import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482723847) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 40136939708425) (lf 1974503)) (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 8855378520966094717072) (lf 140203773485231)) (node (node (lf 100615985504407) (lf 117661166649416) (lf 100615985504407) (lf 100615985504407)) (lf 135801968320663) (lf 6241869907) (lf 17114816731)) (node (lf 10805829783) (lf 140200551866551) (lf 9371950412022486253726) (lf 3178761))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 1368229) (lf 1925325) (lf 16846266603)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 12953460911) (lf 46734814781461) (lf 1007667)) (node (node (lf 17593863929864) (lf 15436734566) (lf 17593863929864) (lf 17593863929864)) (lf 12953526425) (lf 68725987057755) (lf 9445872513900345131228)) (node (lf 6509830169) (lf 12953575609) (lf 141302345474265) (lf 3178785))) (node (node (node (lf 188423) (lf 105563317338136) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 14832771277) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 9003002018649834291348) (lf 2056371)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2072769) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 864779649745617040) (lf 1859779) (lf 106993846205060452603936802) (lf 3162443))) (node (node (node (lf 10268844169) (lf 105564659515436) (lf 10268844169) (lf 10268844169)) (lf 59926672416781) (lf 1827023) (lf 9298240007368016167084)) (node (node (lf 14295441557) (lf 14362894422) (lf 14295441557) (lf 14295441557)) (lf 1351829) (lf 123709622509781) (lf 16577650871)) (node (node (lf 50579682574356) (lf 16913399932) (lf 50579682574356) (lf 50579682574356)) (lf 69823216705591) (lf 69825498701855) (lf 1157564759124345056)) (node (lf 8338730055520019054755) (lf 117111747289221) (lf 9003074083391570215076) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 548871) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 43985364615176) (lf 1876169)) (node (node (lf 1433735) (lf 13893025846) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 5704933395) (lf 9372022478413690945710)) (node (node (lf 118209782145171) (lf 16107765832) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 6376087579) (lf 2072701)) (node (lf 12819095707) (lf 140200551833759) (lf 436900847076114464) (lf 3211535))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (lf 1368201) (lf 1925315) (lf 16040943787)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (lf 11879686289) (lf 414377900465750036) (lf 67076786634802)) (node (node (lf 88520954929289) (lf 16913129596) (lf 88520954929289) (lf 88520954929289)) (lf 549473243359494170) (lf 8389369947) (lf 69826438225983)) (node (lf 35736342700049) (lf 141300197744817) (lf 9445746397716005191888) (lf 3326247))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 13758931085) (lf 139104127639781)) (node (node (lf 46730922074131) (lf 126456722931776) (lf 46730922074131) (lf 46730922074131)) (lf 1466531) (lf 51682885648406) (lf 9224480056518695862450)) (node (node (lf 3959644179) (lf 125359358771296) (lf 3959644179) (lf 3959644179)) (lf 1564735) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 2617548835) (lf 42336097181701) (lf 15504007331) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 11543371820) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 53331750395921) (lf 9298240007367613317292)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 34638307680279) (lf 123709622509721) (lf 8389615707)) (node (lf 1302559) (lf 96114251522628260181950494) (lf 105784551419033653416149022) (lf 1157563658807279808)) (node (lf 11611185315) (lf 8412670170696942895236) (lf 61029808136231) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 13490495625) (lf 7449976939)) (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 14430150867) (lf 16175194289)) (node (node (lf 7896026205551489900678) (lf 14228774996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1515703) (lf 14832853203) (lf 68727664902236)) (node (lf 14966841503) (lf 1581121) (lf 123710025212121) (lf 3326223))) (node (node (node (lf 11074117765) (lf 1966215) (lf 11074117765) (lf 11074117765)) (lf 1515657) (lf 5436448837) (lf 1941613)) (node (node (lf 1812111379) (lf 16107651130) (lf 1812111379) (lf 1812111379)) (lf 16174817457) (lf 121510599237781) (lf 2007251)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (lf 12819325083) (lf 68725987057741) (lf 69826371108926)) (node (lf 87046201075363972919787536) (lf 1597507) (lf 9445746397715736690848) (lf 3326257))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 122610110881943) (lf 16443547861)) (node (node (lf 102265185853586) (lf 139653010145376) (lf 102265185853586) (lf 102265185853586)) (lf 69823350956091) (lf 1135028616763703500) (lf 141304359002305)) (node (lf 3615787041520735256611) (lf 55531042086981) (lf 59380406698052) (lf 3227987))) (node (node (node (lf 95117487743109) (lf 123156845821996) (lf 95117487743109) (lf 95117487743109)) (lf 3288719403) (lf 12396644407632502259728) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 1966275) (lf 47832446984211) (lf 47832446984211)) (lf 34088551858198) (lf 119311307448473) (lf 8523833403)) (node (lf 6375612447) (lf 140200686117051) (lf 140202833862875) (lf 3219847)) (node (lf 15369281699) (lf 98530627489893313900199942) (lf 60480052314150) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 1695879) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 12175328519692063703106) (lf 7449960491)) (node (node (lf 3288473609) (lf 139650191573046) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 14430134419) (lf 17248952529)) (node (node (lf 144128933447761928) (lf 15034081376) (lf 144128933447761928) (lf 144128933447761928)) (lf 12416639129) (lf 14967070875) (lf 141304224653533)) (node (lf 35736342749209) (lf 4362584096) (lf 123710025179345) (lf 3277079))) (node (node (node (lf 13221798021) (lf 17046757502) (lf 13221798021) (lf 13221798021)) (lf 58827026571307) (lf 7315497029) (lf 68726792429645)) (node (node (lf 5570224147) (lf 13087801408) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 8117540287063797563540) (lf 2023635)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1532077) (lf 6241820749) (lf 140204310388959)) (node (lf 106113677861009) (lf 811075) (lf 7181475939) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (lf 24741897609229) (lf 778319) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 1695939) (lf 117108257235091) (lf 117108257235091)) (lf 1466533) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 6241394715) (lf 139653278580836) (lf 6241394715) (lf 6241394715)) (lf 69823350956079) (lf 69825498701915) (lf 141304224686305)) (node (lf 11476983971) (lf 97926681079912863791333380) (lf 15906676963) (lf 3277151))) (node (node (node (lf 112159850864772) (lf 138550008840236) (lf 112159850864772) (lf 112159850864772)) (lf 7449468971) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 84023517546408279781031942) (lf 17047249022) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 135802505339063) (lf 1008925627905540248) (lf 16980599019)) (node (lf 4228112407) (lf 140200686117039) (lf 140202699612375) (lf 3285391)) (node (lf 1876133) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 11543085063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483354682) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 43985364631620) (lf 1892553)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 1728595) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 7010591510958326464662) (lf 8255152219) (lf 17114816699)) (node (lf 12819112095) (lf 140200551866543) (lf 1843297) (lf 3211529))) (node (node (node (lf 4630683653) (lf 15033171975) (lf 4630683653) (lf 4630683653)) (lf 11879637129) (lf 1794255) (lf 15906726059)) (node (node (lf 14026940553) (lf 12482895930) (lf 14026940553) (lf 14026940553)) (lf 16174686383) (lf 50583239802948) (lf 811091)) (node (node (lf 88520954929301) (lf 1966159) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 6510321755) (lf 2089087)) (node (lf 4362346513) (lf 12953575601) (lf 123709890961569) (lf 3211559))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 15906513101) (lf 132507057873125)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 1761367) (lf 1859795)) (node (node (lf 7969822190145161560200) (lf 16107880534) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980123821) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 1008894837821472912) (lf 1613893) (lf 15772459235) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 11543273516) (lf 110511187435657) (lf 110511187435657)) (lf 59926403915789) (lf 1958095) (lf 8855504637150434525356)) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (lf 1098979476094877844) (lf 119311441764553) (lf 2056315)) (node (node (lf 50579682574348) (lf 17047617662) (lf 50579682574348) (lf 50579682574348)) (lf 69823216705583) (lf 69825364451415) (lf 1157564759124345024)) (node (lf 1351717) (lf 125908377182341) (lf 1892455) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 1597447) (lf 1597573) (lf 1597573)) (lf 10846928735012479320070) (lf 114912455614661) (lf 1974473)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 6107619411) (lf 16175194349)) (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 6107586587) (lf 68727664902236)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 53332622934048) (lf 3244303))) (node (node (node (lf 11074084997) (lf 15435874311) (lf 11074084997) (lf 11074084997)) (lf 1450149) (lf 1925339) (lf 15772442795)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174686381) (lf 50583239688212) (lf 2023669)) (node (node (lf 101715631349911) (lf 17046683727) (lf 101715631349911) (lf 101715631349911)) (lf 549473243359428634) (lf 53332555767885) (lf 69827176546398)) (node (lf 53328528744465) (lf 12953460897) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 15906611405) (lf 130307900350637)) (node (node (lf 5704425491) (lf 16107700288) (lf 5704425491) (lf 5704425491)) (lf 1466515) (lf 47834259308566) (lf 16980549861)) (node (node (lf 6107389979) (lf 126458870415456) (lf 6107389979) (lf 6107389979)) (lf 35738356244535) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 2886000675) (lf 55531042054213) (lf 15772442787) (lf 3342667))) (node (node (node (lf 3020038157) (lf 13892943916) (lf 3020038157) (lf 3020038157)) (lf 15906218149) (lf 53331750363153) (lf 1957999)) (node (node (lf 30238650343447) (lf 15435874371) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 119311441666201) (lf 8389615675)) (node (lf 2214846491) (lf 106115691405495) (lf 105785658228184424664121374) (lf 3162371)) (node (lf 1351843) (lf 8412670172895966150788) (lf 60480052543558) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 12282355879) (lf 14564335817) (lf 7315742819)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 14698586323) (lf 17248952557)) (node (node (lf 7896026205551422750854) (lf 14362001487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639129) (lf 16846135515) (lf 8389492828)) (node (lf 1318945) (lf 35738356162593) (lf 123710025212113) (lf 3326229))) (node (node (node (lf 13221601413) (lf 16912449543) (lf 13221601413) (lf 13221601413)) (lf 828759099600830600) (lf 6241787981) (lf 68726792478821)) (node (node (lf 3422724115) (lf 138550948364346) (lf 3422724115) (lf 3422724115)) (lf 16174686353) (lf 119311307415701) (lf 2007219)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (lf 9224227823600260169882) (lf 6510321741) (lf 141304358985919)) (node (lf 106113677910169) (lf 565315) (lf 9445746396616225063072) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 125354526933016) (lf 40133852274697) (lf 40133852274697)) (lf 26941055131685) (lf 1695823) (lf 139104396091597)) (node (node (lf 5704425477) (lf 13423370312) (lf 5704425477) (lf 5704425477)) (lf 12550824099) (lf 122609976631495) (lf 2007269)) (node (node (lf 119857371898002) (lf 126459138850916) (lf 119857371898002) (lf 119857371898002)) (lf 35738356211759) (lf 1135030266232471756) (lf 141304358904033)) (node (lf 11476967587) (lf 55530505150469) (lf 59380406698020) (lf 3277139))) (node (node (node (lf 112709673787525) (lf 125355869110316) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 132506252353741) (lf 13503516619794991923246)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 30239925518358) (lf 123709622395033) (lf 8255266875)) (node (lf 2080595991) (lf 106115691372719) (lf 140202833862871) (lf 3227907)) (node (lf 1417381) (lf 98531217785703672605851654) (lf 16040911015) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 14227767303) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1695949) (lf 4501501009324950700074)) (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 1369121227842879504) (lf 8043744303020015894674) (lf 9445818464107209818288)) (node (node (lf 17593863946260) (lf 15301640271) (lf 17593863946260) (lf 17593863946260)) (lf 1581241) (lf 9224371956933029675162) (lf 17249050861)) (node (lf 53330676293663) (lf 35738289045536) (lf 123710025179297) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 94568200896536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 7315628109) (lf 68726792429613)) (node (node (lf 5570256915) (lf 109964048269376) (lf 5570256915) (lf 5570256915)) (lf 3959873587) (lf 9003002018649834406036) (lf 2023603)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 2072763) (lf 8389369941) (lf 140204310388927)) (node (lf 123705863905425) (lf 1614019) (lf 6778806307) (lf 3227973))) (node (node (node (lf 9731907717) (lf 139648178307096) (lf 9731907717) (lf 9731907717)) (lf 59926403964965) (lf 909391) (lf 139104127590573)) (node (node (lf 14295408787) (lf 14227767363) (lf 14295408787) (lf 14295408787)) (lf 1466517) (lf 9076770979996205891734) (lf 17114783927)) (node (node (lf 2214764557) (lf 16108011622) (lf 2214764557) (lf 2214764557)) (lf 69823350956063) (lf 53332690034719) (lf 141304224686273)) (node (lf 15235080355) (lf 117111747322053) (lf 130307497681093) (lf 3318163))) (node (node (node (lf 112161729912964) (lf 139649520484396) (lf 112161729912964) (lf 112161729912964)) (lf 4228243495) (lf 123709085524113) (lf 140203907735783)) (node (node (lf 87421443301523) (lf 13422420040) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841255) (lf 1008925627771322520) (lf 16980599003)) (node (lf 6375596055) (lf 140200686117023) (lf 140202699579551) (lf 3293443)) (node (lf 15369281669) (lf 8486466157489704943750) (lf 16175128805) (lf 11543830572))))) (node (node (node (node (node (lf 1106053) (lf 12885426183) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 40136872591368) (lf 16175112393)) (node (node (lf 1695889) (lf 109963377180726) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 118209782161559) (lf 125357748158536) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925158) (lf 6241869851) (lf 16846250171)) (node (lf 14966595743) (lf 140200551866527) (lf 53332690051105) (lf 3227913))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 1450151) (lf 1925327) (lf 16040943843)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 50583239802900) (lf 811059)) (node (node (lf 84122774184073) (lf 1966287) (lf 84122774184073) (lf 84122774184073)) (lf 279255615845777434) (lf 68725718605909) (lf 69827243663455)) (node (lf 6509830161) (lf 12953575585) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 14832738501) (lf 139104396091627)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 1499315) (lf 52232641470487) (lf 1859763)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 2072749) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 1008911880453079184) (lf 46734412161093) (lf 15369789603) (lf 3244363))) (node (node (node (lf 13490069641) (lf 13087637548) (lf 13490069641) (lf 13490069641)) (lf 486413501586505740) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 119311441764505) (lf 8523849851)) (node (node (lf 50579279872012) (lf 139654889193596) (lf 50579279872012) (lf 50579279872012)) (lf 69823216705567) (lf 52232909938719) (lf 1157564759124213952)) (node (lf 55528357404707) (lf 7822338331541218279556) (lf 61029808365639) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 10847144907794593103878) (lf 14564270279) (lf 131956832239816)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 5839151123) (lf 132507192107217)) (node (node (lf 6715326495144419672198) (lf 139651399532616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 8389607532)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 53332622835744) (lf 3260687))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 13221568645) (lf 13221568645)) (lf 1351817) (lf 1053962173398220994) (lf 16846250155)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 121510330785941) (lf 2056437)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 549471593488007194) (lf 68725987057749) (lf 69827176546366)) (node (lf 53330676293657) (lf 17248559281) (lf 9445746397716005191840) (lf 3309867))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 14832738445) (lf 139104127639725)) (node (node (lf 1677893637) (lf 138551351017536) (lf 1677893637) (lf 1677893637)) (lf 12550856883) (lf 51682885550102) (lf 16980549845)) (node (node (lf 10404369013426501148690) (lf 16107962464) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356244527) (lf 1135030266232520916) (lf 141304359002353)) (node (lf 3422871587) (lf 46734143692805) (lf 8634112179769926238370) (lf 3178833))) (node (node (node (lf 3020005381) (lf 116559775957036) (lf 3020005381) (lf 3020005381)) (lf 8707655931444491223180) (lf 12396576851988690042896) (lf 69826438324327)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 123709622493385) (lf 8523833451)) (node (lf 2214846487) (lf 106115691405487) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 15369281699) (lf 1630279) (lf 60480052543526) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 1695751) (lf 1597603) (lf 1597603)) (lf 15503581351) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 1140957193) (lf 16107618358) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 14295916691) (lf 16175177937)) (node (node (lf 1253401) (lf 14362992726) (lf 1253401) (lf 1253401)) (lf 12953526455) (lf 14967070931) (lf 17249050875)) (node (lf 2214846489) (lf 35738289045536) (lf 141302345490653) (lf 3211543))) (node (node (node (lf 11074183301) (lf 16912539772) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 7315529805) (lf 59930565189677)) (node (node (lf 5570207763) (lf 139650460008506) (lf 5570207763) (lf 5570207763)) (lf 132504104607889) (lf 121510330671253) (lf 2056439)) (node (node (lf 101715631349897) (lf 126458065109076) (lf 101715631349897) (lf 101715631349897)) (lf 1581243) (lf 8389402717) (lf 141304358756543)) (node (lf 123705863954585) (lf 581699) (lf 1859683) (lf 3277119))) (node (node (node (lf 9739988966106397196292) (lf 126454038577176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941055131661) (lf 663631) (lf 139104396091565)) (node (node (lf 10182981044251920580612) (lf 1695811) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12550824083) (lf 9076798002144061571270) (lf 2007253)) (node (node (lf 119859250970779) (lf 16107995236) (lf 119859250970779) (lf 119859250970779)) (lf 35738356211743) (lf 1826911) (lf 141304358904001)) (node (lf 12013838499) (lf 55531042021381) (lf 55531914428452) (lf 3342675))) (node (node (node (lf 112711552868493) (lf 126455380754476) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 123709085556881) (lf 13503584176538449985582)) (node (node (lf 84022336846697872777953286) (lf 16913031292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34088551759894) (lf 1008925627905638600) (lf 8255135803)) (node (lf 4228112411) (lf 106115691372703) (lf 123710025162911) (lf 3252619)) (node (lf 11611185285) (lf 98531217821735768159698950) (lf 15503777959) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 1679555) (lf 16040960235)) (node (node (lf 3288604689) (lf 12482797626) (lf 3288604689) (lf 3288604689)) (lf 11879702701) (lf 1744981) (lf 1007715)) (node (node (lf 13745371906056) (lf 15302516836) (lf 13745371906056) (lf 13745371906056)) (lf 12953526425) (lf 1810525) (lf 17249050845)) (node (lf 2214797329) (lf 35738289045536) (lf 123710025113761) (lf 3195163))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 3984911095072614285324) (lf 59930162339885)) (node (node (lf 3025491222364862709779) (lf 12885549120) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3691405347) (lf 9002984002601856041108) (lf 2056419)) (node (node (lf 7969822190145161576596) (lf 123159664394326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980074669) (lf 8389369933) (lf 140204310257855)) (node (lf 123708011454617) (lf 1630403) (lf 7181492323) (lf 3227975))) (node (node (node (lf 10268778629) (lf 100067101294636) (lf 10268778629) (lf 10268778629)) (lf 26941055082509) (lf 1712335) (lf 130307497500845)) (node (node (lf 10268876933) (lf 14228676692) (lf 10268876933) (lf 10268876933)) (lf 1515669) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 6241394709) (lf 138553901154406) (lf 6241394709) (lf 6241394709)) (lf 34638576148527) (lf 69825498701911) (lf 141304224555201)) (node (lf 12013887651) (lf 117111478853765) (lf 16443613413) (lf 3342687))) (node (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 100615582834835) (lf 13893173320) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 1794139) (lf 16980598971)) (node (lf 6375858207) (lf 105015911309487) (lf 8265145767599913156766) (lf 3326211)) (node (lf 11611185285) (lf 1646665) (lf 1892581) (lf 12214255623))))) (node (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 43985364631560) (lf 1974501)) (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 6107603027) (lf 9372026984762365821102)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925142) (lf 8255168603) (lf 16846119099)) (node (lf 10671579287) (lf 140200551833775) (lf 53332622934096) (lf 3162383))) (node (node (node (lf 2508919334607006007301) (lf 15301640199) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1515687) (lf 1794243) (lf 16846282987)) (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 12953460909) (lf 46734747664404) (lf 679987)) (node (node (lf 119307280507029) (lf 16912449615) (lf 119307280507029) (lf 119307280507029)) (lf 549473243359494186) (lf 6241869909) (lf 69827243663423)) (node (lf 6510092321) (lf 17248559295) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 15906480325) (lf 132507057873069)) (node (node (lf 1677893651) (lf 125357211287616) (lf 1677893651) (lf 1677893651)) (lf 1532083) (lf 51682885648454) (lf 1728691)) (node (node (lf 3959676955) (lf 139652339056726) (lf 3959676955) (lf 3959676955)) (lf 138551351525548) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 1335331) (lf 55530505183301) (lf 15772475619) (lf 3260747))) (node (node (node (lf 13490135177) (lf 109962706092076) (lf 13490135177) (lf 13490135177)) (lf 11879686315) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 30238247673875) (lf 15301640259) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680295) (lf 123709622509769) (lf 8389615723)) (node (lf 50579682525196) (lf 69823216672815) (lf 69825364418591) (lf 1157564758318907584)) (node (lf 55528357404677) (lf 8412634141899923931268) (lf 61029808365607) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 11745419427) (lf 13490512009) (lf 1925227)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 102157552558725185994768402) (lf 16175194321)) (node (node (lf 7895918115861830975622) (lf 14227767375) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953526455) (lf 14967087323) (lf 8389607516)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 53332488618016) (lf 3293455))) (node (node (node (lf 10000375941) (lf 1966087) (lf 10000375941) (lf 10000375941)) (lf 1515697) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 121510599237829) (lf 2007267)) (node (node (lf 119307280507017) (lf 117661971955796) (lf 119307280507017) (lf 119307280507017)) (lf 12819325099) (lf 6510321749) (lf 69827176415294)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 15906480269) (lf 139104396091621)) (node (node (lf 5704458261) (lf 139650862661696) (lf 5704458261) (lf 5704458261)) (lf 12282388643) (lf 122610110881991) (lf 2072821)) (node (node (lf 102815008776339) (lf 138553498501216) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244511) (lf 1135030266232520908) (lf 141304359002337)) (node (lf 6644097059) (lf 55530236715013) (lf 1876069) (lf 3211601))) (node (node (node (lf 5167751181) (lf 117659287601196) (lf 5167751181) (lf 5167751181)) (lf 1433647) (lf 12396644407632502292496) (lf 61030076833839)) (node (node (lf 47832447000599) (lf 1966147) (lf 47832447000599) (lf 47832447000599)) (lf 34088551858214) (lf 123709622493337) (lf 8523833435)) (node (lf 4228128799) (lf 106115691405471) (lf 123710025195735) (lf 3195139)) (node (lf 11611185315) (lf 56630687899719) (lf 56631426072614) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 1105999) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503646887) (lf 876635) (lf 8255299691)) (node (node (lf 2214731785) (lf 138550679928886) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 14698602707) (lf 16175177905)) (node (node (lf 144128933447761928) (lf 15033172047) (lf 144128933447761928) (lf 144128933447761928)) (lf 106115288719513) (lf 16846151899) (lf 16980599021)) (node (lf 4362346527) (lf 4362584112) (lf 123710025212065) (lf 3227927))) (node (node (node (lf 13221666949) (lf 17046683655) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 6241755205) (lf 68726792478765)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 9003002018649834406084) (lf 2023651)) (node (node (lf 119307817394313) (lf 16107864148) (lf 119307817394313) (lf 119307817394313)) (lf 12953542829) (lf 68725718556749) (lf 140204578693311)) (node (lf 123708011454623) (lf 680003) (lf 6913040483) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 16107372568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 59926672416811) (lf 647239) (lf 132507057627309)) (node (node (lf 10268876947) (lf 1597519) (lf 10268876947) (lf 10268876947)) (lf 1515699) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 2214813717) (lf 138553766936676) (lf 2214813717) (lf 2214813717)) (lf 69823350956087) (lf 53332690034775) (lf 141304358772929)) (node (lf 15235063971) (lf 97926090784102505085681668) (lf 59380406452260) (lf 3211615))) (node (node (node (lf 94567664820356) (lf 16107536428) (lf 94567664820356) (lf 94567664820356)) (lf 7449485359) (lf 132505178579089) (lf 140203907735787)) (node (node (lf 84023517438318590189256710) (lf 17046683715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279253416822489110) (lf 977398781112287384) (lf 17114833147)) (node (lf 6375596059) (lf 140200686117047) (lf 140202833862815) (lf 3260675)) (node (lf 1351813) (lf 7896134315035445444742) (lf 131407143526599) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 14362001415) (lf 4630585349) (lf 4630585349)) (lf 11208532105) (lf 1794253) (lf 15906726115)) (node (node (lf 5436219409) (lf 13087752250) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 51132995625029) (lf 1007699)) (node (node (lf 17593863946248) (lf 15435874383) (lf 17593863946248) (lf 17593863946248)) (lf 1515673) (lf 53332555817045) (lf 16980484317)) (node (lf 4362346521) (lf 4362469408) (lf 123709890961617) (lf 3277083))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 14027432133) (lf 68726792233005)) (node (node (lf 10134659219) (lf 13893107776) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 9003002017000365523092) (lf 2056403)) (node (node (lf 7969822186296669536392) (lf 125358687682646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1581229) (lf 123709890978005) (lf 140203773386943)) (node (lf 123708011454609) (lf 1728707) (lf 6913024035) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 102266124582956) (lf 110511187370117) (lf 110511187370117)) (lf 59926672416805) (lf 1695943) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 2007225) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 17593931038732) (lf 139653412798566) (lf 17593931038732) (lf 17593931038732)) (lf 34638576148511) (lf 53332690001951) (lf 141303419248833)) (node (lf 15235113123) (lf 125908377247941) (lf 15369543845) (lf 3195235))) (node (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 135802505322663) (lf 6376104027) (lf 17114816747)) (node (lf 10805829787) (lf 105015911309471) (lf 9371954918371161129118) (lf 3350935)) (node (lf 15369347237) (lf 44535120453701) (lf 16175128777) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27d6108823286df0dbc04849f38426279e4f3837313e31aec18549ef84220b3c18149ed8c16232a4f5c28313d3060c04849e786e60c0a4f2c60b10ed278e150809093c3124c25d49df890a129a4eec6d909b11e763f9879c93b7036c4e542a7854e07cc18d823293b325ec17149d793ae0a9c15588ca93af2184158887693ab13c406c813e93a714bc25547ab8fe61eaa4e8c1f310e5237646e8016939f16dc2ea49cd903a244404849cb892a030a4b8c8d3102625c244fc89f1006005a4e4c60b126d271e3058954938b0384278813e93871b3c36a89389383260c48249bf8316054a4dec3610e5d26ee03e84190f1226e63f987c2936f0c14184818d021d26d62a384ba9367124426d49b18a5e26a60d3858a93471bf436449838c0e24224bdc2cb0592005a4bac1870182043247dc49109b11dc624884d48ed7036424a84ba87e314ec387433d837602420f7c98312160cf433d81ef110a19dc33e866b07e21d1436c8907110a240435d86ab102623f447d88110ed602443b88847063e26a445d897511421bac15d834b064e1c344d1897a92eb0c7c19c886712ea0b8c06280e111fe26be24289ab8a7612924d4c2b103660eba3b8c90701de26b410282090ee222ec158831b075e26a40c9804f023d1dc63b8899d1356228415d834b05e126ae0b488fb10220ce4433819f019a0a644bf811e933b067c1cf497f80fa015c3c387f10f011dc60cf811a8ed7241c4428901056626ac45d89af12fe211c07789ad120203bc04988fd11a623ec46888110412081c4d886a7057e13243b589b3023604740d6801f1206129c4ca899d11fd1dae001876b0ede1db43b887810f12015c03e8171023d25fe1598061063e25fa4d8c093120223f446988fb1022045407782f106aa01f43c387890eda1dc43c0876f136226cc08d81ad1206265423e85b1133a13da4d9c8fd11a6006c068811f11fe06b4481899d132926c6468881100ae000c063811c935f0acc0498907110a23ec4688811032602844bf831f108e03bc08f811b0036015c3c0876d0ed61e1c4d68209040e01f4001835501660bc24d6c5ed0d4a0bca4bfc907135208142f685b712fd26ae18d83af014206e419a89a9108e228410280ef05760bca1f8c67b120e204c47e88d307f219f447d88d110220d2439d83f111760dec1b880911142024c15a86eb05760bc417780e5040a0824103831b064e0ca411a80b702e601f43c487710ede000c00c89a900c2211c077833f1202219c26f89750d861b1c24c81e1002d26a6483823303e6219c4bac1e303f224143dfc5b7133d0fc6335867b120e181c48285b70bd617b410483f10d420aec450870d0c760ce443343f1869223ec468881105e226a44ba8399072e0fc40b6809d0f231efc3bfc07d0efe1e424d4c34911f620444bdc2f1073205b44bd49a78a6a162a4d2c1d90439268e12b839693430f0c25341ef9306242c19e867b120e19ac36d81ef0e89267e31d85d2933b14fc2a2842c933706b41cc41ef83de25fa4ccc1f905c5265623e85ae83df0ddc45d838111421bac40983490db6234c2db85ed0e1a1c3c102863b10ce14ec47f81ef108e07f60cf839883df1b54162831301c20c2417180fd03fa07bc00b49838d9e0cf433b89950db6221434588fd11a61c841a0833b130622ec4508903132f0d2c4c04995867a1d144ca868b0e41265646988fd0cee260c48183490682260445d499383ae17324c8c16702c201b40a48147131f000c03e876f0fe61e224c6c0030eea1dca4c5c5430a9610b24c1c5410a9210b219ec74713060cf448188bb069226060d3839892e70204041838a867b1d0436d88851302242c19e88670dae241c36c89010e8e0d2435c86ab11fa234c47d88d1102225cc318864f0c8a194c482842d0b6e13f42a0851b028a0cc445082bb131623fc17885d101de0f0c42380e1097d262e15d85b705de0bc419485d30ba2081c07886f303ce0f444c4c00308321dcc3f787c492e71d04355898112161b6c442833d0db224043a383490d7623f446987210a3a151c2a0854911fe10b4242897305120cbc45082490576074c17884a501de03144238987863e0b8a4c2c5470e41260e4c083411215260640888d111f61d043a383490db2240436d88850dae241c19e886712ea25fe303890492eb18ec2db85d30ba21c3438981e703ca1a8437386e9086e0bc420c80f10f961df6001877f0ef90cf63a38741067a195448586db110a18c436b89070db224044ba88bb06e225fa4bac63104a20d2447d88110e1a1a844ba497f914225f6375870c867b1d0436d888504a21b5c48386d912021d1c1a488fb10220cf41c18379114222ec15d897592f603cc178433d8e821b5c48386db110a09443a383490db2204c47e8975067a02440b4837b117623ec408897b85de0e5c1cc820912f302744bbc07d05361e1c3f887ae867b2214480834911f62344408808101260ab434d846508fa240c19e890b12ee1a7437586e70dd222841b888bb05de0bc44b48209040e03c403e86070f1224143b8876f0f86000c20c863907a6174219ec343067a0e2a4bbc2f10c0e24142db86a9098a14d42c3497585760ce445049738cee18bc35b874092e307ac0fb801692df228445688a712db0f2c25144298852005a4b5c0ef099525a6079855f06aa259e26486a705e1) (q (ReplayFast.packedGroup 6 0x285e18383050202285a577c0fd02712bb6109830495d7144428784d495d30dd41b9809093c70abc4f14ae78db61d1c3a284630d82189c18282170d092b961c3838901212b8e082814095c3121456fc3ef09952b76478842c95b7181c333474980c202aa3a3c7490d6a1d1a56cc60b09ed2b5e30588ba95ab18ec3894ad38e1e1a7c2514ad1890a132a567c63b12a9154e01682328a9b154c20f854c959b181c4a44acb8dca1c3a401c80301212b2630388ca95871b843644abd8c52092a55cc48b0aae131a4f9c6e50e5d1eee3f787ba8f0b1fbc3c249d98dae1724364497b8d6a1aac329872082d30c544f9413589b6137424b857e82630284014813100d100ae55c890d030606040b48193106e23dc4958abd12a22b0c467802b026204d402e897b0a6a0e7c1cc870f0b1e09d437486e708ce11ac4dd497b92ca233c41c88f913b2087c4bd833b060622d444c8ac786960e624ecc83911f21b3c4ec4ac58c521a6a561c1b300552b063758abf8a6a1c3a55ec1b500551f2e3e5841895771ae425b4ab980ce00aa538c5430a3527a61848307051a27a2208c303060e087c0e1c6ab05c500ae0c9804f10b600ac062812080570dbc41c80a10822013c42d8069005608c41148abb0326216c090811f03862ae436a8abd097d070e072885b107223e449685a3038613ec27c81850daa2af44b182e30c021aec5384abd81ca1b1c35c84910612251c07788989577064c09084c11573033c49d4ab78c7629ba260c6d505c61b1c25e44b989721ac42604411805a10440344ab581ca046a559c6b506092ac61e584a6955f16f42df8988954f14b42524aa38d3e129254fc0eb01ce263a542c3cb15092a6610889b6951703bc1784a1b87de17ba508c34b03f9262e077811a8e2b1c542f9c6f7125a1be447c849f1276262c50d86bf0d7a1ab42f98aaf12b117ce37b8aa312a22a6449686f911f2127c49d898b143620e437e86c10d7e1af435689630ca611cc1a08345151612dc25d8aa514220f8406d82e10106029400b824d0d3607842f9868895171bdc24f893b1546254435688f9125a258c54c885b0682233c1a2887b154e1be44c586fd116a1afc2708947153e12fc1e186c10d5a2ac454582e29563078c4e78ab0953f20e447c86c10d6a031406d80e305ba046c00b80e501de226454f83088f131e2403e4aa38dee20e447c849f12761afc49686f913161ab455984bf01c6036c00b8aa70dfa22d41a082dd119e2a7c551839895671bdc5358959154e23e44968a1b0dfa22d437c83c3088e10fc1a08345119e21ec54a829512c61a6c3008a8b07321a241478aa2956318044af4aaf8cb20f7c25f82e10bc12aae1e18aaa955316dc2f54a998dee2a9c1a088cf063e1bdc24f893b0d5a1afc49686f911f2262c0708a1b097e0f7c4ac83c30dfa22d436082e303c6273c4af8a9907312a9e37b892d0df223e424f893b1316286c0c98aa910b62a9c4a881a7155b0d044674aab939e2a22554c6f70682067c4674aa58d7e1ab45524aa78d7e1ab42778aa58b6610fc25b4aa38d821ad41a4834b060a2262550c0ff01852a7e102821111320aec1a582ee953b0a041264a998d821ad41a4834b15312a6e305890c953322641888a97842e0c1254ac1a7073d127e37b849f14c92a4e1108308952312142524a8f8eb6258a24fc6f7093e2a3653489588eeb042418447738312055224fc3cb093e1bdc47c892d143610bc37e88b511ee20dc49586c10d5a1dcc0f18a8d05c51dce53e85d501a6032c35185b90b76000c25187730a4e1dd43e2c7c508312a361a2887b0682233c4b18a8b86220c7c300889910b6257c0cf85b7139e282412f85d09513257c543c60112c5127e06286f711f224b450d842f11ee20dc49586e314fa129c25586a30d4e121c244849f068a21ec0f381e50c6a2622542c5b70ba12a0e08284da950306b408d4a7f8a5e29da53ec5d50d46129a53dc5550b1129e61e589de94ef0f2c2554a75820a0c1a539c10506320c1a538c3f909bd29be303895894db194c4b14a6b8dee29a6303896294cf04a41194a6586de24323e3c21106091de620c87790f8d093e14381d9049d298e34e85d2867b06d419e4a61820a0c2252fc04100860bca52ec5d30d3a1c3252cc54314b11f060dc82af0f811ed603e83690f1a1fa43da4a5b830a02940484a59892612fa52bc101012129560c9839894a70d5c1cb4a51892612da527c2a30121293606f84bc94971af43a142a5856a0a9404847c186420eba3b6c76d0f82106224fc6a9093e1742524c5b70ba5291e17882ef01e20824103898e948b0fec30183f694871b943864a418312054251fc6110c2a17420c5c18b0a3215fa51ec485099128ee202809b080528e63788326946f1a843974a35926e1d644984a3386c20bc2518c6e1060d28be3e18418945b1b6c1834a2b87060e140484a298c162532513c74f144b15cc36c874494470d84467436f8c16258a1b6c36d06dd28862ae872e943f0e041834a1d84260df41814a1b8df21bec2164a1986f20dec0484a178426024250ac631142714743904a118b5216cc0c281c0941f1b6c1c48306941b111c222872094171bdc3904a0986960e52503c703066528163728a038c761c32500c6eb0e1d27fe34f870e93fb27b445d49fb939e231a4fcc211059e0c224fbc20f0465) (ReplayFast.packedGroup 6 0x1f825ccc83711ee26ea5cbc82f11de26ea5cac82311c626ea5c9c1a9073d2e464aa89490ea62562516c37714592e3e165880a971b0edc1d984a294bf297c3fe49a1818a26825c5c91b11ce209c4dd4b8980a604825c3c5c50bc1181630283e4970b06641cc4b8385760ca25c0c35f05e12dfe49480150016004c4324b7d8aaa1cba46bc91111ad29c637d86f91096002c5384b7b8d96193c3904b3b96ee2cea5bccb390ca6232a32fc6550cbe2b725bbc64f0cb22b764928adc9677255448e8653002a002c59d4b75840a17b25b9c0e5060d29c642586f90df629c25b8c041007e047a5b7c43312c61d644a844338e9e1d344a64431886610c42554b6d877e0f04364445588aa11642c64b6b887212aa5b2c4a5086e129a3aec75d0eb62532286c4870296149c5b2850c96d30edc1d984a696cf06641a78398951f1d445474b65890e13fc2524b618de205ec5b0417182de05c439745618de215845b04b6387aa1dba28fc4870a3e12925b0c3650e5d2d7e0a285550a35235e00588d696bb0d440fe4b5b82920cb259cc8bf16712d661ac835b0ef51db6236876d0f992d5e378835114412d5630e868496a702fc0874b5191120054005801310152d3e0678b4d8a5e12925a5c6f114410a161428684968311ac2338b4096931dec3de83f2968f16dc2f74b45879629f2522c00b14892d0e0c481910a352d062ac85611375074611d85bf03a12cfe24480e701792cf643588770ca62a860058aa09677004c3f44b39802a004c00587f2966f0b2443247ad81ca28ca001c0030f5a08fa550c013002a1f7a538c01500262112522c0150026227a46bc01511ad28be11e87c2940f15542c549a58aaa1d123c8c3cd09550fd622b879107e9263e35686bf097523e647189171046263a47ac6e513e60e641cb870f02e213fc2b4809d0efe1f72478c67f0b8e18ba07dc0d901fa03ec09c8a1d00c2024236ec4d709b21b741fc48ed859a0e0450348e981b22a82118c22904620c12472c44b088e12fa16ac05b0155053e36885e081f70b5424a80fb029e030a470c7130e1a14a429e86e70f89237635686bf0979236635986c7097d235e009881c91a70eec25f40179062005a441c8251105219641a8864908b1fdc422480b8ffe202a3f9c8070fe5207640e88dc8fe320843f847ef905a1fba3f4c8290fd11f8e41c87e28fbf1fec3ef47db90261f6a45cc6fb14e1206622f8a44885b206421647d3902e1f4a3dbc03d0f6d0ef602683bc876320341d8480f809626921fdc45f07f50fde22f83f687f3117c1fc47d590321f521fac45707e90fce22b83f287eb0ed41fa43f3876a0fca216c80f0859005600a842c8017002c2164013802610b200bc8f1002d220e472801690cb23d400b4845908a005a405c883002d1fce45c80168fe3238400b47ef91da005a3f4c8e9002d1f8e47c80168fbf219400b47db91a6005a3eac8d9002d1f4e46b80168f6f202c00b4427884e005a1dec3bd002d0ec61d88016877f0efc00b441d883a005a1ddc3bb002d0f061e080168f631edc3d847a98f6e1ea23cdc7b70f351e4e3db879288331f6c20c407d8fb601f2001c7db00051dde3f48776891f1fbc24747a58fde1e923cbc7ef0f2d1ef63f787bc8b831fcc2e047d18fe628ba3b7c7f30edd1e1e3f887868f931fc43f145c18fbe1702247c7d1091d1e3e3ea848e8f171f4c24744198f92106203ec78f00f91e1e3c3807c8ef71e2c03e40038ef6000a3bbc7770005285e18c8a16953f010454f47c388b61f0a557c3b9155d25fe01f897e954b15145524a71892629c2522c3bd148928761668a1c94670aec519420b8086082a07ac04101e90836021820c891f0edc24745c18772170233ac45b0ce911b622a846c87b30ecc1ec467388b619ca2b6c4590ad915a622c85688ad711642b543d787660f5a02bc03f00ad015601f805487eb01141fa43f3808a0fca237c45508dd11c622a847081f3010407c40f7808203da595c3811655296e2308a5a94b31b3452c43e587760f92034c04700d1120622e848088ff117423f410f8092043a089c04902250436024810c8223012408849a5850e2692342c4630d090876025821c8aff11842bf449b877e126a1f3c3bb07cd0fa61dd83e88d0f118c34349938782264a2e6c3c10b99160623085808afb11842be43fb877a0fea1fbc3bd07ed1a26231868887f30ef41fc4abd85162af2098c0470261062e230818a92eb01244ba4b3586ee1d541d74b3395461c3a598c5730b592cbe29d8aca965b121407784c88f1b1e3403e4b2b8db61c0c3a54b298d6e1aac2f049b9883226e43eb4b2781de22a23b7c76f00052c9602d8232964715543a549eb814a27aa590c5c503c12c7e372870a963b04241834b1b8a76280258cc3c315a52c5e2b982ad88f2139c2d4429f855a0a7c04847c3883219cc3e187f30fc92c56030874902861134017807a96271b84085830696231b043a24b0f8092012c41c86db06192c36573874504261b041824b0b820a135a401c8a510052c2628e8a00960f1b0c35f862e960b19dc3a14b039402226a580c06102712bfe2b3856313752bf6303887689bb19fc3a144d789ae1ae426e4afb81ca04f257cca0111611e363f4878c95ef22ac45a855d11510fae1dd83ea95eb03941794af3890a128a250c6a309421752578c51d1595))) (q (q (ReplayFast.packedGroup 6 0x1d1c49686f1064e0e5c1298a48998f0aec663437d99020df40484cc983c6174a663c36105dd331624184a498ab1b0462a4cc387c62362660c6430cee1a6a61fc3cb187d32fe3aa86770e8d2e3e1648b8e997b01f43f54cbb83ee202a65cc63b0e2132de0a28324996b181c44846058bc211143024cb38f1a1e6407c4cb18c7214c43894caf99020c140f0828907191946328864316fd311646e8c448caf195c3238b7e992f1c14311833297c317cc36685430e412c061908b009357033c4d540fb801a03ea59fc00f17c12c4636d8b108193032459f49b5892226d25ddc5cb17752ea638186ff0e022912334c52d1595198633084210cd112a62548ba8985b11546164c85876632125a0c4591681157e22c855e976f11645db4aff88b22bfa286c6f50a1903ee18c80fa98af1b5462b4be180222f825dfc3b7177d2f563688bd4973324ac5cc4b9792462e5a4f4cc6f13d100ae050802a9533003c54c4b1187122c425d2c6e91749074616081d0967f0afc59f4c8d8552325a4dac6cd136931563aa8c5498db1b6c6364c278db2309a541c6e115052eee1698bba87eb01141fa48e9893223a259ec64d16791dd637087748cbf1b84646464d8c9a197a5bbc64916ed23c637f88f0954321ac5504a45914a2912625c04b189531163828c44982b0b1c60a4819809a20621fdc04d07f50fe602683f8995b1ad435b8289052218ba64cc92d00163262655c50f0b0132a63188a84994f16dc1e585d4994b031409f4ca381ba32860fb82e297df2fbc64fcc2f022500ae01581c497bf03bc5ef4c9d810201840898140993714fc2a28014993324b400a80130fc52fc65f884ca964b0abc5924c9783ea2c92206c4df081a13624dbcc6f136d0fde02683f6992b2ba4589809086fb0b34109837d0609324e36384d49923033c53f4a9980222a62647c23d0c35323624c810909bd322e23581af0b1d32262db8a1a990f281442c4c85878e0f3c4c44c838aba288434f84c699030c240c6830498ff1c0c1c0874298fb16dc10385ee98f714ec3884c798e861d040c8857c98ef125463a86c705c531d60f581f7077d31ce28e871297fb2ff425e4c71897a12ec22283e698df0124025830898db084c1c3830498d7078c1714c698c4a1b2254cc2cf15311f1e16787c68d871b0c25f4c67892a02fc25f4c65842e0c22628c0c118a1318e15c86a898c3072c1054c5f86b219c43964107820e283a62ec52f0b15316e0f581f70fc51ec63d887ca98b30f544bf4c57897612dc06d83ba98ab0de433e874298a7118c230874089530edc1d984a898a3061c08749b589c226d2627c5710e021d12626c2cf04320c22014c13d00520502625c5f507f1312616783bc988f1b9455f477585a21dd24f8c381068d0c0e4f88302978f124427086cd0a8e2f1a622c6fd0e0e2dfa621c42d002600541df83bd0fe215cc36c84df09aa13a40864c418dce18cc3864c3f894e1a8c2e84c3d8a4615642c54c3b840a08ca3f0c5b90fc10c2e19082af05422ba40488101061530e607e89d4986f041437084e5136530d61e58c338a762b4a341c6d70d0530362948c0c84371b7c10d46838d060de43a14c31863204040a04c2f8286060409f4c2d84ea163c2c5809f02fa1dea4c2c6cd130930ae2b986d909a930a613b82730bd93026604870c984f15cc3a9874098471d040c88742812f026c04b858c8f5f0d4c1aa877f0f0e1ebc61185210a621f2c14d8c258dce18dc3864c238f0e1ebc38787130dce1ba44dd863f053530860d6839e964f2c9c08f49ff8a5a27fc5534c1f810601a260ec3ef0999306e3eb856a9833148429887d0982f063c0864c1585920b2c44f4c138d4e132a608c0ef023d303e2908c0d8dd21c3a605c397073e2f441a981af1375157e2af855713752eb62aa8bac98131a742e84b11830206145884c0198021742603c1a1134d30160828a8309ae1b1c39a83069807031425d4c018d3a1c2a5ffc0e109812ff61e185d096232c441834a4b8dae19ec3a98a4b0bf12fee22283ea826b135c26d81350d8e06445894bf78dda2fda5fcc491096d2fde37789ba97eb013c2034bf3809e0a541194bf18d4617aa5f7c0df097a00b409f4bed8a8612ea526c3dd14992fae0778a8b0d4e13225f4c3ef0bd52f9e148868497cb06142c0496f890a12744b74be389221b225f0c2c906222a625efc1a102352f760fb8428975b2eb43a04bd585c6130416582c917a92f6e07285550db92f6636384ba97af17cc5bd4bd587c60eea5e9c87d0dd6225a5e8c355179f066c1cc4bcd851a0a3c3a14287850e07641254a4f8566293a5e5c3c308292f260c0810c978f12dc5e2c4bb178700dc1f348dd91ba11144c74a578d421cb210dc31715d20c14183821b14ad2f06162831306112efe245848d13112ef626584cd091a26345db4bbb848e07825dcc2cf05a20eea5dbc7c50aca1dea15ec2bd057e1dba5dac5730ee12c16382875307021b6c5824bb38d5e1b0c25e4bb18d021d0a5d7c3570e5d2eb633585ea975715743954ba98956147c1e289ba974f174435184a2974b1494387435f8c2a1aa21aec35f06ba1dea5cac917172905ae1a7816b07312e8e1618ba189121aa20b5c16b06512e7e13b87c2973b16e42e84b81857603ac5c04b9b8cee1bfc3a047e18f8a16ec4c6464186c21cb220cc6410832) (ReplayFast.packedGroup 6 0x22a41f7840491a70efc4694d4781ca28f20c5c2d10315350e1a88d429a8b182c4a14d438c16350c2ae894299bb2ba466e83029a87182c39786f1116135065a68d3f89061a7c5be84de9a7b1a7439285ec9a7716dc69cc2570ba516162c283989a6f311c49c4d27876a0edc46f855d098d33de645858b0b0e1cbc398819b08ce19c45fb4ced85320e7a5eec04719ed1a1e36f82c5062631bc10b8bc1060a041407e81270c0234dc67682910d0e349c0f58bdc9a4f1b7c10b8bc1024e041418982c51a4d34de35785c919420f0269ac6df042e2f0407e8105058a0c4c640830518de1b3c171833b03d607dc1c68d3387820a446764d3181ae03743f948899186157410b86df1a5e1a7c37884c91112226a697c55d042e1b7c510872b069219ac18286c519d934b60cb81a30ef52f3e1ad8bce9693115c5a44d2b80820114568881e9a530d444c04c4d8dbe3132693c2e30c061b5427a418b89320424061818b0cbd349636a82e31a4707dc6384d218622085c16285c903d632ba68fc0db01c62db268ec233024a136a68dc60110ad34662028a3b00a9345e08284e5186e00a46244d07801600546834d158202283a185c2170615137637f84dc9a271c042bc874a84030f8c100814e9a2301840a04d0f837206cc0484d0d805a31c2685c7010af21d02684c3490731341e00988449a0b04f40a1810300c20242681c00b002600543f449e9801627a2680c091123a2c4a67fcc6f123a244267ec083038933ee1a4866b19f315543a3405980b2050a67bc063012133d602e8029027e248401a823299e708a40a04b9f8c222e7a1f2c02d07c932662b78c9899e318241fc4cef8dee1d3c3a04ced903217e24f5c53f13d5171e33f85c70bf133ae1c08a2499d3252c300894c99cf181c4ad4ce58c921782671c60712a533862a58cd699bf0e04166830c99bb084c0484c4985a231224f5c54509c227ac0058013077a1dc2552c4e11549336e27385b0999f1b2c2a48cce99b3002c00980150fe1335e009800b002a220a66ac3e307be10b4669c013002a0eea668c013002a002c3f74ccf8cb2282a64dc5c50d91309e33d8c26943f0b3450f4c958e9e1d4c4b04c438e06310a629c0150fb5310e16686c896f3232c3228b7898531d345bd4c178092013426d457b923a1d143a1857b178719f40484ae98092012c1814ae5818a046a53ac20514e70d241814a4f8c62282a515c349144928662a58b38942f305c26a462d92d615b21bec62d03c101e603c837c93c701e44f149eb80f2326a185c079061527a603c8c42925b01e464a413580f204d210dc079043524a603c8a4e801701e4005401380f2004a07dc07901f5005603c8014924b01e4574492180f227aa48ec07915c9246603c8a2a922b01e450c491180f2285a14fc079053d23f603c89e8854b01e4152433d80f20cf21b6c07906d9024603c809091ab12dc01b84ba917f12dc25d8a0d1785145e28b86c8914b0d441cc488981ca21ae1668308902b0d2c1cb47d58dc20b34539408f89ca023a3b2c3ef098d118e29e871288c3157451e445d892a0efa229c55d1361109607284cc88470b1418982e2883703f4184408d8dc229d203cc8bf00f224a4230845d011a118c49287590d360a5421184250836114c3b2892d010a0d441cb445388ba023423189250eb21a6c14a888908a60e5a3b2c6db18a5118648c88bf00f224a40d3808d124a108c212845d0836118c1cf8399052a1a6c3a6892d06a2021619d8a4480f322fc3b2891900f20214444445388c2118c1a48357125a1d4c3a3408591aa205422988a5125a1b941ab8a530e5e1cb45218acb0732184413b843b09fe05c404e89ba80f31d9445f82c5124a24643848391011a021420d86070c160c4448e88fd124224b448a8a0510d607cc6148c351222038407180db00d201e43ea823303b209b2614c2e30daa30d44884921811a249422e846108c61d4c595869b05560d1a452c08d124a117423084630ea61a6c3a3829506920e5a3b2c8bf0eca249449686070c02182c48e892111fa229444485b711aa20542298c4117a2333c290853118161f2c3e88c290fae1f943bf8675035e027c2f5858d07de15b2667cbd1188216dc46a881508a61c4c3878c8b0c721ba44dd8c291815332e2968adb87962b4a452c46108c62cac56088a48ecb160c45f870907220234492845d08c61c8c3b2869b122b181c1558915123922fe046892508ba118c45f82b10d361d543af875b125a24646238928922b2814435484b89ca1dc2349c3cb0bad0236492808d0846193432b8631067225f4452408d924a1a4c046445f85321eba113c2991375023e0708bd4811b2494212841b011a22fc30383410ccd0236492808d011e181c48e408f844e21ac212841b0b9e199c3678391040a18c422f84610c02182c110892111fa0cec66588a511120b1410882e30e2e023c496884b0faa197c6448914909703745ae884a811b21ac492808d084a106c56d4ccd8fa20a5c14c8788811b2494211842516760cec0464c538dee1d34629408d8682180449086310e361c5c665888906220b14047892d011a182c47e408f8db6314a046c5b7102a114c047808d0e460e3418283030dc2039448a83ef17e2132c5a3866d14921744245848d03923212665c8a5117e023c046846108c60b9415d834b0716)) (q (ReplayFast.packedGroup 6 0x35dc6a84135826a231418c80d503163134444418b826a35a44624135858a0c6406a818b008e0174030845d026a1b7c626821712222f04640807901fa02446908d3288bb019c02e804701c21b5417181eb03f21174638413583160184162831901aa04d435c8a7f01ae03f4061813d02fe071253fc6e10d56019c0278c831af20c646b282c51aea24bc4808af714fe0b8a641c6e100ce181c4a689430aba32bc4d88934826b062c03082c50632035409a80d701fa23f409e413581aa0c640c5806707f204d40278d2f190635e64a58931120624f44a483ef07961012641c067190635d62ae831908a624d46af88fe9907017416283190fe227e40928c829a5f0b1418c81f90da60b8c09282291781062e162831901aa35dc6a8818b0dbe359c3018601129a0c6416286df042e31345e080e5060a35dc2fe8d511a5e24bc4808af7127e08cc490814314ff031453f4d5181c21b5409f82e3194601240f58c75077612f20c5c18b1aea1b846a84d758316035418c8d7700be3546305894d1a8a24dc5ab8669194b22c45a6c33b12c1017e18c810500be04d44fc8d508317035418c8d77058a2d3435586e1194a252c4988903127a317424283ef05c603744418b2f0422132c4a780e50676062c0a04ca58dc232944a1895b195f0c646bd4ca5863232bc2ae86071aea254c49a8ca5120d35d66b1855d1af1358e2ae83191abd32be3708d750c0e24fa5a6c3f901aa0c646bb8135195e252c4988903127a0fbc56880e5027e27e45a64caf81aa0c641fc81351ace35dc6b18caf12aa35d44ad8d7b9ac224226bac9410b6e35d2657c2c5063207e436982e301ba005c10887c70b8a32bc19781e09aef035c07e813e9ac70c643038d6312a6250449a89070aba32961e58a3d13be03946524d638c0e0c646b185b71aea15746bb8d79936223fa6bbc3191af2035c6bd8101191224a46bb4d7b9ab62f026bcc319185e04fc49480fd191235de102823303c6329c67b4d75858a0c644978901079617540f18a7f1a9e031436782e29ac7358c49f4d7394aa05026b8cc47119927564ea80df077935a64648d6911860c642ae8d5f13f935a6464831901aa1b8409a83f906321b8408280d500ce05046b48205026a0fb43048b47118d34be2ae84c90d3e34ba6b7c0c5152135b6023813e9ad728f426683ef11fd35a6435818b83160c0a6b3c0490096021c0448ae910d60e326b2c93f12a6358e4828d618aba357e1f78a749abb2d5c4504a75884a29d209ac105026928662a18a18989b0c4c16286df020a028409a8c4d1aaf035c6a8c0dd077934de11a81e098930ce443c405f8dc2041409a80a1027e0fe402f8c4881431b84082813f027a028447e4687813e16321b7c6c718922a0a06ac0d506321a1c4af88cf1a6e0b141b7894712a224ac47b890d09ea0fbc36a80e105c6078c0f981f910f625642db8ab9191217ac2ea8a4904fa0f1c31a87d11a9b1f9433a40af891a02bc2654d4383d208cc14e82a9012134de4a883190dc2041427284eb13f224ec1fc82c51362155432f84df0fc6316c3588d5299fb03f4514c2211781062e0c18cfd0719035618c80d5058a062c08280fd024e317417186d5145213d20c5c0d50d0e28a40c54c5d83d607dc441418b858a252c18c83f91206062c49e84f507de1b5407082e303c607ac0f981f703f221c4441894913962d1c4e78a05040a0f0c4a78303067629643b9418b86321b8427289f91262062c06b8b4d81ba220a0c5c2c50316220c0fb82e30d9e1b4c4a78c3512911e4e3b787a30415035618c82c501aa1e4c072810501fa049c461855d1aa2230436a82e314e707ac0fb87f28f27035434388c90f26230c2ae8a7309e223042428c5d018a2d3262ec4f11182019c2ae83190272064c62e4a7391860b1418c88bb09ea0fbc36a80e105c607e446384c7168e1a7c1028a730e5d1e4e34382c506321b8427284eb060e23041fc88bb069214bc69f84a5094603141e588c703f21b4c17140d581aa0394024810501fa049c16283190f2613c4641846119ee0b8c62389c2990724bc57b82e30a5e1b3c6414cf783d607dc40e4af783d607dc3f84793858a0c6427a86d505c607ac0fb87f10aba353206ac0d519ee1e4c2ae8d371a862bda69bc4f1125e14bc19d8c83959625123c9c4f119061e4c5ab89b1114d320e19d89b11a6d1e4e4d8892e81ab33dc16283190d0e045427a849d0daa038417181e303d607cc0fb81f91aae320c22c85590aba237c480886f0fe224fc05684951396069c0a289cf14920f0c1e383cf0c6a12fc3e5851d0f2603540b04d57928221d44a98b57140a355a6a5c33b12b9320e67b84f50daa0b1418c80e105c607e46418d4b06920d4418188a9114222b46adc2051911320e67b831909ea1b5416280e105c60cec641834904420c0a641c9f31216320c4a24cf7858a0c6434386e109ca13ac4fc8c6f060e0fe467b855509be197c3588c75077e354e06e82e299ef0d246a9893511fe236c40d890f19ee14d439789390de2356619d88a69aa7354c39786e50de2355e4ae8d55867622ba6a9c72f0e621bc422d8d5506762284400889d1aa53556398845b13e623cc419890b1aa714bc67b4d51947a230a53ac4c70d3e1a8c3978a750bdd353e62389449a9b234c28e89a89a971cbc37888a11152320e1f78c829a93) (ReplayFast.packedGroup 6 0x328c07a8cc505c503d60f181eb194e239c3f480ad0f2a03d2662c485018a29e45b2895717160d140d1887317470a641cd47999a5635f44a2833b127e237c1a288a90b6e0f2c4e78a8510de1bc45d181e703ca097c62f898d1a5a0e6a3cac7950f321f443c683c5147532ee1da83b90bd532ce24287649957346c42a47d58c16211a3b1c60710a517c66af83ef0e5217c219ec2e115d20cec0f581f7067a219215bc2c506761f544a282b705c61aac36983051966255c102821709e62574644890a856f1f5457482c501ba035c43282110f8e27bc35b81270202048c09281e10466091449482b70ec602a42d88cab0b650cf607e8303143a087c19e813899672ba448880610376050a54bc6df152d32362858489029931265f788b3068a217a5f7c33b1891114e0f981eb03ee1f7a0d2c4530e460e440158851034a07f25cac297044d06961a888ab067606922c2c311112d114e391839108a501060208cb288a700ac5ca8bef06920d5c2c28669112e32342298944991b0c4416286e1060e03940678a8098ef20ec19c883e97df266c2c24b9597de2e5419d8c4b96ba22aa605c1f703d6005a5f7cbef17292fce640892904652fbe19d80cf035a26041a4835101aa0b1422988a916e71b8408d831116e52e560158b9517db0d4419d883e972b00ac4c08850934707ac0fb884484f709ec2f64227984a089a412c7bb07ad1856035815e8b830f4425545858cd221621cec4850d5109560908bf30739023e5e88ccd181500ae047895104aa259429a808f119e09544b2802b1132254449588f7106e1c3c38986eb0dce1ba445a833910f618fc605829708bb2f44612822718150956047802b1132233c4a880a58676265c45a408f8056023c46280a5129e09542c2893d0dca223c1ab89f30e5a159c2b183571596294c1cc8a43013a09dc21d86111729095604780a504a90f2636282e284ab24c40d2cb2f129d0296015808f111e23140d2831f01c21b341ab8255014a0f2422e812887930c7c41280e10bea0b2c164888300ba2fba12ac33b063e03841a2887111561394278893d120633a415d86f106ae208c4718917198e28cc51c832902d6317c39683970732081c07280f10c320954129814b02ae0a640c9813911f226ec02783c9004d06960478931118a00ac447833b11560aec37883571046238c48b81a5198e28cc5d7872d090a03c42b1827d0d52179c0e78615041a1e8c3e8876f0b822d9401089a2978b0b2c06b82e296c3170c67241a5911e0d5c4118917022a1bc415d8cc714661cb45b0827d07320ca4696814901ed023e0478d71034a023c015887f0676226c1b08bed014a2f125f6c4e5178b2d2c4614b418d9a124c5f6478f8efa1e3a2fac6d518ed161618f86d501c2139424884bd09761614222854f0a1e2f1461786bb058e0b2457d84d9068e0ef40818a4d038a0fe42fa8c8c811f00ac0478d7916812d5e30589609683311c44b4a5581c211746a88495138904a652a8142811f06945a0802b1af2023a052c31f01c21b3424884bd0976150c2c28b57178a30bc35d82c915f6136460b83bb025207dc52680a5189608ca617c31f08ba35425e2c00d1a652d5e0c2857e938b0b8c0fc8d248b0b0c7c0708143027a011c02e845d01fe3312047c585063e1b34248808f00ce271452680ff171e3542047c6cd01c2124425d854b097a0cec43e86f1063e03543ff872f0aaa34cc65d808f07ce01740528d6511292d060d2802b09ca35e42c248bd86ae0e622c2c88d06762d5c43e44a9978a2fe20d2c02b034a12a444588c10b0a24e2254c1a5005612a433488cc814b050c61780a5038912a63348d79112d06966708d7b19c235fc19d889b068a0694430423787a218f421e41a585760d843788329147208dc11e856106c21bc43978805116e22f44fe852f1682163c0d281570951360604f858e9aff35e46704d7d88b611643984d7b918235e61ab89809aeb181c2fe895a9ad321d4300887699c300ac43f888b19c234bc19d80d5034e21f4378872f0aba22342aa86cf07361ffc6998cbb0a5e069c18f888711021ff414a8297053222546b28b8f10160b8c0e380c51321359618f805d194608cc57d860b189534ce18f80d7093203fc09f80670db933860158ce11a5f0d1442e4ce1805621fc44087fd034e14bc19d80d510fa1bc4397855d111a13ac4428ce111220f2c396839b147e163c14b8b4099c3181c44a4cbb83d632ea07bc79701ed2f6e5ed872e998b0b241dd44698ce61f0c3f684690efd16163728357159616145d74caf83260e6a649c485091203da641c10309ad313632288d6983309cc13b8a5705dd2bee35d8c92950f150c6704a7f8082010c17a403380660f9a4d1c3d115e610ec2eb488983c61752343c2c71345103e04e8686826b21cc1e5886681ab0d5c1a8887c805703540c5802a80f330943878c190f1100ae09a802b1275017e20783f8805704d446789511072035418c82c5034e14bc02f805d00c2019c015890d00f2162c2aa8a7f128e12141f784a515a2031457d405f826a2a1c09a80d5063235dc4a8852f00be251c2428889018a1292444c13501aa0c646bb8c5b058a0b8c36786d312ca256461a8a6480bf1b8402f407992be1b7c10b8079178234844444a7f8dc2041405084d9018a3312444c0fd0fc5062e162831908ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc0c9890909e6019c0a080e51466354219ec2b70fc2069419e85639afa29fc1cb83990346065c60c8976867b2cbc4798d7d14fe33341cb8399052e065c3c6807d0f121f643f58471067a1cb2238c69d17ee0f44218c63d0ba10cf647985830e5e0cf433984170b7228fc2b483d5090a0af4354433d97de331215bc7e101ea2cbc44b833b10fa1bc43968b2f112e0cec43e86f11a5e225444087fd110e33341cb839904ee065c03e87890fd60adc3398d95147e0b0c1608b62856f2fbc444415b907a056c19d8345107e20ec113c6f10576364c51c85b7072e094c69c415b90b21fd44218849044d03d61c88723034a0adc6bd815b12aa1f8418c87090f2a18044a9860b01ea24120adcd7b056e1f840d2815b1afa0e5c1cc84310c160c4c16287090e460e444088d830f2a0a5c4808d251a5a1bc43de833d07e635c456880e518c910c618986cf1afa160c391839102ba1c941fa833b068a1e5423843f5832e068c1e58bef052e34b41fa8785080634646d780d3086105761e58a7902ba2bca238c3cb1afa217c431886f0de2158c397415b8fc2069415b8d7b1afa1c242c1872307220b141898dc1199a0e5c1cc8795052a0a5c0ad895b042e34d463280d7024a08de605823282b7065c41787870f9a0c4c47780f5067a11c447a8bf702b6057411b4dc1868a21da6bdc2b70fc2214c42b834510760e5c30088550faa2fbe542825f194d0ade15b8bee9aaf2cbc4ab4c878c16242a15bc52506260adc597860112b92fbe42c884910861fd43f0822692df003400288448fc31f845f783511ab11f865f787e11af5222630588848fc32fbc1a88349190e1b3c19d8dc11aae22b440088a306260b14450896f079629e429c8527018a032c06987e111120b8a643cbed17dd06963918391005606944264bef97de255c597893297df0d5c6438bef01aa0ce442e4bef990e0d445f78dbf914e0ce44364bef858a0d441a48d9706260adc5f78d8f115d2fbe5978bee990f0d5c6df8c87140a225a643c349058a321c5028d8f12b9370641f8dbd115136fe50289389b7b0b14189808c990f0adc1898c869b770bbc1788209040e2a7a5f5c55d17d5366e35f86f90df6366a6dcc2bb151536de26f89750a352e7e5218acb087613fc5cf4db581ca28c26d9c63f0c6e1f2a6d8cb5313dd36be3c387cd08dd36b607180db110536ae30885bd0bd5304e0778c129b5312546384da795fe1caa5edc6f117b628ca609cc131515315e46a8c569b4b038c06d87ee9b47038c06d80169b4313fc24584c69b3f1d645bd4d9d80720eea6cdccd5096d31861938c8918be318202cc0df00b13666033805d18e1346e07180db10891c963ca881e856f14940d283911b320adc39186e50f2a2514305890b07de1c9215bc525056e0fc445983510c0e0cf215bc5250c0e0694391839107e22fbc128833d06920ada672c1f71a350cf60d2872307221e5407a8ce4856f0cf415b4045808a010c2f74d99965e21626cbc35118ed324e64986a89b2b1cb433986191471364e15d8cc714721cb413e8619019a19cc3d487ec9b2318e42e84173928a041442c404182e602dc0204d8f86222a5a632c3110dbe31926c6c62b03be1732518c3111461295e52b8a8a9af70cec06a4d77801600545b6417197ba10520b6c16d02e21a8417840cd85761bc46bd8cc6804f03340134d65863e359252ac6d514a933fe36d8cfe948f29fc5234027879e009a234c45b08d1359635b8d6497e731bc5f949c58daa271245fc6cd117d1e56189879494ab0c7c52a47e187721f82690c6df1a4133d60028cf48af71b6c2bd4d1f8daa347a602c6e11809350e0078d4299ff0c6467f430b8dbe0c2a5a4c045169129362788a4c9a270c4c6bb4ca3863e328a343c6cf0d0d310e36d8c42960306e45804a878a8e2a1a5b0c6cb16c1333e3a78cce9a171b646894cdf8db2342a50fc6db19bd195e36d8a1e89bb1b5c26e45c78dae171a328c6550cad11263278650806711240194b8f858a2e3a6c5c06104653626024810b012123d634f88f492f30af417848f596ca2fda2b3c19f019e046a292cb2f12c1089e372872d034a160c113839704ee23d2113cacb0a4a14dc37289f30e5a0e5c1cc856704ee089c4bc4d8781ca2b42530c6e114c1361630f85cc98a7004c0058c529b070d144334d7f8ace1dea6bdc327039608326bcc3b307721742506ca0d07d5009e03681e700a2009a6adc5490e41158e24289df18c6158c25180d3019614e43f04c63890a318c6ad4a7580c2050a392c69d0e4a29d26b8c9071acf182c4ad45f98bf20fb42654d658d5e1af42e48ca316d9356e24289df0946031406980cb0a72149c17187e11111355e3058d51867622c2699c33b1151349619d88a09a3707ac4324795858a13a4370810501421e544fc8d5699cb0b140d28cc50d9e0d1467084f300ce35dc3058d45090a34ac6be872d18be1cbc33685630ace23bc605887705c603145b28ccd137533864688811120a240443384850e5a317c397866d199a2bfc29c83d1094533360d18ba2998b2d5c48547998d6e18ba3cac2c509d21b8408280a11506359c4fc80dd01ae0efa07ac2c505ca34ac3cc84851abe0fbc26580e50f2a03d434e87258e4a17aa07ac5670ac60fbc24284cb1afa1cb462f866d01e91e5635586cf1782356c4ab40f587de) (ReplayFast.packedGroup 6 0xe144f48541092e0cc428d4b4f8ca6356a59dc60107f101060cf8040965b125c2bc8db68887110c2404b2399ae19144a64b1796ee2cec3228954961f060c1c54a15879630fc50a84aa95371d4c58b4a818ea611e42b98cda94db1f642b5404180820e62509cca9127d277e1c08304815708b4055497f8c1604d2495c2c50acd1e5618883048acf0c4463743d98c0e17321a6c753112901ce3d68ba517290106020807307b21e544b280cf12c60d3428e852f16de2f5c4ac8a7915350d3602080cf152101060678041069a25fa020c04100e60f643ca8b6f12c90106020807307b21e54367896480830f64039804112a225fc067834d858a01cc1ec8947069236d4540404180e60f643ca8965019e251c020871f07b21e54039896514da258c3228c990c62193c4ac82ad187e243204ac4790b51010603983d90f2a2594067849f067622d40cf834d12fe1c8428e812105ca01cc1ec892b019e067c2b3816102ce0254020497f80e60f6444c834b116a1e5419d896490931d3c2be47eb91560d2c44744778cd62c8a236c34b112d01ce039846d08ed147e04c897e88db11b436d83d9093e0d2428f87450aaa351c16288488c531454364446d88da147e2428b4f086511b6236851f0696121419d8b4f1155147e2428b4f111d0a2e314828b0d0911b628f83d9093e0d2423686cf112a033c3f589df0a8215c4390868b0e8d277e44a8b510c8a282c28e8a908fd715244bd451f87b21b3c24f83490e8a1d0c6278555165a225433b851f16a1170621685c088ef01cc23b86db0ace0b141728795069203942c2830688ef1e5444b846d81de159a039c46d06960d240398477111a250c1ec86db0d9e127c3a687450e86155433b87eb136224f23f5c74d189e336428fc6530a92282a23bc07308da067c1a4834b0a3e11da2e0c0131aed147e16283d9161e1b3c24f86d914620c443e380e502122db40fb8ae505c511de1ec849f144e1b6444a888f0e9a06b43a2852f140d01ce2368795128a147c3ca834b112e1c0437f8b7f069e0d341a48961058a1b6441a8a3106221f1c63685c1021604244328d89032624a4039805b08ee02aa28fc46d069a0d3c1a5851f035a1e5444b8945069217064b082c5124e20cc5188d8f062231b46c4895d0126182c1cf890b12ee181c5f789568a3f1e544a28349129e3254512446d86921e544ef846d194a1b6c3ca8349137e147c4d588ab11661d343a285551361147e067879516c606b41a482cd16e511b63ca8ca506921e544df89df0a3e1fac067846c8a571804103895c8a3f208c0d68b7088db0d243ca89df13561b6423688ab116606b43a686cf0e8a1d0c2aa85790cee29143298a130b1511b63ca851f16d211b228fc33b112d11b61aa83530f2a2d8c5b2846d0a561702236c1ad07b20e7c090851f01321e343c389bb12ee1f643e686350ada163461f846c96cb1e54303833b12ad2d8e19d894e93bf26ac64a8a25137f34cc4a249ab8dee1c0c45949138cf61d2a3d8c9130f6123d63a987450e8615dc5e14889984a2e545c989ba90930c441834809821228c23f5c917035a11523f0c519137d073e3c6877b0f121f644c682bd0ad6073c37486a88f63237c40f89ba8f5b14dc3cb479f957a1d0a143c629050d1e5e31f8712839f073c17945fd91c623dc46f85fd11dd1e561f8869f13551c9631c87128bfb1d4c51243d987b207f22f3c60717150a6e4bb829b10121ec21ecc5fd07b20d4459788b287b30c8c16385fd033e033c597856707320e7c5b88121124e03941a4835706b60d6404c889716b21e343dd879f0e4a16144bb8d8f14620c0c4ae8945040a277c2f8801f0bce0f62392c53916ca32340b0423b858208ec51c45fd8d9e0cec0cf80cf16ba159c1cc839f16e204845b488b1114603941a4835b06b2035404c860711ea0b141888c65146225dc45688af1152179c2db8c628bcf02645f78c58841f083c0f045b983c62922292c1e3139d057611385250d960fd40d2872307220cf4477882f124607e41a2831f067621dc45883510de20e5c397872d199a0a5c2fe895b02ba19b444a8795058a250c171848515fe03145b24525867a14922b1c6fb0a82367a238c60710ad0fd642b833d8c0e089e07a884d0fc20694113890f103624dc1cb83990346065c4bb827304ee1cb43988d3d0c0224d2113c933067a1b3c19d88a707ea089c445425384a634ea1fac8a70de20c7c49b881b121e1c8c1c882e5058a1e54651892f08e224d430588ff07ea357c62f8ccd0f4a35fa238c2c518ca348407e881c867b24cc49c833d10da24dc39183910c16158c4458795126e1b9446d890f0e1a2b2c31c86330a521f2c3d4892f11fe180449a83f50672229a1facc5f18c23224160820a867b24e415bca051265056e30588fe81eb056c07a8873165e0d144ab40f582b61f8407a8891165e255c48d8827067622b42dc815d85761bc41cb8399052e065c69687971466331c39685e71925056e15b87e10ac60fd419e82b70fc203d40ad81a50b060574238860b1a4a16e63788d9288e30e5c1cc8ccd052e065c3058d7d14fe178c12888d107f211c43978ce10aaa13a426b87ad1a4905761cb8a7f1afa05721fac33d1b821f8407a833d056e056c0d285830b72256c1fa860312110fd6491882f072e05761cc815d07e916e61cb8399063e)) (q (ReplayFast.packedGroup 6 0x1b64678864c80f3073c00d885d069a01e200dc1cf0036077c39181cb121d077e00d81cf0e460edc3a98a2a8037054c24886d9039e0e4400d87f910c621a40e5876910e206b41cf899b0bce0d241a587af01ca217c20787030aaa277426f84e307b1072e3a988768037054c0e7839103961da40fe819f06960d2461288df0c7e117c36a81cb09221b64391811516e2147c38182c70d92099417384e307b2006c4ba84d106661d2c0ef862b0cfa092a1ecc6d9099e244c1fc401b8c7e124436c84df0aaa301c36a86d906962dc428f870309220b1c36485b500361804451401b8bda0bb4103811f0236006c06388f885cf1b5436c870309220b1c364811505ce03944ba811b066603140ef862b09762ecc55e84451a161702173c72308be18fc46f8c2516e2099436a86d90e06124416386c90b6a26cc30083ed0bd6228a132c45b197a19d20e5c75309c212442b989dd01ca067c46f863f08be2dc408f811b11de248c00d80c70f121dfc60682bd0ede22246d982f3039607240378264839f054c0e782e710f2225c4a781ad07b225140778961106623cc493845f073e0a5c4b4811f02361e2400d82bd018e0bcc295876e87b325841cc86d509221b641a4834b116626ac16387430e8a1b243d886d50db2124436486250cf60f62173c1cf05ce217403cc88f1336308414b8299035a221c3fe8881125621f45e980789257221c3fe872306461ed40be89a685cf073c39182e7121f0edc3fc886910de21c407781ad0bcd0ede46f863f08be0edc48748df86aa2e121dbc1ad08aa2dc463083b5076e25ac46f490f91c6208c49e80ef08b1117e0d48cec85cf073c173887708be266c4a6445f833e2dc41cf88ef1246117c4a642e7839e054c36c82e710e221a443187f9133630841a4834b0f5e217c207870313490b9e0cf863f0daa124436c839f16e20e6414c834906960d5428f8703058e1d0c3a286c90cd619ec33b85790b6a170421788a3121e047c08d801b135a32ec2f582e7040e115c3c48b950ede1ba405a86a8921f1b5436c870309220b1c36485b506921d0c33582ed0bd9228e4a588eb123e31823d8c01103be1f84199451f915622744518c60839f073c44b887902a60e4408a87b1033e2514077883311e6249c1cf811f02360e644b08299052e006c1a483550ef61e2428f82bd07fa0bcc1fb8205149625741f78207099612344c647b1921e24aa22cc7b108ae116426649eb876a0edc26541cf82a627ac0e788771457160c391819f112a18fc1cf839905320d5441788ef124628ac4a141cf839e1fe4434885d10de03bc0cf85e695370aec1a58a8a8bcf047c1cf839901320d4c1aa8976839f073c0cf86eb158e179a0e7c19f039d28ae07787b18f1a1dfc3ec87b10e1e1c346d9848b09fe13223d8c69f0dd215ac264463f86a60a5c1cb41cf8e46073c3fe8887111a0e7c14c829707321ed40bc817d09921a7c2f3c70d0c7632d20e7cced07320d4c1aa8c250b061c8c0e7863b0c7e30342f341cf8e1a1c4c350869f0dd2297c29e87b101de132c08d811f09920ed422b801b018e073a4f5c90f033e27ac512cac7112927ae4588a2b073124ae27085730922277436c8c170c9a1b544958a9b13d61bfc512874112e606341488090953713842b9849113ba2cc42d48181174924ae2b986d90e060b1c51287410d920e0c31285f70d09243e2b986d90c9a2e6c4f58a9b1675054e020839110da24e40a9890f111624ac4988769035a010449c8b67114e1bac58e870c96cf0c4416286db0702195c6c7830501ca24d4102860b11fe181c4998b93023e16dc5a384010ba124ae020892a921f010443688db1036243c6308b05926224ae3a989368fdb181c49b4153808224e40a987ed0db604541628311167e24ac582893092571b6c020886d11b6206c4878115133630841a4827505320c1c628879f114e1bac03ccb6700f11e7e36d87030f3e23b20a9c7ed0db6010449c886d058a0c444958c6d1a0202040a988a70dd61c3458e8936960b2c1449b4a2b8e0628aa58ec6071725054e16286db0e060e043a28743163a0c142bc828702a52c160208939072231640cf804110da24bc61286db022a2cfc162831118da236c40d890f073e0a6414b839906920c1c6c7830501ca314449a82050236047c00d8b05114e1bac5b3870d0a3e18fc12f83ef03a22ef2582cb05049623b262cc3470e0633aa3f6c041127221b446d881b121e222c630804111161fb450888a68fdb0104498888b127221b462c8c25033e010449780ef126e236c40d890f0e460e7c1cc811b023e0a6414b834906aa006c3c4877f0a3e0af43f683fd05e619d41fb8205149624d4631c3ef17e131860d6839f05321ebc4cd4c598e062894614c34903f92c761688b1c984f15e445c4b3189c22cc25e1c0e50aaa13325dac2210ee92e9605381c08ccb112c3324b93927218ec4994b3d8dee30a2326c4e11769016e3268b3d0c8a21da01dc05b03ea00ea0a9c15311d92e2e367895c96e71b4c4a94b698d9e25125b2c60b120d2d8e06789ae96a31b6c2bc85151532361436446298db61f1c3a28d850c512a06494869a91eb1b6c48e88f4944f197c0a8440d89be10341fc49e9944e15cc36c8cef05222e6c6138b4f13d22c3c1c58a81031a0fe426f86c7092e17024f4cb4f0db215cc5cd8a270986) (ReplayFast.packedGroup 6 0x334207ac75910aa0ab407a8934855b261427780e111ba18a207ac5cf0eb2072c32488c9093a03d44af849f141627a44de84851281025632488c90396224c45788a3171625741a582bb123e23ac415882d12960ab449a804110aa24ac4a980f512be127c3a7895b13d22d3c4a08485137a282c3228cd109fa15c417882ef01e202544838a150d260f2c06981c909462e7429c8988812b13cc04a49bd8a3a128c1e58b64925722bc416894b055a192446481cb1126228c5c5895d11ea257c5358ccf0e9e24ac2a08cd1068a1c7c4ad89b58b8619dc0f8862f06c609243a382810b263302495c82d1296192446481cb112622bc451895d055a23d44af8b3d12b523d632489df119123b632488c90396284444942ad8c9223240e58893114625742a3834b057623b407088551516250427082ac91db192446481cb1126228c5c5895d06960aec4da894111da2a2c42a48ed8a8e13bc3b584bb0d8e30ba416c6491192072c4498997115d1ff616589da8a431ba4290870a832b1bc44de40c982920322075c0eb032a046a324c95b19c60cd4457834112ba1bac19f8a0310e918a637d86f919a1072e0e586490ffa18a40e547fd8dd6072c19f88750e1a18ec67389528fdf07cc4a9879f8c7621d2324c335115d18a61a0895c84ab18ec60441cb839624d412a8b8b16e6359c61a890684ab23240e58935008221543cf8629129620b412a874f0dee256c5a788f508fa02040dd87fd19a2191433b8a808c5b035c5774255919225740e5893500822154189879f058a14ec12a83810cae36f407e8941152203145e682e284ab0d1c46481cb126a010442a83130f3e0b1467f8ca303e602040308bc50c5a1fba0e5c79f11920b1436a81cb062223b417180c501c6038406d87ef10aa08440cf82548397072c3cf86d50c52252c16285470e9e1bdc390833b12561924322895a8c931924668492b8ca6256a324c6f70e9e1b6c2b88c4f09262f6a0e5c6d50f3e1b6c314894b0396151c3a786f7199e2cf43908649125633420e5c79f0daa1b6c314894b0622244c0fc81cb13e22a646d24aa5897e23941f3479f92be23243cf89df926a0576020815c84ab215408d80e506060d2412a479f8c52252c3cf885509de062a3cfc8c912be1e7c4ae8b5d1aa91e7e464895f123e23ac41589df115e067c565839f07323034521843b04ea0d6c444833910e918a646485830c521c8c01588550f3e0ed44ae479f919218a419d8d29115d18a6464895f0db62a943cf86cf0c520c4c5a88cfd17892d461628cff00c21b3c65183130db62f343f7821117e6256a314c95b12be17cc42a833b008224d418881ad0d9e1b6c1628ba50ca619143278cd1092618a45a88bdb8d920e2445c85cd002205425d2c5f30d9e257c416872117c2152c5d28cd11a122e7a3cfc8c912ba301c36d8bdb12ba0c4c3cf8bc501fa1b5432b893517ce0d1a3cfc8c912ba0c4c0d382c5183a2a943f78d530d5a1b5449a8be70db60d1c1c0879f0fc21d1260ec6db0f8e2f1c1a48295073527c61628cff00c2020418986db0da6328c5e287ef0f8e18b44f84aa5954a24d436a88c9058a0c4460e895d11da0b8c0708c0790aa0ed61da898091db0c4436a81f903e607ac0fb87ef092a0d1c32b8c43018236344764aa5980e2a9260ec74d12b5301e2c187090a5a1da4303895317ce2b5443a4be78a5a0ce450088ae97b707ac0fb8cfd0fdd2f3665181eb0fdd2f1e18c82cf0422362c67f4aa592b61d344ae48a38dd60d2c15d83290732056438742ad8d9a0ab44a98d9b1b3e256a156c5cf136a038442a80c50d9a228c248882d12b61d6415688bf07f22f1c35a8aa509b6064c55a42ad8eb20ab42b783db0df219144c24a4b87de292a4eac06709ca0c643708105186e27e44ea813e9793126407f84da87931b541f182030792053a515cc71097a001c5154bb3891a122c5df8c851b2107c600481f10c092ec616580db13892e9625685f4973f1bfc634874295771aac55d4123824602fc5e443db87ba0f6c6694b938dfe2ec25c2c5cb0c460782216c42d002a002c00983bb077e12da2e0c6b90b812d9e1b08bda8c831bc43204b498e862cee144862e96631bac3544b1d8cf631fa3c8c555183906ae02981ab023d133e26783f681a303443c84a4b81de304c5f88cfb099928ae016862a93bf0d444d6c6e513e61cb45cf83969357157426649a58db6277a4cac70d0e1e10ec6d5841892d70aec1778327040a34da1b2c365065205dc397492b92562f9c627447188e2214a495c57119dd249e42b8d9f10a11b0e361814e92270b141888998921f033c5ef4363865e0a241244247848e2af213cc363064e09e439648a389c22fe2443c41f0856199a434c0db14e5202626484c701e62d223fec5710a822652316c2111a85109636d87430d8210941864455800e00bc0898b00876b06b429a8acb184209d45b88ac1181a1c4c3878c070b1e115421a869f0dce05f404f89bb0f1a1ed41da87d90c591ec6162880885470a8c5e682328f5f18ec52e464d89761b1c52a462b993e04fa2f3c0491ad914ae30388308a3f3104612887287b30b141888ca0876f1c3c375885f15aa22b21a6c63b12f909c6380851a82d71bac193816b072e1c34138825712ed0b9e07084ef0285092e0dd8d0f0055077e162830f0609073e0728ae48397))) (q (q (ReplayFast.packedGroup 6 0xe4420e842708521c8c01587ef085b1b3421640b78a12219434180b68a131a0c3f181150a1203140cf839902360d2407282db0dae1b7c1a5880b05ba0c1a284c0050d06010440e86d511a62c2405b87e3000a0f04214841d084e29141df8c4310ca053619c8078816f1f8c0a680c5016d05360028041103a1b3420e84270852234c04280050852010440e8a870d9a1bdc0a687f10db22db44cb8b8e829b00142148041103a2a1c34386db132e202a05bc0050fa610a4020881d0d061a4c54381ad0a3a162c3f1839902fa1edc1cf82750b1e027c3c687d90f121e740b0811b016e14242b6814d0d121a1a349c0050082207436687e3022a1a4c46983230dad1a0e3418005083a109c2148b5d01091a0e020881d0daa21943a787f10082207434183b511051d3e0028041103a1f4c3db83b11596290c28e843b11a603140cf899d181a046c090839904ea03b404c888912ed1a1e0028041103a0efc1e086cd0d0e227c54d8b8f16da1bdc5ae87e28dbf1a2442246d7800a2114020881d05b603143f183bf078210742138429148a2ea40cf86d51a3e310c36c880b13161fc2216c58309de2a1c2164693800a227c37b841d084e10a41a087f30d1235dc5088b8e8d131b6c36c880b15361fc2212ccf908491a1650b84da8d0700141de83bf09c230ac3f1858308521b5462b851d150e2b2c432467f8cfa0de43a345e38bc61a4a142c5e3050919ee2f18d8c8517178c145401b963a006a306c5e316a910362f1840c8bf317e400d46038bc63612300cd65003517fe632801a8bf7363c00d45f7952e006a02fc5e300bd0c2e185801a89bb137400d45c78b8e006a2f3c6830035086e10d801a8b9b23c400d45c993b2006a10ac2150035086610c801a8a5719fc00d445f8bee006a22cc5c90035085e10b801a87f71b5c00d43f98c06006a17cc6df00350b9e2ff801a854f178c407421d8bc61a12044c5e30439021e33d801a80ff178c4c9404d8bc61732025c5e307f501262f18688808f178c306403d8bc60fe2007c601003500362fd801a800b01fc0448087009627342f380050fee13bc2954005854e0014024882100fe022404385e70b06203401e80ef1536200c19d88350672237c3fd819f0c7e117c1cc835708b10016403885500922084153800f008e179c03f8089010e012c4e68807009a25bc077858305ce0a9c4068817001e00140068335067e227c3fd8a330dd62e046128c0d0e1e15ac29e89b885cf012441082a7001e011c2f3807f0112021c02589cd009a25bc07784c90d3e0cfc38687fb0c760be2026c1bd063a0b9a024c07f0112021c02589cd0bce0a9c02680490922138460b84d70db2155441c874f100e0654409474f8bce01fc0448087009627342708491182e1b6441c804d0092135c2aa82a7175e1b9437888350676200a025c5e7009a012424e804b10421d3c02087f709d2135c2b9882b10711d3e0078005001a1d3a409c3351005012e0078005001a012c3a7c807066a0d0444f8b1b1069012e2f380410fee012c41a874f1026001458d89af0a7630540628af3079620a436981f9130d012e153804b008e003c0028049001a0cec44f834b102a0e6414a8193063e08cc17081388e9f01043fb804d008e13cc29d883115a611e45e545e78e9e003c006800510d62074441852f0bce021c03f804700921fcc01581c51362155441684a5018a0c7c09c482d809a01242418485105a208243ac4070acf18042b3486b8e9e179c18f80e1010e01fc0238049038a04e242ac341106920b636c84de8bcf1d3c007800d000a1fcc2f3896f11060a9c044808700fe0e641a5880306760ed441a47ff8db22cb22f3c00f12de001400685e711051e7e52480250ba102f624680bc8bcf06b42f388068e9f003c002800d1106179e0078005001a0cd41a0889f158220d22b3c3ef003514ae070831f0bcd0be62958828854f1ffc04482f90646159c36d8087054e0e343a742a78ffe012c2b386db1072011c15387fb068220d44188607140a20a22b3c7ff000a2e3c2b342f98ffe0224043807f10060be4024804b001e003400282cd061a0dac3f9834910aa0124025831910d50be63ff80490096021c03f80891006287c3cf834906d60be441c800f001a00143f9882d00562152416c00f105620b442ac1fd12dd20b6023804909de35ca415c00f000a00343f7c15d10391e7e3ff874f86222ba2349c2910d1118a603381050c5205a468744af895e12d40a1464983da27d2096cd0f025a05a2314c4eb15c5072e18a82b10eaa2cd436d87c11a1e315467f40958922139425d4073890a25b200dc0951a961924464801b126a010429d8855063e2ccc38980c500e607e43f74073812a0b1c17183390f3e2dca00dc6491192256c039894b0e12072c04a82c7112618a442a819f07320d5c4af8339003518a627782ad8c162952039c6491192072c449891f11d620ac314887500e6318442a4073863e192446481cb11260254163891f11d620ac156862910ea318442a8073126a1b5407082e303f214d456a895280e72f440394629867202522b1c52d0e250ab63248a951191025632488c90396224c457834b012a26044a540f58e9a282a04ac95b115e23b432488c90396224c45788a312ba1d6404a86311716215415680f512a623d45eb856312be29ac1a28549136a) (ReplayFast.packedGroup 6 0x620dac1b5003106de0db80188adf15bc00c45418a8200622d2c5a5003114fe29f80188b47168c00c41bd837a00622cdc59b00311386270801889d313a400c44e789ce0062279c4f3003116662cc80188b3f167c00c45a78b4e006223ac475003111f623e80188b3b167400c447b88f6006223cc4790031165e2cb80188b27164c00c45758aea00622bbc577003115c62b880188ae715cc00c45958b2a0062239c473003115162a280188a93152400c47538ea600622c8c59100311d663af80188b43168400c44ef89de00622a3c54700311d5e3ac801889db1d5c00c445b89da006222bc923001e115c2db891b0c0e248a22bc45708b617aa481c58f0b16027c2af48c588ce14c42c748af86c225aa14ec2a9053a0242455c2d101fa2a4a438c8130426299c0b440198032231419f887085270aec1778327040a08d41494019915e0062447c31910a303f432b47eb8daa0384171424f849e09b200cc8ab00322c6c49887eb10a2240c36a80e11256228c447441b85a2106a481c1f310e1238e268851a8fd71fac4a888710672312a3f5c87103e6010449888af0fd60b1418886db1232232661487c6915f0ce443847eb8fd607f2438c8e300321c2446488c51206214443888af129218ec502870d12a21bac03c88ab058a0c444d248e390e200644a688e312a22814566492b858a0c4417148e391c6240c42888c9118a010449886d500321c24438892b125a01e44a482c5062218ec6358a48925b240c42888c9118a010449886d500321c2448980789257006446488c51206214402089310e1236b4108807891c7240c42888c9118a006438488e3042e223c03c8951122f0d5c4d648c9922e0064438863b119124a616481eb06360b8a492c4d50e8e00f404349198daa36b41714903929a2b344a6860b0032246407089310a76031453b8902923321c400c88af129218ec48c492185762cc248fc1b914e9246600c89190e1a006418f853b1262006437588ab058e1a7436a8cc905c524760f1891492331c4c00c491780321c343758335115523e629e87969107139452a4823858e2952208c2c5062605a458088130fb2104409c4005862e0012348c27f0ce90a8e1fd80870e85095e29d8cb8834b1394050402b810e1d0200cc919003200ac44788c5129e0cec3f581a503f2252462e82e103c60d1443888ab19d20aec056831f05de0bc44e78209040e039412b8193032e068c09c88f900ce0f3c481425785760bbc1038209139e16dc2e980ad072a248414c825712620c941ea814711f100ae0d2801918ba246407e802b0db628a20d2c019129e1b3c18f82a305c603844988919118a04540d2849f12a203144a684330c0e2524305894f0d9e285448142a380320c7c4a786cf178a246435d86c1058a0b24441805d0056253421982a3001e022411987fb0d22308a00cc91d0622223c00c8919118a253c19d892511550bd607783571826295c17a85e9001d006648e8311111e253c19d88ab05760d144388919118a1fac428819f008224c448f894d1046245c3038949072a0a6414b8b8105de01f43d38929003200040f3888312420832494c8e3122e36ec007491f929e214448f833b1155247e48c88c5008224c41918b5d1252254248ec919118a21444a7833b115624744a7891f067624644628851008224c4494892b0db62cfa495c8c5115624944474929929e1bdc21982c90022253436784910db21b242e58a870e42194c5918c270af22442492c851153624f248fc94d1232231442880411262253c36788e3122e0cec1a288ab10e2067c6d6891f111e1fac15d892505c60b2c4418019001e2e8c6dd49259232231442880411262253c0cf834510e20cec455894d03c607e462e8949001e248615d82f1072a29240728257196e1ff248fc919118a214402089311b5a253c4a686cf058a0b8c00782c5129e24644628851008224c419d88ab129a1b3c17081f918ba17d448f84330dee1b6c364807f085619dc5da8c78923f214448ecb5d12a124661a0894e922b2924007491194821d12483c6b703b60c1247ac71d075d23c6409814091db048408e819d153d23ae22c82f9059e1b2246ec9d5007a30da469c34f032e0e62464c949115f181c4a648938fb20eba0e5c3770395222618b8b3487530c841d4869310d704041814855863217da169c101012109160778a32812b038404a420f85a609141074839855e1d2241ac2510cc120c628e8b1e8c53290c4b14005800a18a2096c0050259072e00281ca8497001412543db800a0f6a416c00516cd20ae0028d9c9053001462b4601800a18022fac0050be9208600288d2861700141854817800a3402409c0051a1d203e0028d048af700142bd480d800a347a405c00518e9201e002892c900700145dc421b800a086a3fdc00512511fde0028bd48fdf00145b643bb800a0eea1e0c0050781109e00284268853001421443bf800a0efa20ec00508391b7600286dc8fb3001449247d3800a24823dbc00512391e7600289188e9f001448a46df800a244214fc005053d0a9600282a48daf001452d436d800a0db2048c00501211a4e00289e28d1314ec38946878a6a1c4a216c36f020a0c5c0144085800a109c20e8429016e211421688830d9a14243f186f70d06265c0424683800a202c5c786db16d9142600280b7108a)) (q (ReplayFast.packedGroup 6 0xb8c16487e3149a017416388b512562264534894b12ca0d044678a89007a265c49a494b951229a418f80e10daa0b8c16388b50dd617d45e282c90fc6293402e892b007a2afc49ac4ef097628ac0a1859715f5248e55f84ee92232a14007479981ae03f420845b98da60c7c491457b8d9a151c390454d8ff61a6a220c441126d1486372870f157e147423e8b7d0b5d1106303844089f715c40154441926e04cc00742318a82152446b4177858a34520adc28305021e645c94133926e056c4998133118208c443681770c760cd44ec4177826627a446041338216222c499823110da05dc426813309f624e20bbc9330216222c1fe803d02ee24bc118886d0b6e206c46d8115044e24ec36c84410d62270c31d863f0e1a174437483c708ba24d2220c177125e0454113893b0db224cc085888b07fa00f4118886d08821484274857317922bec26b85ad19ee048a290c5b71036236c2bd89390c7618fc29085d1078e1172220c115044e24ec4458937088215342bdc9971ab1110636c84e90ae62f245758b9b15f6135c67b88d70246110400c44fb91b60cec453819f004e0aec1a58a0905322612099c86d0e12281403c893a82170c440bb892f126608c4436810b0c762814386871312761b8c37588a7070214d44ea410b821623040bb892f0dc20ff401e89371272270c2dc893b0be615ec19d89110e42147427d894b1736197c3a288d70692110422681fd109a0acc67b892b161604cc3a4494b8aaa26a42b944fb8dc21504287849715d6137c08284fa92231b844f8871f0af2125c28d865f122116e649c810b1182089c19d8b5d114d042e0bb892f126e042c523893a82170b14516810b054a2cd419a8341114e24e43758abf0ae606fc33f880682ef16e44a582c5126608c4436831112761b6c1f783fd0b6e206c6448205134a0c2418288a701ca0d243db85eb1ad6132c049827d0d4e1a7c194832702ee08f4132494b8b720fbc49985b71296291c46085eb0622357c39481fc948f24cc1188a4710d9252e499823110da089c52b45b9926624dc118886d111616e449d894b14af2304523ca0513d1252e17a82268b7324cc44585b7046221b440d8949040a081c525884d0b7223044dc89390676229c4a58a2983ce0f3c2ea49b987de16dc31d85d10e1a310434f86e912be265607884ca9297236c15d834b05e203cc4a581a3053228222dcc31f126624dc118886d056227a419a863b114e1bac55f81bd075e1d3c03085b90465252664489328abf16dc4ca855f0ec90bde1a483a5074605040a180e505c230ec17b41b18362252240bc14902962622118c231068a24e2118c33f118224dc00789c9126e291c16289b90c620ce4453881703e60c44155860714ae1a6c4998b5d03fa19ac2db893b069217b436d8231040a2fca40bc339114e1bac387851d158224dc523847d058a0ce44538311145204545ae81fd12760d2436d8c6d102e0c1c04884f71622063c2d64a29909a0b1423e8cff1451295e155884d0c0e1a6c49982270cd616dc49d8cff00c22dd41194a478672229c445833f11462302522c57309a928a619e893a93730ce4453834512fa24e22e9c5d3149216d44dc429f853e1a6a50bc1b7037e0242501c35312a127d638b8b7a93e3194c62649b185f226c24f4c3411271278e23e801893bf11f42d3889293b711f434d49d992fa229a4eac6d90ae61d12339c7e70ce5274621d8611083127362a085490a110c5e0828317037a050421680630fb20232260c0e10daa0c7469181431a1a13024dec5190afd26ee0a480c702c126e616282f90d9100ae1fd802a936b0f5c3dd87c4936303f45e048ed8106012434d445788ae23b24cac4571765264e22b89948edb115c3b6416b88ae05aa4c8c4571b65262622b89888537115c14d498b88ae36ba4c2c4571b7525de22b8b9492df115c4bb408f88ae023a22ec45708b925b622b8bf692bf115c642495d88ae2efa4adc45717790d7622b835c92a7115c5ac495188ae26ea20cc45708311de622b87788fa3115c3e847cb88ae1f2a3bfc4570efd1e3622b878c8f13115c3c4407d88ae01f23c3c4570f0d1f1622b87c48ef7115c3bd48e188ae23824a7c457155d253622b8a9e8f6b115c3da494b88ae291a4a4c457132111d604084750b5e16cc27485808fdb11cc2d947178e2e1fb41a0871714d6057456445099672004c00a800b0a111c5e37c86fb19aa1af436581f90e2e17824a0c6a505d6286a28bc47b0829145628a8516927b20ec0208860926b15cc27484d4925b14b419a8af9066a0cfc303892c926307e44e8492d8a5a0eda095c47b037e0062091c12b02460b8a491c1f91789247e0de813c89531244254491b88e615142d449198b5a029c2d448718db215cc5cd48398a8e16a423c864f0d1a22fc35c87408f27296425e857d09dd1da62b9874086cb13cc0de85b2819b0d8406642798de209e20b7c6f106c905b60b7816c8087010c3c94767864221c23b0c321123d06e60dc88388cff1d5433f424b8106092a2c1c5830ec113d62c184f489f7160c27d41c58b0607122a7c5830a9d13e62c184f88ebf160c3b345b18b061da223fc58308fd15fe2c1857e8afb160c2be454d8b06153200cc5b1003116ae2d580188b5f16bc00c45ad8b5a00622d4c5a9003116ce2d98018837706ec00c41bf837e) (ReplayFast.packedGroup 6 0x84430580dd002d0ea618c8a2d0c260502114c21b025e070c1098813040a0c642ee80e519e5049610d81c3040a0ea420880e50bba070c1098411025e0b4c07e821102e6037c09241738852109c20e87db0c162b72092c12f0386084c1698411024a0404409809101fa086c1d484c300961c8c108820502e623fc40e860b006e1054114847a82e703940628115147a118454885550eba14742d5847b135e05ca208c12f0386084c409831919e50ea609781c30426204c18c8cf3025e070c10982d31026084407e8101020a1a4c04887f1005e0b5434c894285a7204c18c876105a604f20e1c2c506320ea411980610fb21b7c181812503850eb601e8c370bb104be09784f109e6182c1148751126e24b44b042298682160a097c2c506320e9c04683ad025e127427a84ed106e1d744b08b2f12c504be1628319074e02341d6821b025a0454114841101fa04040978233040a084c1088903008e0244444875b0d321d24180807102e618343248905121a28144334649991235844ac460d988e251a208c2c506320e9c04683ad082213d441b875d129510461628319145a0e9c4f7808d043613bc20880df0bb30364180c7f10fb635843f14229858a0c641d3808d025a181c2ec8301060e0c0c4a58b2904521d7409c84b309e90c062ec8607058a0c641d3808d075a04b410d80fd020204bc09382330c92084c180893709de1b4430684af0bc21a8c47a86bd0b86160c10e874a8d47143c2be460d8da21b0c410417381ca05cc48585dd87de286c35184ca8bb3181c1628319074e02341d6821b0c621c6c2ee85d91296040409781270466084c180860d126e13bc2c1896d0d7e1b8c37f870111ca1c345bf496d8d921d2c249857c929728b42c184ef126d245629d8b32920720dc279804690072b0449c430b806e200a10dc00f043508de18c82330ece0184449421b86320be410b830b058a086c184806101fa08da467c4e109221b6452246c38da207ec1f186c2916b06ec38bc1b50121127e020849d093e1c5c1134809893a05723c0c6d909d227543a089190f0216b23e1c6ab0f7b1d043a287818f6e1e741488b0e8ed715242a08adc8e630a6414b877a8ddb1b3436582268ce716bc2d6847909ed17a62c085ae8bcb116c23c85b28b0f107c23985af032216022aec4ef0a8e1daa000cc470b0e00044b085e50aba182c48583ef14360bb44d545e5801e2582150c2a110250ba635382e9099115762ae86a3098e1a742f28baa8b0f00041ab8361041911a618d831f10810fce03384f10285083619d83411135025e19a88b280032fac2ae84c314fe349c4b38a210e6228dc079869f0dde1bb417784c704fa17a42348587012e1e1c03e880912da1e043d3843708120154000820c812f157451086ef14fe130c69387310dda259c0798a3705de09f434f84c70bd211a42c383f3012e102421b87c287e7157451087310d3e1bb426383f30f7a19ca41bc759037a0eba342c0db01c61072313c6c705961a12309c0671219175e373870d0c2618445f442618e1e1b9c48140a5814a2a3212bc6d5000e004406d8829097e116c1f340a584ae029442d804112761b542eb883712ca067c188833b116a0d1443d8a890c4e17d449581e3073e29244e781fd052e0a6431a863d04c20f0c1a78b99097e052c28e81628c4f175c12b80a510b60104313893a906f20dc0fc895903e621ec31d81e3014a216c12b85d7058a292461485fa906f175c12b80a510b6010449d86d51256189e07180db016e03140cf831103fa0d2455a89ee84af233c5568965066a233c45a8ac10dd6175c162831112c60ac43ac833f10f620dc4a386e1122a201c0df860708fa0ebc4ac869b001e178c12b86250c4e24ec36a8be2900f1b843ec8aed100d245634a860b0eb2181c2eb86e110f61c24162831112b2095c49d849109c22ec44e28c5b01c61f8c3e38211074a16cc2a28b850ccd20de45a896315821d6443d8ab70dd6182c15884c318f624ec41b81e303f224544ac48f78eb2277a41bc6d50bae0b1418880a51256038c06d87e31532084435b823303c201a4041847d049a188c56245d7906e175c41b833f10f6258c55b8837066a25f445a4837919e2264052885b106e284445a4837867221ec19d89651132029442d819f073e237c31f8299106e1dfc47b8c25181a26442318b988baf0d044b245bb87de16dc1e58cb315a232242f58a3b02f609f451f8264814b029453241a58c7a18d40d240a5814a24ec534895911ee20dc1e5894b12ca1b3c24f834510f60084318863d0c6a258c16c851d0a5e1d5c39040218796174461f85d7173a1a8c2dd80210196128c3be85270a721f2a4a5c0a5127629a461a8958926b098c0f2881702c50b6625184ab090e122406984a1034b07944c440a5926a07cc43d8c5b05b2078c0708a6912b20c7c47b80a50316069407e84ef09e2251c2ff890d0b6e0fbc55c8c890bd6292413e863d0c221f446a640a594d2256449a81f310f6078c36a80e1063e17d444c894b119e269469184ef0f5e02944b249a594d2256449a81e30daa038418f85f509e22aac25e494b926a1b54070831f0bea29a41a0833512ca22d43758923121a019c36a80e1063e17d453489350682259419a88b50dd6248c48684f102862afc0de492387fa248c69149358daa038418f85f5178a))))) (q (q (q (ReplayFast.packedGroup 6 0x240409b84ef01f63572018c02f05a2001445d8983022a00c4113890d19fe23fc07e803d0632344c06b8139032606ec27a852f140e197a018c02f1306241407e82d1000a0c6406c89cb027204fc0bf84ef0daa0b8c0e281e3049600c44e7885112160f0c52c8154824b037436983d882030b3c67f402f805e2422046c6d507b1012e1678bc7056633fa017c9710c0e00bc16289c10b6e001445d8319022a012c07080dd044e1f6c05282110db62fca025c2c5000a22ec18c811505c61aac35686d50d9e2fcc47f8227121608140528cff0062039408282fd120228f423b85ec80630c6409c865703762b04450402f858a001445d8319022a01841168cff121a1fac1134005820200bc10d831903aa070c0188005020a1b845308775007a0494097830313f21b1c26f803509d20ddc213857e8063075418c81c30d26052c0178031025e039407e808d0362012c0628035084e1fc42428461154e1f8c432875105fd012e01781f900620c640d8808d025e03f410d802f0096182c0e581f70601012e01883190286064c017812f01fa06c4415814b011a086c0258047082a1194297858e811b00bc0f5802f00620c640de8143006a04bc07e821b0296078c3f8808d0fd2329c0b9408d829600bc01a80fd01ca086c3048ae10fb500c604687990061023609681d50632070c349814b093a00bc10d800903d207b4046860b039613d448188f70eb21f6420e8748811b00bc0f681e9025a075418c81c30d26052c10d81e3008e13cc046834906ee0dac1698942811b0c0c1d780e5046d00c609681d50632070c349814b093a086c01781e3011a07ec01a81f5024a039401887d912060ebc27a860b046f21dc4a189550f5e11845478960806307ec018841309ea11f4023408d8fe207540a5821b011a039456883ef02e502363f8831906060d241bb836b0fc6227c5a5808d002d00c601882d483ab088401741c386ea21aa0a5c14b03aa070a097c319025d0756278818a838727240a5c02f044208ac10d83190386052c11b81d503f600d40188047024a072c082893b125e35840de883702861f6447b874883ab00bc110822b04360c6440e81d503d207b45308047125e072c49d8d61037a20dc3ac87d908fa10740dc423784360c6416880fd0eea05a41818a2d125e204c49d81411ac2023449b414b829608dc13481b10fc6072c00b42ff8db60ddc0e58319161a0ebc2be81bc84d308dc0a5821b007a30dc0e1802f15ee1c8c0a5821b007a30dc017822b063209a40de84ef18620bfc2138581002e06f441b875913c61f6217fc1bd005e08ac10d831903d207b402388370eb21f6423e82a1962a16ca134cd63043508de0fb802e845308f41934223878e10c210fc48b0995070e01788ff029606c40fb87da836307ac017414b81fa03640924147969613ba097c16911e1049618c8169102604e2080c22d005d02363ec82af005e05a44098319011a04e401a875911ee1d24134841c811b00bc18c821f00c21f64181402f805e02340808005121104060178147128502360178147011a250a06fc0d901be1fc2046c21b024a00bc0e181010632088c09c80c502820b1446e86e109d202341a4893707fa00f46a04125805e04bc4b1402f825e029418c821b025e04940e1823704220404111814102720ac430583af0c0e00f417f8349018a00bc114814b09ea350447f402f863204bc09281c30202088c0a08139028e0ac41d787d9069213a447b8749005e1044290807b068625120a5c03d018a08a427a814b1a8224ca0a5cd3f156211020a3c1c302020c6411b8205025e086c1508067028e24344b18c8914dd051e18c8125038608dc08082a100ce0ea41b5814b1162051c484414b84460c6409281c3043604bc11b810102720504150806707520e8c3ec83490986081447b8749005e10a42088c8900f60d0c290890a828f1bc410d8237040a0c6408081c30446049409c82a107520eb40628c890fb2024c1a48391022a286c35283b90b7e16f42148a390652052c0a38279105e1e243c38b970f561e8429c81b1047d10a61118319024a070c0978237020204e40a082a107520e8c3ec8349098623dc30385210e92255c0178343083b01ec208c44d0b0d0eb611183190386086c11b810102820a8403384ef040a23fc49b860712910ea611283ae844708dc0e1812506320184111889280cf019c27981408543040409281c3025e0c641508067028213c41d483af0562258c49b8669068225821d4c34906d6182c169c963169622c2150c4c30202070c18c82a105a61f6403084f502810b4e08082370386049418c87c1075e337411184f518610a861508236820308dc1098125020108de0928319046e1a4c1d1886a854304940e1812f04360c64109821104520a8402e81390203040417e87c101210a8626182a1038604bc092821b06323584180890901fa0ac458088928543070c097812504360c644b182b1046e0ebc10887d905fa0184580814109ea08a606f83ac83870a843b3412f824a0b1467f83770f81049610d82c5025e070c10988130752012c092822905a6251a1d4c319020a344440342d386321d5460289428453049409781c304260b4c062881304220b1411483a901fa10443ed890d01be13b43a888ff13fe242a208c12f0386084c16982c51026049411483a901fa) (q (ReplayFast.packedGroup 6 0xbf600d839113ae21dc00d886d068221e419a885f0dd61c3c28e8ac1058a0bf42fd80050daa0c3c0ea8083011605a44038607021e2d4c4398c67025e0f0c29242fd80360ddc1b587d910f6217c1a486f10e5e15541a083a5074e21e43878ac10a3a16bc23e887685f7290c43d42f9859e326a0e5c69303950b563aa867f142e16ba10bc2170ce908762708bf8842f09fc13b8396841f016c2bd412d8bd604b42f741ed8c16219a096c27d0415004636880110b8a07b41088bbb1886083c50f8491021e35d40c7821d1655012e4f2886680372184025886d13ca219c0968879042e20ec00d86d506222b2c28e87f903fa0d6c1ac819f073e25bc029809f0242102406283c304d317d425f401b825a012c436887b0db6006c439834707021c0c36a82c50622244c3e3880c803721840968879042e20ec025886d076a067c4f2839f03fa09d41a3834910f61b6c43386d50e06006c437849109c215cc621874b09aa00f422f401b869230342e7851f058a218c00d870d0e261a7c29e82690bf5006e191887b0db60b9443186390fa221dc3d987e50ea60da433a801b02f2318a10bc12d10f22794433804b10da1b54162831301c20b8c10b887b068e2144229421790da0b1418980e10daa0b8c10b89308553311c277421790da173c36a8313058a038417186e51246075e35f814a825b012c4368861025a1bdc37e887b10be0d440fe883b0316051c018412d809621b4096814b8922125435c86d5058a0c4440582e301c22a64406412d90c2012c43689e510ce052c43d81d705f21b84437812d055220ea096c6d5058a0c4c07082e303d604b20ebc861009621b44f2814b10f6219c36a82c50d920b5441d831301c2085c171803103ae04b66b0812c85ab012c436886113ca052c43d82a910c10b4e19d885e85530cec169414b829635a210bc2c50c02085c4d8414b8db61b5416282a910760c4c070814b02ee0b8c229807f08350aa616a86db022a067c0ed84f9167e1b6c36a82c5101a20a45a0851d0a96162c55085550551076e16286d50db61b242a384330af6076c40686030bb612fa0edc6d5058a004400485c503b626dc16e8aa485ab35a401e8c371076067c36d82c505aa0314406811b01ca0c444fc42d58daa0b1409784530622244c083807f0ee90b4e5ae885e85531be436a82c50db61b24312871d0e810a863a989d480972794433893d0626127416288610062130c404887b054231b467f86cf01b201841548bc50fbe012c43b42a98626114c1708d1301fa13d445a8138854324f443c80310ff20a842dd8d68854321cc49886d31256031448a428b842e171a134c3ef1b42132c3b287d101da306a127c5430df6124c45f42378a8629420eec547117d076638f86f908560fec26e852b0b9a1d040c8836303ba00442e481d90b8e134c35185470935086e277891e83f70ca42828710839713b40e541d58eb2072e50b83ae838b16842d183ae8387172c1be86c880ff125416286d50db61bdc19d86c900fe10ac31281550ffa0bf40848b9f10921d2a0c3c1870a3506c62d780190a8e13da01cc0390aa505ce4cb88b082971b3c1628313133104de2b885410b5d04b6277855d0a8e20ac25c41258786273a082c09117ba06ec28b814107da361a080c6d50da6089a06fc1bb0541035e10882cf03c22fcc14540c38fa2306a038c3250d420caa018c02900e20d244c0803a805301c401886e1020a0c64274802906de29841098217018623f40488067032200f458540c380c206ec0a04029806213a403886e1020a0c640148cf503760bec47e40719b7a00c201dc03106321b8408289f9000a0b142ff8a311a62237405088c109d213ac01e88bb00761fcc09280d9118e332c466403b8632028427481050932030c32f81890a3226f432b81548063040436d83190076004416782110062250c57b8bf280770b1401d80d7077600dc0388251000a023449780df01b20d1a06fc03b07860c8c6998c33128903663678ca281af00ec09681010632001c16880fd10a233fc507806101ae107c0aa80751a8a0fa203ac0d9139501c601d812d02021b6c18c886f00e20b44428841b19fe018415480d7044201d206bc00707ce30e41f540758842111c03a824e80e300ec41583bb10de00ec01b8345025e0ce44a2892f163622a201dc94300e221bc08080df06320b141a28cff128a018401d87f101fa214406b813911522b040dd403b81ba00ea06fc1e9009501c64a1860b1202003c096893f026e052c06f892f194e078c03840df8632040436d812d127e250c007860b026e106c0a587f101be02320a5c31902021b6c20d8af7009504de4808211044201c449780df025f1b54495407182020c641728a850c7625145b486f7178a24ac06e8682807701c401d412d82021b6c18c812d00220b3c10881ed00622fcc4a1412d824a16e43f84101800a230c4a38319022a0b140808227127e038436a818b05c613bc0f181f315ee069c43780fd139604b42ff814511521bc41a8832b1a760e6a080c00511861b4c48980e1020104b618c8657143a04bc06f89ef06fe0244030824b028204b4277412f8632287409684ef027e04f40308716825b0c6432b8947064634cc6a7410182ba24ba018c05d00c204043f8402f805e0b4400288bb022a00c40308cff121a16e411388dd0316) (ReplayFast.packedGroup 6 0xca45af81948007000c10788788007000c42f86eb157e0032001c003066a2182006c87713ca219c001886101d6034c23e89e510ce0474006883b026a219c00d885d001a20ec001886110f6086c437849109c220b40ce421b80362174001886110f603bc10d4135800621843ac88670036217416986ff0e9e21bc52582a2823b034c23e800310c2083c43c851d0b262b2c43d874f197d034e4f28867000621843ac820f10f204d408e80d3003216a450b851d0cfe2b2c43d411d80062184075c3430239034e4f2886701d620ec270886f000621843ac820f10f2006c42e80ef026a098428e8acb10f61bfc19180d284c3000c430801b10ba0b5443d821b94660672107c003041d04d600d885d13ca03ac41d8867026a13842c884cf10de03bc43785550006218400d885d12ce133417483ef05e6081408e800310c2006c42e85c710f60d840ce4135803621744f280eb1076000c430875910ce2bf409a85b30a3a151c2a2853f10f22a84565887b04c21bfc4378a4b01a7034c151413581d620ec433800310c21d6436a81b7142e165c08e800310c20a9400d885d10ce1084215867909521a6c43785810c42292c2f340eb800621843ac86d500360c7407084ef037a086c00c818f01d612f426085df0fed03ae24a84910225034e00d885d000621841a48371074d012e2d987350b55000e57e813510f2006c42e88630ff2303428f800310f60d5c3728a53159626b41cc8c5f0a7a02740cb89508007006c42e813510f203ac02587f910ee000c42f87030db20bfc43380d3130213841928573007a1dc2069c34906aa0d4c150853501a62a5217fc13510f22bf428f8c0d01d6012c431887707fa0bfc29a81a70b1e1c4c1cf8435064f027c3b642ff89c611e4130c7530ae60b4c48d832b0b5103ae09a80eb10f1012e09a8879009603ae180886c809721bc001885f0036217402586ad0d7e1c14381870710f62a84000854501d6219c1ed845b096d012e437804b026a21e400d885d10c61fe417f8535034e2a544c088c506a6098217fc32710f6000c42f82c707fa21dc17f834903fa20ec2778a54864f04d443c839b159620ec28e800c85ff0ff400d885d0ea60a8c1918a4b14aa20ea17ac49109c212ea169c75310e109ce30b835e83db0d54178401f87ae008c00f8120826b000c16940d3991625ba001c00310f2006c451885c80b7038418f83f28007006c42e899705ea0a540f6851d0a8215242a38aa110da057443d8433000621dc02d867708f21a6a001c86d072224f43078295003621741a582bb00060bbc102831f03f22d841f282328007006c42e82bb10c61fe4439813505de128c25582730d3e122406984a1064e072400141ed83da21ec43b875713ea0bfc436837d8082089a17fc8770eae07b443d801b10ba0d2c1c8837f10ce0e640c985e483db10cc37b8877167a21cc17f805b0ae207b4436837d1072116c43341ed80561c8c1c887f9127a1e0443785bb03d90bfe21982fb8dee1b3c39042f58036205442e411d81d604740cec33510bd04761be8ac110f103ae00d885d001a20ec075886f01de0bd408f819d06fa21e457e887305fe003441d863301d6006c42e886f01de0bd408f811d018a067c31c82fb07510bd6075886f06fa21e457e887305fe21dc31c863305f6006c42e800d1076014c1d183a905ea01e443d43a990ee1b5443187f910c2275c3ac831b125217d441483a9142e166c2d3826f0cfe1a6c43d866b0dca369a1d4c01b10ba0ebc19a8349074f36e442f43a380a2006c42e80ef0ff2038c06d87df038e257456f800e81d70df443c8afd10e60bfc43b86390c661b5400d885d001a20ec1fe88630ff21244270821d105212ec254843f038e031407583a310c207f41a9819f181a2e244a843a38eb216cc0c98a1702360484137805100a6253217fc6d506fa21e400d885d001a20ec57e887310c6147c521870d0d421a7434f86e90ba20f0c1e3821d0fa221bc3eb80ef151613240be856a85f7003441d8afd06fa18c433082fb0cce111c43c86d5043a0bfc00d885d10de03bc521887b0e06292c01582a30aaa0d244b3439b803621741ab81fc85f721e43a982fa86fb0b4c006837d10750dfe006883b003621741b081fd10c10df600d885d06822844430420f8682218200ec6b317b1003643b836f10de0034107801d10e5083e00d885d13ea2cf43ab800110f50076070800d07fa006c42e85cf003a0d0419d8861132e217a00ec4ef0eae263c127820e801b038436a800d10e621e41b7886f0036217443187f906fa003c2db8c8907de0c7c10482070bd617d425f83c30baa17442028a3b147e18e400e855e86fb038436a83fd06f9003643c83fd06de21bc36880e106fe21ec006839b10be1bac1d184ef0ea612ec25c89e109061ae41ef8aa1173615543b243a387de173c4318ab913250e6e07086d10b9e0b1c18f893105c50dfe07086d100362174000837d89de19321b7c4e5092203841b4c6d509750d0e2a2832b8a7e2a82192c6d90ae61d4c5cd80871236337c55043238036217427084ef10de292c41d430f8dce1ba43e2430190c614ec1f88877181a1c4c56986e7087210642e7897e85ff25f442f42fd88f213cc00c42bf857e2e82082c53716d5006e17e801b066a0d0442f8b1b10f1018e24284f30106018c08289a10285))) (q (q (ReplayFast.packedGroup 6 0xcdc1a180ba866f0cdc1a1c33b132e20fa19bc64f10a619143298d070c6208dc42d874d07221fd4421833b107e00841a58847066e11e40c98136866f0e6442040bb8c8a194c683884d0926193c429871f0e9a1bdc2b8802b107222e42db845b0176211c5f4833b04ae19ac520874682d70aec1a58399102a02740b543018a820c02195c34500050c961f78aa88603152468341ff83fe000a11bc23710b20c0400642378dca2afc006c00d10b2210c11b83238dca317c1ac89ac846f08dc1918d9707310c8e00688590dca1c3c2948a4308761fd4421819703461dfc4a888570fba18cc30888530e5615a43058d750bae211a11bc00d10b22814238407d902a0aec14c816a801b0034538807d0ca6215a03ec00d0dfa20fc1fa83510dc61cb4335872f0aaa29c42a388570eae11cc34d85af052a32ba006c3f50a8e00344938852804b1d5c5bd400d9956215c2db83f50a8e1bb424e839110861d5c2bd86310c8a19543298a490ba2000c284802503ca0f0c249823708b602ec19d8847107e286c1a8800d199a01f2180c1a717da0e6217fc5730f010bce366854b01e908e633782390c350ba627481bd0922130216cc47906c90b3600a800b00260ef215ec04110a50a8e4278041125d09fe1cb8299184a1dfc606899108c61f2a13dc4790ea616a2134cc0f0c7e1174298879684c30aec1b08a38848f1b342a38bf90db215cc2198771081616a210dc3ef175a32ca0e5c5770395085e3db8744839b0cdc001413385061d0a08ec491023903b624586a90a0e1d9202ac5b7145216dc2ea83ef147632241f785b70bd609f40f2804307de16dc02285eb0ba2100c51f863d12ba086c4c5403f808616dc14b80ed03ce079412f85d10b6e011464483ef07660f1c03e803f080e262c099846f02fa05ec4bc87ce807f16dc1d98c8900fa0fbc2f5803f00aa04cc0e682731282132a0e6c6a7091a13144c682f106aa1dea099c3ef0eca1334246898d01e61dea02ac03f078e0ecc1f7895d00aa2edc3b24055807e1e144c6805501d2132a076c9cf02660f3c1e383b3052e0fbc2db80450bd629242038635039a01540768aff042e09943f28565016503b61f78765099a122c0768950839b18d41e383b30f061e140598bb709161d92099c043078e11bc3e687c90f9e0ecc14b83ef0b6e01142f58a49131618d405986750aca1bbc1ad872e805316dc0148a2919120e7c14c813303ca097c6bc807c82670e7c14c8295073200a40848133191208142db8a2907de17ac021839114921efc4e7863107860ecc03e81c704c2091c3a9875712ca225c2c281cc84c300a408481330daa010c09a88951b46151c1888268848f0d2433583ef0d3611cc0a988970b0a109405281cd8e52357a0a9c57b0df21bec28485f2826b00a42db8a29191201141cf829912c223bc31d8a5d03ca26e403e4133808604d449d8b050b9e04ca09ac0430b9e281449b89390eae04ca084c5b7008a12740ae85ba805300a45f7839e8053010c1fe839f073200a40848943125e04d44a38a0506a226fa09ac349008609440a981cd0db604d41a588a9067601e44a241cd8ea616dc3a287430ae219ac33b8cd90bda08140e686530af50736128894500f20b143ca41538e061bdc454834d128904261a4804307fa00f412881090db215cc085893702a61d4c37b89d4821713843b84109852a083c05283490086173c1fe8a0506a2042449b888b12721d5c0854109807a1384084887d11661b842a386cd1366073c17a4109807a2d3427081cd092204243ab88970dc21dc44d9859501ca2b941b441cd8d6a31140e789b28213124427082510b9e077444b86e1059a1dc44d9856f01ca042408d80c506d215142c98b7f0fc2325c19982470d3500a601e8029039a0d24130827b125e2234277834b104622a213dc4e90db215cc3b884d5126e1afc1504261841e22645028351011d083e1ab80a4839b0d2441e884d109e02ec42b83570922216c36c85730ea62492014c3490052213442780bb0dc2124418882c50f8e346c4e240bb909a138442740b38c6a18f43e8404380862602047c2bd112d010e54a8297034e083c1e783c7076616dc05d808f179e2f440be81750b1a0ffc5a385eb0086292431a87d10fca1a42021c1e504ba082c021815f0f4602cc05a82730fa102ee2db827b04c20a8a047c5b7008a083c1d983cf152a0a5c14c877b0f4a1e240d3827f039a1dfc3ee83c712a218d452481e504ba082c4c6808f06ae15b42c683ff0bd609cc05a80bb02bd09fe2db8045152a0a6414b877f0fba069c1078b47191217b41ff827f0b1a1ca42b642bd867621f2151c3ff0bd509ee13d858e839b073415e820a84ff083c1cc826184fe105c2db804505461e9413082650e521c9c1ab858b0b1a14041ff86a9168e073409642618b6e156c130858b0b1a140c28083ff0d5207345a342a38fce254c33a427f991611ac13dc4ff0b1909860be83550b1a0ffc096408f87de17ac13e8ab9008a01f44b4808f0f121dbc15e848d04e501f61f785eb04fa011409680430f4e123403e821b899605ec3b2420f834e083a10ac27f04f5083e2db85d10baa097c1cf419d8c7a18d41e58b8d05b104d636d86d911190476270882c81d71bc4194823b102d034e37888ae803708541194003800621b4107830110f1003615d83610de2) (ReplayFast.packedGroup 6 0x1b5406940f980fe004442b80e101a71a2449b407f8022215c0258631063e0b1c03f8003159e16e436981f906be328c0708017126e2e1c29d8b1880ff0ce40254011802225542db806312c2012c4778079119601040cf833900061efc09a8acf03ce17444708713086e209203cc335009500460258011033e01e2008c04b002201e619a88ca80231b4c03189610096010449b80111b460ce4489889500f222f44b14011808224dc0318961022a012c477882f073e0e6403f801112c501fe6068acb06b614f44bb80678672000a008c0110299018e19d804b80ce034c44a82c50096034c44a806312c603e403f83410daa0cfc489817681f3012c0698895000a215c18a807f116223bc41780c5020e2424162806312c61bc41a0833f1b460b844b08003038e084438785290a7a290c6128acf132235d4590879b0f5208d4096816f04f228e41968951041617c40a4815900a603e408c412d80fe034c44a81070096242416280631b460c5436a82e1068225844b188b1000a215c5218631067e000c5678b8707861bc4387853d11de14a461287d10f9e26443d48d75038e20bc35282c3025a1df41f7805112861024403809308dd072e6ba8954820f034c44a807f1162116c0e586b30d8e0c2c25b851d0a8e041a0e5c04b01a62254031896300960d0419f860902ef25841b2800281a7012c1a08961067e000c06988b10dd62584567870c81a705dc025831b00fe0d044b086d503f2034c494815705c613bc22d84e10596215c4848943002e0f246ba8631149618a2069c1f902ee22c4025831b00fe0d044b086eb1b460b6c30485c501a6258c0ee81cb069225aa0eec3ab142e04c44fb41cb875e1a4c1578577039616b400c85450901072e25884b30b5e110c0a74177809601fc19f800311620d044b086eb09da258c1b0834d12aa07e40bb8da305b617144b5417783f201fc36a804b063624a40ab82e30b420b2c46c83e3002d05ce2fa84c082af07e43fb414b89d216b203fc04b126e01fc458410794022582033c8b100960d0403340f79ade0b8a031c4ed00c501fe1a0836880c70c541bb8c6d03962b9a025c8b10096018c367806795822582031c8cb0096069c458806701ee28944aa81a702ae215c1da896100c60b1418886db0dee052c364807f0736368a03fc6db058a0c440978c0b020e07f41a485fb00fe0c120abc2c501c2062c09784f103e6302c484800301fa010c2ff40f79196012c49b80410a5e057442b896302e60c7c44a86db01ee24ac4558c0a81ef010407b885680cf232c02588b100ce24dc02088570a5e069c5638895122603de6b7803080cf232c02588b100ce03dc4cb889481ef07e409786db01c20be442b86f7076a2582033c8cb009622c4031cd2912c5012e46588b100960c7c18882dd05be215c44a8041126e018c2a382f506fd018e46588b1105e0872025c8cb03ba24dc020815d10ae258c1d1849f16de019c2618063058a0d8c67f88b500c218b41b188b5058a33fc06c86db05ca1b3c605868312562f1c10889f90f8e049c054804b026e1dac24d81c280c7077449b88cb0082215c458815d12c60e8c24f8b6f00ce225415d806281af1b1430040639196035c37a86f300c5019e4a1803109d21b642b989d505fe1d044b9854905221ef40488019031a019c24040638082215c1a28003093e018c44a834b072e0a5c14c82f111a60e640728b970326019c29c8909078a2bca031c4c316de1b3c4b188ef105e0b94162817706c6018a06bc8cb0082215c1a2800316de127c367896311de20bc07b889500620b140bb83630986018e06c8cff116a018c48483f701ae35d414589550ed6293c01040d7912a258c1628cff00c200c436d882f196616ec10d855512aa16d43a085b903f2035c34140f780820aec1a58399032e0bc4194881502b205240ab8731152203da1d1c8b106d32c6c4b041dd919622c441786d506d2215c0ee834503e625840b588951256368c0fe834906a21f1c36d896287370b14684890686d3232c36a88b1105e13bc070818b0bea225425d8547043b05ac4b041dd919622c41a3821d112a2d744b18b6f0dee0da454d894309c2124412381dc86d31b542a38a0b1162225408a8b770ae222e4249897506d20dfe54d894286d313844ee421d868e04541b482c50a8e1b544b18b6f0dee1b6c505814b0d92187c17c866311ca111c6d1821d15310be60a586d512260be46d143699196067c45288b086cb2b3c5214363858a31b21afc1f9058e0b8a05ec2c30292031c05e41b38642022c0d9880e86b30eec25e4343806221fa19bc8cd0dee2de42bd430181c20bd20a0c34b144502fe0a080bf02850a0619f8002836b11e427987570a8e03842f285a9168206d42c041f18b861d5c2f986770c5e1b2c19d834503e209241b182810e8e164c6604237846e210217dc2bb0d5107662b785ac801b215c05d885b001a0d0442040bb8dee1d5c0ec80bb0c8a19dc50586af0d5618bc5cd8743051215dc16ac0910ff6276a05dc1d90eae0bec35586db12f603d441e8d070d2a02ec2b882d510810bee3ab86f703b20c043a0868b05f50c063ab85550ae615c42bb884f1a0e194c179884d090a0b4c043860b0eca211a169c4730a9907663ab8547109a0c04169884f0c16211c39187f50d9e0d140ec85bb0ec502ee11b885b10ae)) (q (ReplayFast.packedGroup 6 0x146c66c83251a0503c61a487570dee2dec01580f70d561ae439d8a0b033a18c407c8a851122209c47388ad118e0aec1f7813709fa09c40a282f105de01c420180f1040e08f41e683c5131104de0d88d0281771bdc3a287470d561a3450540518db6085a00bc7570dee00942cf85a7017619ac00b805081771d5c37b80250b3e2dec0158479007a11cc07b80bb118e2ce445d85b717d21ffc46140bb8dee1d5c015802508f200f42cf847301ee0a1c3ff80250eae1bdc2cf85a700a319cc34a82e0804b03dc37b8757004a0a843a287470d7219ac33e80bb00a2024409b85a3116a05fc4bd851b050d04de37b8757005603dc2d781370a9207c414384f303de2fa430385b71a05014637b80250eae1d143a380bb01ee01442d781370a92002c14382b30e9201ec19540518dee00943ab87450e8e1aac2d1805081e70cec12b815081771aac3ab80f7027601463458a0a804b1bdc3ab802b01ee1c2407981db027616bc0c981bb004a230419b818302b5009605d86f70eae00ac01288c70b6e22dc0498349093a033c0fc83810516046c09080ef033a230c33584e70bda22ec1758051130907e624e86f70eae00ac07b813b010225cc3678a0b16f22b642738497007a289c13841db81e61bdc3ab802b01ee076c020800d09e613a40dd81ef0b5e04dc2a481f1067625cc36d81e98436181c68141db81e603dc3ab81db09de06ec11885ae83b703dc3ab81db057a11020edc0f30dee1d5c01580f70ca60a1c0ad844103070cc445c415b8dee25cc220824708b6124c0ed40f38eae03cc220854709de16bc0c181c081e71bdc3ab802b01ee12740ad8041001a13cc27481ef01e615042a481f1002a002c00983c10d9e04246818b1703f21812079c6f70eae00ac0ad8041001a13cc0f787b70f3a0d2407b872316f616bc0c987bd0fa62c3c39d897b0d3609bc0ce80f9090a06c44488827115a0aec3b280f3072a0a64681878d09fa29b20adc7b70f3a0d2437b8757005603dc44d887f05760094463813b0b5e1ef43e986d90e761a6c4618631151600342798a85117504ee2a085491671009607b86f70eae009414f829c81ef1bdc3ab86770c8a0b840ad87410d56282c09d859f088203dc30581ee83a70aac45d413b8cee1d5c0ad874702760c2c3a741b18796015209dc6f70eae056c01586770c8a0b843a387410d6e18bc1978441033a32b436d8b0f003211e40d881ef07de11941c5818d0d56282c28e8a91018a2fd409d41b18cee1d5c37b864505c2056c3a08441033a1b6c01580bb0516010452588ba82b7191433b87570aee15342bb86450dee1d5c2c9847d01ea024435786ab169103de37b87570c8a1a6c0ad819d07fa005c3a087470d6e1aec35587d30c5e282c0d8832f03d2056428e81d3063e03da169ca77118d06763ab86f7002e182c480819d0ae215dc3ab86f7002e0b5466c865305a50b563ab86f70aee19141d380f50d5e1aac317874305120b521d3c6450eae15dc1d1c5930a9906763ab86f7002e00ac3a086ab074606740f843a38dee2dec50980f483e315042a48cd8833b1bdc3ab87410d560cac0158017103e1c8c24e8645141607c428e893f033a2a121cdc7570ca6152434d87ed12f604cc36b437f8e9a00421b4cc0d184a18ec56a87af0e1a14f40f3869d136a17421aac27f06aa0e7c60688f912ed01f61a5807c86cb262426f820715e90d8e152883686bf0674010434d818a14bc548427f8c7e0e640cb827e868f13ec05240bf80c202fc64e41d98a8207621a2c60b00210cfe00780108673181c008432d90b225146dc88b2861706fc4f142ff967e02da123c8cf09c2091c01e42f981c2012c09742f394861b9439689f309fe274216dc2db09950b86219857a816f038406d80e3016e346a06ec0dd00ba050a001c47300050b7e189862c85b705ec06142d98eb20b620f6c4b711aa0f9c20f847312362f942d940f381e607b215ec72317c20bcc14342af90b2010449c42ab908e010447f40b5816a1e2a143c015050d00de25a803717f50a7e36586590a92282a14ec541167107fe03382811135034e0ff80d30bc10a2e43f888b008220f2128c25112650a1e009800b04db02dc422421b8b6e086a128c2bd118d037e12880de80070a7c00142018402000a135c29d0005099e1288664849b0944443424984a20eda121c251050d09066a18002846b1944001421d84a22af20fac251153907ce120800283d3099c001407b84a201ea0eec64b0005072e128866682ef0944331416f8486000a03bc25100ed05661288248829b0944126413584da000a096c65d000504661288346820f191c00140f98caa000a069c65b000502b6135800280ff07d4001407983d2000a031c2ab0005012e0f98002802f1b643b44011802e018c4b0801100960b1c03c8895062201fc19c8963000635d41b2407980f2215c03189610022012c47782e5029a245c4b1407f870217da03cc07f00f2242203fc06312c2012c163831f00fe24dc36a80e106720b8c1af85f50006078c4aa8923159e298a03fc06312c2004429d8adb039501e600883f8802f01e4465401180962d340258067015a004407c80168023012c163801110ae01fc0698ca2815b004442b80ad0b72255403f88ef105e1efc0f381e5131a238207cc04b058e004442b831f00fe07ac07c82e301a7) (ReplayFast.packedGroup 6 0x8e639e80a484631cdc052422f8cfa0292113c6770149021e04380a4844b1cfc052421b8702029210bc7550149083e39980a484031d3405241fb87f602920fcc701014907d637f80a483e31b6405241ef8db602920f6c703014907a627188fa83bb27ac4ad41db87420bda0ecc6e903f5074e2db879e83830d9c60c40e98d9a1e4a05ec0e9017900fe14c803e836b001422a41b18bea27120a2c52f028903e637980f8835316f411c41a58d76189a0cec495176105fe36a817e81a71b2c06940dd863e03720ccc9e903010626279831681ef173c07b408d81c602320c2c2c50bf5060e1be807882bb057403c418180f223020bfc68511c905c635586bb130d04b60208079022a04b41004161931a1cc20adc571014904b609681dd050d054e0b0816700da205a0a2c0cf0342059a03fc37f014901e619c8011001e00444998079028a029446d807f00860da40ad893880ff00440a280a50ea6110203cc93302a6213419f8011028a02940bf807902e2222a03cc0630b6e0c640188079103a017403f82330c16081450d88fe80f31b6c18c8079059e08445e38c8104d505fe0088145014a05c4445888f114e11043a688030ea505c60a280a508821d4c4cb8dbe82a705140528153127200440adc74d0881054e0088441028a052e05283b50ea505160a2814b06720ada0a2c14b00ce05120a5c939029635620a6c0170021052e1a8814b13360e44220872302960cf43af414b888228d449c4145828a229c1a888db10360e6419181a9033225bc1cb4145914e1bc4387835111b6089c2e782f282831d4c052413b8ae6029209bc6c1156504ce0788933002e255c19a82810a760922091c77b12a2263411e82c316b503e631a8c8e81ef2c5c224896081e703f43f440eb862a201a04ac56f0295022e456893f048a224200bc341002d01de16182c1004e2632010c5ad1232070200bc017014a1d5c010854113ea025403b85410ade1bec24b851b0d9e107c07581d909c2139c078844106fa033c04540eb822a1b3c0bf80f3038203c4220891906fa033c273808b942a22ea03bc01700421d5c2a089f5014a025403b80f108820df446180cf14f22b5a03bc0950eae00842a086fb0d9e1c84318833b0656022c00b89f5083e124c12b860b014a01dc4638b5d115901de0528077033e0e645ae820f0692035445082c5005217ea03bc11509261b3c37d820d118601dc43f85d3058a10ac0f183111256038c2138a9904221adc0f08233183e053204ac6cf0eae00842a089f5002e003404a849309de0c040da81ec812b008437d87570a821b3c3908631002e02944fa80f1044e110430589111175022e3ab80210a821bec36786970e4101de0a08db88043003c30380208077201445b85b713f61744015c1e7034900863058341002e029407585090ca61d5c01084410af61bf435f86bd0d9a11cc4e6802b065600ec34d80490106022c03b809509c203e203bc6cd0682005c3ab81ed09de07042f4403b845e08ac11281f505c6078434240218eae0d0400b80a501d614243298473139a00ac01e849d06fa03c445d86cf06560084261803b19460fa42288077049611d201dc4f701f100863298757002e02944e686cf0e421afc10686f10656201445b802b12f611cc461803b01f203dc2d7857509a21fec34d80490bc60a3c186887f0576008207bc757002e02944e686cf0e421afc2cd840d030203da07cc4730ca6005c05289cd0eae1fb42d4818501ef1fec47681c08077230c01d84e917921fb426d8a73024503ae00b80a50eae108432286f902a603c4220837d11761b3c19587210a3a083416980cf001a01cc075834281eb22d4274880e81e3231c1be893281d7329c542825b04c100862db8ca703ce1aa415f8487034a008205dc67916750216067850c80a30d8415d8261047a03aa015c6b30d821c82012c321106d005e1a086f70eae005c01282e10056152414f847312f61fb4028839b01e215cc3358087116a182c12881d30b6e1c8c0428805118216ec461408597d20a8a015c0850dee0094170801701ee1d5c59c80150016004c14388d707760ef401585550ae615dc66c80bb01ea1aac07c8c531966003a07cc47901e205c205dc00f01ee021400b8b39050e004c00a800b07760ef401585770b261d5c37b8025017603c40b88c5305c2235c2b981e919b103c633e81330d3502ee0158593004a15dc3ab87390a9900ae07b80850dee00941708b390eae00ac02880bb0db207c4078860b18a503c646b832b0c0e04da05dc6f70eae03dc0428b39050e005c3a0867d116a1a3c00c4051804a005c37b875700a1021601280170dee1d5c2b8854100a316b448c87c301e9009600b80f70dee1d5c329805102762ce42b8883904f616a42d68919118222ec23280250175014600780510ca6193c318801701ee182c07880150016004c6298085150a2072078c6f70eae15c41278441150a07ba028c6530c9e005c07b86f70eae340c2b88541107209ec2d485ad123202ec499890508ca0096028879d01e21ef200bc0f70dee1d5c00b85730ae216445bd80250ca603e45bc8cd9050e13cc2778c5313e204dc0074025802e164436780f4802f03dc37b875700560094232847308fa11e42cf8b7b00a2005c27784e903de02ec3ce844101e21d04335868d0cfa03d404886b10312)))) (q (q (q (ReplayFast.packedGroup 6 0x23c1a8834906560c4416285f70676228445680430299001e4ab8b57121601645298585073e0e5c1a8802d1166019c0218961000e00da02ccb571216255c02c835706a200b41c98029189101665ab89571066060c1cc8193013a016418f80e100e6225c0e0816d0ef61e243d287ab015e22cc16381b1034e13ba057ccc704c2190406682070c32094c11f407381c204bc0c5803119ca051c07d88b280b30e6401bc19f10b1007e31e801e805b0d241ab8185112d001e00b8007006e255a003c01702ba13bc07081150202173c0168495178a001c25e83c303c6273c173402d82ba038408a810109de30bc36382c5058e0b2425e80d510ca00b40944007800e36a201bc15d01c213bc0ab40358c0e005c4ab860b1216147401a84ef09d224e40398944806b005c4ab83210c1600d401b8058806b005c4ab8037002e255c0028897037a1d6419082b1075e182c057859308fa024409c836d051a0a24459803505761bc400785b7007a1aa426b8afb090603fc26a88650d6e07ac0f040af86c60a940de8759002a006434d813b0522024416980df039901660de8759054a0ebc00b80c308e602bc02c88968187005400c869b0a1e0b0c11240af854a1d640de83af08fa024400b828d08e60b9428e8607006a0f9c1408957121623cc419817306be24e201bc1bd0eb20ac419083af002e182c48585cf0322063400c813d08e6031401b811302e6144449c86dd014329e44a240158c16005c22580a101862dfc311861f0c4203dc4ab8235002a18c428e81c902ca005c48588cd015e08140078a4903a6079436a88f30b6e32245a385ed0ba2251420086710786138424884bd030e0314070889708ae08da057c0171216183c419800f007a16dc52481d30ba2078c0f283c3078e032c0578944819716dc01f895d0eca2fa43948396815f1b542708491097a061c07080b7034a0782050c0150c62147400b853f02ba02843ac82188143030c05080150a7e05742878017119a02bc0de82fc818700543188830815f0054318851d163e14fc00a801702ba059446640a18a7e0054318851d002e182c05081650649028658f89388047285c13d81c4802b182c00a401380260b3409d81f109aa137c27482b7031a0a1c123810c802b0054321844b0046005c16a8b7e804702bc34581410c62147400b84fd0a1e144c1a380a1020e1c4c41988f31216225c4a28a91090a2bcc1f7802301961d941e2894f15a22fa40bd894104e6030a057c015002e0b5407b853f12710056345844b0396062400a8933120a005c28e86310392239c41381410c621474083893f152212145798023078a003c65983ef0aaa132c05782b701420d24448894105de081c4c6830f0e15072e00b80150896072c21585508397005c00a82db0282112c185868b020e240447f851d090a18c40e481cb18a6143c1a380a10b6e2214490832380ce2282185c1f903ea314a16dc0170a3a18c400a81c902820b6c1e5844085b718c428e8c008393242c4ab893907962e9a083c13b03e20b0200ac53f089618c428e81c9020e08d468182cd001600540098c53059e0ec43f887110d3a1a7c37386e90ba20b6c00741c9802e18c428e81c90e26255a0e4c0170896072c30782d503910b6e1f783c705b61d920e4c631002e20cc479890b001e00f42db82cf128a32241f78be91492072413e867503ce1f9c3d2898d041612344ca42cf827607c4085425983de0c2a0e2c7590b2e0b3c50b4187858a2b0a0b2c16505020c742258017030e154408986430661061e00b860704990596318851d163e005c28e800f0eb20c8c220853f0daa112c3188859106623cc07b895712162dfc11a85b71492009c30781e5066a22cc2e886f1078e205c0b2818706c22e0a0b2c31b03c6147449581c5018a0d240b2825900e10c8e303800f0c62147400b8b1f0646255a19bc85912ae242c0678c3e866314fc27780e10daa002c00a8013077e0d62197cd09057d0c9611b804104310c8e542890a82e7038436a85f51a462ffa089c017037a044c277855082730a2c13d8090822715440708172806b001c02e8233006a050c09c84e9022502860a080a085ab18c463941c585621d6400781c5075e07540df81b70b2e084c4f3860b046600f40348007021e2bec07542cf845e0ada143c2871671086658f88cc831307e40fa8d02814307bc16040598eb206f400b82470fb20dd423e80190a1e0b0c21680a10aa212b427781bd0eb2091c3ec837506d611f402c815500320b0c0c48d1715062984474803d04320ef20f9c21b0231063e0f78247057d061e58f889682df063c0c3406f8c7a14cc03783c708790026465886901c2018c0b782cf04220024188806704660c14640806901060b520b7c063042221a4167800901c21adc37081e102de07cc188823300d2020416a8db0862f232c00b88cc861b159c60941e9892213840f8813b03d21b72185c21b05790c0633582b685ef086c0f682be85e70a7c16042eb845e0af2170c66b064a021a16ac72307190b4e391838e80931c8c02442c38e461602052c74b01490b063a080a4857f1d1405242bd8e86029215bc74701490ace2bb80a4854313b4052429f8d02029214ec38301490a3e1c280a485170dec052427b86f20292138c387014909ae1c480a484af15e4052424b86e20292123c3770149) (ReplayFast.packedGroup 6 0xc4c6518075009a01e41c882510062121426182c50d9e328c18980f103de1c5413582710122018404c801716de22d450682df019a1fa417189f90422049c07282331032145c05480470032035c11285f88133013403c839104a20b1436780f104e209ac04880610062130c18989550c1613d468980cd069a0b8a03ac3070f8e03ca026c0f7127e01d4429819f0072239c413804d11222a6c456833b06aa255a026c95501a603dc03a88530016040404c86d500720e440eb81ef167e04341da89570e2a03f400786c908560132086c1ef12aa2e4400b82f70231034e07b807510a6067c00581010072239c413810d12ae034c1aa889107320c4459f8349016e0c14110812e821b03dc49f807510a6002c08080990daa255407e842b067622b454d889103de2cfc28a804d001d03de03a88530202026436a80f70276095c1da895701fb1c544aa8b1704021c8207bc10103e201d4429819f01321b5407b82f5076a255c38a895504020cba07bc10103e2124403a8853033e002c36a80c5016e03dc27084e3076a255c38a86c908b200f455a84de81ef07c4248819f156a136203ac09901c2040436a803911ce209c18f85f5097e12ec27884ef00ea224413480f680eb0c7c07086d5058a02340f7842307ce033420f80fd00ea03ec3b983068203001c04c86d50202214c070831f0bea0aa425d4101800e00e44738827133a2b2c29e852903fa0d6c4bb40998a3a02642a38957159602642a28189020213bc29f8d030a8e00e400a89551722089c08686bb0559043616082b30745040604c853f0a8a340c2a389570a3a00e4473882710a6067c08081890e1e0d54375895517222244456822704b1040604c854715e2255a069c853033e239c41381ef06aa224204cc1a701a6214c00583b512ae001c2a1854b1a06026444883b501ef255c0d3833b158e22b204cc7150daa075c0f786c90c4a1c7404c40d380720e44070831f01a61c2407b8891058a04bc066811901fa311c07dc1ef04360c1a07bc03911ce209c13440d392ae001c19d88ad01a6265c44840d38a86152c681831f01c20cec38a85f50daa0b1409781ef0d92033438e862501fa272c3b982bc819b07dc0f587e8819709c4182404f84860c1201cc04b019a1b54065870900ce22b401c82c5062224ac06280e1016e214c108819f01a608cc02780f70612039408b40f7914a07ba069c295073d0336065807900ce14ec50088ac81970cac4ab40a5814a2582057c4e90566320a052c0e11272031447988330c16181c485895706be0f2c2938a7d094e12240158c3e803f292400f89ce80ff173c003834900860294157804b00ce01fc0f78311025e1f1c05b40a58086173c0038349015e32241f78205155219ac04781ef063204dc1818bc3014902be018808f80ce01fa037c2cb166d018e233806e8067262440b86f50651005600a883480170b1c16280330a3a023c031800b049201fc0fe409d844e18ba005c063011e00cc0cf83910082060408a82c9059609b428e82c70d821aec36287090a8e152c2a1800700160274057862f02b20a2450380a4815f089c008409d8d821aec38c861d0133342415e40638066045416482cb04da0e4402081810d8a0f8c101814f00c6150c5bb4063822a0b24165826d04061b141c8804103020f8c0a7808f00660b1416380630a7e005406580f680c70b24165806304d9023e1c880410302045416482cb04da00cc16282c70d8a023c1f1812d01a614fc1da88b3132e225a047c32b0066067c1c880410302045416482cb04da147416282c70d821aec15c81fd069203541cf827514be01fc38786e917a61bac46f88ad113a023c29f85451162002c0a08227057901fe23688b280fb0b2416386c10d76056410e82890579018e16486c70d8a0f8c101814f02fe153c215860704cd00ce16283910082060408a82c9059609b436386b311aa00cc163806300fa01fc0cf839906960d440a5889680ff0e442d884e1015e01cc44b40398072255a03ec033072201040c0811505920b2c13680b719861c24003807e80c700cc16483910082060405b8115059609b466182c700fa018c00382011165018e1c880410302045416482cb04da0b1c05b8cc3115a23641e1825500c501f616388b080670b14163809d033e00cc4598ac7112d00ce03e803300c70b1c1c880410302045416482cb04da1b1c35988d5058a02dc46c83dd114221f4400819f078622c41cf839911be0ed41a9896f001e138404c8d488073228c448403380fa0b2c16483910082060405b88d9105604541368cc307ba00cc16282d70dd600440318039001e1c341538631026901f604e82c70722045416482cb04da01040c080b711b20f0c36386b311aa330c16282b900fa22cc44b834b07322a2c0d684e1128901f60668255104e01f444840cd84aa22b2065c8b1015f228c44a409d822a0b24165826d072201040c080b711b20f841ee86c70d66235466182c5058e1b0435d87090e42001c19582d7013a02bc0bb861d058206441c58283051a00e2057c6c70d82005c32284f9050e095c5a181511171027636086bb057e0af430e8177050e005c12b84f8811f310465887d112a21f5c2078099182215b2039c32d11660d2c4664059848e0a841d7402d8086003a003c02d000e00de4c0814c805b0d441ab8345000e)) (q (ReplayFast.packedGroup 6 0xfe07b8a16805306f4010c3af003b0ac4008401998f624ba00ac321017d004e273812a801715143f64003829a000c00e80130016005400c88970daa16140f7808d03ae067c010811903da086c07d86c9030a1f1c33d83c101820cca010c6d5022a012c01f892b039e07a200cc013022a000c01b801d002a006400881410042127401483fd05ce1efc1b481e3007e2202014c63b033e0e7c4be8297053207f45b8870d0f6a1a7c0be8179001e132401489008033045400881410042182c08a804b007e019c00c403f8daa07bc17f892a8033067c1cf81fd04ea2dc4440888d110a21f40668053013e21d200ac01d0026045401b8003002a00640cf801102820084305894501de00440a0811512160b8403981ed007e0e541a482bd056e1e440fd403f807e003a00cc013002a0064001404f85ca023a00cc11500220504010806700e5005600e8013006e000c24e80150c7600641fe8d7906d10066008819f073e0a5c14c81fd11be2dc4612870d06920d5413286e30d3a23442fe8be9001d00561a28115033e07f446f839f16e20d4c1a58067114200444b781410042014c59340138006007401b801310b2005441e81ef003218ec36a8311058a075c027845b023207b410d86c90f8e16d405b8bfc809f004c00a883d0622216400e80370006006431d81ef009e2a6405b8011123a04ba027c2cf007a07cc0c2401983de1b540258311058a075c09780cb016e08443e389f9167e320409d82cf09c2362412080650262028c02f8019041e23aa00ac01310b200dc00e80150c761fd4421871301321c341aa827f0a521b9c0d181971405005600e801310b21fd40b58c768027000c27786d5063e03842fa8d990976050c00988b50b4a165c0fa829f056e0b043e9828d195a08cc00a80ac8007053400e8055006e06040018041001a013c06f40558006060402a807503e20c7c05280f50022050402d811880ab00dc00e8075198a25141e58055067d01d600e803700ea013c06b40758022182c02788851022234403a404f87960952001c01d0302010401b8003001a00443058c350555000e01b801d009e022c06884e9027600443058003015208bc0438091007a02ba045c04f01a2130c01884e902760604008860b0152022c29d8adb110a20440b588a0815306ec4f1404f8302010402787f50546004400785bb0151037e00880a98c160aaa027c1810152013a06bc0110c1600be017800e815334ac008860b0062004400785bb005d013e02789450022182c4858109001d013e29d8adb0022182c408888502d60c8a00ec0d1029a035c054801d0042004200ec0df0152007416283110232013c62880fa81ef08bc00840f384d62c4a065c1ef0195037e06880d7015221fc42080371196008430588c301de22ec17080df056e0d2418640a993da035c277831f033a035c53980a8811704ec0f881ed020e022c15f40d783020c5c00e88b7100a00dc29d835f13f9007600e831681531b5427780e1178a062c0b885f505c6366425d86c10c56050c009813b01ea1694179401d8096035c01b801d1082232c0a0802101e221fc0548ad681e3023409781ef167e036c3f940a991860b8407781ff057603c4545401d8daa13bc18f80e103162ffc5e282e30bea00746cc8013095e18ac46585a50151032e10980ca81e30d2415b80df8f22003a06bc8cb006e060429d80d38c162b6c45d40d182820042066c6eb01320e64386834f0c6630344a840c3913a20044a840998a7a1c92009c5450661000e05484e9027607c408386bf03f2136411a80130206000a027c1ef03da026410d804f0665008609d81e90922138448d80a9050e07e429f816f004102a60fa8227020d00360068858813307b412c408b85220a3c048405b83da0a74175404d848e0a8418a800503de06dc50b821302d20c1409b82d1031e04ec08740478d8207d414285f68073081c0e840378072255c01b8341118d00e64aa8037118e011c429804d037a00e418e8005011604cc36a80e100b613bc2fa8a2a811700dc463804710a6013401c86e50c160ba41f8893280f3030c2d9404d988e00e602388530072013401b88c7063a0ac441b404d806e231c0de8281042e0c7409c828b056a11f43a480df09d206d403d844f089a1a6c11285ae808f00dc463831b006e231c02383351159011e01b88c7008e2b043ac8954808f25540078037118e011c01c83350502182c45682bb05ca241401e804d126601e449f808b01de2a2c1f78349099a2fc42aa830080f31384248882d059d0136482803d115a0aec375870911ce209c6ab853b019e2d8c06880c9010a1c4408284a5127e18dc24181f102760d92023c891008e00e44488037118e0cd4456828111ce2b2c2948a4312aa264430587a9120a01341a483a50a421f62026c037118e0ac444882c5030a0ebc0ea81bf04de05a407580e5127e17741f78d5f04162fc4394823a808f00e401b88c7048e07bc0ef8213142e01641588954807300dc4638335158222b201bc039009a01e401b89570a76092401b8957009a01e401c88e7104e011c44880758a761c3c1aa863f0dd21b9c0d181970f5a2542023c391009a094418f82c701e207bc10d80fb0062215418280e5040a17744e38904806f00dc19d88ac806f011c448834b006d011e3678391009a03c412882c503de) (ReplayFast.packedGroup 6 0x23cc41981a1042e16dc52485d103ca079c1e1860b1216018c016851d005e13e424884bf018a046c09080e700a60102017c4b917f203145ef8944805b06844dd802f131a19ac019809308d604e401f401d970214bc0678145003a12ac0368a4903ca00b2021c02110b101064c68032807f29ec15b403385760d744c2402f857616dc07c85ed0bd600cc20082ed023d00760d0852f1922243c06789d3010a04841ea80b3003900b60d0852f028a033c1e8808502a62a8c03581a9024500a60088015000a00dc00c831d068a00f40018217066a0ac40148021106623cc44b88b3003e0aec22089c301c224a40178945005a00c631a83ef0b6e03b450d8aa9016608246a6402d806e008441988f3003e270c016402f802a0c7400181f109ca0dbc425825702e611142a7402d806e16dc52481e3178a174443283c300ba05cc11984e5040a32244a2401986820056008800f003200dc00a8345117600b44208011000622dc40280270042233438a82010d9e32440c0820d005e18c431e86350e42286411380410062230c27c83ef017a00fc0d8819d10d2038c07887f310fe071c077821f131100fe1f785b7100a0c445f48c8910fe09f40778c7d03560772018c011003200dc0018015068a22ec01088cd040200bc318802d108232440c086cf0e2a1c842a58a19044e010419d81f109220af416086c90322172c2a6880d08fe25cc188808d12562ed43f7402f803200dc00a8345117600b40018021119a00441008715108232440c0820d0d9e009c0d0802f118613e412780bd16f21c8450c860f0b6e230c1118805149217440f2895f12ba155c3b2402f908212440f8801104021c5419d86cf0b6e29242e881e3078600bc43f82c5062203cc0c3892b101a172c06d89f9143205443908bf911c62de2017c5b70ba20f1c1e18a4903ca12441068201004e22dc15d8031005e0314090811b00a6253410a8984806312440f8820d0d9e1c5445b880505ba0b5c25f86c90a3a286431289bb0c1e0af41a48032805b00440018019006e005401088cd001e00440018019068a00dc00a8715040200b40c086cd063e038419d85f5006200fc31887210a962864113804101b20b8c1f38a73045608b434d847f0102029c07482df12e60ada020c6c500fa18ba01fc31f01c217d4017c6cd04021c542db8a490ba2078c1e182e3005e12fa018c2010e2a220c1b7802f8d8a01f450c871f013900b600c8345117622dc4028015000600dc00fc52f06bd00763c187d700ae15b404d858880330d140018015006e004400e8019005a242c1da88468033004400e8345000600dc00a81a70e2a1b3c100833f0086006440882ab108e0e7c1cc8631093a097c390801f0a3a1eec616401980860aac24e8018803b0d140018037002a069c00e800f008600a648580218c761a1a00ec00f00863494563801c8033069c2db8a49073e0e640f3825d052e0a64010851d0a6601142e8872107ae0f0c32986450f7200643c380c502ea057a010c5b7034e0e6452481e503ce09740b18167008a35e40ba80b102c10076017888480331b3452c88d90b8212fa00ac32b0006005400c8041030200740258021112e16140f7812f119202da010c1ad009e0e6200ec01500320ed40014019802a000c01b801910b2004400e88970062003c64385b7106601fc5f48399072e09dc0d7819b12dd00764cb80671165006600a8003006e0064008801d0faa004400e86870c7218cc010804b0daa03843058423110900860d3839f130209d429a8bd1181e360414d401d8d0e18cc31c8535034e2a544c089a71916303c13a817d053500660c080190c6618e4665852d171a069c54a858f181e0c9a00cc5630301005600188cd00ce14d4581401381a60042001c14d00060a840098247062a013402c82b10d260acc15b8047031d004e00180190542225c02f8013002a216400e89450276008200ec2a101de0074010c2b7007e008200ec2a10aaa0acc34983af0326165c2cd8a3d0992046c49c89c30906300a00ac2a10051004e0018019112e0a841a4824b027222cc15d8281002a04ec00e885905e2039407381e912720214009802390b224e406788f3106600dc485833700562d1200ec89700c213a40ed4015854204e4140828b112e092c45982bb037e0d244a28a8b001a005400e802308fa0042011c1bf037216bc0da844d00f50076140828b0d2604e40df82a1044a1664032869b002100660018019062a013400e80588033015400182a100220ac4007833500be075441b83af045e182c01182b70276166c2ce869b0c620adc2aa80370b6e17441e1805b00322d8c22086d5157612dc35f82bc803317441e1888d11522484375848300321b5425b405b907e1bac02d405f8636000a02dc84f107a211c14983ef19120bb42664055806e000c1508139037e015402d863b002211f463985ae80ab000c09c81bf05161a4c13d824704960d2401b82a10aaa04ec0ad8239044a08c402a815500b618ec008800f08fa182c34d807900ca044427b87fd0daa01cc02f870c80e716dc31d88430fea20f441f884f108e1bac15d83ef1346076463e84c70906123403982c90d92172c683842f133e079c114898880e70224592884480cb1a4c3a481b5089e01ea02fc6a10dd62f4c54588a880b70a0400140558742000a010c2a10041))) (q (q (ReplayFast.packedGroup 5 0x75c04682c506361d6400b84e10dc2042c075819d0ade06fc6728865001608440e18b7e803b1bc415d8361151600b4519823b0652142c073878e801b003c0008003000e0c5c18d82b1000a033c00b8335116623cc4198037001a225c162860b1216009c00e80eb0141007601b83cb010607541a480370b6e17444e7863d0c6a079412d881700e1003601b85b7093a000c3788115002e0aec06486a9090e182c01140058002000c0038317001a06f418e80051386006427780e10286006e07085f51b3100160018001000e0c5c0068003002e0cd445986f1006e003c00b83351166001444b82bb0b6e006c1ce8944803700d416c803d002e242c3ac82b1004a0c740de84e9012a16cc3f685ad01ba11f45bf857500de0244542801b0c621abc35680ba80370a34144829107962a144e7863103c632b45838d1d05c50006008802900010066220875b1271000600c801f0042003c000831b0342000c01b85b7008a30f41a088f3112e0cd445985610c16007448540018342000c01b800116e230f41a088f3066a22cc3788261047a182c485800f00c6006a010c019003e000c00388cd004221fc106800f0622201445b81a1000600dc2db8561187a182c00e88ba8043000c00388cd116e007c00c803700420b9c45d806300560832010c003034230f40008020805b1bc417d4021806e16dc40288b70006083437882bb06c228cc13086a90476039c11e848f0f1600ec3e283d30eed006600f89c30006001c0cc846900420d0442c802d000a038444b83f90bea000400c8944805b000c003846910b2001407088970bea00044a2836f09ca12f46cc8445027e153c07f850f185e182c01e8afa8043000c0038469119a08dc106834511760084007402b832a0aec13086410ab209e45174021806e000c0318805116e16dc514805110fe35841a1401f806e00840158037068220cc479801f190d00ae001849d030600dc45b8805003e2b5a014cc47000500766b08063003a000c37880370f8a1de403b86a904f2123c05a89510292185200ec66d01f1006e2db87c50ef201dc354878b016a02e408d40158006281401b400380060a0400a401989ca348c6cc81b302861a4c00d881280070cfc01b8019005200540018011008600840158897003a025a015c31b0042085c0f782470f8e182c4858c9108820234432819d0f6213e200ec21700860084479883303420aec00e89c3088200bc31e86350c16242c0188027128a1244016851d0a4600cc4e781e504c600ac40b80c702bd00ce41983c3097e031406d80e30236219407381c712bd00b601386350c7a068449a8027139e00e4016402f8042) (ReplayFast.packedGroup 3 0x1643f800511350026008800d0016003c0008067006e000c11b86e500021b54025892b018a1c3c6068c410a7a002462f819f16ba07f41ad80c30242014c45040098002012c36a892b01b6023400180090fe500360018007062e002e0008280800b091408e88c280030054008800f0002005c0018007062e00344e180190c16242c002831b066a0ac4459811511e620cc01b85b7007a009c00e8897011a002c00f81b7142e06fc109816900d2043c119819d03c6168c0928c66803f0234000831b0eb20ac400b8003075e1f641ba837308fa01e400f82c30b5e1514258807b015604ba00fc00308560934024854c8017)) (q (ReplayFast.packedGroup 2 0x26000800905022332004c029000b002c002800303060c5c00281810006060c01b853b00250016008860b0022003c004800509de00f4006831f033a1b54070801b0c55003600284ef0daa0c7c52a836f02e6006c57d8597095d0026002800105f10016008860b0016002400182370002019c00280d503f9) (ReplayFast.packedGroup 0 0x88607000200140018c47000d000600480010655))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h90 h94 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,Z1822,(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),Z2060,Z2847⟩,⟨⟨Z525,Z4106,Z525,Z525⟩,Z1387,(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨(R u71 Z736 71),Z1592,Z2434,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1892 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1213 84),Z2126,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4123,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u84 Z1437 84),Z2332,Z3205⟩,⟨(R u14 Z771 14),(R u94 Z1633 94),Z2473,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1050,(R u101 Z1933 101),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z424 65),Z4070,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2169,(R u121 Z2941 121)⟩,⟨⟨Z597,Z4142,Z597,Z597⟩,(R u94 (R u90 Z1539 90) 94),Z2358,Z3258⟩,⟨(R Z805 u78 78),(R u101 (R u65 Z1704 65) 101),Z2511,Z3661⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4002,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),Z2801⟩,⟨⟨(R u90 Z482 90),Z4088,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u94 (R u90 Z1331 90) 94),Z2250,(R u121 Z3041 121)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R Z4163 u56 56),(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,Z1566,Z2392,(R Z3311 u124 124)⟩,⟨Z859,Z1756,Z2592,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨(R u71 Z328 71),Z4040,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2858⟩,⟨⟨Z535,(R Z4110 u56 56),Z535,Z535⟩,Z1391,(R u37 Z2291 37),Z3158⟩,⟨(R u71 Z745 71),Z1598,(R (R Z2457 u44 44) u176 176),Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z4057,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1220 84),(R (R Z2142 u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z577,Z4129,Z577,Z577⟩,(R (R Z1470 u30 30) u157 157),(R u14 Z2339 14),Z3231⟩,⟨Z775,Z1641,Z2482,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1070 u69 69),(R u101 Z1938 101),Z2784⟩,⟨⟨Z444,Z4074,Z444,Z444⟩,(R u121 (R u90 Z1270 90) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨⟨(R u14 Z605 14),Z4147,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1553,Z2369,Z3262⟩,⟨(R u1 Z814 1),Z1725,(R u121 Z2529 121),Z3668⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,(R u94 Z1119 94),Z2026,Z2805⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,Z1353,Z2256,(R u57 Z3111 57)⟩,⟨Z705,Z1579,Z2404,(R Z3316 u124 124)⟩,⟨(R u84 Z891 84),Z1762,Z2613,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),(R u116 Z1860 116),(R u37 Z2703 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4044,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R u116 Z2892 116)⟩,⟨⟨Z544,Z4115,Z544,Z544⟩,(R u90 (R u84 Z1422 84) 90),(R u101 Z2307 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z751 71),Z1606,Z2462,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3932 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1016 84) 116),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u1 Z392 1),(R Z4061 u56 56),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1226 84),Z2156,(R u121 Z2933 121)⟩,⟨⟨Z583,Z4133,Z583,Z583⟩,(R u94 Z1476 94),Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z783,Z1659,Z2486,Z3551⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,Z1076,Z1957,Z2791⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,(R u121 Z1277 121),Z2203,(R u121 Z2980 121)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4152,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1557,(R Z2380 u78 78),Z3294⟩,⟨(R Z833 u145 145),Z1729,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3701⟩⟩,⟨⟨⟨Z285,Z4010,Z285,Z285⟩,(R u7 Z1132 7),(R Z2036 u56 56),Z2824⟩,⟨⟨Z509,(R Z4096 u56 56),Z509,Z509⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2264,(R u57 Z3118 57)⟩,⟨(R u7 Z714 7),Z1583,Z2411,Z3320⟩,⟨(R u90 Z899 90),Z1787,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z340 7),Z4049,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R u121 Z2106 121),(R u116 Z2902 116)⟩,⟨⟨(R (R Z568 u44 44) u140 140),Z4119,(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,(R u84 Z1428 84),(R u101 Z2317 101),Z3198⟩,⟨Z764,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2466,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,(R u37 Z1911 37),Z2770⟩,⟨⟨(R u1 Z402 1),Z4066,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1235,Z2165,(R u121 Z2937 121)⟩,⟨⟨Z593,Z4138,Z593,Z593⟩,(R u94 (R u90 Z1531 90) 94),(R u14 Z2347 14),Z3254⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57),Z3632⟩⟩,⟨⟨⟨Z178,Z3958,Z178,Z178⟩,Z1082,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨Z470,Z4084,Z470,Z470⟩,(R u94 (R u90 Z1319 90) 94),Z2219,(R u121 Z3037 121)⟩,⟨⟨(R u14 Z656 14),Z4157,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1562,Z2385,Z3304⟩,⟨(R u65 Z849 65),Z1735,(R u116 Z2568 116),Z3754⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4015,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1145 7),Z2054,Z2836⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1374,(R Z2274 u124 124),(R u121 Z3136 121)⟩,⟨(R u7 Z722 7),Z1588,Z2420,Z3324⟩,⟨(R u90 (R u84 Z905 84) 90),Z1814,Z2646,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 Z910 90),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2064,Z2850⟩,⟨⟨Z526,Z4107,Z526,Z526⟩,Z1388,(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨(R u71 Z739 71),Z1594,Z2435,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1002 84),(R u101 Z1895 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z4054,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1215 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z573,(R Z4124 u56 56),Z573,Z573⟩,Z1447,(R u14 Z2333 14),Z3211⟩,⟨(R u14 Z772 14),(R u94 Z1634 94),Z2474,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u101 Z1934 101),Z2780⟩,⟨⟨Z436,Z4071,Z436,Z436⟩,(R u57 Z1254 57),Z2170,(R u121 Z2942 121)⟩,⟨⟨Z598,(R Z4143 u56 56),Z598,Z598⟩,(R u94 Z1541 94),Z2361,Z3259⟩,⟨(R Z806 u78 78),Z1712,(R u121 Z2519 121),Z3663⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,Z1095,(R u101 (R u71 Z2000 71) 101),Z2802⟩,⟨⟨(R u90 Z486 90),Z4089,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u90 Z1338 90),Z2251,Z3105⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R Z4164 u56 56),(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,Z1568,Z2394,(R Z3312 u124 124)⟩,⟨Z864,Z1758,Z2594,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z938 u20 20),Z1845,(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u116 Z2886 116)⟩,⟨⟨Z538,Z4112,Z538,Z538⟩,Z1392,(R u37 Z2294 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z746 71),Z1600,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1901 101),(R u101 Z2745 101)⟩,⟨⟨Z386,Z4058,Z386,Z386⟩,(R u84 Z1221 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨Z578,Z4130,Z578,Z578⟩,(R (R Z1471 u30 30) u157 157),Z2340,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z776,(R u94 Z1646 94),Z2483,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1939 101),Z2786⟩,⟨⟨(R u14 Z447 14),(R Z4075 u56 56),(R u14 Z447 14),(R u14 Z447 14)⟩,(R u121 (R u90 Z1271 90) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨⟨(R u14 Z609 14),Z4148,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1554,Z2372,Z3263⟩,⟨(R u1 Z823 1),Z1726,(R u121 Z2532 121),Z3670⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4007,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u94 Z1120 94),Z2029,Z2806⟩,⟨⟨Z499,Z4093,Z499,Z499⟩,Z1355,Z2258,(R u57 Z3112 57)⟩,⟨(R u7 Z707 7),Z1580,Z2406,Z3317⟩,⟨(R u90 (R u84 Z892 84) 90),Z1763,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z948 84),(R u116 Z1861 116),(R u37 Z2706 37)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,Z1177,(R u121 Z2096 121),(R u116 Z2896 116)⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,(R u90 Z1423 90),(R u101 Z2310 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z758,Z1614,Z2463,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1017 84),(R u37 Z1907 37),Z2758⟩,⟨⟨(R u1 Z395 1),Z4063,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1227 84),Z2158,(R u121 Z2934 121)⟩,⟨⟨Z585,Z4134,Z585,Z585⟩,Z1499,(R u14 Z2344 14),Z3241⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),Z2487,Z3608⟩⟩,⟨⟨⟨Z159,Z3954,Z159,Z159⟩,Z1077,Z1958,Z2793⟩,⟨⟨(R u14 Z458 14),Z4080,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1279 121),Z2207,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4153,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1558,(R Z2381 u78 78),Z3298⟩,⟨(R u65 Z843 65),Z1731,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨Z286,Z4011,Z286,Z286⟩,(R u7 Z1135 7),Z2051,(R Z2829 u56 56)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2267,(R u57 Z3123 57)⟩,⟨(R u7 Z716 7),Z1584,Z2414,Z3321⟩,⟨(R u90 (R u84 Z901 84) 90),Z1788,(R u116 Z2627 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3921,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,(R u101 Z1889 101),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1205 u20 20) u56 56),Z2112,Z2909⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4120,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u90 (R u84 Z1431 84) 90),Z2325,(R u94 Z3199 94)⟩,⟨Z768,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2468,Z3430⟩⟩,⟨⟨⟨Z87,Z3941,Z87,Z87⟩,Z1028,(R u37 Z1913 37),Z2771⟩,⟨⟨(R u1 Z405 1),Z4067,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1248 57),Z2166,(R u121 Z2938 121)⟩,⟨⟨Z594,Z4139,Z594,Z594⟩,(R u94 (R u90 Z1533 90) 94),(R u14 Z2348 14),Z3255⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57),Z3635⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3959,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1083,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u90 Z476 90),Z4085,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1320 90) 94),Z2220,(R u121 Z3038 121)⟩,⟨⟨(R u14 Z663 14),(R Z4158 u56 56),(R u14 Z663 14),(R u14 Z663 14)⟩,Z1563,Z2386,Z3305⟩,⟨(R u65 Z853 65),Z1749,Z2573,Z3756⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4016,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u7 Z1146 7),Z2055,Z2837⟩,⟨⟨Z520,Z4103,Z520,Z520⟩,Z1378,(R Z2275 u124 124),(R u121 Z3137 121)⟩,⟨(R u7 Z723 7),Z1589,Z2427,Z3325⟩,⟨(R u84 Z906 84),Z1817,(R u116 Z2674 116),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2685 116)⟩,⟨⟨(R u71 Z322 71),Z4038,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2855⟩,⟨⟨Z529,Z4108,Z529,Z529⟩,Z1389,(R u37 Z2285 37),(R u121 Z3149 121)⟩,⟨(R u71 Z740 71),Z1595,Z2439,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1896 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z574,(R Z4125 u56 56),Z574,Z574⟩,(R (R Z1468 u30 30) u157 157),Z2335,Z3225⟩,⟨(R u14 Z773 14),(R u94 Z1635 94),Z2477,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1060,(R u101 Z1936 101),Z2781⟩,⟨⟨Z440,Z4072,Z440,Z440⟩,(R u121 (R u90 Z1265 90) 121),Z2183,(R u121 Z2943 121)⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,(R u94 (R u90 Z1544 90) 94),Z2366,Z3260⟩,⟨(R Z808 u78 78),Z1723,(R u121 Z2523 121),Z3665⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1101 u30 30) u150 150),Z2011,Z2803⟩,⟨⟨Z493,Z4090,Z493,Z493⟩,Z1341,Z2253,(R u57 Z3106 57)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z4167,(R (R (R u14 Z677 14) u30 30) u142 142),(R (R (R u14 Z677 14) u30 30) u142 142)⟩,Z1569,Z2395,(R Z3313 u124 124)⟩,⟨Z871,Z1760,Z2606,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u20 20),(R u116 Z1852 116),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z2888⟩,⟨⟨Z540,Z4113,Z540,Z540⟩,Z1393,(R Z2299 u173 173),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z748 71),Z1603,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 (R Z1904 u69 69) 101),(R u101 Z2746 101)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,Z1224,Z2150,(R u121 Z2931 121)⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R (R Z1472 u30 30) u157 157),Z2341,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u94 Z1647 94),Z2484,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3951,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),(R u101 Z1940 101),Z2788⟩,⟨⟨(R u14 Z451 14),Z4077,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u121 Z1274 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨(R Z625 u5 5),(R Z4149 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1555,(R Z2378 u78 78),Z3292⟩,⟨(R u1 Z825 1),Z1727,Z2537,Z3689⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4008,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1125,(R Z2034 u56 56),Z2817⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,Z1358,Z2260,(R u57 Z3116 57)⟩,⟨(R u7 Z710 7),Z1581,Z2408,Z3318⟩,⟨(R u84 Z894 84),Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3918,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z950 84),Z1866,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z335 7),(R Z4046 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,(R u121 Z2100 121),(R u116 Z2897 116)⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,(R u84 Z1425 84),(R u101 Z2313 101),(R u94 Z3188 94)⟩,⟨(R u14 Z759 14),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2464,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3936,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u37 Z1908 37),Z2760⟩,⟨⟨(R u1 Z396 1),Z4064,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1228,Z2161,(R u121 Z2935 121)⟩,⟨⟨Z589,Z4135,Z589,Z589⟩,(R u94 (R u90 Z1527 90) 94),(R u14 Z2345 14),Z3247⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2488,Z3610⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3955,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1079,(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨(R Z464 u26 26),Z4082,(R Z464 u26 26),(R Z464 u26 26)⟩,(R u121 Z1280 121),Z2217,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4154 u56 56),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1559,Z2382,Z3299⟩,⟨(R u65 Z845 65),Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3706⟩⟩,⟨⟨⟨Z289,Z4012,Z289,Z289⟩,(R u7 Z1137 7),Z2052,(R Z2830 u56 56)⟩,⟨⟨Z514,Z4100,Z514,Z514⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2270 u124 124),(R u57 Z3124 57)⟩,⟨(R u7 Z719 7),Z1585,Z2415,Z3322⟩,⟨(R u84 Z902 84),Z1791,(R u116 Z2630 116),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z342 7),Z4051,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1209 84),Z2117,(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4121,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u90 Z1432 90),Z2329,(R u94 Z3200 94)⟩,⟨(R u14 Z769 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2470,Z3443⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z1032,(R Z1931 u166 166),Z2772⟩,⟨⟨(R Z410 u137 137),Z4068,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1250 57),Z2167,(R u121 Z2939 121)⟩,⟨⟨Z595,Z4140,Z595,Z595⟩,(R u94 Z1535 94),(R u14 Z2349 14),Z3256⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4000,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1088,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u90 Z480 90),Z4086,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u94 (R u90 Z1326 90) 94),Z2221,(R u121 Z3039 121)⟩,⟨⟨(R u14 Z665 14),Z4160,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1564,Z2388,Z3306⟩,⟨(R u65 Z854 65),Z1753,(R u116 Z2578 116),Z3757⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2057,Z2841⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,Z1384,Z2276,(R u121 Z3138 121)⟩,⟨(R u7 Z725 7),Z1590,Z2430,Z3327⟩,⟨(R u90 Z907 90),Z1818,(R u116 (R u84 Z2677 84) 116),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2856⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,Z1390,(R u37 Z2290 37),(R u121 Z3150 121)⟩,⟨(R u71 Z742 71),Z1597,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3927,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1898 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1219 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,(R (R Z1469 u30 30) u157 157),(R u14 Z2336 14),Z3226⟩,⟨(R u14 Z774 14),(R u94 Z1636 94),Z2479,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,(R u101 Z1937 101),Z2783⟩,⟨⟨(R u14 Z441 14),Z4073,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u121 (R u90 Z1268 90) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u14 Z602 14),Z4146,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u94 (R Z1550 u78 78) 94),Z2367,Z3261⟩,⟨Z811,Z1724,(R u121 Z2525 121),Z3666⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4005,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u94 Z1104 94),Z2022,Z2804⟩,⟨⟨Z496,Z4091,Z496,Z496⟩,Z1352,Z2254,(R u57 Z3110 57)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1571,Z2401,(R Z3315 u124 124)⟩,⟨Z883,Z1761,Z2607,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z944 84),(R u116 Z1854 116),Z2700⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2086,(R u116 Z2891 116)⟩,⟨⟨Z541,Z4114,Z541,Z541⟩,(R u90 Z1421 90),(R u101 Z2304 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z749 71),Z1605,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3931 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1014 84) 116),Z1905,Z2748⟩,⟨⟨(R u1 Z389 1),Z4060,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1225 84),Z2154,(R u121 Z2932 121)⟩,⟨⟨Z581,Z4132,Z581,Z581⟩,(R u94 Z1475 94),(R u14 Z2342 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z778,Z1657,Z2485,Z3545⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R Z1075 u69 69),(R u101 Z1941 101),Z2790⟩,⟨⟨(R u14 Z453 14),Z4078,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u121 Z1276 121),Z2201,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨Z637,Z4151,Z637,Z637⟩,Z1556,(R Z2379 u78 78),Z3293⟩,⟨(R u1 Z827 1),Z1728,Z2541,Z3690⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4009,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1129,(R Z2035 u56 56),Z2819⟩,⟨⟨Z503,(R Z4095 u56 56),Z503,Z503⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2262,(R u57 Z3117 57)⟩,⟨(R u7 Z713 7),Z1582,Z2409,Z3319⟩,⟨(R u90 Z895 90),Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z952 84),(R u37 Z1885 37),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z339 7),Z4048,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,(R u121 Z2102 121),(R u116 Z2898 116)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4118,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1426,(R u101 Z2316 101),(R u94 Z3193 94)⟩,⟨(R u14 Z761 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2465,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3937,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R u37 Z1910 37),Z2762⟩,⟨⟨(R u1 Z398 1),Z4065,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1232,Z2164,(R u121 Z2936 121)⟩,⟨⟨Z590,(R Z4136 u56 56),Z590,Z590⟩,(R u94 Z1528 94),Z2346,Z3253⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3956 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1080,(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨(R u90 Z469 90),Z4083,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 (R u90 Z1315 90) 94),Z2218,(R u121 Z3036 121)⟩,⟨⟨(R u14 Z653 14),Z4156,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1560,Z2383,Z3300⟩,⟨(R u65 Z847 65),Z1734,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z4013 u56 56),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u7 Z1139 7),Z2053,Z2834⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,(R (R Z1367 u59 59) u155 155),(R Z2273 u124 124),(R u121 Z3132 121)⟩,⟨(R u7 Z720 7),Z1586,Z2418,Z3323⟩,⟨(R u90 (R u84 Z904 84) 90),Z1813,Z2632,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z999 84),(R u101 Z1891 101),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z4052,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,Z2122,(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4122,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u90 (R u84 Z1434 84) 90),Z2330,(R u94 Z3204 94)⟩,⟨(R u14 Z770 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2472,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2773⟩,⟨⟨(R u65 Z415 65),Z4069,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1251 57),Z2168,(R u121 Z2940 121)⟩,⟨⟨Z596,Z4141,Z596,Z596⟩,(R u94 (R u90 Z1537 90) 94),Z2356,Z3257⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨Z182,Z4001,Z182,Z182⟩,Z1089,(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨Z481,Z4087,Z481,Z481⟩,(R u94 (R u90 Z1327 90) 94),Z2222,(R u121 Z3040 121)⟩,⟨⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z4161,(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,Z1565,Z2389,Z3310⟩,⟨(R u65 Z856 65),Z1755,(R u116 Z2583 116),Z3767⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),Z2059,Z2843⟩,⟨⟨Z523,Z4105,Z523,Z523⟩,Z1385,(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨(R u71 Z733 71),Z1591,Z2432,Z3328⟩,⟨(R u90 Z908 90),Z1819,(R u116 Z2679 116),Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
