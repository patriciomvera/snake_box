import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013838499) (lf 140200551866551) (lf 139104127639781)) (node (node (lf 918820095555379332) (lf 100067638165556) (lf 918820095555379332) (lf 918820095555379332)) (lf 1384489) (lf 909391) (lf 8389615723)) (node (lf 6641530511650192507012) (lf 11879702699) (lf 68725718491165) (lf 3260687)) (node (lf 88521223397525) (lf 65425170161687) (lf 107598678076771388835266596) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 1630403) (lf 69826438324327)) (node (node (lf 82209907429036952849055752) (lf 12886425658) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915941000) (lf 1522266157645053970) (lf 2072701)) (node (lf 13745439023113) (lf 3288703017) (lf 9298167940976811278492) (lf 3490077)) (node (lf 6375596059) (lf 31339772715033) (lf 13208400242012121219142) (lf 3227987))) (node (node (node (lf 319495) (lf 1597447) (lf 319495) (lf 319495)) (lf 95119098552453) (lf 1477229061658427460) (lf 1657385143260282928)) (node (node (lf 10134659219) (lf 2031811) (lf 10134659219) (lf 10134659219)) (lf 837765199746654370) (lf 14497136790) (lf 69826975227967)) (node (lf 88520954912905) (lf 3959873587) (lf 1843297) (lf 3375405)) (node (lf 1318945) (lf 33539064504365) (lf 128108541542568) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 100066027552796) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 6241755205) (lf 2056419)) (node (lf 86321931657363) (lf 130303739076749) (lf 6376087579) (lf 3252619)) (node (lf 102814874558611) (lf 33538661720085) (lf 7181475939) (lf 3424567)) (node (lf 88521223381137) (lf 69823216672815) (lf 1941613) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 15235080355) (lf 9371810785588483047582) (lf 139104127590573)) (node (node (lf 1433745) (lf 125356405981236) (lf 1433745) (lf 1433745)) (lf 10920688686960707141640) (lf 1958095) (lf 8523833435)) (node (lf 10256524826167014998022) (lf 11745452199) (lf 139103322218715) (lf 3358995)) (node (lf 121506572230805) (lf 93696104703966975552176150) (lf 130307766132933) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 6778560517) (lf 140203773485231)) (node (node (lf 10805715081) (lf 125356808634426) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 14832672917) (lf 14020088513050675216444)) (node (lf 48932092846101) (lf 97318524526761) (lf 12913153249393756454942) (lf 3277089)) (node (lf 86441664369572614550798358) (lf 34638710399003) (lf 128108608413863) (lf 3490139))) (node (node (node (lf 1368199) (lf 2031751) (lf 1368199) (lf 1368199)) (lf 125905424130181) (lf 1477229061658427400) (lf 1007733)) (node (node (lf 12013723795) (lf 2031823) (lf 12013723795) (lf 12013723795)) (lf 1053944579064422562) (lf 1843417) (lf 14093884496544902398014)) (node (lf 972861642219094152) (lf 3959840787) (lf 106389051217826615441096736) (lf 3522861)) (node (lf 18143888220177) (lf 68723570860077) (lf 7315742763) (lf 3375461))) (node (node (node (lf 756688309476966532) (lf 16644276252) (lf 756688309476966532) (lf 756688309476966532)) (lf 96218610196643) (lf 14027432133) (lf 8389566565)) (node (lf 10537312403) (lf 1062946280693907596) (lf 14832853147) (lf 3326211)) (node (lf 120409073901723) (lf 93091568007182266614972436) (lf 106993846205060452603936802) (lf 3227961)) (node (lf 106113677861009) (lf 11732696719070564040734) (lf 59930565189677) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 24741763391523) (lf 106115624206496) (lf 1067481769849749676)) (node (node (lf 927837191354318982) (lf 12886392886) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824421) (lf 6510223437) (lf 16980599003)) (node (lf 100615985504407) (lf 16040452263) (lf 15101305037) (lf 3375385)) (node (lf 990878240020267148) (lf 100617327796375) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 13221601413) (lf 11274616839) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 125907840311429) (lf 1144045712428351662)) (node (node (lf 7674638256168252833928) (lf 1597632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 14765555860) (lf 139105067180253)) (node (lf 84628054252200188107210772) (lf 97318390276241) (lf 17114603743) (lf 3227943)) (node (lf 14966595743) (lf 94905178124557991190806554) (lf 1044962122311188646) (lf 3277151))) (node (node (node (lf 22541666164741) (lf 94568200896536) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 1679555) (lf 1007735)) (node (node (lf 15944596496403) (lf 16644866148) (lf 15944596496403) (lf 15944596496403)) (lf 59926403964965) (lf 15101272217) (lf 140204511707326)) (node (lf 32437673631771) (lf 12148170899) (lf 12986944727638820388896) (lf 3375413)) (node (lf 10625473221738958618640) (lf 68723570810909) (lf 15906726115) (lf 3506533))) (node (node (node (lf 42334217805837) (lf 13087604776) (lf 42334217805837) (lf 42334217805837)) (lf 127005338443943) (lf 14832738501) (lf 8523800631)) (node (lf 10537345173) (lf 4228259887) (lf 1126021967399051418) (lf 3514795)) (node (lf 981886983952621714) (lf 12148162724) (lf 15772475619) (lf 3440955)) (node (lf 8264866511433774596240) (lf 140200686117051) (lf 7315693613) (lf 3408241)))) (node (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 581699) (lf 8523735147)) (node (node (lf 2214731785) (lf 123157516910646) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957412) (lf 6510223377) (lf 17114816699)) (node (lf 12282224791) (lf 26941189365801) (lf 16980353229) (lf 3490073)) (node (lf 4228128799) (lf 104465886920854) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 12214919222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499043) (lf 12027736546106338197510) (lf 7315529777)) (node (node (lf 5570207763) (lf 16913006716) (lf 5570207763) (lf 5570207763)) (lf 129205167038635) (lf 14564253847) (lf 139105000063196)) (node (lf 88520954929301) (lf 3691421747) (lf 14967070879) (lf 3457321)) (node (lf 12819095703) (lf 1126004372998078618) (lf 128108608659625) (lf 3408225))) (node (node (node (lf 1677860873) (lf 12886147096) (lf 1677860873) (lf 1677860873)) (lf 30239321546787) (lf 1925315) (lf 1007667)) (node (lf 29139004497941) (lf 97318390292645) (lf 6376104027) (lf 3162371)) (node (lf 10404368998033204142098) (lf 12550824099) (lf 1013431976714698912) (lf 3506485)) (node (lf 106113677910173) (lf 34638576148511) (lf 16040943787) (lf 3424615))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 14832738445) (lf 2040040)) (node (lf 99516339626117) (lf 7449468971) (lf 68725718605853) (lf 3244301)) (node (lf 51129505521685) (lf 12148048020) (lf 13134604257418382426180) (lf 3309887)) (node (lf 2886000675) (lf 140200686117039) (lf 68726792429645) (lf 3506545))))) (node (node (node (node (node (lf 1204357) (lf 3228023) (lf 1204357) (lf 1204357)) (lf 15235063971) (lf 140200551866543) (lf 130307900350637)) (node (node (lf 918828891648401540) (lf 12886376500) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663461) (lf 1712335) (lf 8389615707)) (node (lf 1237015) (lf 11879702695) (lf 12839366271999406604316) (lf 3293455)) (node (lf 88521223397517) (lf 93694038668630720082395158) (lf 13134604257418382180388) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 1859779) (lf 110621361574202983892762670)) (node (node (lf 9731940489) (lf 12482797626) (lf 9731940489) (lf 9731940489)) (lf 1400875) (lf 14832836805) (lf 68726792364093)) (node (lf 18143619751945) (lf 3288702993) (lf 1826911) (lf 3522845)) (node (lf 4228112407) (lf 31339638497305) (lf 13208400242012121219110) (lf 3277139))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 125905692598437) (lf 12101460473105837752328) (lf 202317522141232)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 1053937981860438178) (lf 14899789974) (lf 69826438225983)) (node (lf 720660063086346376) (lf 3691405347) (lf 53332690051153) (lf 3391789)) (node (lf 18144022470681) (lf 33539064504349) (lf 136355080093864) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 12886179868) (lf 92919001391241) (lf 92919001391241)) (lf 88858040197222780681601030) (lf 7315497029) (lf 2056371)) (node (lf 99516071190675) (lf 792728653582860428) (lf 104576584825608357357961242) (lf 3260675)) (node (lf 120407060603027) (lf 93089501971846011145191444) (lf 6778806307) (lf 3473719)) (node (lf 106113677893785) (lf 69823216672799) (lf 7315742821) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 12013887651) (lf 106115624206496) (lf 130307497500845)) (node (node (lf 1302663) (lf 16644472884) (lf 1302663) (lf 1302663)) (lf 10920724715757726105608) (lf 1712209) (lf 8523833403)) (node (lf 87421443301523) (lf 12819226795) (lf 123709890977949) (lf 3424531)) (node (lf 720662262378037388) (lf 93696104730989123407757334) (lf 130307766132901) (lf 3408201))) (node (node (node (lf 11074084997) (lf 10200743943) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 11953940561512599404548) (lf 140203773452463)) (node (node (lf 11879456905) (lf 16644522042) (lf 11879456905) (lf 11879456905)) (lf 58827831894059) (lf 14765719748) (lf 14020088513050138345532)) (node (lf 31338296188937) (lf 106114751783085) (lf 12913288357382577569822) (lf 3359011)) (node (lf 10805829787) (lf 94905178124558541550665770) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 99517413499013) (lf 1477229061658411016) (lf 958563)) (node (node (lf 12013756563) (lf 16913129596) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 2040025) (lf 14093884496544365527102)) (node (lf 972865490711134344) (lf 12282405043) (lf 12986944728738600517664) (lf 3178801)) (node (lf 53328528777241) (lf 68723570860061) (lf 7449960491) (lf 3391845))) (node (node (node (lf 756688309946753158) (lf 98967321215016) (lf 756688309946753158) (lf 756688309946753158)) (lf 100616656707747) (lf 14832771277) (lf 8389566517)) (node (lf 12147925139) (lf 1062944631225090188) (lf 16846151899) (lf 3350935)) (node (lf 120409073868947) (lf 93091568025196665124454420) (lf 15504023779) (lf 3277113)) (node (lf 123705863905425) (lf 106115691405495) (lf 68726792478765) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902627) (lf 106115624206496) (lf 1135037413930401964)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 128104447402149) (lf 794705) (lf 16980598971)) (node (lf 10671562903) (lf 16040583343) (lf 16980386013) (lf 3408153)) (node (lf 990879889489035404) (lf 104465887019174) (lf 1062977070778040484) (lf 3539273))) (node (node (node (lf 11074183301) (lf 11275395112) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 15369543813) (lf 7449976913)) (node (node (lf 1204243) (lf 1695936) (lf 1204243) (lf 1204243)) (lf 129204361732267) (lf 120960776175764) (lf 139105000063196)) (node (lf 84628054252196339615170568) (lf 106114751766673) (lf 15101321375) (lf 3375401)) (node (lf 10671579287) (lf 138001528610971) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 1677795333) (lf 98966247473176) (lf 1677795333) (lf 1677795333)) (lf 6641602578041397330052) (lf 1794253) (lf 974947)) (node (node (lf 29138736029715) (lf 16644882534) (lf 29138736029715) (lf 29138736029715)) (lf 59926672416805) (lf 16711884953) (lf 140204511576254)) (node (lf 32437539397651) (lf 12550856883) (lf 123709890961569) (lf 3391797)) (node (lf 10625756950164884652048) (lf 68723570745373) (lf 16846266603) (lf 3539301))) (node (node (node (lf 9887797112474236461060) (lf 13892911144) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875314855) (lf 15906480325) (lf 7986798647)) (node (lf 99516071190661) (lf 7449485359) (lf 1810525) (lf 3522821)) (node (lf 1286173) (lf 12148162708) (lf 15504007331) (lf 3506491)) (node (lf 1335331) (lf 106115691372719) (lf 8389501005) (lf 3441009)))) (node (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (lf 55528894275619) (lf 680003) (lf 8523735143)) (node (node (lf 3288473609) (lf 125356540198966) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 123709085556881) (lf 16846250171)) (node (lf 6715326495144419672198) (lf 3288719405) (lf 14832738461) (lf 3522841)) (node (lf 6375612447) (lf 855784546461073558) (lf 1892455) (lf 3260747))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (lf 125905692565667) (lf 1035941177349128326) (lf 202317522370640)) (node (node (lf 1812127763) (lf 17047224446) (lf 1812127763) (lf 1812127763)) (lf 102816082649251) (lf 14966907031) (lf 16980476124)) (node (lf 84122774184073) (lf 3959857203) (lf 140202699612319) (lf 3506473)) (node (lf 14966579351) (lf 1126004372998013082) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 2751602697) (lf 13087473688) (lf 2751602697) (lf 2751602697)) (lf 30239724216359) (lf 1925339) (lf 811091)) (node (lf 29138736029701) (lf 97318390292621) (lf 6241869907) (lf 3187075)) (node (lf 87421711769747) (lf 12550824083) (lf 1013430876934635680) (lf 3522869)) (node (lf 106113677910169) (lf 69823216705591) (lf 15772442795) (lf 3457383))) (node (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (lf 6715398561535624495238) (lf 15906480269) (lf 2040024)) (node (lf 10537312389) (lf 4228243495) (lf 68725987057741) (lf 3162383)) (node (lf 51131384569877) (lf 1499191) (lf 13134604257418382426148) (lf 3350935)) (node (lf 6644097059) (lf 140200686117023) (lf 68726792429613) (lf 3539313))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 140200551866527) (lf 139104127639725)) (node (node (lf 9961593105864873607174) (lf 13087703092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 22542605918217) (lf 1695943) (lf 8389615675)) (node (lf 30238247673875) (lf 12819243183) (lf 12839492372788972978204) (lf 3326223)) (node (lf 121506840682651) (lf 93696104730989123407855654) (lf 130307766132963) (lf 3260743))) (node (node (node (lf 78582687194285503361908741) (lf 3473791) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894308389) (lf 1613893) (lf 140203773485287)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 14832836757) (lf 14020088513050675347548)) (node (lf 31338296188949) (lf 3288670225) (lf 69825498701915) (lf 3522847)) (node (lf 6375596055) (lf 1405154423310975000) (lf 13208400238163494748198) (lf 3342675))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 99517145063557) (lf 1477224662940811272) (lf 202317387923504)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 1053944579064430763) (lf 1777753) (lf 14093884496544902529118)) (node (lf 7969714099905612644488) (lf 3691405331) (lf 53332690051105) (lf 3440941)) (node (lf 53328528793629) (lf 68723570860085) (lf 136355080077480) (lf 3309923))) (node (node (node (lf 684626317392527492) (lf 13087506460) (lf 684626317392527492) (lf 684626317392527492)) (lf 88859811084653856798556166) (lf 5167947789) (lf 1859763)) (node (lf 10268876947) (lf 1062946280693907620) (lf 14967087323) (lf 3285391)) (node (lf 120409073885339) (lf 93091568025198314593337380) (lf 7181492323) (lf 3506487)) (node (lf 106113677893777) (lf 11732412989545260630046) (lf 8389501035) (lf 3244399)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 12953567408) (lf 139104127393965)) (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 10920724719606218145800) (lf 6510223437) (lf 17114833147)) (node (lf 100615582834835) (lf 16040452267) (lf 16980353243) (lf 3178773)) (node (lf 990879889489084564) (lf 93696104730988573316399126) (lf 128108474179749) (lf 3424585))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 15369609413) (lf 1076488969238724782)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 10994736874783114616866) (lf 14765719700) (lf 114852565098911132447113276)) (node (lf 84626873552489231146975240) (lf 106114751783081) (lf 15101321435) (lf 3178789)) (node (lf 10805829783) (lf 94905178124558541550665754) (lf 1071984270166999238) (lf 3277149))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 125906229502117) (lf 876621) (lf 958547)) (node (node (lf 801725406134829203) (lf 17047347326) (lf 801725406134829203) (lf 801725406134829203)) (lf 26941055131685) (lf 1777817) (lf 14093884494345342271550)) (node (lf 972865490711117960) (lf 12550840499) (lf 12986944728738600452128) (lf 3211569)) (node (lf 53328528777233) (lf 33538661785629) (lf 109412288176133265261609002) (lf 3424613))) (node (node (node (lf 24740957921293) (lf 100066832859176) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774371) (lf 15906513101) (lf 7852564533)) (node (lf 86321931657349) (lf 1062946280693858444) (lf 14967070875) (lf 3449251)) (node (lf 837756402579759250) (lf 93091568025198314593222676) (lf 15772459235) (lf 3359035)) (node (lf 123708011454617) (lf 106115691405487) (lf 8389501029) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 55528088969251) (lf 12953452704) (lf 1135037413527748780)) (node (node (lf 1140957193) (lf 13087719478) (lf 1140957193) (lf 1140957193)) (lf 128104984289447) (lf 6510223377) (lf 17114816747)) (node (lf 12282175639) (lf 8781505959783715651750) (lf 15101304989) (lf 3424537)) (node (lf 1302559) (lf 104465887019158) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 13221666949) (lf 13221666949)) (lf 99517145063587) (lf 1026932878448541828) (lf 7449976881)) (node (node (lf 1543675923) (lf 15302393956) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 14967054535) (lf 16980590828)) (node (lf 84628054252200188107210760) (lf 106114751733905) (lf 140202833862815) (lf 3408169)) (node (lf 12819095707) (lf 855786745484361882) (lf 1071983720075411622) (lf 3342687))) (node (node (node (lf 2751537157) (lf 100065759117336) (lf 2751537157) (lf 2751537157)) (lf 8412490009117514285188) (lf 1925325) (lf 974899)) (node (node (lf 29139004465171) (lf 16913465468) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238059478307651620) (lf 136904298930329) (lf 140203706269886)) (node (lf 50031738724379) (lf 12282388643) (lf 8302034753247350751392) (lf 3424565)) (node (lf 10625756950164884619280) (lf 1564735) (lf 15906726059) (lf 3359079))) (node (node (node (lf 86321394720901) (lf 16644374568) (lf 86321394720901) (lf 86321394720901)) (lf 100617059360931) (lf 13758931085) (lf 1684415537855905846)) (node (lf 10268876933) (lf 3154468903) (lf 68725987057755) (lf 3547567)) (node (lf 18143888236565) (lf 99517749035156) (lf 15772442787) (lf 3522875)) (node (lf 2617548835) (lf 106115691372703) (lf 8389500973) (lf 3457393)))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 29140078370853) (lf 811075) (lf 7449927727)) (node (node (lf 5435957257) (lf 16644489270) (lf 5435957257) (lf 5435957257)) (lf 1044928033423917192) (lf 123159329751244) (lf 16846119099)) (node (lf 1253401) (lf 3288719401) (lf 16980353181) (lf 3244315)) (node (lf 2080595991) (lf 31339772813353) (lf 65428391780423) (lf 3293515))) (node (node (node (lf 73735) (lf 1572871) (lf 73735) (lf 73735)) (lf 125906229436579) (lf 4765294601) (lf 202317522370608)) (node (node (lf 5570224147) (lf 15301640259) (lf 5570224147) (lf 5570224147)) (lf 129204361715875) (lf 14899937478) (lf 2089087)) (node (lf 88520954929289) (lf 3557187619) (lf 17114587295) (lf 3522857)) (node (lf 14966841503) (lf 1126002723126591642) (lf 136904835899561) (lf 3473761))) (node (node (node (lf 2751668233) (lf 16644243480) (lf 2751668233) (lf 2751668233)) (lf 56628540153895) (lf 1053962173398220994) (lf 811059)) (node (lf 29139004465157) (lf 130303739125901) (lf 6241869851) (lf 3195139)) (node (lf 102815008792731) (lf 6863008549520194945170) (lf 1859683) (lf 3359031)) (node (lf 123705863954585) (lf 69823216705583) (lf 16846250155) (lf 3506535))) (node (node (node (lf 95118293049477) (lf 12886310956) (lf 95118293049477) (lf 95118293049477)) (lf 8486285992611741450374) (lf 647239) (lf 2056315)) (node (lf 12147990677) (lf 7449468967) (lf 53332555702301) (lf 3211535)) (node (lf 85837127663781805736280084) (lf 34638441930775) (lf 13134568224772871192612) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 105015911309487) (lf 59930162339885) (lf 3359091))))) (node (node (node (node (node (lf 1597573) (lf 3277175) (lf 1597573) (lf 1597573)) (lf 12013854883) (lf 140200551833775) (lf 139104127590605)) (node (node (lf 1302673) (lf 13893009460) (lf 1302673) (lf 1302673)) (lf 10920724719606218145828) (lf 1827023) (lf 8523833451)) (node (lf 30238650343447) (lf 16040468655) (lf 15101305051) (lf 3490065)) (node (lf 86322065875085) (lf 93696104730989123407855638) (lf 130307497681061) (lf 3342663))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 6778626117) (lf 131407411994799)) (node (node (lf 14026940557) (lf 13893058618) (lf 14026940557) (lf 14026940557)) (lf 32438613270563) (lf 14564237461) (lf 14020088513050675347516)) (node (lf 48929945329673) (lf 11215841098488869093392) (lf 69825498701855) (lf 3178785)) (node (lf 6375858207) (lf 1531963) (lf 13208400242012120989734) (lf 3359067))) (node (node (node (lf 1237127) (lf 2031623) (lf 1237127) (lf 1237127)) (lf 125906229469349) (lf 1477229060987322376) (lf 974965)) (node (node (lf 10403111059) (lf 2031695) (lf 10403111059) (lf 10403111059)) (lf 1053944578930204834) (lf 6510288921) (lf 14093884496544902529086)) (node (lf 972865490711134356) (lf 3959840803) (lf 12986944728738600517712) (lf 3457325)) (node (lf 53328528793625) (lf 33539064438813) (lf 1925227) (lf 3342691))) (node (node (node (lf 756683911430455428) (lf 13892812828) (lf 756683911430455428) (lf 756683911430455428)) (lf 88859811120685952352403462) (lf 7315628109) (lf 16779067570)) (node (lf 99516339626131) (lf 8707655931444491223180) (lf 16846135515) (lf 3293443)) (node (lf 102815008776339) (lf 93091568025198314593337364) (lf 6913024035) (lf 3522871)) (node (lf 123708011454621) (lf 11732696719070832476190) (lf 7315742765) (lf 3260783)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 12953567392) (lf 1135037413930598572)) (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 10920724719606218129416) (lf 663629) (lf 16980599019)) (node (lf 10268893331) (lf 12819226791) (lf 14832853149) (lf 3277079)) (node (lf 990879889489084556) (lf 105015642841239) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 13758931077) (lf 1144045712696787118)) (node (node (lf 11879587985) (lf 1572931) (lf 11879587985) (lf 11879587985)) (lf 96218878664867) (lf 14497120404) (lf 14020088509751603462204)) (node (lf 84628054144109948558278664) (lf 106114751766697) (lf 140202833862875) (lf 3211559)) (node (lf 12819112095) (lf 94905178115550791936065562) (lf 1071984270166999206) (lf 3211615))) (node (node (node (lf 1140924421) (lf 92369177608216) (lf 1140924421) (lf 1140924421)) (lf 125905692565637) (lf 12175328519692063703106) (lf 958515)) (node (node (lf 1220629) (lf 16644833376) (lf 1220629) (lf 1220629)) (lf 59926672416811) (lf 16711950553) (lf 140204511707358)) (node (lf 1269787) (lf 12148170915) (lf 12986944728738332016672) (lf 3244337)) (node (lf 53328528744465) (lf 68723570810925) (lf 16040960235) (lf 3457381))) (node (node (node (lf 24740957888517) (lf 12886278184) (lf 24740957888517) (lf 24740957888517)) (lf 100617059377319) (lf 14027432077) (lf 8523800679)) (node (lf 99516339658901) (lf 3288719399) (lf 16846119067) (lf 3482023)) (node (lf 981871590655615122) (lf 99517816152213) (lf 15369789603) (lf 3391803)) (node (lf 123708011454609) (lf 106115691405471) (lf 7315693645) (lf 3375473)))) (node (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (lf 29140078338083) (lf 565315) (lf 1957999)) (node (node (lf 5435957261) (lf 13893025846) (lf 5435957261) (lf 5435957261)) (lf 792726454291169416) (lf 663569) (lf 17114816731)) (node (lf 12282159251) (lf 1450033) (lf 123709890863261) (lf 3473689)) (node (lf 2214846487) (lf 100617260679318) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 13221798021) (lf 12214255623) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 1630279) (lf 7449747505)) (node (node (lf 1812111379) (lf 2031808) (lf 1812111379) (lf 1812111379)) (lf 129204227498147) (lf 14967054487) (lf 16980590812)) (node (lf 84628054252200188107194376) (lf 1466419) (lf 17114587355) (lf 3424553)) (node (lf 14966579355) (lf 1126004372998078634) (lf 136904835916005) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 1794243) (lf 1007715)) (node (node (lf 15944596496389) (lf 17047683198) (lf 15944596496389) (lf 15944596496389)) (lf 90673421238059478307602444) (lf 1794139) (lf 1148555359906676926)) (node (lf 32437673615379) (lf 12282388627) (lf 1013431976714764448) (lf 3473717)) (node (lf 88521357631641) (lf 34638576148527) (lf 16846282987) (lf 3408231))) (node (node (node (lf 112709673787525) (lf 138549740404776) (lf 112709673787525) (lf 112709673787525)) (lf 127005875298467) (lf 15906611405) (lf 16712007896)) (node (lf 12147957909) (lf 4228243499) (lf 53332555816989) (lf 3178765)) (node (lf 33537319477269) (lf 99517749035156) (lf 1876069) (lf 3277119)) (node (lf 2885984291) (lf 140200686117047) (lf 7315497005) (lf 3482023)))) (node (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 1614019) (lf 8523735087)) (node (node (lf 5436219409) (lf 138550679928886) (lf 5436219409) (lf 5436219409)) (lf 1044931881915957384) (lf 114912791199888) (lf 9372081034554964132026)) (node (lf 18143619768341) (lf 26941055115281) (lf 139103053652125) (lf 3326235)) (node (lf 4228112411) (lf 31339772813337) (lf 65427854647335) (lf 3342667))) (node (node (node (lf 188423) (lf 1572999) (lf 188423) (lf 188423)) (lf 99517413531813) (lf 5973254153) (lf 1657385143260282928)) (node (node (lf 82814444134824463330082835) (lf 2031683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 129205167022243) (lf 14899937430) (lf 69826975227999)) (node (lf 119307817394327) (lf 3557187603) (lf 9371954918371161129118) (lf 3309867)) (node (lf 8191210140627843104918) (lf 9224227823600260169882) (lf 136355080093924) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 138548666662936) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 1679437) (lf 111830139851395718072385586)) (node (lf 10182728842672787832836) (lf 130304007577741) (lf 6376087635) (lf 3227907)) (node (lf 120407194837147) (lf 1482805) (lf 6913040483) (lf 3408183)) (node (lf 123708011454623) (lf 69823216705567) (lf 9224444023324234498218) (lf 3539303))) (node (node (node (lf 112711552966797) (lf 16644407340) (lf 112711552966797) (lf 112711552966797)) (lf 8486322024707295297670) (lf 778319) (lf 8523849851)) (node (lf 12147925125) (lf 7449600047) (lf 68725987057693) (lf 3244303)) (node (lf 85837127663781805736230924) (lf 34638307581975) (lf 13134604253569890156580) (lf 3227973)) (node (lf 11208532131) (lf 105015911309471) (lf 68726792233005) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15a4374877b0f8d29b615a83b694d71a6c1db471d856e083236fc15900021b7c38e4a6982320e52533c6630da5299627384e50da511e623b847905d1175e2eb86d304de298e331839294c30d4c52fc69b05720eda104c209040e199a52ec16f07711c9e393808483a302140e887278df6202c3934a5b8c4a1b422d3c25d0c36169a52cc67f0d511c36081814687cf0f9c380c70d01090eee3f48700876b0eec33183b494af0ce44e04a5586d2294e39c828694a3043c25f4a4f85520eaa526c26f0725292e33f86cc949306e40484a4789ca12f2522c3f507e60242521ca150dda0d92520c339120528fe19a89448baf1b5436984890cc6175c1c982730c5928f6329857a8eab124c32246cd8eaa1b343544a3b8206148c25f4a3984660ad41714a37856a083251ac33b078a0daa519c67f0d911dfe402877e94630bbc31e4a2f865e1032516c51d096128ae3428a2989fe1aa2513c0d914411e7e3cf844e930b193c4c2412d86ce1d4c0964a25869a0dda511c225051d27362af89bb139a15ea510c1370ea60d9a50fc3390711287628684f094371a6c4da4a19878a256a50bc02d00c9285633486590cba1ab4509c7cf0af528462b2856711c5283e19c89b2941b041c08288f094170894504c33906d123e61e288f8940f040c4a3c52309851ce64a38738940b1a9c501c9250c89278e0f283ee93b3102c4bac3330656024246dc32711b602124acc1cb0aa11f3e4ac87ce8e2b1c5440487bb129b131c4f1493f899e19ea472c4c713b11c664a68718919b19a42f686a68e37202438a46f58dea1c6a37ec6fd0109231634688d7119a1a3c46288e512ea24fc500c47313ff132c255493f8d1a2314466893e93fb23743c549fb8ea604da4fcc55f0b4127de07b837293eb23b41b549f387aa104a4f8c0fd06e527be2ad8469095527b60db817093d701fc17546ef8dde1ce2236c273072511ae236846b0d751cde404873693d3198c4f3c24706e12796126837693c7124c2a849e1886e16c24efc117072d1e663cc844e93bb04dc39c87f70e2d276e2c189cd8f961cd2063c0c7139927660e5805d026d135626a867a93af0cbc17649d58b72164a4e9c26b0725274621685968f5b087c147479b8f5a1b9622786e50f35273e12d83d707090b261848205059127360d9817093971f0438c46ed8eaa1d5c37686ef102a1f3c4e4c6ad138f195c2bd49c587820cec48149c3892611224e0c67304ba0e124dfc5b9053126f62bd86570d4d2576334895c9377097414349b984ba0a2a4dbc50d096126d61a983eb077126ce33583cf06c926c606189af89d205ba4d6c1e9066a104a386c7010fd21dda06fc00101be1b64405870c935710b425549a9849210cc2ca49a78a5a12f24d2c1110121268e1078364921b24343b6481d903a207c3a849a18eba203a4cfc5d70ccd267607a84ae8f2b02bc18380908db71b6c3ca844e9337157c2bd4999893219124cbc67f0d4d265619d83c506d6264e47d86a68d9b202440a46cb8d9a194436549918d160eaa4c7c6550cb21b224c6c8ed06c9262e445822511a12626197897c930f19c41ed8386930b196435443ff87fa02440ae83ff07710ff615883fc9307186c31d47978cc21ae2390c797089d0ff61fe83b68de31bc4390498188061014048497f8a621b4a4bec233052d25ee15a83bc92f303c44bbc51d09590fbe1f683ee92d706ac1dc83bd035e25aa4bac68f0d22117226ec4e109ba15324b9c91d101d25c61fc83fb012125be14f81ff054125b61f5839492d70c2c04849698ad616424b3c23906ed259611c837092c713cc359496188e611c4359495f8d1a1aca3c2c7e90f09257633f85fb0d4d256e34286a88e8f0b5c3a386a692b31fdc40b495784d60a5a4aac3f70da1254e1b4895191da15fa1f7c3ef0121253e13783f3073125363e0881892970c140d7809092930cb4137829e928f1bbc3ab47238dea1c8a3a3c8170fee1d1a4a2c32d0121250e3f887cb90261f2a4a0c23506e122b61e983c7115924fe35a86bb0d1e23923a1c8130e8524f607580cc92770d44071837292730cbc11f8296926f182435a48a5869a0dc23e6c8090f9920ee452883b002524d63ae87329267132c33d493187b61b22497c085089e1bf44068796925b1454256492b8a3a1ada494c68d0d69249e2db86788f7f1f043df48119022204c3dc492591ee1fc2491c91d0fdd24861a880eb06e51f6640487d88ecf1bd43b3491f8f92247640f881c92371f64404882292331a4c33349178ad616e42d749158a3a1ae23b0c82310121d82489c64b0c8e09742d1475b8dea1d6a488c1330ea71d4c4098712921f0fdc369490d903e203a485c0e509591ff63fe865e921303f41bb490780f20bb2382c7870dd702143758704920b01e40484903843a0d92480c3cf04560d9213fc20504fd23fe0ef81ef012123f6112836491f7238440a48f986760d9a47bc8131021134e269867a91eb1f243eac81f0fa91d7640f875c91e7000c006825482ff05fc0be806f02a60544478c001010a1b7440686fc8dc3000436fc6e10dbd23be2bd88ed8eae23ae3fb87ce91d3013418b829a91cf0ce41b348e58a1a146422e48e38002113c36f88050f312386376875491bf1a1435348dd90261d4a46dc6fb10161d2a22cc45900252366130861d0b45124624884fd0aa1) (q (ReplayFast.packedGroup 6 0x2bce1ed86c695e30f6c1d8479b8c321b1a281c79b0a052bbe0ce83ac95db17cc3524aeb86a21e9a10ac56304292ba64838a448f5b0844370805180a21eb2108c21104b20a1a42dc38510b60e1a573c56f0b2d2b9614781f505192b8e133828c95c30f641c347e38fc6188a56fc4250b2d22ce347869111652b7618f828e8393015c0e4813695b70f8c1f086fc842b08542bd4ad9839a1542449c41b0682224a56bc34b06e52b56211866695a71b743974ad187aa2a3a567c6090d712b36345872702622ac634581a515611c9e0cc819b0d91074e39381d29597120423f86c48837106c20e87fc95931a2c2938ab0958f1a2c1ee8abf8c3e1b1a3cbc7970b2d21ce4398abe958b185c2d74ac384960de2560c52708f917be2f78798957f001c008800f0f3927ce4f98a8e957b1cc41334abb8f1e1d5a55cc523156f186c33786c48c6f153c31b86ca956b178c2b0857a956718642f1863c95630f7c3644aaf85fa099a556c9230c792aae34786010d712aa60a983ae954f105420783f512e92a96081839a94bf1d5c3778a84916722cc52f47a1800e1e82551c03f007a04ca545c5e715152a86395875693bb0e8c4ee8a22953f1f4c2bf48878c0e18043d1c8870f452a76110857a9537033c08181329533173c3164897912e0044003800f0f4d2a5e4a1863c952b1a2c5474a9386960dc2548c5ad0b620c443174a8f8cde186c3634a8d8f1a1fca545c5f7150d2a2634886b6942306d40de84f090e3001c438496b919221fc508896a950f1494293892e950b017414741fd854e159c0fe4a8380a20a2a036c31f00da0b5a535c8c50d6d1e8e008800f000e1e8a52fc011001e001c3d248c18ce2096c30f83850ec21b1a453c8a711811c963928716918328444604a3586a2039c1b94a1d8b962866000873f0559284635b86bb0d1e1a443068006936b1d744e0496b8d6e1aec34786910c1a21c2460c6b70d761a3c348860d0022003c41d48b180ba270a3d0c011001e1e8244ac05d098e270a42dc25b10b522163d8852890e3004400787a890cb0a94478485b84b22832422c5e10d75210e19086449083191439bc7370fe51c1612c8211051511f623e8705087102860368495014120fe110828e907319c41c2483580f20b8a386c2570e1a0e22419c6250ae2177a417c3eb081625d40888a18905b0cbc205481f856a29ac008481386b6297c007480d91ba1d7a405c69d09e120262b68666900f0d6c1ac8456900b059434e89b490070cf419f86e088f31ffc23c82e9100311d425847ff88ee11cc25847c18d3a1f041dc47f78d320eda3fac32b06661f9a3f4c5250f3e1b9437f86e90ac61ff2085c35b0216059c06647e787de02440ae83b48fc30d641de47db86720e1a3e2c33907091f060b584568f67107c258408f8d0a25aa045c08b011d004e41680128f5321243d447a790721e9a3d2c83f0f491e8e41a87a28f4320bc3d0479d90661e723bdc69114391176422845c807700ec3bd44218096108213fc04904fd10ee242843a887311f420c843888bb210c22e401180221172003c00708b9003e007845c8027216c00947a99182004a3d3c89500251e9645880128f47221400947a190ca004a3cec87100251dee420801288af115c00944218842004a228c4510025107e20f80128847108c00946e98ef61ba238fc77b0e3d113e3d9844e810b1ecc04240018f660002371c7e90dc51df63f487e68ceb201433a44a1900a12823b4c8050ed11cc640287308e43203439046dd901a1b72379c80b0de506a63be81a8804b1df4012473d8efa1cf23a4c77d0e91197e404865e8df7202437d478d90121e32384c8130e111dbe409876e8e0f1f0438340a18f8202823c8c7c10f211e3e3fb87f48e571fdc3ed47258fee1e3a2e6c81f0b99138e40f84e283fb207c0fe40bf903e02fa33ac8030ce91c2e40386748cbf200432f47098ffe197a2e6c7e10b9915a63e2856889c71e9c27147078f52138a250c7a109411c0e3d284a08dff1e8c250444f8f3a113a0fec72b03f906a639281a8817f1c2405f46fb8e1602fa050c7070141021638180848de71bec04246e78dfe0212012c6f30049000637380008dc71b8c00046e98dd200020bfc3c702fd283601f8a0c87ff0d4c1ff4995883a2842376c6690dd925ae3358994811f023c4b549ef8a2227ba50cc3530729236633988d8920319a44804a178cd628d24c3c66b143123e633588f887fb0d4c1fe4967869e259a4b2c341130d099e020826684c70104131426580820992250c41b094115a620e85688c471204311452b88fe14aa294c47f0a5110ae20b842a8873010c21c4109807e04223cac045142d12262448794893f0d3c4b24067808a019a032c04500c901ae022806a8907120c24f449d8906127208dc047023509fe184827e84fb012413e462d891218b213dc04904f514fe243853e886b107c21a462f891218ba318c4890c6110ee210843a80d3011403449b1831226c2540c61b14ff157c2d14a7d87ee104a53dc5310aad0eee1dd80848e031b1c31e831d0d8a18f40d383250e020f9253cc27106291b7636e800094ef017c14b4a758bc20b92539c2b705c929c629186d68eeb1df43ba476d903e1db24a5c0af129529be2b7820c8e5b19742bd46d9822e0e52118c00104621b64405872c8ffb207c3fe47c78002) (ReplayFast.packedGroup 6 0x2912629c4330b2e1e5c2b6850d0a32001a59fc5b9167d31461d1888a989f1a3c30086b4989b124c263867f0bda1a945bd8815102e2064293878d0f1e1efc31d85510c32187c0e784409897011c02584c0825f040c0974a1b9436311a624c391098525264a4826f065a31240158298928717c4620894313052e0e27f83d117061542624c08900ca2522623ca4514d2024214ecbe500ca0a72622c7bf16e5310e28c86ba988319b411585f1133530fe4998c3d91160e7c44e4c3b881a103c196809c90d730ec44083a110d530ee1cf83a310d930e64b98a94986f15cc13685ae986b045c2614c3382c20642618c495089530be213842911c530b61cb81b9072530a6614885e985719fc3624c29873e227a613c8f50b41309607e8378984700b414b49f58be208ac4fa899a9843011c0248398983f131c2498810983b0f3c115836a9837148c2a64c19895e12b421284f30af21f3c3554c17895e12b42388434982b011c02483969023072c27f855110221aaa203c26f080e0e4a58ac5ed162a300a14fc29900560a7a50dc33100be090415049d386aa274a357c0c109611aae35786490d551f9e03c818e83670d4c1f58395072609bc1358c0d065e0cd404887e70366286c1614c13924a1a924a0c34f1281304633485ed16392ed63348bb4981f09141bc4bb58bda2ed46014c0d813a102a444c66b0cd22222605c3db1529302625684ab01d6107a603c30b058530161f5840c980719a42f6899a980319c456d86fd0a4e1b225ffc66f15012fee3378bfa97ef2fdc4484bfd8e3204ba5fdc61b101e1f5453f4bf986820f6c1c64bf791060e7c42c4bf581b6014c09b42ab8f320aac3734bf38a5e1a5c3694bf187ea14fa5f7c35504ee0e5a5f6c1470052052a5f5c5a908752fa643783a310b12f9e1aa842097cb0a64055829c945319fc514499f933e18ba4efc35713bd219e2b58249046e10842d847a190ce1e825f1c4c90a262caa5f0c8c90c02181c4384bdf80ba131c09b4bdd86160c3c1064bdb878e0eb25ebc01117ad2f66007800702012f5e007800708ba0d7456a4bd587ee10325e9c225067e034c1b44bd189ee14942a54bcf8f321bfc34387fc95f7158457d4bcd866a0cb45228091179704441cc4bc9822a2f1e26684c09743284c4ae417b89f22e820bbc17702f615425e2c62b07f21b425e1c7310dcd2f0606a8366977f086c3704bbd81aa1b725ddc2250b0502760f281d90121026e04d809d0c892ee60f1841494cf0fdc207840d14ce12225dbc1f506c92ed63e7899697670f542064bb181120192478c25b04b223c25d7cb1b02692eb60dd811a972f0d9c5cb86a89757040c21b84c090770d3c1a8883a955b2ab43634a8d8c8a2a342254ba981a21b825d3c34307112e9647b8734974713d45d0c6830d512e7e35486a708ce13d43cc4b9d89262e6e27f8a0297330c845014b97819e13cc2564b958dfa1b9c36e880301a60d9a5c9c5ed044a288c39a88dd0f962e463968364971f17b45ae4a67835a06c45334b7583ca07645228b749407280c3574b8d8cae1a925c5c225050d2e2621284b0970f187432146818bca1a043534b858c3e18644974b8390221aa25c0c02d006e0a725bfc49313052df62f68a0496f71a94408854693f319bc30d89f896f3033c2564a6794ce0e525bbc35504ee0e6a5bac97508192dce249854e96e3130425e81bb0182046a5b7c21d051d1bde37986f700e517be2f185ee88832a1c23e842708812db6026844896d715c43334b6981ea12bc5b3c02d02912d9628684ac96c71a243624b618fb2208c3624b5f81b223925aec22513352d6e2dd867896b3124c3214b578be218f247ec33911f9229e348850d0d6d21ee453887a96ab1d4c4724b058b8219e24a2cb53160a29140ec894508192d4e0f28b51866a10525a7c321150919de2658676969b24cc4554b4b869e08f41b84b49839604c23b0c761151d2d1e2de8678968b1a3c35b4b43899612b25a0c23b049e11624d0c9a107112cfe2b585b0967b12c42c786b88e1f223c342889e82130e241c286e303461c3c0844b3b899612f259cc30f06221b42599c30916652cde336822f06d129b61ac8a6c966b0d6c0b083b8966708141614b3186960e4a4b6c35312d917062cd85c0965f1d644e587bf026228ec2a54b2d835a046a3b1c72b0ec52cae25584ad165300d421a4b278a0e14bc2ab4b25895e11c425649a5948a0e4c1ca827913492bfe2f48afe964704542604b21857e08324e6c35506ae107a4ddc221064217c44e6434386860d1436e49b5844226ec4e687330c9e26d258fc6c51247248c31d4b1d932e249431e4b1b8e361eea58cc903043a1d5c37789b8962f2c342fd8b1591d6205c3534b138d4e249431d4b118cd617b411286a711f60d92587c8fb130d2c362fd8a9c8b930c4413d40bb875a02ec1d583ad0b92056438f879e961717d41908a0481f3218407c87a696130d2c1ba4ac186a20d3c3d449c389261a9440a881710321e343c787bf1386191431d8547063a0c9430d8ac0960f1e3440a4b05948a103a581c34107b627043b08a9496030f641eb86e6920f0ccc4834aff8ac22a7257ec5610af1273e1a089ce95c30d040838ae095f71e642b186e0957f1c8456d8abf125d2be62b982770b5d2bde126837095d32ba42054af186822bc257ac2130db9))) (q (ReplayFast.packedGroup 6 0x1a7e56a845908ae1a7a5c2c22304261b8251bc3590ae608cc51b4b71897a2dc40dd8c170006046a5c1c7670fa52d762af867304ba185455085a4958b095c5624b21837a14fa405c16510152c66031814288ff106c23f4abf8ce22afa565c39d1631209e02c882694e719ac5c74a0b8cda2d7247ec66d16411fa61ce88fc8c2b19b450541b3801206ca307c57514e5115630784550c2911fe23f87e88e032b2c3804abf95962afa5c0c66b172d2df63348c188f5b0e843d6485b8742216a5b0c66b17252c6619c8b18904f131c4134b23882e30ba240c48117092c5e3348b7c91e301044784b158cd22c5a543c47f150d07363348b1481430734050481f86b2207a590c3a317a52c363358c1c90cf16e44334a2b879628aa57ac31d170d23f633688fc95bf19a45864a0b873a282a0fec34703f926be30189ae83671a740d94a8b8662316253bc67117f129ce1ac8b2088fb010c23e408b810e022a4d8cc5110e920ce34a883290e32324438410b81ca042a024c04917d520ee1a6883a8877012c21d49af847629ca4cac20504f91ce639c836491571cf41434827892a073c224872502691f0615c83bc8e97181435a46fb86ce0d9406e8af48de706d44d8464f957619122e9c66d085208bc2bf4149828e052405480668b9b11a4241412f86960dcc1cb80cf025d0db626284c7164621721b1c3630c9e0db20d9c16b06b60034001845b0f82301c1de412b878a04ac1f588aa82570f3c205832f10fd009e35e811d187e24cc628887518ae22dc42488c9004e234409588ab07d60d4c1c78a6913a60e4c1ca81b311a6095c081811710d21ea40e580d9002a131c24985cd0ba6235433f866b1705174e34983b9135e1ae22e6c4930c3619bc46388470bc2260c3f787f30ff21f543df85a316e62f4424885510cba196c291899509fe1bec46a814f0ef62f822b2c0e910d10ea61ab87a882570ea4345893318ae30fc6288875004e234445b86bd023a0e3c46985cd0cde186c55b825704d620a441388250eb61dd43c887bf0e561e3c2b284c709262dcc4c185a3025617842ae8adf0895159619d820f0492090c3d4887f06ae045c1e0839507aa0eb40a780cd019e0dac32585a28753315c4998c3f18a221d401388d1109222dc35e811d0a460e3c2e6826b0752092453b43a99266314443a8c3f18ae22dc01388d1023a1af41c785cd04de148c46488490752311c21d8c48875324cc6288875187e315c45b802711a2047435e838f0b9a095c469861b0cde149c4638847117e024c24983a90aba168c3ea87d90fde208c4c18643158e1bcc3a58a8b064d0ea608e86bd187e24cc62b88c90a46314443a802711a222dc19a838f0b9a09ac5b082a110922fac2618103186a1ea400a8c490926024c12b88d30c3619bc293833b0d16231c42388bf0866199c2cb85e10ba6260c3f787f30faa24742d18a8f158e192c32d85650ace1bf454386dd08be034c37d887107521a446324b619092017c53bc43b186a1ea22e6c8d30676232442485cd06aa274c11b856f07aa29141068a95066a0a8c41482970eea028c4c883c50782235443f8a1b8c120bb22e6c9df119221243d48249129229141cc81190b9a02424a4c33514ed173619683f308190e3e464884904e615ac2dc8c5513be25242d787a910ce18bc5c085cf0b31009e4638847117e22dc08e8493071e148c50d859b04e6317c455844110fe0cbc01344418be208ac29385250926131c336833b07821734630863b0c8a187c1918441150e1e2c5b084270f96158c2be4c618cda1fec3f8875b0f960dac2bd858301a6158c61745cd8d1617c430c8561156a0aa42e687c896c317c4115866d0f261e2c3ad87cb06d62ad42c180d3185d009e08e84930a46286c13989df1192212401387a913a6262452280a90829009e1398c5b02322324424824118b20a5c5228091005a00a401383930cca318a50dc57711922124469843b0b7e250c61a894910fe0cbc14f826b1892286c3d4438f871e131c41387bf16e6072c43488c91092251445b4a3d81f61ea24cfc27306aa274c2b983f3133e16d21c7cb610926131c4648849116e28f443f832f18c222ac345833b156e234c1398c6707aa29141c786cb0c2e277c62c87a90ae608cc4c485b5041a013405180a9086e0a8c22487890f1a1db43dd89910762151c1e1814f09e6063c4344c6798c222ac3458ab711a609cc19788c910920e4c4e9866506ae1ea4120829700be00b4014802702320244631cc630b6a0c341714c6596262352631c4b9095d31861978c04947b124c45b894311a609cc51e88ab18bf0fac1a98392947b17c41158493098e19b4345833b078231845b9812518be0dac1ea87570d9223ac51e4c6187820cec2f8822b0cda1f0c3dc875b0f9623dc1b5858312ba033c06c842511aa28b44344c5f867622dc0e0812506d61d5c3c7840b18bb0c5c3224b618926131c33688c9109222dc5b0887f045617c44a188d304e60e641cb896d07aa291419b835506ae22ac19a87a90d160f0402f8297006600dc62e86c90ca615ec3e887bf096213cc2a34c5d898e20a4413875b0f7e0dac0928b7296c325b4455868b18b6095c13988d30cde186c5b08a7e98b70cbc464884913be0e641cb8a4506aa1ea462cc24114ed0a7e14f829904661ea262bc933111531564e9823717ca) (q (ReplayFast.packedGroup 6 0x20543ad878d11f20d9406d80d901a6084c43486dd0a2a1e0c46784c7087222c2096c485074624cc3668b4d0f2e0f1431b88cf09922de447088150eae1bbc3ac87910ea2247425680cf095610b4219842500ba19bc469856b0ce2227445b8847118e194432a86470d4e17d443f86bf0b1a18e421b804b0b5211144e68633038223fc09683f3154918e626484c1134e011c08b8871139a1ea413b871c8c67122c24b86330c721554572828d0a461b2c1ef83dd144d1afe2f0856b0b26083c39c828b0c72095c4f084448c6f24cc02e86cd169a1e5c1e2866f11a615ac42388bf118e0e8c32886550c8e131c2498b0b10fe18dc2f085e50aca109422587930f161d6c47b88f913c60d922b2c4b10b2e033c11d824f182215943d446378926131c02e86510c8e270c5898997140a13ec27a86bf0d82186430f880f10320c94497891d0f7e071c31b49118caa191c2c88593084a083c22589fd06c91e5e3668b4d12660e8c32a864711aa1e5c28988c9119e03641e18b5506cd1e5e3668b4d126619bc46983a30f2e233c264805d095610b448885890d661a3c34888708f2f1b345a6866f1266234c2b583a300ba1e5c43f821d078230ea3cbc3a30caa191c3048acf15561a44438842d0fc212c43cb80cf0066083c3d4836901d21d6443489cb11c924464bd891110fe087461dc3210e7124463048acf155625a4348891092f70f04555887f0c1225ec4b48911885a21c2366c66f1266234c2b58671113a22dc1d186510caa191c1f583530cce1a4c34d869d11aa21c448884f30a3621a41e880d90d9a0d9a488c42d0ad60e8c32a84ab0962131426480cf119e0174608886901f603a43d487e116ee21fc081821d122226ca608c6550c8e0f440e58a2097ef095c3ab86ef05152f8e32986550c8e08942f688ef06d12f7632986470be22a725bcc6550c8e2de41b34bc397c62e0e23986ba8e7319543238739051d2d4e256803513992cee34986b88ea71d4c1b448c990d2147446a44878a3a143428c87a0890b2324242848716752b6624c8ad8964b0f344734aeb81a6036c3744a978be614043554a818bea1a9a52bc635051d290612e8a80946f2bac1b14a279786099a3b0c761119527ae102827a93c72e7c0698b8493b3072c51349d1843a0d8a4e0c24d1449263601b843490730d0441c4905899a12f2465c39d14ad0e2605a838891370e745204889868a04141c4481f844a2634505400b93b6002a3fbc23704661842005c8b91196002c5a983ef18751fd6249863a8f632a5c4cd438b871619541c144718eae2384475881513790ffe1ce889c85c31d4c098420394761b220f0c6930d6906260c4890511aa0ad417083ff05d21784005800511360d6423881e11302080c3fa8189138222241ea88d1117e231c423888b116e1fdc1f583ef11ae227404981e50cfe19c41ce83391182207c3af88210f8a1f6c36486c7034a18641dd86eb0f622744352881b102a1d6c3e686151776008405a88f093a3069446388bf09b21e7c27d8528903f237447b86150d4a033c27981928407002c15a820285c3002c002889b00fe0b8440f498184da28da3fac18910e911e630d8c1083c30ad40f0800b0407001444d881f03121fd410184788feb062400582b5076a05740c089d9116d0ffe00582b50312080e3fa88b683c30b844ed81e107fe06d40058189040520d646885ed11a9080e45b897508290786005800511360ad417089c103120d64238894b106a0b8c10789e307aa27444c0840103c221d44698203117127461ea88b913a222ea4edc69312552746469867f151e20843e58c031169080e5fb8883116a22441018a72938308ec1d982ea8fc308ec30589d088132a14249884087ff0ad400580051136063c3f0851b00210ece30183b28313132c0c442e1856a002c002889b06b201fc03c801107de26042ba87e10d3606d41ff840917ba0c4c17085de906b0ad4005800511360d641198a39106a01fc00885750fc22f740da8090920b002c002889b0d26147435c860d0c0a0042238c23912110ece305801084070ce45c189c083130ad4005800511360d644ed8189047615bc5ee8203085a004430187e105d606d448242038ade08ec25585970a36180c008418993b60ad400580051136305c10184ab0a3606243f0801084070ad41ac800b000a10d4239847108ea27ac17482031296063c1d9866693b70ad40058005113629b440f83b50d262c9428d807f02ba03c407e84ab084a11cc21689eb05d2083c119831712ea276a62ac8ed06c531462f6858293b7216444188b9116a21bc5f4866b0bda276c5424c3f8d6a11dc35b4c2f8c8e19443534c1d831a0644052808290730f6c41c49858cd6237447b898506cd30661a68372980f143428c889695d70374401497b8c121a4435c489b82ca1a74403897a91330c9418e8a868e1f1b74397826681f305cc49080fd01f20dcc1a68aeb111e092c1288037048a21e444d84b110da145428e8899113e1c3c33483c909262c2a3fbc3f10fed2a5e30d8a9681f30de41b8834f01f12fe621984b097d70afc3f04bd38cd217ec1108746972f08f41bb4aeb869e2baa5c9c6c905fe1b125c7c1cf00ae04d23f0c69b0fc12e1e342866b142e23ec3564a4985620b8a182c69d02ca0ee203ac1e500ea064a022c045082a103c18280ab1491) (ReplayFast.packedGroup 6 0x1596219842d08ba003c008841e88fb1464303895e861b18944aa406b8ade199a004c933119e01742638b5511aa01d446b835f0ca2191c249806b0012198434c86950d2e2d3443883c513b22c2c434887f0a361592035c493098e0174329864711a2262c41a85c50af61f4c3e887cd0e7a1e443f9828b116218ec12b84370b3e185c2d988d2801324cc4678aa700ba131c5aa88d5092601d446b811d0ca2191c0358b0b10fe002446985c30ce628ec44e820f07ee11f42cc88710a6e1b5c30b862d16260c1c1868a748b3310b4305859888fb15b43018910801324cc02e84c716aa235448384930c8e1944585887f13b221a432a856b001213cc28d850f09461aa4438881b0c061d6c4d18596801315ac333859b126601742638b5511aa241c24986470ca22c2c43f89d910d2211c45f88c700ea235c004856510e214dc278880b029e058c5a6847d019e036c06984b1084a10cc22587a90f1607cc47b86e10d022e7a23ec4c700ba194432a864706ce28843a88759039e071c3b68791075e0eb445882f708f91596499842d0c161592004c56b12662d5446a807511ae180c419856505660adc21984a70f520024065809d0319241e24984c700ba2784389878b1162112c21b842509822a6c257406b87a20f141e78869169a21fc1f88189166a1ea421980fb049e01f425880390a36143c03588710c06241a5aac0751266235c346892b12522c44434860513b20f3443f4b2f8d1a1adc494850d17c12ca6287851b10e12c863128b118d6e30fc286887095d311c41b24abd8d1a144c35b4a3f896210cc21683a91012305433388710ade108c29b8a3e87530d541d44aa7926622da552c93300ea235a533ca6712a9276632a864713b1254e4a9892c9523068c09a49e3819e10944f14a4b8ad6090c2ca4a4587aa29c251fc16309e128ee32a864706ca1d643ab87910dde11242cf828a8df32af437c49e389e612ca4f0c6510caa237447b8b8093af2dc426049c38d1a24aa4dfcbad097914ae2a884d90a5512162ee820c808b121402249a7890a28fa1d9c485076526962428ae8831312140c4499f890a30324bdc48518a525de2428bcc92eb12145ec4971890a2f5a4b0c485188d2516242894492a712145ba409d890a02724a5c485134924b62428aa6800f1214003400f890a003a409c485102523fe242897480231214008482f890a20ba477c4851489219e242894a900b12144b84797890a23fa1f7c48507dd024624280908f2b23bc1b2473991720f3c43e44318c16093c21885988c730f0c5a64633884a12ca096c867137d01d64998671113a19bc469812d10ea09cc03a88d50ea6047431c89df071e23441af86530caa191c2648739116e18cc40d88150eb61f341b58b0d041e21fc1978297106a2df42bc8029084a040428a84aa8ea70f1445b8c5f16991ce606780d9125a21a231cc93300ea23544678739169a22dc1e28671113a19bc469812d10ea09cc4ef811d06be18cc40d875b0c720364434875310fe009c32a8901071e23423a9c48504e6316c02389448c730d7c01388f88c6719c444e866f11a609cc4ef88d50c8e265c1c78834853f0a7c43f4441805a10d21c7c5b90c7101d63388933113a19bc469812d10ea09cc03a84c90a2612ac01a89df0f520d542b986670d1e1a44438842d178501d635e866f0ce21a84499889d11a604b443a8633116e0e3c06c8869119201d4331892a871f24cc35088cf0e722d3445b8671113a19bc469812d10ea09cc4ef86330d7a04741af86530caa191c013838f11a21d4c1b387590eae272c3df88eb0882072c43488c900ea198c1aa86b90f52178407d8579084a28b203ac48504e6277c60a8397072612e4522899f0f5203ec03a444186be009c26388d304e6211c45f88c702622dcc081844118b621fa3a9c27313be0f041e1887f10d2316c19784b9133e1ea4545824101f60a5c3ca8a2c8e7324cc338889d0cde234c096887504e6317c45b46cd988a1d62319c933119e1af43378671113a234c096887504e61ce45a689330c8e1b3445b812d10ea19c444e86bd0cde131c469811d06be1954013838f0c66072c1e183670eb2272c3df813114762dca319c8d10d4223242558633006a10d4107822b08e611d44eb887e806b12ac01a84ac8e730d4c34986670ad615c42b986cb095612b401a87a9086a045c22984bf16420e6a366c0cf01b225dc43446cb8a1a146443846c1895612b44b08b288c7315ac43389a9053913ae2758666825b1214096893311a20d7c4c58671113a22dc1d186530ca21954323863917c617b458880cf01b215ec1e283cf10d21f345a6887f100a20541f581890d4a2984279887100fe30cc3d4842f885e12c231cc35f025a24cc4c583a30caa191c31c84c9119e1b0446480d90ea62392360c6bd0cde24cc31c84c9119e124c2628281025a171402e88d511a20d7c4c588d30746194c32a86470d8215fc2bd84250bc212c435c80cf0cc21a3c1b48a910eb210dc3c888b08d83195432387d30fa21d6c3c8836908961afe0678b888c7324cc46a812d11a20d7c4c583a30caa191c31984f31192144c06c88cf06d2131c0e58b2e8c67194c32a8647095618cc256463794960d92319c0cf084a254a2d4c3c5162104b609684f30d9a2d343cb83c50cde24cc42388bf0746195432389871036)))) (q (q (ReplayFast.packedGroup 6 0xd7c1c1878700ea1a3442484cd0e9a18942b886d10d9e199c1f888050b3a043c25d835d040e04822cec4cd0d1a2f143c2859d029523a601987a88f0f24cc597838280e317dc03882d680eb24cc20380750705194e249863e87070024499885d1092101c46b8671113a0454405892d070621fc46884cd0456101c004893310ba19c444e874f169a0f0408a880b1092194c32a86470f0e052c5f6814707aa23bc02680630752033c43a839706d6095c3a887570eda1bbc475857b13220b3c144480b909207a4477880b0f0d0e0e499800910ba235c2038671070622722cec0ab08290e0e2b581151092167426686910f0e12fc1c18bf09163018460b483394261a9a413c3f7022a1e1a405c1e903b604fc048827907311fae1e28b4c8f2f10cc12785968f0f21241ca8399075209e45f6878583d2076c0484753805a305a3a7c11512d91d3634686cb0d811c2e12482370f5119d6305860310e1190626689788baf003c00945b3828e053408980630121000631180010fd5101e20388b68b572a2c198897d0f5116762ce84cd0cce12bc07a83a8861b1334186459d8866202a23ec6090b2d110e13b85b0880f00242698858871f16ec21d43838a2616cc1c0c4ab0d1e0c9e3488564861b13cc27f84ad01e221a203ac84900ed0026499800906be30f44d888b700ea235c1fb88490bae14f44d3840c85570ea436c87a8823700dc257403984e60e4c1ab838e80132a9c01c8009126601d446b88490236234c2988673113a0fdc3698663080e25843cb833514f9046e553803900ea24cc46b8009023a0d7c32a8647157a14c446a838105560c34193886901b20d9c46888d5106a046a193c4c903ce145453d411b8a62132425f86530ca2191c3ab88e111d620542bc86ad084a13cc2598a7b0182077c08d430d84e60fdc53186d2855720cc34a869713b2268a095c0e91479048631285710b6901de3468a6680bf18042cb4039926604845538aa50012233c4698673113a0aac46a812b0072131c46988d111aa194432388350b7e124c0e68c2f162e2c4c1078815062e1674150878d16d900e64998009154e04844698673113a2a9415588d502560fdc4e98849119e0c3433086630d2a1a5c1ca840712c221c42b281170f52092402f80770b2e00e42f080fb183e21a2186c933119e2a9455381210556235400488d30ce6227409584c708760fdc186886901b2072c483430d919e124c4bf89d30ca2191c186824901f628fc279850f0a361aa443888190ada1efc2cb85470b9e29c2186c7a901d22782095c84907a204ac3a9886904de0272155c0091266234c339889d07ee1954323868d125622c451786d310d221fc29b80d906ce1d5c47582ab18822342155c68d11a619cc44e847d17c221c421d856d101225fc1d482490b2d04865538aa51266233c090893300120aac46a8381061a227449988d111aa211c45f859b00120a0432886550c8e20d4617881b102a1d6c3c688e712020d9406d80d304361ba436e87870e9a10e42638493162e1124589805905e60c9a090c9330556235400485b90ad6048434c86950d2e2d342b2887112d216542f087ff041e048e067808e824324cc1868009055623541c0889d098e15ac00485b91266195432384930cea30bc407881b102a205c40c875d0eb61e343c787bf11ce0d941078595084a048459f85af086e185c22188e90c810486212856b0cce16e44d4825704da1ea406481210c4a16ac2b285370985048624984c70caa16b421b8443024604845b98a45070519d62f085f50b26090c43f438190920f441e283cf10d22d3443f869907e2260459a832f0f5203ec120807d05c60ae4158809d1652064a186c933055623542cd8009050201d408e86510caa191c1bd827307ee19d4385875313be0e643a78785071e040c21c88d1106a124c5028c2f1626209c40d82f30eb6240419342ab801224cc32a86470d1a24ac43480d903960c3444e84c716aa014c02c8b2f11a222c41b387510eb21d5c3b689cb0f7e23ac0988107020a0e04458868d125621a442388bf118e124c590868d0ca6194432a86470da21b3c1f88523169a15241d584f309fa13dc4af82ab0bc21b8410d857a91631a344958869079a2c44494860510fd0c36346827307ee0c3445886d3073214dc25b88710a321b021d8c3b105460b8a4f7c5b90ad626a433382730b3e2cfa4f0c3a90cce25fc404856f09621ea428d850f001d241e21d890692ff2124219842d139a199c404856f10e2107c29b8c34920f131c32a864706ce1d644e587bf0262281c5b948b18b7215ac4d4880b8752199a2cfc35717cd00264998875154e00242cf88b1154a202c27986a112660d7c32886550c8e262c48383f1169a0f141b288e1102a20d4356490792662fcc4bf86950a2221c2405caa700122a9440583f9126621243cb84c914f5202e0048aa5154e2fcc49988490a6225fc36a869510e214c4264880b120e18ac3cb430d8d2a0c324ecc5110a2a13242b28975095d268e26489118aca12aa458caa7001222c45524907887612f2458c933023a0d7c26488330d2a1a5c43885650a2212aa419c4c90a6212fc625897f07ee0fec1f883f902361e5c0648a7b164e202428889708b3f167c004480b899227ba2d9c5130992199c5a984aa8b3f24cc03a88d7157a2352129c00704a5) (q (ReplayFast.packedGroup 6 0xa1a5ebc6850ff92f3602c81cf026924061e78900978b218c51f88a096bb00242af8c27141510f630a875711d61bbc112866d0abe2d744dc843d0afd2546336895106d52f0e3e7890695d31a6c5744bc18bea0f4c3554851831221425dfc1230d6d294e10e8339073a097452989b283430f7c1d681a10d912eee0a986e0824714340914bad867608ac1e08364857f0afc1db486381b214744314bab87ba0eac17c86c68c17182c301800e974b129433d4ba18c0e1aea5cfc36b0f9a1cb259cc32116711e9607d80e90f4923062fd88c082e3064c0d5817097131f3c2be41a5834a1f6a548c199152102e605c87fc970f19941ab89a908ad28de3018a3696fb1a145a646d986ae1b625bcc24300bd0b8617088e696eb1d2c5884b718bda307a4a3c94716e52db64c388fb11f12dae3cc8683173d2da62fd822b13352d561178bbe83f707ec0fa857a96a70644052818c938f271c3524a658802299259fc3390676223a59ec05900a60e12532c3530da21adc5328c3f0d6a173c3a64b3984420a1a455c907044222ac3e946758cea21fa2ecc5d916652cd6552857e868f0d1c153899084d309a41064b278d362c9a3e0c69b0f8121e60c48878965f08a41b148038dc2200c10b89b2870b0e141c3826104be2832594c34d124216841b84a758cd628a406c8a74919b19fc46645d78696175a48cc99512312c9e2ea83bc93f703644fd491992322c861ad842093f727ec1b145ff81fe03ac3d445eb89ea17fc2f5879e96331a6c40445d79242175a562c22b15892bee34e866695d31a742b24a458ce22912571cae309592b9607d81928893010c01e8448840724743ae868b04062592571c4ab006a03a420f4ad5974a265a4ebc4cb13ad2b1633485fb17412b0e0728968957b263c48587a8931f10cc07a84b292ff00dc20f49118d361a74488480d8fd22034465401381d203ec00948a38a36143c4bf45a5808601042d2489391461a2c449419d832e1c9c32c838681af24743ae81a1033a263c1c3402581ae00923d8c3210f61005e01e801692fb19cc4be49ad801226b24dec669189900962148024918319a44de409587c2230200bc095002d2a9620e8afa88e319a4238481f8cda207a520c66f14812a7e3348c5095370f145c34a4b8b72292a4f5c1e916311f862b787e08fb700243ed47c580121f12018c47500610c2618489ea867f0cfc1b3434386860e1a53fcbab13f11e8634786910f41225e3068896888f1e442234a258e6a0a2a125c24b144929f65728ae294f707e41324579882e10742bc4a7780ba0a3253ac8fb06c525fe4bf869b001d0096037822d00a6009454f4a7180520a5a531c9d305552976031814c8b43092c11c87a88833106420e85a094b7116c34d8a5c949317d430d8b1c8f6308842f887b08c8f191c43a479d848e1e72522c75d123a20e456286c6917b045c25f451f8a3e291200bc0170ded21ee35b869310f5160620e84170b0222f2522c6070d7128fe34986b6947b181415c82e4947716ec1398298946f15b42c94a278c1a1ae2344c6890a4a1b22233c46108ce15f22e4c69d0d3617224aec23304da0a6a071c35101c60dd202fc56d00bd240648088fb12b9284e3748702940f040c53b49e183ea09924ecc329149118de33586368b0719ac2f686a50f9e2eea2bec57d0c96160a4d6c75d123a080c3ed48c3918619fc20d49a38cda2eea0b7c3b702de0ef24cec4730c2126562b983591231261633588d482df06d40b740f381e62b0a405c35b0ccd096612c880a92ff0d6c0b087c1001d25f612e8a7e92f308f412887a892ef00fc020838a8b9315942584031806210d22d8c5b10b5a07fc2e4479d84a208f43ce411b8236305a4b6c22b06c525a607a87a88f2b19b432c86570f29257e2b685de90fb22e443e873916292016402833f178124a627f8984920f157c56f48e983e60ab2102c3530409098e36e872f04c5091611a82450f49209e1a983b707260c244ca4205904e0e6c10283b6904f0e6c1db830904f9202e05a80de900b2e1451b83648f0f143428c859d0e9b199c22e80070022003c211465581c603cc3d446518cd62ba2323c235048a1ea205dcaef0175175e4a0837311d20dc22cec68f16d50c9e59e8aab064d110e2b98442880f03ac07f8ad4870704542668bc916d21082091c519024501de1fb8c2100ed048e00380110bad04860208a26815709cc1cc407588662672004c009080e24cc424885d00ea234c337867311ae22741fb8115072a0e6433183550da62ce413e853d135a024203ac00912662174424840700ea235409088d7015607a40f181ed0f0a201443488cf0c562f1436a8699169a148c27f81c10c8e28ac40c87bf09261532055c93300122174266893300ea2354203812111ae0e0c1f88b4d109220141fd800910ba167447f89a7015621fc43a814d043a17d4091459d882a101a1c1c9330012217426689330242235c203807511aa0e0c209800910ba212432886550c8e209c2ce811311fe269c43f88750bea0ffc48188e1102a1ab4279830d14f6233a2cec41302962fb40558067134e14f425f44bb84e625da1c1c41110920f141e78b4d10fe1a6447f853d0da5081e34a8a5a824324cc004885d099a24cc203800910ba19c444e811510162fb40a383a9072e09dc07287a880eb0024499885d080e) (ReplayFast.packedGroup 6 0x2722562c3cf1589035e33880d696bf19bc6234af387462d7a354c1e30d512a862638bcc93cf19c457948cf8cd6279a457c671115d15063368bac83e315040f845218a82148224ec541093914fe2a0853e8aab155446745598ab2233a2abc557119d156e2ad88ce83d707ac46741ef83de233a0eec1dd119d077e0ef88ce8a5b14b4467450b8a16233a284c509119d141e28388ce8aa7154c46741ed83da233a264c4c9119d126e24d88ce8a6714cc46745358a6a233a297c52f119d14c629888ce8a23144446745178a2e233a28ac515119d134626888ce8a27144c46744cf899e233a0f3c1e7119d135626a88ce927f24fc467497d8fd22a844be4993879e264a628c3370676199c34e8b4c97db1fcc31d448d891a13ec2a84a4587b62912125c0ff049528562f6822517d9111e50a8c50866310dc223432986620ca404848a382c2228a05ac33b078a1a14004898716da18dc407875d0eda247405a4c678572180c1754c6593be0fcc13e47ad8f5a0a3402b86e6846b0d3c11a837498c709dc1064bd786822f5a52ec1e914b931860f4894a96d319ac5b44c5b8cc60e5262cc56f0845314e33583c511bd3146376836a989b25fc2574c4b82aa05f2623c67f0bea0c8430d8aac919f24cc4674c4592fe308a61dc347062928c61f0861f14621f12569c83912ca09940828ad2986f10ec5e44c3386760f0c1b24c2f87de0ee24b6c3cd12d90a1e1908286984f0f0c1b54c21873a26ea241c66d09062eb243ec3a3043a0c8452f8878860700cc08042bb8cd60f4451440af881e0c0c0d680af012109a6532886503b623fa0b7c359057609a2006c00d056a06240b74047808e21f25ccc04717312abe0238aae827f011c09f4a65808e29924a9c04712a525fe023897e90cb011c4324b87808e2e1a571c04715c51ece02387b28977011c25d4785808e1e122d9c0470b65299e0238a66880f011c20349a7808e269a34fc0470d3d269602389a4933f011c4cf4c09808e30224b0c04712c125160238944813b011c04e49cd808e27325a0c0471681252e023894a925b011c4964807808e201a47fc04711fd107e023841e8847011c2114457808e115a22cc04708b111460238450905f011c41748ef808e23ba433c04710cd1226023848887df011c1f74091808e024218ac3c7062927461ce88e690f30f344e84727911e21e4430454b8a4e1c9c2a54b4981b22d224dfc4cb137d2a6606c8a5387a2239a4dfc9bf098127561908a5291a72754469459b8b362a6248cc91911a5291652288d297df30dc469446d88da234a51dca3b11a525764ae88d2932b265446948278b36209a3c3c78711a508162cd82048b6316c44694be997de234a2cec59d11a512ee25d88d2922f245c46940398072234a055c0ab11a5081e10388d293df27bc4694a4b9496234a221c44311a504b609688d2930326044694b7796ee234a5adcb5b11a5252e4a588d295f32be44694a7994f2234a13cc27911a509c613888d284db09b4469427784ee234a315c62b11a5189631288d28c4f189c46945738ae6234a139c27311a516de2db88d28b7316e446945bb8b76234a13fc59b04fd09f62cd827c8c5b166c31645b58b6a234a2d7c5af11a516b62d688d28c63166c31845718ae2234a2b5c56b11a516fe2cd85be8877166c21d45c38b36170a493c92711a5120e4768c4088df11bc2414b3780ba26e2424c0db166d012e0e78550808f012c02384c1099621225e2c66b11152e66432840f066a0fba448c6851121243e1e785f5132d1a36346890e95cb1a2c05a4aaf8d2620bc1fe8784953b0d940fac68b03e92a061f58353076d29d624c83250c891f4640c87d1138d255e215802100460daa3f1c6830d02265c35584fb0e421f8a23ec24308f9253e11b8956827f1e1409f894e94cb1054207833307dd27ee1e785f51731234e49988d293cf0cec1e28364927b0f4453a48a391460632498c4cd0959243619d83ae9177131c02e89fa91730d4449e46838d0613d435248438bea210a028c32100a122be345893091230f2454041c3820e070c0984301869a279a16cc2d906020b0a43ec415081e0fd44d348638bea307a42cc3ad121a1a9a41ec07d15c91ce65558433136e001a354c0f1032517ae35485eb0d4d196647b87cb04422302328c5f1064219b41408be910b20024165883d115e1ce454e87c90fa61f3448e875b0e7a1fcc47e89c51672014445086510cb20cf419c86dd0e5e218c43e88bb11221a4c53248638be21ec455787008ca30a045f4866d0be21ce454e87d3043a21643ad89c511420b2c328886306d11ce62f8828117d20874165865d178a194645c87390ca12f16190828117d2216410e8a5f0cba19b41408be910b208744e28bc506d1218e4318a3e982b072c4fd4c11869e08d448449c98f9623dc4e4433f81a60cfa4eac56b13a927b627689ec981b043c2604bf389fe2f02432c415081a07a41f743158d160eb44c8815102a621920facbab003e26441d686c70b9607dc05b8a18816b2eac00f83db12ca20e44c886c7016a07d450e42bd857a0c52596c13901822cb222ec45d0022001c007841f095511962fe82d708ca15f25f8c92b0d761a4434784b10ffe001c21a49e1850a27825f6c6690ca21e5432e883297cf016c5f1c32505192f661ed820295e71a2c5794287843a))) (q (ReplayFast.packedGroup 6 0x8ac3e7846d0cc61acc468888b04562a0c5a6833b01561b2c10388d68b5721d44fa803911a2011443f8a83169a09cc42e820f16022cc423689d311160cdc1ab83a912fe00cc25880ab11ae16ac46a82070d9516ae27983c10be21bb44678b0d1392049406c87b910d2253428a40ab969a222c1e088d10cda17c405588d50037006c4078996815713cc35085ab0a2623243ac81cb188d006e48e876d0d7a2d3444583c111a219b400485f1108e23540558471161a2eac0d0832301b2006a580c20f10ea27d401c804510fe21742eb87cf95062d341fb88d70d160f5446885f1108e22fc445833b0cda0f042d587510eae1db44758347075a2ad42be8945084e10a438288688b57222c2a080270265048e2b885de81572344445866d169a0cec00488d7108e22fc46a87cf132e02ac2b1880f01b6034c3b6891d0dc22eac0d08370807309cc01c85b9024623bc3858be4808b01144778a2e808b09cc54583a9072e277c2d580a900891f3e468866d11aa20d42bd87cf18a504fe336813e9477179c35849f590ea011c45b494b82aa054435848578cba195c1d641eb80c607ac0a545cd87ea2f2a09fc33b027d12ee0f684d1029907a619d8c26808f30dc023413f878227d2023c2730976011c51d829700c2018c09cc3a9129502ae4458b4d11aa20d40474047815607a402340ab929623bc1ab835512fe02ac25d8413027204fc25740ad89661734056814c83bb07ac0ee809090a31a4c5e6484d970a0dc2009c857109a21440094adb865a1e1239cc0ff0e712a962b585928267011c47681df134e103204cc131013204ca442c5bd1109218644080f981f22182541c27318bd29de11180db1411297e1ad8c2f02ce024224ec6ed0fd102c624e80b0844f089c5414a1f8012287a526c05717c5008e4778a4d12c10086011802106c5248e28986b28dd70fbc1db43158792237a16cc0930709025e30d89231529007648e876d079219fc2f8822106422c2c58a8bd317ba2bfc10a84650afa2c7432e865b012e2b1c00e81a109021bac18a870509f21b0c271408b869a103420789a7011606ac34d83b5114a250416c48ed91de07bc02347ab8eda238a382c15302aa236a31cc3cb02f50c2e17682e5014a06bc185450583be07bc048431f8a0a18e43d5431984ba017459b8a770e0a087c18c831f04911d1e4768b6886170c2c048401b8d0a0f042f8822b011e2c5c3a3801b091e125c3754a0d87a213fc31b49e994ca10340f783ee8173113c46d8569017126f605480908ea703dc0a68753095d03460a980d102f921f606c887c92eb0d2c3334801983a20040c8492f81460a5a3bfc77f0701225e15b860505c9074e3028896813302640e948f187422c0a463c8c716d51eb646387ac91c7231c5d645eb918e17aa3f1c8c70fc5048646381208bdf231c2f74315918e0c5246dc8c711c5221e4638b34870b231c1c24017918e005a42dc8c71549074646381d08f47231c46d47a1918e2f3a3cfc8c716451e6646389bc8e43231c60046fd918e23c237bc8c717291bae46386f68177231c05d43e7918e0f9a373c8c71601074e46381d28dcb231c42d46db918e2b6a358c8c7125d140e4638502889f231c2274639918e1b6a2dec8c70dc916de46387208b17231c3cf4487918e1baa1ddc8c7077511f646386fc810b231c0424381918e1e621b8c8c70dcd09264638a0c82ff231c0bf412384e6277a080c6910d1e198c3308565020209242cb812306e2221a124c3810a32297c12443818d1e1a44124858b0202198c09187a30d761b2c5d2837284931a3c34885650cc2164433c8be082031a3c34885650cc209242c885951352181c3588247001e12c444386390201092634786910aca198412485970c0e1ac40078007096218e44f48887020304040b98486849316e42de868f0d221594330847d049208dc149824712ea1a3c365820f118e1a3c34885650962033c1c084c5118a1a4c33188bf11162d3442e87a910fe0cec24380c1078e0e5c61e889d06c60f6c3a8875d167a30542644123890e1a3c348856506be31ac09185b71741121e34786910aca19841af87a118d6048c637868f0d221594243835f0f4231ac52fc58b0d751fde1908a5f06c51e8634786910aca19843fb87a10c0e164409188688fef1a3c34885650cc2121c2588c6d0b22165430387f7168e04aa636c68f0d22159424384b10cc2048c6368c6f97c2165a636c23702552e8642e868f12eb1b2c31cc4cd070116de0b9835f023a18e42db88748c731a3c34885650a2612c45d089748b6f1a3c34885650d2619840e58c6f0b2e083c31c88ba82471a3c348856506be16f42db812318da21cc28c89fe98df1a445f04c6d98da1a4c5a6868f0d221594462866118de121c4ff4c6f898e01741d183c315e6305438b820f0f1e165c2f08b7e98db144c267838082471a44347856518da134c09189fe98db1a3c34885650b8631ae348868f0cc216442ca86070c12094e008825289df13bc3334c698c3a0c6c3214c478f7e2532071c24701c5231e49988c69877231435a4bcd8a261ada572c67115c92eb61e38c3a967b19cc59e43858ce60e12101c671040522ee1d188ba8fa317b43e848598d0a21624fdc66b13f52eae3458baa83431a2c0d045a98d0a16a2170c39f05c106760cc819c84c7010413149c98cd2) (q (ReplayFast.packedGroup 6 0x6c0b8443584e20a5a0b8c51d04de2fc200dc51d003609bc35d892b0d1e1a440b88a01002105c607480fb08a2184200dc0e901f61ea4160807702e2006c4958693020222a200dc0cf06be270c1e088d111ae04042b78493122a178423a8875003622741ed809704da10d223ac21d0642193c1b144358d1616e448b8a450c2e1fbc31d417183e603c44e1851d13b62d342a087570f1e23ac3a8891d0eda1d74115866d0aee21142c08245133610a419d83c100120d7c42388d710ba2eac24986450642006c569889c806f008c44e400b858201dc01b888302e222dc3d280f1086a22d428e86a114d6124c2f88651128621bc2dd800b17de228430b8541157618ea21ac51d04dd05c628e8a2d02e224aa122c22b0af905c65c188b2806f147407e84b101fa0914612803702e22454239858f086905c601b851d0d2622cc0808691100211d44798170848b27c407e8351048a0de222ac68b14890b0622a82c1125511b607e84b088d7125c32242c18a3a040416084cf116d115628e81e7179a2144347869108aa0044007845d000e133c3d444558a3a1aec23587ff08f6156407489ed031d0afe34d8359057d0fd633085710d6a30fc30843f395b62e6206bc1c707c6035a1efc4ff12b106a626484ac81af041c06b852703510f7630a86bf13450ec626684be873303f46088379146a25fa1cbc05904910e463988370871312c43ff898d06ed0e062b7834586b2199a19ec56b0c26165a160cbcd0d761a3c4ce84aa852b2b944674293820627aa00cc019003e0a2a148c3450711098e31e82630c7509ce36286c707c614a2137c1010d6d02be057840c835b06b4048426b8db23132131c09f0f4501ae1aa806a84832a5c1e8817b100a1a041c04207899212aa0f8c33f04c60cf45db41ab914a2d32099c25d14e623d45ff40bd92fe12c2055c5ed0cd623743e588f711fa08544d18ab50d061e7a04ec25d143d01de499887e80bf23ec355401d879219a4466880f103620543a487cd003900e605e84a0804b21d449089410c8e17fc1bc402380ee22dc0118bd5003721d44fa801b004622dc012826b04de095c42e809d00be04cc01c8a2e80bf095c137826b013a235431888d710ba04cc01c899f00be0d4c34983b908162a040d58b3314b6000c531405f90fe222c434885d01b209ac1378b4d05821a2c09f88d10202222c004826b04de104c02f80ab0d66257c36540ab82022f845c38667072a161c0d689bd0541017e080861b052610ec2498a630866017c36586b30bc2161458f86670a46312204ecc0511ae2f14445800910ba2d3419d83c5013a21a406c81f1101e206c3ad88f9004e141405541f191ae19fc353889114521a0454b817b0bc221fc45f85b70f5e235c02688d10cfe186c0f887df0fb21dd441181a10a522ada0f8c43b0b4615743cb87a9022e1324260409d91ae222c1e2804d11a219fc5e2809d0156203c35388910bc221fc12189a4815724740558412809b2fec4664033878a102c1f58b4c8053090c4978a1a804b01dc43a88b70046006c4fa885d005223540268399004a0e4c1ab83550752046462285ab082614740f88512804b2174026888b11aa024c1cc885d108e22fc10388d10abe19b462f8393169a0cdc1d48a8b129200cc01b887f041e046c2d583c1096e13cc20986cb11921a340e085c701b2235c1b58951004a1d6421383dd07be1bc462586b0840f0e4c1ab83a90e162522026c0390265009606c833b0abe19b4115836b004a1eac3a8403991160fac5a6833b07ee235c34588ef07aa235401380ab105220843ad87750f9600e443f8207078621a446481e500f2064c026812b029e08cc1d8420786760eac1d682a3029e013443480d906ce0d8c336820f11a21824172404d8a3a07943f3403987d62d3419d83f711ae1a2c477809307aa211c45f83c118820eb4468814f007221a446481e5031e2d4c051894f025500e61e0833b01b22cbc471402980ee222c43a88b70046006c4fa820700520f5447783f707d623b443f803909fe0a4201cc87f1516024c5a683c50676235c33f83a90d4200244238987101e1db448e81a107562eac36385cb010a277c39f88e90d3d00a6103887f178a222c42e83990206317c5a683c50726198c1d48241052e0134014802d0b5612bc2628273096e00e436988d6807300e4148c95310d100e606c803884e7154c209420798be2f145a6840d07aa0fdc46b8c39112102ae1ea83f7152a235a03bc5d710e901162ba84850ccd00e60e58bfd1451008e00d89f510ea22dc4d383f50046222c103832f10fe0cb44d38291052a00e4332866306a60ea41c88b4d0876217402288d7098614cc249894313522342022c94512aa21a42cd80d90b2604fc468403987ea29a2011c875116e269c011834b1859008e13582910bfe2c2200dc8b710ea09cc4fa885d008a21fc01c801b08aa11b44ef80770d96184423987ff0b5612ac1cb8393004612e41fb83f30c5e16d42b984230066252203bc46d150609cc34785d10b3a25d419b83a900ee16ac01b8c2280ef2344445822b015601dc46b45ab875212c40198a7088db09cc4d383f5040f04641cc401b90ea27d42d58a93008a21fc01c88d115062174445822b0f9e11b433182070036299c46b401b91aa2d3444583c111a219b4115833b0be2006a103c8d11116) (ReplayFast.packedGroup 6 0x9e62848a88835b0e4c1ca82790359254659681a883bb077426885b28bd315842f4857a92970eac5ed82a51295253e28984d108b90cb6196840a911b22345b7887691030024338888081fb03f42824149926621d2086c10d02911cfe227873e833b00240d2819d16e5252612e8937050e1ccc39a87d511ba244c44d4263865e10520d3c1a704c500ce01983cf0f9d03c60788504928b2b8c28249398be613ec3554109901e206c3ae875b02111a7e080869e926f0f34005c00b0a09145628a8504925f19ac19d86850c9d0abe13a82af14dd24b65bd8551033607423aac3210bea1d52495c4930b5509061e8866b11ba0902038c321043a01c20f3c1e70a0924a61e98c1e91af24cc46b48df969a089461946eb8796256a194c3cb11bd0c4618e826685fb0c4414b42f185fa18f417782f10f8905ae51887a30c89059e57382b506b22ba4375833305c901ee1ad83b707720ac40b5816701221f9c194807b05d9249647b87cb15be17ec5c649158ad604044ba490985460b923d8c6690f61081e2128206920319b446e87cb11ee0da44d189e30d4922ce19788b2871f0e3c4eb48ff8672240238ac4c70e2a04da419c6690bda20ca47ec7ad06a63182055c225015520be07f87970cca20ba075c35101d620ba47ac52b180d23ce1ed8b4c917708740e583cd117523b606c892891d315d415b85de849b093430485968e972b4420646f1929a2c6c5ef452b8d1e1d2a23bc23912fd11ce2398477095501de295807687eb1bc403b4189831201da014c02900ed0b2e16583f480170b2c005433d85960cf2471ca1b00ed074e0e98076916b289c03b48b393d201da44bc89700ed1e5e3cb807686170c2c03b48a998ce01da134c26900ed03ce07980768497092c03b400d801a01da194c32900ed094e16582529147292c03b48a192ba01da445c98100ed1d2e3a5807691072abc03b487f94ca01da305c60b00ed1c7638e807690df2dd403b486993b201da429cb7900ed214651b8076908b2ca403b47c18f8201da2ecc2cb0bb116862d08076908728f403b45998b3201da41ec9c100ed20be4f28076886310c403b43b3876601da416c9af00ed204e53680768fc31f8403b41b3859606ca402ca2f00ed20065a080768fff2bdc03b47e7902601da3ecc82d00ed1f3e47f80768f5b20bc03b47ab947201da3d2ca6100ed0ff61fe80768f37262403b477f92ce01da3a9c93900ed01e603c807685670acc03b42dd85ba01da157c2af00ed0b7e16f807685b70b6c03b432b865601da15cc2b900ed0ade15b80768c270b2c30946058c0a01da301c60300ed1846165861080fb01f403b42b5856a01da197c32f00ed0956165825481070b2c04142c385960b0a162c2cb05890bae175807685cf0b9c03b42e985d201da03fc07f00ed01ee03d80768c1b183403b42c785960b1a172c2e500ed0bb617680768c13182403b4233846601da11cc23900ed093e1278076847f08fc03b4333866601da3a4c05715b91ce6432808b066a0fba398c3d505b20fba316c4d10aad0c4e189862c8e3b15d438e45bb8b7601da394c1cb1175023604681db0b6500d6266803485630ac403b40358956242c01a841e87e70fcc43242ff843608bc50c42fd85fa0bfc3e241a5834e0692171c2e300ed1a1e343879a8a9f2d9c0a442d1878e0b442fb8705075d14ae47f841082130ce4084821306c9042619c836511ce088c084406780ce00b601684ae852314ac2a7424191ee090200cc0190522037a084c29102111bf61a78b968de31d2c5df46ed9266217236cc32116ad1afe477840c8937126c2ad46a996b6213a353c5e10bea165c126c24d00ed127e24f80768d3f2b3c03b40c3818612c232cc3d30cb10bce32282f30c7507561dd872903a91a4626881ed0ea51a362b885cf0b8a16ba33bc6630ce506260c4812b107a228c3d44673919e02d427a86508cc70ce4506465191c220543a8876d0eba0ce433f83db078a261c629896509f602ea327c5f5132626ca11dc23b00ed191e0088007001e1082320c97906f1017e2fa83cf00be283a318cb0f119d175e2b984228ba30c8452445bb820224da121c24300ed0e3e1c786768b5717d442189250d55166e27d8aec8b0f0d041ed89908b0b24b403b45818ce20f8c36d86fd174d154e0e58baf07bd14a62f68754844f0dfc526822704910f8630d825d0ce617d41908b5f0c7a0f841f187ef0ff61d7439e88890f590c3e189830f0b5d147e20f85948a0b24cc434442b81b225b220bc4170efe10aa26dc4c90979133e2f485fd0b6d11ee23d8550896f137c26d8546890b14945b1447b89b2153a23ac4c917b10e661e3868b17b60d1c38242c18dce1f1200dc3231331002e005801b12660b04320832786be26c442e42c185021904011826f86be05c661e885c80371474137817104de1474160801b09610b0607e80f11362214a00dc26f003627c4445401b84de198c48a87ff111611d44c68c248017002c00d826f05820c9c078851d0d5200c4258426f8a3a09bc35d892b0d1e280430842c180360b0403b8327073111d608089150a3a2aac28f80fd0e7228b460e85650b1e058c484834f0f650c9e08089150a3e14744458be101fa1ce44db8ac1064e2422236c4c710b90e66249888b004a21744688321044217c44208a8482e3222c1cc846c8037))))) (q (q (q (ReplayFast.packedGroup 6 0x7b4259889d07ee26743e785350222316c1e444b3888224fc46a885d09a223442f6883f18ae127643a88d107a22a9c42e81ed093a13cc298855688d314c44ba89510aad110628a844101fa06a2220c9f1154e234462b893f10ea2354220885d064e27ca220c51503ce134407884b30ab612ec234844093e70f3c190805d16c10ede5a683370d320eda4f8caa71327079c4c949eb8b0a227a4f4c5e9081d20fe499846f10b9101630b86d6880310144cd809085fb1a6420186d7060e0bf21dfc60510e502fe06a80be87271a6441f840107260efa4f2c6990cb1278e31586d68dbf247418b89f2876f0fc41db44dd89ba1b7a29ec53d0da5277e0f281d907de27763e7840c93b7078c4c9c415081e0fec3e7496782ba259a4b6c51509a203c44c948b5916a1b9232cc3590cb10b760b2896d031e0fbc16e83b493b30fc4368462d8c7e185c4d745098a1207b431649d38a5e0f22468c93311a1272607e85151313262425849c38a3601fc0c949c1985e057404846bf87ee02ba2c2c58503b207943e786be937b079404841ef83de2d424dbc78f0ea917661d08408872717641c944058d3210144d9499b8d32100c4cd49b382ba0ee24d7c3f70da126ae077837882ff0f5c3738ba902fd26963128695061216d24d1c6950ac9141631286950a09267e26988d4933b0fdc209499b85620eda4ccc0091756068437b4993931212ca4c8c4c9120126361c486b8931300c40c9498182c206324bfc3db06f9111e470844692ef206c40a875b088f1f3422348878a62136a2fec8e710f200da211c0070c8e004400784230b6917a61fd83f90121153e0878146899f0a0401143c987ee1b4a1a3c6970d2a21c2167c3c911a905565a683c118ad028626681150a9e12ba027c3db0d161d443ac87570eda23ac2c38bdb068e17a4152815302a205543cf857d0bfa0b3c44384cf009e0282267c47d0d62133c57e4975899214c425f496d80f2063a4b3c18f05b60ed24afc4d101e21454256494b81e224c224ec225093925262f085f50486164a492c50f095920fe34c84010da112ce07885150965069e30d880f102e1f5448e878f11b22adc0d38a8e8cb30ad40068165077918ce334883f04421cd43e589250cb215f427980fd0c651cae30d89e7105220943b3872b14fe2592480c47316552266263805d044a19b406c81cb15e6277437887130e3613f43e587bb156a22645b948d783961bc243dc51d10f51f065b2853e8d7b147435b44c1988224dc0058c54837713040dd853e8a4305843e045058a621b3a189c6cf06261b4a05cc41b017105ce0b98520810305cc040416d82e605b20c5c18b0a09063e0c785048323064428245178a2e1412285c50b0a09075e0eb850483b30764282407980f2141203ec07d0a0903b6076850481f703ec2824181830214120f2c1e50a09078e0f185048a3b147428240e181c21412074c0e90a09039e073850481df03bc282407f80fe141228dc51b0a0905960b28504830b06142824187830e14120afc15f0a0905760ae850482b7056c2824183830614120b1c1630a0905860b085048a7f1af429f462f8d7a18ba36bc6d711ad1b3e36788d68da71b4c46b46d18da2235a36ac6d511ad14d629a88d68c4b189446b453b8a76235a314c62911ad100e20188d6880b101446b43fb87f6235a1fcc3f911ad14de29b88d68a7b14f446b462b8c56235a1f8c3f111ad0fde1fb88d68803100446b46978d2e235a34ac69511ad1a6634c88d691db089448042d18bce0b421bec3c71295089e1be822682130e7408443e187420f8204ccaa301311f1e1ce894888eb19c423a42738ce209ca253c357094d193e335864e85ff08ac17f44478cda2e421a1c66d088d04364bb83428007000c086468d87a223b220ec41d0f8d1806300868c80530cbc01447d18cd21f422d4c33b0b51253e1cf8a9881eb040407a49238cd6294a0b3c23b02cd01c61e6807091bf19b446f45a78cde169a45ac3a314ed219e1d08b36908b1a7440541238d36048a2efc23f0bbd02761ce809c855f08ec157400d86b20032347c93310890c2e433830a8a671a3c29944ef8ada13ba2d0c9330b410bd617a8a7a88df24cc07940a7814e11ba299c60112bd0436072810c8213002408442f985f22872297c52f11ad046608c8533097d146628c88b4872f0b841cb8a20815f0d2c59880af07291d4e3c284cd158616ca100c91d0eda0cec1e28009153a23e2062c2011586031201fc03f0082287c41b467387220992091c2b9024500f601e8041051514c629888d680170364005465598ae227461e88e68bbf0cbc171442b862a314c0798c5686930dc435886e105520d24554436f89a2141c2564305860a1412079c49f0caa03cc56083728327064c2824303914a24ec4bc418d831a1412095cc57136210aa062c201025603141b7830289d719fc33584ea89df180c3cb44eb843a193a0c4c6630a0a211c45f867303122d32253c11709de13ac06684a711790c2618485de87930f245a6447788ee12ba303c35315f5143e287850485931d4c19782c905c503d649186070c02253a016c0f5005a05324aec3cf11350a5619c83c5052a23e24adc5111355080e1ed820292b3033c06c873f8a2a06a2156c3ab075a0ab40aa873e92ab036c401474784561d1c507462d8a5a18b24a9cbb90a09) (q (ReplayFast.packedGroup 6 0x22fc62b8017079a08ac09584470fe61d140368073169a0cec14483d50da2185c329407381162a9c462815480a317c4336822b079a226c3ab88eb0af6196c3778b3904b62bfc19082110ea20ce4223874505ae01bc038806d0ee21e54144870507aa0f6436983490a4613dc2714017954e0ef4468812b0116315c092817f02ae19b41e085f1064204fc19085f107820a04115866d0012217c1d18541088e1d443ab87450eba1bbc475821505ae0b54232888d167201443a482a5002e01cc57086f882af134c0ab413f8d0a04fa0abcaa7077a315c0bf88d5079e23442fd81250cda04ac3428321027f124c5024129816e138a092c8d118ae08ac336812b027e04941e6812910ea21dc26985f109fe2fcc427881b039603643ad87231536253c1b5817d169a21b419b814f072504a662b813f024a022c5ad83cd11a208ac336808b025622fc42388d5006e17ec19c8bf31036205440b875b0f9a1e3c1b580dd01aa06e42498ab50af60c6c31d80018ac60002092c13f11a2315c115866d154e04ac0ab883110ea21dc2f881b1169a314c497808f102a20643e687bf09a6213c069812501b604a42bd8493091a11ec42d415781162d6c09f88d118ae08ac46a83cf02ae13043ab88e111d62054460415791aa0f3c46885fb006e19b40458aa70256078c078849302ae2d341f8840b062e269c501815d06a9055e19c83cf045619b42fd847106d6047442388bf0d0a10ac58b8b13101e205418d83230eda1f341228ab50af610a431185630fda037c243815707b2215a09fc93301162a9c462813f169a05561f8826b03bd04fe62b8037067205fc1e688d1045619b409f885d01b20dac3ab88eb0eb21efc095802302e2211c0e5808b0be223141d3815504d61b4c36585230a6e1acc4b8845f08e6131460a82e100a60414249857b0a9213dc42d415591a217c40458aa707aa17a4049815482ff231435e413f81a2022c5ad84cd027d055619d83cd045619b41b28795088e1d443b8875d05ea1f1209fc8c5154e0e1c36086cb04d603142f440d189a621d2045c8d102562a9c09f81550906022c14080d102fe2f0c5f940d191a204ac553813f02aa120c045828106421afc07c825d01a20e84455817f960a2352068c85f0be219a448381b10f9a2d3440a831481170524045853d0dda0f1c49981cb0be2157c45f884711aa00dc3348bf309fe1a141a0880f1036205c0e687d50e461e3c10c822d11b2034400d817f0dba21640a8847c8a7b05242448335134e17a40ec840e81172d341f8808a87af0f5c35844a586821b9c1c24489881a10540f285e889072a9c0aa86bf118a1ad42f0813f11a21bb42418281072a0c84582889d074226d41ea86d0890723140aa8403987e1adc35a81491282184401289210cf611642528c0e821b0f9c086847c82ab04fc55388d118ae100c0aa85f118821f3440a87f309120e8c2418b4d0d32276430b86d88913217c62983bd83622d320aac8c5154e100c1408c57027e234461d83950bc226bc4ec86d1167e05541de881f10d62152201c8d1027e100c499853c83631a641f889d90da6103c20681b1091114f662b803711aa008c0b887468983315c01b88d5004605c45074403827e23444998c570456008c0b884c110b904fe09f80f706f2133408d413f8256234462b813f0502100c62083210b821f343f986790a51100e468813f0502315c553812b118a2c142f88c410642100c24987cd113a1fcc316413f8a7a2a9c62b88d118821f343f983f3169a04fc06784d311a217c4095849318ba16fc26685759162046c15045298a52235229ecb0510e9031603180890ea61334104857514ba0a5c06286668a431adc35088c8880719b461043bd98ae0f541f881551019075e08181d6870f231419a89a70bd214f20dcc8d111aa124c3348b9a835f06e40d7814285871a640b0866707720ef420185db0585075e12b838c83a30d6c29040ed83ae057c0c640e181da03843d4419980fa1ea20cbc33905e207440cc8197070d0efe28c86b5114e0efa2e6c93310dd1676499859d0d95048e31281228967109427984b089430594438449d8c561b42095c12b118a2f32220c87510fa315a1cac6b5187e173c30841df83c230fc308412b954e04ac1ca81df0da90f2613685fe83bf103c20681df09110bd61d583ad054a0bd40a88390825704ac5538535134e10341cacaa70bd207bc095437d804a315a1aac4f3031909f625086e6822304442e6827d06aa0e52188c1e708210a262f88221088e1e543b88745075601c4154837c84d71a5431286d082572a9c468893f10ea23541e48221093a12cc44e83f702562cc412b826b120e1f4c39e832100ba0a22135caa707ee2cc413b85ff16121324135412b927e110446a83c9093a12cc46885fb10ea315c095875711d60c42259c8d10cd221d41d089bb09651a4634c834d0ccd12761e4893f11aa1104553885d093a22740f683f7081d127642e84d1154e12743488c56893b23442fd849c879324fc46a84410792221c41a8875154e227435f898b18ae0f444d880d906c61d5c47588d10623282c43a88d10cd222fc62b898b13620f4406c8a4306c613e428087570dde23ac10a8ab50b6e1cbc02e8a8506220a2a443c93f096614c621d888689670dec234c4c908d21444283850510e10f2649f8aa710ba) (ReplayFast.packedGroup 6 0x19ca00ecbeb0de60afa00dc93300022a9c46888bf108e006c01587b1003a2d340278c570142073444e40a1800223442f8801b005608841908847117e00745a6804f18ae0d344fb80a110ba01741d084c90c6502865538073113a0fac057404f908e22fc00d800111a200ac00e8b4d05022a9c1e78a1507fe1d3c193402b804a00ac00d8875006e008c4688aa70be2315c12a822b079e0ce42688471161a033c45884ba8057006c01b8847117e0df424980010cfe234433485f104560f3c5628339132e11c458b865b0ac2158c4078815161a0c6c191891d0f9a1c842be842708522a1c2db86dd09ea04a200dc8d50036144c4c886ba8037006c19088d10be2124c32287fb0dea013c62b802b113a0d2c5498ad713ee03f42ff885d08da07fc02e81cb025d00ae0008aa7009e315c468801b044217c424983210c8a1fc43e5857d0852109c3f7891d0eda0a0442388bf00e603dc0158c1902562d32027c8d10be2124c00d83210c8a1fec3ad87f30502088446a866d126e226c2238259113a0c9c06780a08037235400088d10be221d401b8023004a315c00d866d045624dc19c8513009e05c41b2875711d6081c2be404f8a262a9c19c893703da13441f9855b0aae2d34291804f06d6033c056404f8ea22474457401b8926000401b887511aa211c45f88d10be2315c336822b126e250c00d885d04b6013c5a68693033a15ec2ae80a9068a2b0a0cec0370672234433688750fa61d6c0ce836a809f23442498001128600dc19c822b0cda21d442388bf009e07a40cec0cf015301b4553401b91a2124c0008943067208ac33686710be2009c2638365088e1e543a887590eae1eec3f988230eba272c475801b05e606742be857b0e4210a42b180a90db9096e46a851d1296217212cc66d11c22e7a12ac00111a2315c0b888fe845b03ec07483a90bae318c3d441df8cd214042138b890d5904ae1e3834107b6161c09589e6839b317c60c82770bfd055620a840d03ca0fba095c5cb073102a6444810504ca2a841c8401781fa146c2174001954e000449980170d7e227200bc12b039a055405480170002077c11683a1039613fc124c0cf0de1091607e822c847f143c276818c845b0de410cc9210b41077e5538017000202940a441cd802e20fc000c00118ad06e609b813100b204141dd86fe800300040aa80a9025606c646883d116e106660c183b4821b0924086417f81f61ea20abc3a30fde1fc43ae803f0155055600b8aa702a3054420781d913b905461fd87cf0911053631d84e508090346311863a80a323dc3e58669138d000606886ed18ae014426988d1015217b409584ff07a21aac40a87cd14e6285400b8aa707fe23f45a6884711a202a433485ed044a04ac27f83d10d5620543e6857b0cae29cc2bc86a10372124c18e8001162504fe19987cf0656057452f819903150346054812b027e13fc4688669002e315c1e880d1105621742f686ab0cf6205c40c84c509261e3c3df8ad90a8e0bcc501855103361e8a068c0d1002e2a9c0a580a907a20cec0a640018bda2a6c06a85ed0cd22a6c55a857b01ba00020a6c4d301521a145538017065e04ac27f88d10bda1aac40c87bf102e1e3c407876d0d42211c294849305e618ec30b814d08261b540e08c1a829b0f542f483ad012605443d1414b84d22d320a1c41307aa17a4031829703ae052a09fc017154e276c244832f109d02a6499813f11a9029611f832f100a10541f885e90616029405485df0baa0b2209fc8c5002e173208fc103023e251a092c5710c4a16ba090c7c504b21f6a08dc9e30121031e42f88d10c2a1d643c88895086e275a05fc4e50625022e1ea82d90bd101be197895280a3005c4ed8aa6802f014419088d10be204ac0378669002e0f4c5ce40178256234402883210be208841408017154e03f40158ad701f224cc039c5d910b901be01780510502005c0458aa7118a1ad41658c3f072a1afc30886d10d9e0fe4333834f04f616d430084b50cf500be49988d48057078c077837318320de41a78255005600bc0a18193031613a4063406d899a046c458808d029a269c21a878480a30144045812b11a201b403781490be22d6c46a892910b901be00b835f023a2a9c095808b00a2052403783a50ed61df43b4806d11a217c45ad8739108e00dc46a88ad169a19a45f986850682203c40b876d0f1e06e4249801b16260c6c3738a4f0c4501be03688d10be2005c553814900a2022c0958b5b0e72211c01b88d5115a2d343348bf30d0a203c40b875d0eda1e3c07b82350372124c589801b062e185c037826b08260b1c53c878480df0d041ea85e905ea0a4c1c5406d8a7a2a9a028c017118a100a020c1d91379005e09588d118ae19b40928017079a04fc02084d30be20c8402883a3173a217a028c5f1079a08ac4bb8bf31176217a020c12518ae055402083a30dd901064628c57002e0f3409288d1045619b4004808b025617c419084470f2a1d14038806d05ae0b540378073169a237c19d82a705520a943a8875708361bbc4758b390af6010432d805105121c14090826703461cbc05f86dc82ab134c09fcc57024a005c09f88d5025623442fd83cd064206e209fcc57002e0494095813f1176217209fc08b154e23140928c57027e0ffc1fb849d0f0a103a09fc12511a20c842f888c5108e))) (q (ReplayFast.packedGroup 6 0x24cc01140af84362d5437187a08063004c08e800111a202f40e68c570062227c46a8877185202bc0998b4d09961caa057c8d5009b2d6c43b403191a2004c05e81cd18ae19b4000802d0062227443685ed004e2d6c099888f078a314c5da803f809a11e440d822f05de1d6c0f840318002004c05e81cd18ae220401888d10abe0e7c057803f0ec61692057c39f015e00b20abc07f138604be28788708063004c00d80bd039a315c1cf800111a217b40ab8031169a314c407881b0eba1db448e875b007e0a52018c01b006207640f283ef01220ac41da8181025d00c60cc80fb01d2061400d84cb13fe00c4480841f031e0ad40ae87cf05d1061646885ed00260e7c01680010cfe19b40c2419991a217b4009839f005a000433f866d1312061627986a5101e1d7401f879882af23442f680130036073462b839f005a0004336884710ea04cc5a683db016a314c27a880f02ab1944100413380360cbc0aa40bd817a00ba097c185168502f600d80bd025e2344000866f0abe00b433f866900260e8c1128133106e17b40ab85a90c3615ec48f8700826723440998000817b006c05e812f848a315a05ec0bd04cd04860ec81e50f9e0fbc04882b103320ba205ec0130746006c46885a9169a048441b8727025e077c279898903b207943e7809107de0ac41da818302c202f417141df91a200b43cc8000824300b400088d10bda055c53a8225074619fc19c8095024213d427d81df0c2a0996067826483bf000433f88d10cd21d440ef875d007d048646885ed044a0e8c09080510e6a00f2133c8d1044a004c1d1802d0002006c44e88470cee2d344ef887e844f07643e741df805a000446887510eae24744758721156a16da090c001074219fc19c809511a208942f686690ce206e4352805101a6036c40a875f0e6a1f343728581042a089a009c1df04ea0484133885f10aa000433f88d10cd220ac2af801b107e315c42e81330bda069c3528c5309e6004c5a142678242134c00d883f0456098c133800118ae04cc468412183be048413ac6ed0a3a006c269896a8243048413a86a910b909d600d84d304cf01bc43a42598a1e12c2090c1210313211c269882a8243006c41f8c5704c60ce41ce8001045619fc46882250cda00b433b8b4d04ce078c12c84c509a603c40c489c3025613cc28786470d36003441a813f0372160c476841108521d7c1ea812084cf000433f801b107e315c468885d002609962658b43095e13cc212858284b3078c1ce80010cfe2344112866d003600b42f6849304b2134c0788189138613cc287858300a22dec43884271042149429385c7157d098e44e84d310a90966468802d064a29d402d87fb0e7a288a115c99f10bd015e397847d00ae0c9453e41df803616120eec34b11de258413a8b30839307b443a87d9065e06ec1f680e103b906e6000867f11a217b4352881b102a1d6c3e6872d06d106764b387ce80ff064c0c6807f00fa05840b28871001a1ea205dc6a3017504e60e887a8813f234410d800116aa1b7446d85ef0c321a1c559863b013e1b6a016c02d154d02660e48acd0d6101de3498b3b080e0e22016c07703da25b403b84d303da13440ce801b005a06e2049c5f903bd00b6000867f0036026462b83d10012134c42388bf131623445da85ed119a20cc50a880f102a19742b183ff0eda247412c87ad005a037406a8b4d02721b8456381a101260dc20ffc3d10fd1026607b893b08ee0de203bc1ff003601dc62b89330456092c04c889c849724cc56b849f0bfd026600088d10bda006c41f8669033a0e8404c8b4d065203fe23a880e8133006c499824b0992305c07f85ff0a0e1444006801080ef0994004819d000207fc33f88d10bda098c1e28b4d00ee0dec04c8a73030f186c3e487cd16ba24743f980430e01026600d83eb0f4a079c28a819d050224fc2e28099138612840c6409980360fac3d2800102fe0ad45bb8af908860ed431784b9030e240419582e880ef07fc0ce8263078a2d34132801b00ee033c07d801301d2099c1d1809884cf1c9c3d3407783ce14540c9818d00f205741f7807681332344000819d0cfe0ce404a85ed0a2a089400486690d4218543a887590eae238448e88c313961bbc4758815156a2a7c10a86a5084a119c28184d914660f8c1138099098a12aa132c1ff07a2098e468819d03fe0a0450a893f064d07fe00d81fe84731aec0e9c8a703a5003634d800c81ff006c25680ff181208e415a825484b70c942354255803612ac480803105d508ae0f389c8844307a40a982fe833b06740a4420791a219b400083d1129e23ec46641b9837223520cec19d09aa22dc0ce801b03da098a0cec01b033a07fe01781b9927e144c4b5419d954e06740e681b9126605c20e6c933004906e600d8c5703720f144598b4c82ff03a40bf41bb8cb21eac34e869b00fe21c20dcc19d00360cbc00088d1119a203c40d875b1166315c3ae803f123a1db4000888111a219a400d8b3f169a224c1b38295040221541ea80d90621067649f8022825f03a407d87a68257291c094c1bb097902be263849311a20ce400485ed000219fc334801b0abe186c5bf81a7163e2c4c3f787fb0fe21a9434185270faa1ff437a87cb0a8a23646018361037102b602c81cf026e1c9422540a181220ac41da404f84da1e6a015c839158e) (q (ReplayFast.packedGroup 6 0x227c1e88a15007d013e00d88f5047100fe468866d002600b400083d1057600fc49e404d8066009462b801b009a134c0278077002600041ce802d11a20894331885f01b210f2027c4d30036013c03bc8a70a5601b4323800f137d01b600d860d1885013e4688001005a157c009801b009e08ac0c4867f057617b40d3404f89a6004c103838f10ed013646880330abe009462b866d0002004c016804d073a089421e8a410c361f7c3eb87dd12fa1cf43e587bf092626e42bf843f02ed01360198aa7003621d4197804d009e21742df84cd0aea2b0c0728233053e225c13f86cb04a9013e46880330002013430d802d108e009462b866d1102004c08e81cb073e03640278b4d08da01dc38887510f6e1fbc5a48bf514122f442488b7f020a086c2f188da809f004c62b80d911a219b400083c313ce207432a404d90ea211c0128c5706722344019855f0cda00044408013005a235433f83d10576203c40d88150eda24743ad87cd129e21742e9804d169a0f6c5d5858713ce22bc1d6862102a60bfc049847e809b2a9c00d832f10c900ce0128c570002004c01688d1006620dc1318027113222745ad886c80670004012888118ae004c01688d1006601341ce8225009e134c036809b169a0f0c39486ec8137006c2698013005a1a4c51f83f509e6072c06c86f080db134c009802d10be0364063404f804a315c026839d0002220400988d1009e217403688df169a1d4434583db0eba24743ed86c90206148c1d8406d8002009462b8881003600cc46a869310dd013e000802518ae211c026839d002600b444c88d0809b009462b804d169a013c26986a900020f6c00983c30d160ce4468866d073e03641b38751099626b2027c001004a315c440803310ea235404d885d00360004553832f005a13340368ac3009e08cc44b814102761b2c3ec84bf165606f4229853e81370004016802518ae22044688013009a2d341ed83c30d160ce433681cb073e036447387510eb226b43ae876d123a272c26288391756161c5fa81f9072d01360128c5700022204019809b009a006c3498b5b077d026e00d88751116026c42e8ac30151026e009802518ae03641cf802d03960004440803311aa211c468866d098e124c03b87110ea21edc3f78131026e070c5fa8a0909222f4408280590436120446d85e30c7501de0168001154e006c249801301b20e7c0e58875065e211c468866d0eba01dc4a687150f861ef402c875b01ae1e3c504816b041e178442186cb167501de48e875d005a124c263801301b20e7c0e580010672234433684f309fa13dc59d85e100ee1c4c38b871b11ba1e3c3dd8849141218ec5b9809f0d8604143ed40778eba00b424984c7002603641cf81cb00020ce4468866d003604c409b81c317ea041402c885b02d61fec3ad80af141100ce19c88d10cda0004009802d003619fc1e882bb101e206c3ae876d123a1d6c0ff894f031200cc42e8077169a0f6c5d5858713ce22bc1d685cb0a46054c11084cd097e037408182f903f20e3203bcaa7003609a2019c4d30d510096000801b126620fc012889d074200cc58180518d1e2d32019c93300662354016801b1266227441f80250742004c0e584c700ba014438887890f6e239409a8895086e047a028c051169a006c4998001004a0a042e2883f0742115433086650ae6101c3c3898c80a30d344ca859d00ed00ce00d8933107e211c000802d002613fc3cc88d08063000446884cd022a2f2425f84370a4627e448d8ab68007011c266811500062fa41c14013954e004c015c933117d004e00d85850062004c00d851d005608e41d08001006200ac00d887b0a3a2344581803318ae1aec2f0860d0c0a02ac3a887c907b900ce00d8244805700c400d805103a6004c018801b10f601442f08001005a07340138c57006600ac4188b5b108d00ce00083db067600b44688a95012e20a424c875b0ece21241c2402b803600c443d800107b6004c01681cd004e0144302860d0bc2315c19d88d10cda2204350849300561d443c487b70f921fbc42482f3013620a43b380328137000401684930c76186432282f3098e006c564868902661e8c18f809b08c230c2015c02d0926131c00083db0d16006c468875d0eda2474570883912ca2b1c45789e70d121a1c12b81050a46185c211877b029e2bc40fc8a1900561e7c06d80ac81571d7448e883913ce095c30b88a708450146018803d8a3a1aea019c83903f62b4a018c01b006200cc1bd89ea8067234405e8033000219bc33f803106f6004c00d824b18ae0e8c2f68a730b52061a019c033017a00b4000867f11a219a4018837b0026006c1258c5700120e8c11286310bda1f440dc86a500a21efc06980db102a1cd43f888210f9a00f438082150c3e1b7438780570516049c2a54033805a02f40188013003623441258c5707460894019882910421cf401e80aa806723442f680bd003600c41258c57044a002401680010cd200cc30c8ab518561f342a18bec806700c4468801b0496315c05e8013074600b400085a9169a0fac1a98a15001213ec27a867f06f616f43bb818114662e4c1f28195030a00ca0c0c02d0062234405e8013074616a45a683eb06a617b42a18c5f04ae060418b840b030b07940d6418190822e2a099c02d003615441798645039e11243d140bd8062) (ReplayFast.packedGroup 6 0x1d9c0eb404581ca13340878a51124a051429f808700cd001600288d4803708745a74005800a0094137801b041e227419c80278cfe193a00dc005004a261444e885d0036253c4708815004d006e012898504de001444e833910ba211c1e7867f001206c42fa84eb0c9e265c43a82170452203c40d8819037a04540db875b0f7e038c19f80bd0c26171c2e7801317de1ff420f801b08ea2d340b0835b164d006e2368493096e284a002c8d5004a09bc4c2867f108e227442e8339000a083c11b887500360f444a78a0d048218dc47087351042140427c88150d02265c2db8a850f5e18d4139401b843e05fc02280af0035011610f817f041e2274012873f108e19dc0908b4c803712c4287822e800b009444e885d04de26140d8800507a2253c3a888e1102a0aec52c899708ea13cc2f08b4d0456059c3d4835b0035001644e802504de011400288750112178411784d70a1e03fc04984250962033c0ad8b4d0ca223e20adc69d03fd03fe117850f0bc2079c16e8b4d01fe314a049c85d00ba0ce44c2800908da124c2258a8d0f121e4c18b83250eba1d6c5d988b48113001443a802510ba06c404f8167084a2d340c884750ea2256447c4005800a06f419781870111011644e802504de05fc0498045045e035c12c4045808a21d40bf8025036208ac04f87a9084a056c0c8c85d00ba0ce44238985001211b4249812108962d343c48793078a0f6c33b876d123a1d6c0fa89d0808b06c40de8115008a1ea20adc51503ce06340c9816302b601e40a787cf01220acc1724121824221fa049c1b1030e074c071814f0156107c287816301d206340c881d903ca0b7c048830f081902260de8bef11422ec4317404581d2081c0de8187029e0cbc0d881150a1e058c0c681d903ca01940488271053500960d388b7004a315c1a582150362024c0618277041a01140ee88a501120b12000c9490001099662c800084c7256c00040f581ea000212ac303000109462998000849f2fe4000416782ce0002126c3010001092e417800081d703ac000424993de0002123c9150001004e009841c84870934000423d855e000211dc24f000108e64298000846f090c000423590020002119c609000108c62dd8000845f19d4000422b8f2e0002112c599000108861d98000843f08ec000421b8d3e000210ac7ff0001081e4518000805300a400042018e160002035c06b000107fe1c0800083f70cf400041f991c600020f8cc4f00010406080800083bf004c11840b9802602e20e9caa50001070e4548000837b16e400041b9922e00020dbc8d3000106c62b58000835b004c4ab41a7924e00020ccc5c9000106565748000831f182c000418995ce00020c3c8510001061658c800083032af40004179931e00020bbc979000105ae3ce800080eb01d4000414f8aca00020a3c83d000105062188000827720b400041378fc20002099c97b000104c65f08000825f2d1c000412d802615a2093c809000104564d4800081ef180c00040e38b2a000206bc5890001034e11b8000818f094400040c3847a000205ec42d000102be2c78000815b163400040ab88660002054c5910001029e2c98000813f165c000409b8ade000204cc56d0001024e2ff8ad680ef06dc29f40738e3a18bc2da406d8d2e274a027cac70dd60ca431c85010bca02642db817900ae2ac409a404d89e61bac28a402598ae009442e803f81ee000449d86408077000407b856b0b7226a412380e3046a147a019c001099a03c40f1808d028e16cc4d3810f04e204b2018c0010ad6165c2828564805700042b58ae90ccd009646a88b7004a315c000802b006200cc5a585fe8067000444e83a100660c8401d8a85041e0ddc5608433099212ba01dc73511ee2f0427981a88067000437e80eb0f5220bc5fc85070ce900c644e83a1039613fc124811d00ba00c41e9802c8063000408e846d0dfa15ac075883d0f522d34249843307961a9c408402b800204742b580fd002e00ac34882cf00ba00b428a81e70326063405385590a5e27b41a880c31346199a016c3210bea11b424985ab09662a32015c0fd0e7e004c44e86710cfe005c08e85f5064200ac1678b4d07b62ab430c807300ba124c236821f0b562a3427a84fb082d00ae00b832101fa0d341bb820f00e5005e00080fd0dfa03ac3d484ef17f2005c09740278bea0f4c4cb4025800204742b58c5710ea16e44d4824715820dd41e4829c803700042b584c91222199a009c577000300ac4998033004a009c140801b0002092c62b8013005a2344423803b11aa00c442e8327113100c6000801b154e220c5a6868b006100ee019801b004a092c62b8027007630dc42e403b91a20894009802d00020e8c49e4033804a009c00d80010496315c009802d11a200cc269803f00da1bb4453852b0022001c00783a30076226201fc001004a00cc468801b0496315c0138225002600b401f822b0bda19fc27f83d104ca0d0a01fc8d100360004012824b18ae009c1128013005a0e8c49e884b113100ce55380250066000c42e4033908e0094468801b0002092c62b8027002600b41d18898804f008c013802d000210ec265812b0252114c59540278046134c00d824b18ae2d6c427802710ee01b4453852b10e5009e00981b1005900960008013005a23440128c57006601341318027009e)))) (q (q (ReplayFast.packedGroup 6 0x91c62b89b10462002c49b821d0fed00ae0008025130a235442e802b079e0dec01b83a30bea2b5400d402b80020dec01b802510ba0e8c42388d5130a06c401585e1045e181c6288b4d078a314c407881b102e1db448e875b0f1e233c12d822304262662015c8d5004a22dc000898510ba02e41bd8037074619fc00481b104560ea402e804f098a2564333802b041e087c3d480df117a2d3429188f9011e1d443ab891d0dde295c362402b86f600dc1d18847001206c404f802b169a0f1419d88f916da1d443ab88e109e61db448e86ef102a12b456381a118a61a0402b85f30b6e135c0bd814f0bba08b2027c85d00020dec01b805d036208ac1d488d5004a22dc4c280b90746211c0048073041e087c3d480df169a233c31887510eb21d5c47084f3123a272c3778815009e05fc0d440df8cce0dec01b88470c0e0fac0ca87e70a2212c4357817f0736090412b8a2480e72174000837b006e01740d8822b07522354012898501720e8c423800900562d3403980d9048223e438987351042238440a804e80e706c404f8425045614540d480cf01d223e403983310eb102e61bd80370746211c00481b1017217841178607169a0f14629880f1036205c48e875b0f1e2b1c56488cf067e29d442640b986f600dc1d1867f036208ac1d484c700ba124c03b820f043e199c49e80b382fe02cc2588199084a2d3422589fd119d02ce27984e70a3618c4438869b169901de249837b006e211c00481b1013e109422587890f261e2c3ad88f70b3600ac5a683c50676233c47c86811746088c10980b8805706c404f822b075200aa032c35700ca045c61a8077019902be05580fb096101ce0d8809f083e08f413b807280cb115c28780e9094e12c201cc1010a41000600088d5020207c45884013846608ac009824280670d6c16140138466040407586b9083e12a43bf4001917e1a84000800508d1000644e88b7004a0ce41378005130a00041078013019e0da43ac88e113962054019803917e605fa01cc0d3003100ce42e8237043e21d4579817e8027004c107833904de06c400c8201125e193c5a6867d1015004e107885d046e21d400983d10e51004e11d821f041e09bc019822f009202b425884f30a3618c4438812316990006012833904de00144c280010026006643a895d136e1d5a009c46d108e00944c28009036206f408a81b701c602f41a380930c26124c5f785c708b202cc093835b169a24bc3428891042e08a440a881900261ba432f87bf096e1c0a000c46d10ba09bc000801907a20f140bf89e5169900660678493108e002447387510eb223843ae89cb0f7e20541ef8ba312721a040bf85b7089e231c0f989e5025a2d345eb8ae100722a8450f87db05f611f2000c00107a20542000c85d04de000443a801901b213fc46b401990ba000443a805d092611b419c826f03620194117809f084a053c22581230f121e4c3c5878d169a1d743ad88f70fe61a1400c8b8080cb217402e849308da06c434b850f004e199c25881d3049e201c21285e1169a112c5838c52800321740d881bd022a0cbc00082250112307c1a380330cce2284105806501460b8a024c23b043e08dc0d885b10842063c054814f0d2a1894184812480671a5c287845702c614dc278401984de06c400c8027006613cc25186ab0bc2027a019c1b1096202ac0a780d70d2a18944d2812711d212d43d986d701960c2c0c6402783621a5c28785370cce12c4278824f01ae032c0af841f0f9e082c172401983a6178417887e30fe9001655388d5000a00944c281b1113a006426881ed004e0ffc43a81bd0002257c1e88997101e247401980490c2e279c5a6809301a60804561810b06de297413180910c4e21c2049c1bd036206dc07185cf017a184a024c1b1037a04545f787a91586153a019c2370065009e0f684d1004a0ce44c28009036201241e785f509d6009c4cb8875041e203c40d81bd12be06dc3ae875b01c62c9405e80cf0c261c342e781b88093134419c895f07a20124107821f0c6e13cc0c0404987a20ce433f803310ea025402480cf1586248c0f9875111c21db440a89970d022a5c2f08167169a0f6c156404989a2211c0d8836f045e08ac04f814f095a13cc05a8b4d001a00ac1ad87a8806706c40de832f01120a641b7826d1585006644e8005004a00641ff88750066080407284cd1262023452884e50a7d00ce0d881bd036e038c05e80930c26116c2e78bef158601240194093837a0cbc14c827104da1d4a00cc0250672211c00c820f0cc6009c33b80f103c6087c11d8b4d0272055a00cc0250672211c08e8985036200641e785f509d6009c4cb8875042e08a440d81bd022a06dc3ad80e311ce02f4067861308b6173c5f787a90166037c024c17312610066423801909fe02d40a5401981e2078c0378019078a2d340ab82b90d3603dc32c8045827e0b9200cc87509260ce4423867f023a00240228997140a203c40d875d0eb61cf41b288e704260a0c00c404581e2078c04988751386124c42381b10bc208ac04f8425015e1314492887102520c340228049016a1ea43078b4c815f0ce4423811d001202bc407881b102a1d743ad873d0f1a0d94473844b04260a1400c40af861a2962049c8470362074c0c380890bc2055c26b8997169a203c1ed81548113038c0c3814e810f) (q (ReplayFast.packedGroup 6 0x2d34114880702ca02b2001c001000601bc08e800d108e22fc46a8c57113a21d45e283d105760974084400d80de000c0f188d518ae227443a80f1073a020c0498b4d099a055c492807503a2003422c4083873a0ce41e7821d061a18da037c00300de05c446a885d0132315a037c001108e22fc46a885d18ae227443a867f11e202543b08b4d1766089c43f4035879e2b2a001c00118ae2614001861b11aa19fc15d8493101e02d448e832f0e95009626680350956026c0b7814f004a0242001c00300de078c0788953081e269c19a81af036a01840c6818b0a36020a001cc5702e20324000861b02e2261446a889d0cfe124c00180b58bea0f3c589400380020ce4249867f117e211c30d8003169a0f1405a83db011e2c4c06084fb10521d9c3ba80bb0fb5000e11b832f000606ec208817f07de055c03c81c2800708dc0208003030621a2064c8d510ba026606c809881830004337868912e62e8a05fc09d126a0a1a05cc00108b602fa059c00118ca0aaa009c233002603ac1258264815b1cc41dc40ab90ba008c32a40a380020fdc34c8826814328ac1a089a081330aec40d875b12462272022c0010cfe079c44e83ff01261d845a683d500da145c2858871045e1f9c34d82bf057208d4070804480db01b400d822e812b0f84000409396060002047cc0b0001013e5e28c5710ba22744c9800104ba0ce41d181e70cfe1d8447883d5169a102c18b87cf009e29540ae85170a16083c1da887105b6070a046c40b065604443e740898cc2199404c874c80ff0d44073837280ef056448640078282001a039c35307d60c12038c10104f204c435a406d80fe013c07082b5043e0b92033c1011799016e073898080ab08644d5404f86660fbc0ce40498eaa17d46094031819e051a012c69d1422076c089853902d206fa00dc16505ba000e0f281d907de0282000c00109a6000c00d810100cd006e0008003004a006c45b802b8a1203d2012c03f0001006e001801b0262012200dc01b000600040d8804e8037000c44e8031026200f40158875004a000c62b8321073a087419c8937117e211c00084cd00362d343458203012a1ccc3a087510fde08441478071113621e45ac805b00aa193406a861912fe236c3828a870ee613dc383402b800622dc09881b700560802018cc570006143422d88b7113a009400084cd0036015c4988031169a033c43a868b07b60e7443c89ad0ea1019e00081b11792133433380750b3d015e28e894a809f1334286853700da252c485877b097e044c0b64049800600ee08086b4806306f4000803b020206c4333802b06ba034c018402b80020394266802a80632fbc136862f060e0a62015ca51011a1f0200dc0010362133403680750035009e28e821a804b08c4001401b800206c42668919025100165a6821d125d000e55380050006000200cc3c50d0a0cec27f8a2b048218c45b6880f0f72007c10980d50eda2b642a886e102ea07141d783ad05ee0dc2002c8b7000a00640138025130a0004268801b03da00ac01888d5113a21d45a682cf0bea257434288e1102a1ab42798505029e12aa018c00103da07bc4f44027804a0d7c00c801b000a2a9c01381b100021344036869903da0fc413586d3093a053c29a804f0122144424d40198036235444e80250cd600645a6889110361d6c45b802511aa19ac4ae88750002001401880930c56034c3a94031837a00040d885af17de09c43a9401980362354012889d0cd6001400c80278d3206c40de8115004e024c31280d30cce201c1ad814f08a2184c0544027836216b408a8bef004d006e002801b116e000426881ed005608bc0188049043e02b456184ae803723540128985000a015c45b8b4d113a22fc423835f000206c400d887507fe01cc07881e30112270c117834712e208ac31289a511d2108433384cd021e032c0a2818b0146019a039c493078a0ce400484ff145609043188b6d10361d7c3c587f1003e084c06a875b139e2e1437d86e90fca1e0c397878100ee01cc0d6844d08c60342039c4390889015e46a8005004a015c43a83ff09262a9c02b88750d3222fc423800103620fc44098ac300e608bc115880b0f5101ce0d88073011209043f840898002078c07886970a1e03b411f819300f217a408d40778012273c02d89e1058101ce34c83f11026211422b822b049e17840a6406d908a056c03a845680af06c40de8115046e081c4458089108a107a015c52f0a0e155a013cb210ccd006e00081b1037a045411b832f01120a8414c869700c609c413686670bd202443c284570196032429d81be800b22dc0008003117e0012000c1a70002006c08086ed0492009c1af8231088200e2013c0010036091c62b401b80560004012898511aa217445b802706f600dc10e83cf0746006c2fa83210e6a1d0c46e82d51206271415183b6804f00ac00088b707ee21741bd8037074606c4013806d045e09ac1158871029e0ea42888137013e017433384b108a2083c34c80cf01822d3450b8bf70735009e42e800106f600dc1d188b7005606c402b85e1045e181c34b8b4d0cce314c1d4881b015608ec3ad80e311f2033c06c802680af0dec01b83a3036208ac1d4805d098e124c333867d068e1a6403b8137169a083c05983c50e51013e12981fa805722fc000837b005604043768249006e) (ReplayFast.packedGroup 6 0xadc1a382e7018a020200cc4ff0926151c29189048017001446a8985092600641e7800b05020ffc58580a316f9002e00088d5000a00642fa83cf03c62614249843b10ea002c5a688910d0a206405a8a050f7e185c30e83170646006c26280f1129601d44928c0d14ba16cc28d88710f5217a41a382090579006e08e8847061a24b200cc01905020ffc1fb8040803321d40118028800b00044c288d5092622fc423843b000a006c44e803706da011c00c80a31699006e46a800509fe0f444c28493117e211c00e801b17e617d402f880f103620645018229042e1d743ad87bf06360c8c2fe80d50dba11f40e281a50a99007600088d5130a124c45f884704ba09043af87350fe202744658be715ea068c00e83e68037000427f8009117e211c21d8015169a18c45b6801f01aa077c12f80a102062f1a00ac875065e08dc1f88699081e204c3c2899b05620d6c17283b50f5208bc03084ed05f9001646a801500460fdc02380410146001200ac00111aa227400a89d50002005414085c3113a23544c2801b169a007600083c504ba047445f884702120c344c3401b83c60fc403680f10a36143c0ab87e7046a061a00ac89d067223544c2811d0926002445f884710ea00a41e785f500162d344488685125e203c40d88171032281411482170eba1db43ad878f0f7e0c8c16688e7121a0eac05b8197033e1372005c1e309260fc434c832d08160c5c4d38335140605744e08a5f09e606341ac8968800f00042498c57117e211c001843b10ba11b40038101046200e400583cd039621f4011803702e20ce400a8b4d0036192400e87650ee61fe43ac83630452085c04582d10da2185c31f8323059a12945dd890c803b072c08089cb0f7e2d2408184c30a4614dc2a4813112c5006e0008c57006e0ce4011817110ba22fc42380ab05c228843a8810500b2014c3ae84a5070a1b841bf821703f9005608081e1147e003605c8130800f217462b800311aa261400680230746001c2fa8321043a1022003c0010926217423680230746005414085c3117e211c0038b4d06760f1400d88190eb224e4340833f06ca2e14463401b8002217434283c50676124c23683a3002a0a042e1805d117e211c21d89cb0f221efc22584250036203c40d88170eda1d6c3c7802706ca23e40108af50426047c5c786f68037314c4c385e109e600940bf84b0801b000446a8c57130a11b442e8493000622740b88015001a21d402e803502a1005634687b907bd00361408171113a235462b898508da2174001801b002a00345a6889111f6007200ac8d518ae0f3c4c2885d117e211c40c875912721a04055833f12aa231a006c699074e235442e85f5079e26142368493001222fc42387bf03fe00cc3d48015015e13cc02f86ab1406151c4a6800d042e203c18d819b0eba043200dc0010502000c21d8237065e006c5a6803d11aa1a1462b83c5113a0ce40b8898510ba002445f88470eca1dcc40c875915c224e43408ba301560cfc1b2858b15d61c7c0fb8076807b23543428c57078a227419c8171130a11b442e8493001222fc42387bf007a1d44470875d0eda20545708c5312721a045d185e10b6e0b943d782a305220eac0e783d6807b00040b88c5711aa21741e2846d113a211c45f87bf13961a1419c8985001202ac19f836501b6047c0ef8aa104be159c0fb8a1f0ebe1dbc47b870907562e8c13e401b80060fc434c803d045e143c00d40418002078c046400780020fdc34c835300e608141fe87a5102626cc2008007022e01043e7807900d21144058403d90260cbc11b82ed00f601f4132841f013d00a6000832f046e078c3ec85e900c601e414b827f05c5009e0e38a9115de04d200ec0010d0a315c1e7889d00122f1445f8847141e195419f8229042e2bac40187b50bd6203c40c875d0f7e2b842528495039e0a42006c4950095000e000800308762f24006810100060dec42e8037050208c4220806b0a3a0072006c001000610ec5e48001001a170c001837b18ae261446a885d006e009c15d871915e5009e000861b0cfe124c05a80270bc208bc58980730fd5009e000843b004a007428d850f004e04aa00ec17f0039009e04484a30151009604d821f014d0076000843b015e12c43d980bd139a019408b8c35011213b4066400d899e000e0008003001a315c00e843b0c36227443a87c704361334095401d8002186c42388bf113a124c013833900ae00745a683db0d16023c04b8829104a17dc2f387750f1e25fc1918642803b00a40728ac30402009400e86ca804b133408086b9168a0094255833500c6035c4b740298002133421d812b1261009e00081010466009c28c832f046e07e409982e5010209fc014400d8006003462b885d10ea00e445d8230801b00040b88003001a315c42388bf10ba227426380d90396186c249803d126e01bc324864b0106260c3218c690bee179c19182d3150e1b341b14083800219bc3f787fb0faa247437a85a30d8e0dfc5a4406f8002124c30d833903960364263866f164a0b8451087510eb21d5c0838059123a1efc3c784850922260c6348a3a807b086c197823709e61b2c4a6884304721edc5a684a30405003600081710006040435088bf10ba315c44e88c90926009c01e8339015e24dc00585e10262260c3f787fb0eba24743ad808f06c6))) (q (ReplayFast.packedGroup 5 0x217407e8b42801f0914001400b8002000c07e83a100ba0d341bb820f02ee26e40d981610e7622e44e58103026a070402d851b030a003a004c46f0005001e0e68002800b000c03f816b01fa0de2001c9330002000c2988007000a30dc00040058006001c0f6889d18ae0014008800900562352004c00118ae0f3430d811d108e19fc5e2890f0bea02d44078b1d092e123c48e831b151e0f8c0ea8001108e19fc487880f123a2a3c36d83e30012186c362881b0e4620541e68339117e134400584f30a22141c43885c7157e137c270865f02fa159c06e8bbc8023000430d8005113a047400488bf108e08c446a89850cfe0f4400a83ff04ba09043b0882107c61b140848010802b08c446a83d1130a0ce4004800110ea08dc197823111aa19fc30d88bf09a200545a683db13ce20a441087670eea23dc2c38681132e013454b82a30bc205e40c082e703e604dc156808104c2281c0f54015800208dc19781ed0fb20f541f78a8f00c607ac4148087052d001600081ed00ce23544c2867f0c36001448783cf0bea203c36f8b1c800b000403388d50cfe261444e81ed008a21d419782370fb207241ea8b4d151e0f1441488210eea23dc2c38005132d001e001801918ae00540118003178a006c000861b0cfe217401183a3001222fc423843b000e090441086c50a46136a00dc001079e1742003c4c9000e04643e740158006005400cc07111a900560b8889d10ba315c45f884700062f1400c88750036005404a804e8037256442e4019978a315c44e817110ba22fc0018019002a079a00ccbc502e2227442e8c57117e000c00a85150992002c1978006802b000433f894f07a21d44470875d123a205455b81a5002305ec3408a971109002e000861b0cfe17d41e780b5132e122c4078555123a2ae2003c0010876132428a8263128a04ec22e852d09b500162f089088007000400180050462001c62b843b00022f245e3889d07fe040c12e80be800700140018007000221d4080843b070e13345e3890500ea303429b82010f52099409882090cce1acc0c4829704161b2c254813d04a218a42d940058002001c2498c570012000c21d88d5130a002c1e884ff000a2fcc2fa89fb101e20645018875006e1d743df8317067200642628c0d120a0804291854d0382050a002c00111aa002c27f83d1000a261424988bf108e10ec008828107fe0e741b680a3169a0cec5158685101e206c40b88190eda1d6c3c787bf15ea154456c81c5010a0dc43bc83e9075a054c0ba8b8503d10046000800b11aa261421d8875002a08dc1978b4d145620643df8019098a01d460689050f5214dc09b82210022) (q (ReplayFast.packedGroup 4 0xc06180c7016605da000c00109a6000401f80028003004400080070a620014499800711aa040435a800d0d6d0016002800909fe124c00a8001092600240028281000624cc41f846d0b86002a004c00512660022005c001000e01741d088bf000610ec1ef85530f86040c39e84c3063214dc10c8187044a21c2004c85d00ba11b43508003002e03f400582cf005900160038003029209345a68005079604bc052886310b9001e003800309a600fa003c0070012227c08086b703e2301a004c0070012003c033802e801f00bc49980010006097430d885d0742004c02e8321051a1cdc5ac4009800e0524004812f003100260008003029209345a6808f104a1e3c5bf85e10076001c0a4812f11a9001e00080030012001c00784d501e6095444e88f316bd003e007801192662272007c001000e186c001800f041e08642fa83210c7a1fec39e88670dd9003e00080070006003c41f88f100a1003e000800316be0f6c0d54009800e003c00884ff00120f4c49540118002000c007800706be218402a80ef06e60de4063883b07b62d7a007c007001e13fc2498011002b0f4c2d540118002003c27f8007000624cc41f889d03960e8447886f100622d32007c001000e19fc33780030c36003c3aa87ef0faa03e420c85a71226010c024809509e6) (ReplayFast.packedGroup 0 0x154e24cc0008003152600041bd80370502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h42 h52 h56 h60 h64 h92 h94 h100 h106 h107 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z845 65),Z1592,Z2784⟩,⟨⟨(R Z295 u69 69),Z4017,(R Z295 u69 69),(R Z295 u69 69)⟩,Z970,(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57)⟩,⟨Z487,(R u71 Z1158 71),Z2349,Z3386⟩,⟨Z679,Z1360,Z2566,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,Z877,(R u101 (R u65 Z1698 65) 101),Z2817⟩,⟨⟨Z360,(R Z4050 u32 32),Z360,Z360⟩,(R Z1022 u92 92),(R (R Z2086 u42 42) u43 43),Z3158⟩,⟨Z548,(R u56 Z1195 56),Z2379,Z3456⟩,⟨(R u7 Z720 7),Z1402,(R Z2615 u52 52),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z902,(R (R u36 Z1839 36) u52 52),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4098 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1070 u69 69),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3229⟩,⟨Z583,(R u57 Z1248 57),Z2435,Z3527⟩,⟨Z758,Z1505,(R (R Z2696 u100 100) u120 120),Z3763⟩⟩,⟨⟨⟨Z181,Z3963,Z181,Z181⟩,Z935,(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨Z467,Z1121,(R u37 Z2291 37),Z3322⟩,⟨Z631,Z1305,(R u57 Z2493 57),Z3575⟩,⟨Z795,Z1571,Z2753,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z853 65),Z1604,Z2797⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z993 u52 52),(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57)⟩,⟨(R Z515 u43 43),(R u71 Z1167 71),Z2358,Z3401⟩,⟨Z685,Z1365,Z2579,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,(R u36 Z1728 36),Z2847⟩,⟨⟨(R u71 Z365 71),Z4059,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,(R u106 Z2161 106),(R Z3181 u64 64)⟩,⟨Z562,Z1209,(R Z2404 u43 43),Z3472⟩,⟨Z728,Z1450,Z2630,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z906,(R (R u36 Z1843 36) u52 52),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z427 65),(R Z4127 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1075 u69 69),(R u107 (R u106 Z2250 106) 107),(R Z3234 u64 64)⟩,⟨(R Z596 u92 92),(R u57 Z1254 57),Z2457,Z3534⟩,⟨Z769,Z1509,(R u37 Z2710 37),Z3775⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3977 u60 60),(R Z191 u100 100),(R Z191 u100 100)⟩,Z944,(R u101 Z1932 101),(R u57 Z2951 57)⟩,⟨(R u106 Z473 106),(R Z1126 u94 94),(R u101 Z2311 101),Z3327⟩,⟨Z641,Z1312,Z2511,Z3583⟩,⟨Z801,(R Z1578 u32 32),Z2760,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z865,(R (R Z1656 u94 94) u128 128),(R Z2802 u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4035 u32 32),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z997,(R u56 Z2025 56),(R u121 Z3137 121)⟩,⟨Z525,(R u71 Z1174 71),(R u106 Z2366 106),Z3432⟩,⟨(R Z703 u94 94),Z1381,(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,Z887,Z1757,(R Z2857 u120 120)⟩,⟨⟨Z386,(R Z4066 u32 32),Z386,Z386⟩,Z1051,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3192⟩,⟨Z569,Z1220,(R u107 Z2414 107),Z3501⟩,⟨(R u71 Z740 71),Z1473,(R Z2644 u123 123),Z3754⟩⟩,⟨⟨⟨Z155,Z3941,Z155,Z155⟩,Z910,(R u101 Z1890 101),(R u57 Z2919 57)⟩,⟨⟨Z441,(R Z4155 u60 60),Z441,Z441⟩,Z1083,(R u106 Z2262 106),(R (R Z3259 u123 123) u128 128)⟩,⟨Z602,(R u121 Z1271 121),(R Z2461 u64 64),Z3563⟩,⟨(R Z779 u32 32),Z1519,(R u101 Z2732 101),Z3782⟩⟩,⟨⟨⟨Z267,Z3986,Z267,Z267⟩,Z950,(R u101 Z1936 101),(R u57 Z3012 57)⟩,⟨(R u106 Z479 106),(R u7 Z1137 7),(R Z2325 u105 105),Z3337⟩,⟨(R Z651 u69 69),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2525 121),Z3593⟩,⟨Z806,Z1583,(R u56 Z2766 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,(R u37 (R u1 Z1672 1) 37),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z339 7),Z4043,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1018 u92 92),(R u56 Z2031 56),(R u121 Z3144 121)⟩,⟨(R u107 Z538 107),Z1183,(R u106 Z2372 106),Z3437⟩,⟨(R u7 Z713 7),(R (R Z1392 u92 92) u123 123),(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨Z87,Z3906,Z87,Z87⟩,Z895,(R Z1791 u43 43),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z396 1),(R Z4077 u32 32),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1058,(R u107 Z2205 107),(R (R Z3209 u94 94) u122 122)⟩,⟨Z573,(R u57 Z1239 57),(R u107 Z2421 107),Z3512⟩,⟨(R u71 Z748 71),(R Z1496 u94 94),Z2677,Z3759⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3945 u32 32),(R u36 Z159 36),(R u36 Z159 36)⟩,Z919,(R u101 Z1899 101),(R u57 Z2925 57)⟩,⟨Z452,Z1103,(R u37 Z2278 37),Z3317⟩,⟨(R Z621 u5 5),(R u121 Z1279 121),(R Z2485 u128 128),Z3569⟩,⟨Z787,Z1565,(R u101 Z2742 101),Z3787⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z961,(R u101 Z1940 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z483,(R u7 Z1145 7),Z2339,Z3375⟩,⟨Z665,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2562 u52 52),Z3611⟩,⟨(R u1 Z823 1),Z1588,Z2770,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3853,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z847 65),Z1594,Z2786⟩,⟨⟨(R Z296 u69 69),(R Z4019 u32 32),(R Z296 u69 69),(R Z296 u69 69)⟩,Z971,(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57)⟩,⟨Z493,(R u71 Z1161 71),(R Z2351 u42 42),Z3388⟩,⟨Z680,Z1362,(R Z2567 u52 52),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,Z878,(R u101 (R u65 Z1704 65) 101),Z2832⟩,⟨⟨(R u71 Z361 71),Z4051,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1023,(R u106 Z2154 106),Z3178⟩,⟨Z557,(R u56 Z1198 56),Z2382,Z3458⟩,⟨(R u7 Z722 7),Z1408,(R Z2616 u52 52),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z903,(R u36 Z1840 36),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4099,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1072 u69 69),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3231⟩,⟨(R Z593 u92 92),(R u57 Z1250 57),Z2437,Z3528⟩,⟨Z759,Z1506,(R (R Z2698 u100 100) u120 120),Z3764⟩⟩,⟨⟨⟨Z184,(R Z3965 u32 32),Z184,Z184⟩,Z938,(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨Z469,(R Z1123 u94 94),Z2299,Z3323⟩,⟨Z632,Z1309,(R u57 Z2497 57),Z3577⟩,⟨Z796,Z1572,(R u56 Z2754 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z854 65),(R (R Z1653 u92 92) u94 94),Z2798⟩,⟨⟨(R u71 Z327 71),(R Z4031 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z994 u52 52),Z2011,(R u57 Z3118 57)⟩,⟨Z520,(R u71 Z1169 71),Z2359,Z3405⟩,⟨(R Z699 u94 94),Z1366,Z2580,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,(R Z1737 u42 42),Z2850⟩,⟨⟨(R u71 Z366 71),(R Z4062 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1038,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z3182 u64 64)⟩,⟨Z563,Z1210,(R Z2408 u43 43),Z3477⟩,⟨(R u71 Z733 71),Z1469,Z2639,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z907,(R (R u36 Z1844 36) u52 52),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z430 65),Z4129,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,(R u107 (R u106 Z2252 106) 107),(R Z3235 u64 64)⟩,⟨(R Z597 u92 92),(R u121 Z1265 121),(R Z2458 u64 64),Z3545⟩,⟨Z771,Z1510,(R u37 Z2716 37),Z3776⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3981,(R Z192 u100 100),(R Z192 u100 100)⟩,Z945,(R u101 Z1933 101),(R u57 Z2953 57)⟩,⟨(R u106 Z476 106),(R Z1127 u94 94),(R u101 Z2316 101),Z3328⟩,⟨Z644,Z1313,(R u121 Z2516 121),Z3585⟩,⟨Z802,Z1580,Z2762,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z866,(R (R Z1657 u92 92) u128 128),(R Z2803 u120 120)⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,Z1000,(R u56 (R u36 Z2028 36) 56),(R u121 Z3138 121)⟩,⟨(R u107 Z526 107),(R u71 Z1175 71),(R u106 Z2367 106),Z3433⟩,⟨(R Z704 u94 94),(R (R Z1389 u92 92) u123 123),(R Z2589 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R u106 Z1758 106),(R u56 Z2862 56)⟩,⟨⟨Z387,(R Z4069 u32 32),Z387,Z387⟩,Z1053,(R (R u106 Z2169 106) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z570,Z1222,(R u107 Z2415 107),Z3508⟩,⟨(R u71 Z742 71),Z1489,(R Z2645 u123 123),Z3756⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3942,(R u36 Z156 36),(R u36 Z156 36)⟩,Z911,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨⟨Z443,(R Z4159 u60 60),Z443,Z443⟩,Z1089,(R u106 Z2265 106),(R (R Z3260 u123 123) u128 128)⟩,⟨Z605,(R u121 Z1274 121),Z2474,Z3564⟩,⟨(R Z782 u32 32),Z1520,(R u101 Z2734 101),Z3783⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3989,(R Z269 u5 5),(R Z269 u5 5)⟩,Z952,(R u101 Z1937 101),(R u57 Z3014 57)⟩,⟨Z480,(R u7 Z1139 7),Z2329,Z3338⟩,⟨Z652,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2529 121),Z3595⟩,⟨Z811,Z1584,(R u56 Z2767 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,Z873,(R u37 (R u1 Z1677 1) 37),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z340 7),Z4044,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z2052,(R u121 Z3149 121)⟩,⟨Z540,(R u56 Z1186 56),(R u106 Z2373 106),Z3439⟩,⟨(R u7 Z714 7),(R Z1393 u123 123),Z2594,Z3666⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z897,(R Z1814 u100 100),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4078 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1060,(R u107 Z2214 107),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z574,(R u57 Z1242 57),Z2424,Z3514⟩,⟨(R u71 Z749 71),(R Z1497 u94 94),Z2682,Z3760⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3947,(R u36 Z160 36),(R u36 Z160 36)⟩,Z922,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨Z454,Z1105,(R u37 Z2281 37),Z3318⟩,⟨Z626,(R u121 Z1280 121),(R Z2487 u128 128),Z3570⟩,⟨Z790,Z1566,(R u101 Z2745 101),Z3789⟩⟩,⟨⟨⟨Z289,Z4001,Z289,Z289⟩,Z964,(R u101 Z1941 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨(R u106 Z484 106),(R u7 Z1146 7),Z2343,Z3382⟩,⟨Z671,Z1341,(R Z2563 u52 52),Z3613⟩,⟨(R u1 Z827 1),Z1589,Z2771,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1595,Z2788⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4021,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z973,(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57)⟩,⟨Z496,(R u71 Z1163 71),(R Z2354 u42 42),Z3390⟩,⟨Z682,Z1363,Z2568,Z3647⟩⟩,⟨⟨⟨Z61,Z3884,Z61,Z61⟩,Z879,Z1712,Z2843⟩,⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,(R u106 Z2156 106),(R Z3179 u64 64)⟩,⟨Z558,(R u56 Z1201 56),Z2385,Z3467⟩,⟨(R u7 Z723 7),(R (R Z1420 u32 32) u60 60),(R Z2618 u52 52),Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z904,(R (R u36 Z1841 36) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4102,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1073 u69 69),Z2223,(R Z3232 u64 64)⟩,⟨Z594,(R u57 Z1251 57),Z2439,Z3530⟩,⟨Z762,Z1507,(R (R Z2699 u100 100) u120 120),Z3773⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3967,(R Z189 u100 100),(R Z189 u100 100)⟩,Z940,(R u37 Z1912 37),(R u121 Z2943 121)⟩,⟨(R u106 Z470 106),(R Z1124 u94 94),(R u101 Z2304 101),Z3324⟩,⟨Z635,Z1310,(R u57 Z2499 57),Z3578⟩,⟨Z798,(R Z1574 u32 32),(R u56 Z2755 56),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2799⟩,⟨⟨(R u71 Z330 71),Z4032,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z995 u52 52),(R u36 Z2022 36),(R u121 Z3132 121)⟩,⟨Z522,(R u71 Z1171 71),(R u106 Z2361 106),Z3412⟩,⟨(R Z701 u94 94),Z1367,Z2583,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R u106 Z1755 106),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1046 u5 5),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3183⟩,⟨Z567,Z1213,(R u107 Z2409 107),Z3488⟩,⟨(R u71 Z736 71),Z1470,(R Z2641 u123 123),Z3746⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z908,(R u37 Z1876 37),(R u57 Z2917 57)⟩,⟨⟨(R Z436 u105 105),Z4131,(R Z436 u105 105),(R Z436 u105 105)⟩,Z1077,(R u107 (R u106 Z2253 106) 107),(R Z3236 u64 64)⟩,⟨(R Z598 u92 92),(R u121 Z1268 121),(R Z2459 u64 64),Z3546⟩,⟨Z773,Z1517,Z2722,Z3778⟩⟩,⟨⟨⟨Z261,Z3982,Z261,Z261⟩,Z947,(R u101 Z1934 101),(R u57 Z2955 57)⟩,⟨Z477,(R Z1128 u94 94),(R u101 Z2317 101),Z3333⟩,⟨(R Z646 u69 69),Z1314,(R u121 Z2519 121),Z3589⟩,⟨Z803,Z1581,(R u56 Z2764 56),Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z868,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z335 7),Z4037,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1003,(R u36 Z2029 36),(R u121 Z3142 121)⟩,⟨(R u107 Z529 107),Z1177,(R u106 Z2368 106),Z3434⟩,⟨Z705,(R (R Z1390 u92 92) u123 123),(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3904,(R u65 Z70 65),(R u65 Z70 65)⟩,Z892,(R Z1761 u100 100),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z389 1),(R Z4073 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,(R u107 Z2201 107),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z571,Z1225,Z2418,Z3509⟩,⟨(R u71 Z745 71),(R Z1494 u94 94),(R Z2646 u123 123),Z3757⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3943,(R u36 Z157 36),(R u36 Z157 36)⟩,Z913,(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨⟨Z446,(R Z4165 u60 60),Z446,Z446⟩,Z1098,Z2268,(R (R Z3262 u123 123) u128 128)⟩,⟨Z609,(R u121 Z1276 121),Z2483,Z3566⟩,⟨(R Z783 u32 32),Z1553,(R u101 Z2736 101),Z3784⟩⟩,⟨⟨⟨Z284,(R Z3996 u60 60),Z284,Z284⟩,Z954,(R u101 Z1938 101),(R (R Z3024 u43 43) u60 60)⟩,⟨(R u106 Z481 106),(R u7 Z1141 7),Z2332,Z3339⟩,⟨Z653,(R (R Z1338 u92 92) u122 122),(R u121 Z2532 121),Z3596⟩,⟨(R u1 Z814 1),Z1585,(R u56 Z2768 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,Z875,(R u37 (R u1 Z1678 1) 37),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z341 7),(R Z4047 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1020 u92 92),(R (R Z2058 u100 100) u120 120),(R u121 Z3150 121)⟩,⟨Z546,(R u56 Z1189 56),(R u106 Z2374 106),Z3445⟩,⟨(R u7 Z716 7),Z1396,Z2611,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3909 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z899,(R u36 Z1822 36),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4091,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1062,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3211⟩,⟨Z577,(R u57 Z1244 57),(R u107 Z2427 107),Z3515⟩,⟨(R u71 Z751 71),(R Z1498 u94 94),Z2688,Z3761⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3957 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,Z926,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨Z457,Z1112,(R u37 Z2285 37),Z3319⟩,⟨Z628,Z1282,Z2488,Z3572⟩,⟨Z791,Z1568,(R u101 Z2746 101),Z3791⟩⟩,⟨⟨⟨Z290,(R Z4002 u32 32),Z290,Z290⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z3105⟩,⟨(R u106 Z485 106),(R u7 Z1148 7),Z2344,Z3384⟩,⟨Z675,Z1347,(R Z2564 u52 52),Z3620⟩,⟨Z833,Z1590,Z2772,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3855,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z851 65),Z1597,Z2796⟩,⟨⟨(R u71 Z320 71),Z4024,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z992 u52 52),(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57)⟩,⟨Z499,(R u71 Z1165 71),(R u106 Z2356 106),Z3397⟩,⟨Z683,Z1364,Z2574,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,Z880,(R u36 Z1724 36),Z2845⟩,⟨⟨(R u71 Z364 71),Z4055,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1028,(R u106 Z2158 106),(R Z3180 u64 64)⟩,⟨Z561,(R Z1203 u32 32),Z2392,Z3469⟩,⟨(R u7 Z725 7),Z1447,(R Z2619 u52 52),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z905,(R (R u36 Z1842 36) u52 52),(R u57 Z2914 57)⟩,⟨⟨(R u65 Z424 65),(R Z4126 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1074 u69 69),(R u36 Z2241 36),(R Z3233 u64 64)⟩,⟨(R Z595 u92 92),(R u57 Z1253 57),(R Z2456 u64 64),Z3531⟩,⟨Z765,Z1508,Z2700,Z3774⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3970,(R Z190 u100 100),(R Z190 u100 100)⟩,Z943,(R u37 Z1913 37),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨Z472,Z1125,(R u101 Z2310 101),Z3325⟩,⟨Z637,Z1311,(R u57 Z2503 57),Z3579⟩,⟨Z800,(R Z1577 u32 32),(R u56 Z2757 56),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z864,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z331 71),Z4034,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z996 u52 52),(R u56 (R u36 Z2023 36) 56),(R u121 Z3136 121)⟩,⟨(R u107 Z523 107),(R u71 Z1172 71),(R u106 Z2362 106),Z3427⟩,⟨(R Z702 u94 94),Z1379,Z2586,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,(R u106 Z1756 106),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z4065 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1050,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R Z3184 u64 64)⟩,⟨Z568,Z1219,Z2411,Z3500⟩,⟨(R u71 Z739 71),Z1472,(R Z2642 u123 123),Z3752⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3940,(R u36 Z154 36),(R u36 Z154 36)⟩,Z909,(R u37 (R Z1888 u5 5) 37),(R u57 Z2918 57)⟩,⟨⟨Z440,(R Z4150 u60 60),Z440,Z440⟩,Z1080,(R u106 Z2261 106),(R (R Z3258 u123 123) u128 128)⟩,⟨Z599,(R u121 Z1270 121),(R Z2460 u64 64),Z3547⟩,⟨Z776,Z1518,(R u101 Z2729 101),Z3780⟩⟩,⟨⟨⟨Z264,(R Z3984 u32 32),Z264,Z264⟩,Z948,(R u101 Z1935 101),(R u57 Z3010 57)⟩,⟨Z478,(R u7 Z1135 7),(R u101 Z2322 101),Z3335⟩,⟨(R Z647 u69 69),Z1322,(R u121 Z2523 121),Z3591⟩,⟨Z804,Z1582,(R u56 Z2765 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,Z869,(R u37 (R u1 Z1666 1) 37),Z2806⟩,⟨⟨(R u7 Z338 7),Z4040,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1017 u92 92),(R u56 (R u36 Z2030 36) 56),(R u121 Z3143 121)⟩,⟨(R u107 Z535 107),Z1182,Z2370,Z3436⟩,⟨(R u7 Z710 7),(R (R Z1391 u92 92) u123 123),(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1765,(R u56 Z2869 56)⟩,⟨⟨(R u1 Z392 1),(R (R Z4076 u32 32) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1056,(R u107 Z2203 107),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z572,Z1235,(R u107 Z2420 107),Z3510⟩,⟨(R u71 Z746 71),(R Z1495 u94 94),Z2675,Z3758⟩⟩,⟨⟨⟨Z158,Z3944,Z158,Z158⟩,Z917,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z451,(R Z4166 u60 60),Z451,Z451⟩,Z1102,Z2276,(R Z3263 u123 123)⟩,⟨Z611,(R u121 Z1277 121),(R Z2484 u128 128),Z3568⟩,⟨Z785,Z1564,(R u101 Z2740 101),Z3786⟩⟩,⟨⟨⟨Z286,Z3997,Z286,Z286⟩,Z958,(R u101 Z1939 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u106 Z482 106),(R u7 Z1143 7),Z2333,Z3372⟩,⟨Z664,(R (R Z1339 u94 94) u122 122),Z2541,Z3610⟩,⟨(R u1 Z817 1),Z1586,(R u56 Z2769 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,Z876,(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z344 7),Z4048,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1021 u92 92),(R (R Z2060 u100 100) u120 120),Z3155⟩,⟨Z547,Z1194,Z2375,Z3449⟩,⟨(R u7 Z719 7),Z1397,Z2614,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3910 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z901,(R u36 Z1833 36),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z410,(R Z4097 u60 60),Z410,Z410⟩,Z1067,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3228⟩,⟨Z579,(R u57 Z1245 57),Z2432,Z3524⟩,⟨Z754,Z1499,(R (R Z2694 u100 100) u120 120),Z3762⟩⟩,⟨⟨⟨Z179,Z3958,Z179,Z179⟩,Z932,Z1905,(R u57 Z2929 57)⟩,⟨(R Z462 u42 42),Z1118,(R u37 Z2287 37),Z3321⟩,⟨Z629,Z1288,(R u57 Z2490 57),Z3574⟩,⟨Z794,Z1569,Z2748,Z3792⟩⟩,⟨⟨⟨Z293,(R Z4014 u60 60),Z293,Z293⟩,Z969,(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57)⟩,⟨(R u106 Z486 106),(R u7 Z1149 7),Z2345,Z3385⟩,⟨Z678,Z1358,(R Z2565 u52 52),Z3635⟩,⟨(R u65 Z840 65),Z1591,Z2773,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
