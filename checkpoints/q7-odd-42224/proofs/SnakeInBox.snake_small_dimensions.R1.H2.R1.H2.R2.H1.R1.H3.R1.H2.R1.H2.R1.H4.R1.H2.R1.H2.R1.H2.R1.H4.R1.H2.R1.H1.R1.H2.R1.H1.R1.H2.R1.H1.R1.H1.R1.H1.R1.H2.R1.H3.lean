import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14227767363) (lf 286739) (lf 286739)) (lf 59927477723173) (lf 102157552558725185994768402) (lf 16577781943)) (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (lf 252231819058266134) (lf 53332555817045) (lf 3227907)) (node (lf 1269787) (lf 35738356260897) (lf 1859683) (lf 3277149)) (node (lf 3615787041520735256611) (lf 14564270279) (lf 132507057873069) (lf 126454038577176))) (node (node (node (lf 2483134469) (lf 13893173320) (lf 2483134469) (lf 2483134469)) (lf 11879702695) (lf 990910679573217476) (lf 17114816731)) (node (lf 3422724115) (lf 12416639129) (lf 123709890928845) (lf 3326223)) (node (lf 6375612447) (lf 1153027620231119024) (lf 59380406698020) (lf 10200743943)) (node (lf 1351813) (lf 1925315) (lf 69826438324271) (lf 15436316774))) (node (node (node (lf 1630343) (lf 15435874383) (lf 1630343) (lf 1630343)) (lf 12953460909) (lf 123709622509781) (lf 69827243663423)) (node (lf 47830836387863) (lf 4362575917) (lf 53332690001951) (lf 3211559)) (node (lf 1318945) (lf 55531042054213) (lf 1892581) (lf 1695751)) (node (lf 15503646887) (lf 14832738445) (lf 9445818464107209818288) (lf 138550008840236))) (node (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 1499315) (lf 6241869907) (lf 141304359002353)) (node (lf 7896026205551422750854) (lf 69823216672815) (lf 53332555735073) (lf 3227975)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 4501501009324950700074) (lf 16912539772)) (node (lf 96218878664867) (lf 12396576851988690042896) (lf 2056419) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (lf 130303739076749) (lf 14698602707) (lf 8389615723)) (node (lf 5435957257) (lf 9076653869361651925158) (lf 68725987057749) (lf 3293443)) (node (lf 120407194837147) (lf 2398355985748246003744) (lf 7181492323) (lf 3318163)) (node (lf 8338730055520019054755) (lf 876621) (lf 139104396091621) (lf 11544002604))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1098999269854716100) (lf 68727664902236)) (node (lf 5570224147) (lf 1581241) (lf 123709890863261) (lf 3277077)) (node (lf 6375596055) (lf 1153027619828400288) (lf 9003074083391570215076) (lf 11543085063)) (node (lf 15369347237) (lf 5436448837) (lf 140203907735787) (lf 100067101294636))) (node (node (node (lf 9740205138888510980100) (lf 16912449615) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607917) (lf 123709622509721) (lf 69827176415294)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 35736342700049) (lf 55531042021381) (lf 16175112393) (lf 14228185172)) (node (lf 1450151) (lf 663631) (lf 811091) (lf 13087719478))) (node (node (node (lf 385055) (lf 139652339056726) (lf 385055) (lf 385055)) (lf 12282388627) (lf 8255168603) (lf 141304358904001)) (node (lf 252219172996694036) (lf 140200686117047) (lf 53332488618016) (lf 3195211)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 9224444023324234498218) (lf 94568200896536)) (node (lf 128654404575394) (lf 132505178579089) (lf 1728691) (lf 116561118134336)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 1062946280693858444) (lf 51132995624981) (lf 8523833435)) (node (lf 2951695242168969035784) (lf 9076653868811560468630) (lf 12839492374438441861196) (lf 3211529)) (node (lf 121506840682637) (lf 292768064398032928) (lf 15772475619) (lf 3211631)) (node (lf 1315075282931302404) (lf 12175328519692063703106) (lf 132507057627309) (lf 1597596))) (node (node (node (lf 1105927) (lf 139651399532616) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 47834259308566) (lf 9445872513900345131228)) (node (lf 46730922074131) (lf 4228358195) (lf 139103053717661) (lf 3195163)) (node (lf 10805829783) (lf 811075) (lf 61029808136231) (lf 12885426183)) (node (lf 56628540137507) (lf 7315497029) (lf 140203773485287) (lf 109962706092076))) (node (node (node (lf 10268844169) (lf 117661971955796) (lf 10268844169) (lf 10268844169)) (lf 16174686353) (lf 119311307448473) (lf 140204578824383)) (node (lf 118207768879251) (lf 8523358271) (lf 140202833862871) (lf 3178801)) (node (lf 88521357631641) (lf 125907840344261) (lf 131956832239816) (lf 15033491552)) (node (lf 1515685) (lf 1712335) (lf 2023669) (lf 116560447045686))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 134152768077988) (lf 16846135515) (lf 141303419248833)) (node (lf 101715631349911) (lf 140200551833759) (lf 141302345474257) (lf 3342667)) (node (lf 7084274890716363292816) (lf 44535120453701) (lf 68726792478765) (lf 13087473688)) (node (lf 33538393350187) (lf 8855446076609906966672) (lf 2072821) (lf 126456722931776)))) (node (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 50583239802900) (lf 17114833147)) (node (lf 14027071633) (lf 3825655833) (lf 123709890977949) (lf 3211535)) (node (lf 120957017759884) (lf 141300197744825) (lf 1876069) (lf 3342703)) (node (lf 11611185315) (lf 1925325) (lf 8855504637150434525356) (lf 14228357204))) (node (node (node (lf 581639) (lf 15033172047) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 9076798002144061571222) (lf 1139548161054703836)) (node (lf 1237015) (lf 549473243426603034) (lf 53332690034775) (lf 3178785)) (node (lf 12819095707) (lf 1859779) (lf 495452590436827174) (lf 1105987)) (node (lf 10847144912193109417990) (lf 14832738501) (lf 9372022478413690945710) (lf 123156845821996))) (node (node (node (lf 1207006482650996740) (lf 16107864148) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3691405347) (lf 1008925627905540248) (lf 9445881521099733975230)) (node (lf 100615985488019) (lf 69823350956079) (lf 9371954918371161129118) (lf 3178821)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 7315742763) (lf 15436144742)) (node (lf 3020251171) (lf 1712209) (lf 2007219) (lf 126456051843126))) (node (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 34638307680295) (lf 14698569883) (lf 1157563658807279808)) (node (lf 972878685320454294) (lf 1144019871287591070) (lf 9445746397716005191840) (lf 3277139)) (node (lf 2617548835) (lf 43985364631620) (lf 68726792233005) (lf 116558433779736)) (node (lf 33538393350181) (lf 5704933395) (lf 17114783975) (lf 13422362691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228676692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3984766962290204688420) (lf 14430150867) (lf 16577650871)) (node (node (lf 5435957261) (lf 16913399932) (lf 5435957261) (lf 5435957261)) (lf 279253966913847318) (lf 68725987057755) (lf 3252619)) (node (lf 6107127827) (lf 35738356162593) (lf 6913040483) (lf 3211615)) (node (lf 11476967587) (lf 14564335817) (lf 139104127639781) (lf 16107372568))) (node (node (node (lf 2483200005) (lf 116561655005256) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 1098999269854716114) (lf 2072701)) (node (lf 5570207763) (lf 12953526455) (lf 139103322218709) (lf 3178773)) (node (lf 2080595991) (lf 1153027620231119008) (lf 55531914428452) (lf 10201653272)) (node (lf 1876133) (lf 1925339) (lf 69826438291503) (lf 1966236))) (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 119311441764553) (lf 69826438225983)) (node (lf 47832447000599) (lf 8389140541) (lf 69825498701855) (lf 3227943)) (node (lf 35736342749209) (lf 46734143692805) (lf 16175128777) (lf 1105999)) (node (lf 127005875364007) (lf 15906480269) (lf 1007715) (lf 139649520484396))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 1466531) (lf 8255152219) (lf 141304359002337)) (node (lf 1253401) (lf 69823216672799) (lf 53332622934096) (lf 3260743)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 16040960235) (lf 17046683655)) (node (lf 129204361732267) (lf 12396644407632502292496) (lf 2056403) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 792728653582860428) (lf 14430134419) (lf 8389615707)) (node (lf 3288604689) (lf 9076653869361651925142) (lf 68725987057741) (lf 3326211)) (node (lf 120407060603027) (lf 292768064666533936) (lf 6913024035) (lf 3342687)) (node (lf 1351717) (lf 876623) (lf 132507057823917) (lf 12215091254))) (node (node (node (lf 11074117765) (lf 126457259802696) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1761367) (lf 68727664902204)) (node (lf 10403111059) (lf 12953526425) (lf 139103322218653) (lf 3211543)) (node (lf 6375858207) (lf 565315) (lf 1892455) (lf 11543830572)) (node (lf 125905692565637) (lf 6241787981) (lf 132507192090799) (lf 105564659515436))) (node (node (node (lf 9731907717) (lf 16913129596) (lf 9731907717) (lf 9731907717)) (lf 132503030833297) (lf 119311441666201) (lf 69826371108926)) (node (lf 84023517438318590189256710) (lf 4362592311) (lf 105785658228184424664121374) (lf 3195179)) (node (lf 53330676293657) (lf 97926090784102505085681668) (lf 1974501) (lf 14362001415)) (node (lf 1368201) (lf 647239) (lf 811059) (lf 109963377180726))) (node (node (node (lf 9961593105864873607174) (lf 125359358771296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349489316) (lf 6376087579) (lf 141304358772929)) (node (lf 252219172996694024) (lf 140200686117039) (lf 123710025212113) (lf 3244363)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 1941613) (lf 100065759117336)) (node (lf 128654538793122) (lf 132506252353737) (lf 9224480056518695862450) (lf 117660629778496)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 46734814781461) (lf 1040507)) (node (lf 10805715085) (lf 1515577) (lf 12839492372788973043788) (lf 3178765)) (node (lf 87971467575436) (lf 292766964886405152) (lf 15504007331) (lf 3244399)) (node (lf 11611185315) (lf 1695949) (lf 139104127590605) (lf 13423050824))) (node (node (node (lf 73735) (lf 14228774996) (lf 73735) (lf 73735)) (lf 35737416605713) (lf 51682885550102) (lf 1153060609606975724)) (node (lf 46730922074117) (lf 8254906429) (lf 139103053652125) (lf 3244315)) (node (lf 12819112095) (lf 1614019) (lf 60480052543558) (lf 12886007872)) (node (lf 56628540203047) (lf 7315628109) (lf 9372026984762366017742) (lf 13892943916))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 123709622395033) (lf 140204578693311)) (node (lf 100615985504407) (lf 35738356211759) (lf 140202833862815) (lf 3260721)) (node (lf 106113677910173) (lf 117111478853765) (lf 1925227) (lf 15301640199)) (node (lf 1351817) (lf 1695943) (lf 2056437) (lf 117659958689846))) (node (node (node (lf 1302663) (lf 139653010145376) (lf 1302663) (lf 1302663)) (lf 16376021156) (lf 14832853147) (lf 1157564759124345024)) (node (lf 119307817394327) (lf 864796144030826654) (lf 123709622460577) (lf 3178833)) (node (lf 8264866511433774596240) (lf 40136939708425) (lf 68726792429645) (lf 109961363914776)) (node (lf 59926672416811) (lf 1728595) (lf 16443547861) (lf 16107700288)))) (node (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 46734747664404) (lf 16980599019)) (node (lf 7674638256168252833928) (lf 4362543129) (lf 139103053766869) (lf 3244303)) (node (lf 2214846491) (lf 141300197744817) (lf 59930162520133) (lf 3252619)) (node (lf 15369281699) (lf 1794255) (lf 9298226494919463764140) (lf 14362574934))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 12953460911) (lf 9076770979996205891734) (lf 1153060609204256988)) (node (lf 30238247673875) (lf 549473243426537498) (lf 69825498701915) (lf 3277089)) (node (lf 14966579355) (lf 1613893) (lf 15503777959) (lf 1597575)) (node (lf 11745419427) (lf 15906480325) (lf 17248952559) (lf 125355869110316))) (node (node (node (lf 112709673787525) (lf 138552693194836) (lf 112709673787525) (lf 112709673787525)) (lf 3691405331) (lf 1008925627771322520) (lf 9445881521099197104318)) (node (lf 118209782145171) (lf 69823350956063) (lf 9371950412022486253726) (lf 3195205)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 7449960547) (lf 1966087)) (node (lf 7181017131) (lf 53331750395977) (lf 2056439) (lf 16107618358))) (node (node (node (lf 1695919) (lf 139653278580836) (lf 1695919) (lf 1695919)) (lf 34638307581975) (lf 16846119067) (lf 3162371)) (node (lf 972878684850667656) (lf 1144019320927797406) (lf 9445746397716005126304) (lf 3178845)) (node (lf 2886000675) (lf 40136872591368) (lf 13429720636300764741676) (lf 117657945423896)) (node (lf 59926672416805) (lf 6107619411) (lf 17114783959) (lf 13423370312))))) (node (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 3984766962290204688396) (lf 14698586323) (lf 2056315)) (node (node (lf 2214731785) (lf 17047617662) (lf 2214731785) (lf 2214731785)) (lf 105015642742935) (lf 68725718605909) (lf 3260675)) (node (lf 1270064574955216914) (lf 35738221944865) (lf 7181475939) (lf 3244383)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 130307900350637) (lf 138548666662936))) (node (node (node (lf 4630683653) (lf 117661166649416) (lf 4630683653) (lf 4630683653)) (lf 12819226795) (lf 1098997070630109380) (lf 68727732019293)) (node (lf 1812127763) (lf 106115288719513) (lf 123709890928797) (lf 3195157)) (node (lf 6375596059) (lf 1153027620231053472) (lf 486444291670442020) (lf 1277959)) (node (lf 15369281669) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 16912711804))) (node (node (node (lf 40133852274697) (lf 1966159) (lf 40133852274697) (lf 40133852274697)) (lf 16174686381) (lf 119311441764505) (lf 69827176546398)) (node (lf 47832446984211) (lf 8389107757) (lf 69825364451415) (lf 3260711)) (node (lf 53328528793625) (lf 55530236715013) (lf 1974503) (lf 1695879)) (node (lf 11879637157) (lf 8707854109071898083468) (lf 1007699) (lf 105565330604086))) (node (node (node (lf 918828891648401540) (lf 16107880534) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466515) (lf 6241869851) (lf 141304359002305)) (node (lf 18143619768341) (lf 106115691372719) (lf 53332622934048) (lf 3342663)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 15906726059) (lf 17046757502)) (node (lf 129204227498147) (lf 123709085556937) (lf 2056371) (lf 109964048269376)))) (node (node (node (node (lf 1204359) (lf 15301640259) (lf 1204359) (lf 1204359)) (lf 1062946280693907620) (lf 1744981) (lf 1024123)) (node (lf 5436088337) (lf 9076626847213796245654) (lf 68725718556749) (lf 3350935)) (node (lf 119857371906203) (lf 292768064666533920) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 55528357404707) (lf 745539) (lf 139104396091597) (lf 12886179904))) (node (node (node (lf 13221601413) (lf 16107765832) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715651750) (lf 51682885648454) (lf 68727664771132)) (node (lf 14161240211) (lf 1515673) (lf 139103053717709) (lf 3227927)) (node (lf 3468267126628559306774) (lf 581699) (lf 61029808365639) (lf 12214255623)) (node (lf 15369281669) (lf 7315529805) (lf 140203907735783) (lf 11543273516))) (node (node (node (lf 10268778629) (lf 17046683727) (lf 10268778629) (lf 10268778629)) (lf 12953460881) (lf 123709622493385) (lf 141304358756543)) (node (lf 84023517546408279781031942) (lf 4362592303) (lf 105785658223678075989245982) (lf 3260715)) (node (lf 53330676293649) (lf 97926681079912863791333380) (lf 1876169) (lf 14362402902)) (node (lf 11879620745) (lf 778319) (lf 679987) (lf 12214460470))) (node (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 134152768077988) (lf 14967087323) (lf 141304224686305)) (node (lf 252219172996677640) (lf 140200686117023) (lf 123710025212065) (lf 3260747)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 68726792478821) (lf 105563317338136)) (node (lf 1417261) (lf 123709085524113) (lf 16980549861) (lf 123158187999296)))) (node (node (node (node (lf 1597603) (lf 1966147) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 51132995510293) (lf 1007723)) (node (lf 10805715081) (lf 35737953558553) (lf 123709890978005) (lf 3195149)) (node (lf 120957017759898) (lf 106115691389105) (lf 15772442787) (lf 3285391)) (node (lf 1351843) (lf 1679555) (lf 130307497500845) (lf 1278031))) (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 1369121227842879504) (lf 9076798002144061571270) (lf 1153060609606975708)) (node (lf 1243006692703223812) (lf 279256165601591322) (lf 9298167940976811344076) (lf 3277083)) (node (lf 14966595743) (lf 1630403) (lf 60480052543526) (lf 548871)) (node (lf 10846928735012479320070) (lf 14832771277) (lf 8855513644349823500462) (lf 116559775957036))) (node (node (node (lf 13490069641) (lf 125358553464916) (lf 13490069641) (lf 13490069641)) (lf 1466419) (lf 1008925627905638600) (lf 9445881521099734106334)) (node (lf 118208171548823) (lf 35738356211743) (lf 140202699612375) (lf 3326257)) (node (lf 123705863954589) (lf 125908377247941) (lf 7449976939) (lf 15301927012)) (node (lf 828759099600830600) (lf 1827023) (lf 2007267) (lf 123157516910646))) (node (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 16376070308) (lf 14967070931) (lf 1157564759124213952)) (node (lf 119309428072601) (lf 1144019871287656622) (lf 141302345441441) (lf 3211601)) (node (lf 8265006124671624773776) (lf 44535120453641) (lf 68726792429613) (lf 10201194520)) (node (lf 33538124898341) (lf 5839167571) (lf 2007269) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 17046683715) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 50583239688212) (lf 16980599003)) (node (lf 1204243) (lf 12953526455) (lf 121510733455517) (lf 3260687)) (node (lf 2214846487) (lf 141300197744801) (lf 59930162520101) (lf 3187075)) (node (lf 1417381) (lf 1925327) (lf 1957999) (lf 15033663584))) (node (node (node (lf 1237127) (lf 15301640271) (lf 1237127) (lf 1237127)) (lf 16174686383) (lf 9076798002144061472918) (lf 2089087)) (node (lf 47830433718291) (lf 549472143243821082) (lf 53332690034719) (lf 3178789)) (node (lf 12819095703) (lf 46734412161093) (lf 9076870067985174806694) (lf 13422362631)) (node (lf 12282290339) (lf 13758931085) (lf 17248952557) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 417827) (lf 1794139) (lf 9445881518900173848766)) (node (lf 118209782210711) (lf 4228309023) (lf 1843297) (lf 3227973)) (node (lf 88521223381137) (lf 1630279) (lf 8255299691) (lf 1966215)) (node (lf 7181000739) (lf 53331750395921) (lf 2023635) (lf 138550679928886))) (node (node (node (lf 927837191354318982) (lf 16108011622) (lf 927837191354318982) (lf 927837191354318982)) (lf 279253966913945638) (lf 9224371956933029675162) (lf 3187075)) (node (lf 7969822190145161576584) (lf 1581121) (lf 9445746397715736690848) (lf 3195229)) (node (lf 3422871587) (lf 43985364631560) (lf 13429788191944845393964) (lf 123155503644696)) (node (lf 59927477755949) (lf 5839151123) (lf 17114783927) (lf 1695811))))) (node (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 95119232770189) (lf 14295916691) (lf 8523849851)) (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 7010591510958326464662) (lf 53332555767885) (lf 3285391)) (node (lf 87421711769747) (lf 35737953509409) (lf 6778806307) (lf 3277151)) (node (lf 15235063971) (lf 630851) (lf 139104127639725) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (lf 16040452267) (lf 1098999269653364932) (lf 68726792364093)) (node (lf 3422740499) (lf 12416639129) (lf 139103322218701) (lf 3227925)) (node (lf 4228112407) (lf 9445602264933327044768) (lf 59380406452260) (lf 1278087)) (node (lf 11611185285) (lf 1679437) (lf 13503584176538449985582) (lf 17046929534))) (node (node (node (lf 9739988966106397196292) (lf 1966287) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751766673) (lf 123709622509769) (lf 69827176546366)) (node (lf 47832447049751) (lf 68723839311917) (lf 69825364418591) (lf 3309863)) (node (lf 53330676293663) (lf 55531042086981) (lf 1892553) (lf 14227767303)) (node (lf 1368229) (lf 1695823) (lf 1007667) (lf 12214362166))) (node (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282388643) (lf 6376087635) (lf 141304358904033)) (node (lf 13745439023113) (lf 106115691372703) (lf 53332622835744) (lf 3162443)) (node (lf 123708011454621) (lf 127008023060679) (lf 16846282987) (lf 10470227992)) (node (lf 129204361715875) (lf 132506252353741) (lf 1859763) (lf 13893107776)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (lf 1062946280693907596) (lf 51132995625029) (lf 8523833451)) (node (lf 5436219409) (lf 9076653869361651826838) (lf 12839366271999406669900) (lf 3178761)) (node (lf 119857371898002) (lf 292768064666468384) (lf 15369789603) (lf 3309933)) (node (lf 55528357404677) (lf 876635) (lf 139104396091565) (lf 1278019))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 51682885648406) (lf 68726725247036)) (node (lf 945853788618670227) (lf 12953526425) (lf 121510330736797) (lf 3277079)) (node (lf 10805829787) (lf 680003) (lf 61029808365607) (lf 12214919222)) (node (lf 1368103) (lf 6241755205) (lf 140203907735727) (lf 13087637548))) (node (node (node (lf 110511187370117) (lf 17047347326) (lf 110511187370117) (lf 110511187370117)) (lf 16174817457) (lf 123709622493337) (lf 140204578824415)) (node (lf 100615582834835) (lf 4362592287) (lf 140202833862875) (lf 3309867)) (node (lf 10625756950164884619280) (lf 117111747322053) (lf 1974473) (lf 15033171975)) (node (lf 1450149) (lf 909391) (lf 67076786634802) (lf 13893025846))) (node (node (node (lf 1302673) (lf 16107962464) (lf 1302673) (lf 1302673)) (lf 16376070322) (lf 14832853203) (lf 141304224686273)) (node (lf 88520954929289) (lf 140200551833775) (lf 123710025179297) (lf 3293515)) (node (lf 123708011454609) (lf 1646665) (lf 59930565189677) (lf 10201096216)) (node (lf 26941055131685) (lf 132506252353681) (lf 16980549845) (lf 125357211287616)))) (node (node (node (node (lf 873787397950718084) (lf 1966275) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 50583239802948) (lf 1007707)) (node (lf 11879587985) (lf 4362543159) (lf 139103322218715) (lf 3162383)) (node (lf 120956816408716) (lf 106115691389089) (lf 8634112179769926238370) (lf 3309935)) (node (lf 15369281699) (lf 1794253) (lf 139104127393965) (lf 1695900))) (node (node (node (lf 319495) (lf 14362992726) (lf 319495) (lf 319495)) (lf 11879702701) (lf 8191327264458147414166) (lf 1153060609606910172)) (node (lf 1243039678052057092) (lf 549473243426603050) (lf 1826911) (lf 3326235)) (node (lf 10671579287) (lf 1728707) (lf 56631426072614) (lf 1597447)) (node (lf 10847144907794593103878) (lf 14027432077) (lf 9372026984762365821102) (lf 117659287601196))) (node (node (node (lf 13490135177) (lf 126458065109076) (lf 13490135177) (lf 13490135177)) (lf 450611) (lf 977398781112287384) (lf 9445881521099734106302)) (node (lf 118209782161559) (lf 69823350956087) (lf 8265145767599913156766) (lf 3350935)) (node (lf 106113677910169) (lf 125908377182341) (lf 7315742819) (lf 15435874311)) (node (lf 1400875) (lf 1958095) (lf 2007251) (lf 125356540198966))) (node (node (node (lf 1433759) (lf 16107995236) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 14967070875) (lf 1157564758318907584)) (node (lf 828750302635278472) (lf 1144019871287656606) (lf 9445746397716005191888) (lf 3195219)) (node (lf 8265006124671624741008) (lf 44535120437257) (lf 59930162339885) (lf 13892780056)) (node (lf 59926403964965) (lf 6107603027) (lf 2007253) (lf 139650862661696)))) (node (node (node (node (lf 4630585349) (lf 17047249022) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 9003002018649834406084) (lf 17114816747)) (node (lf 1543675923) (lf 1515703) (lf 139103053766813) (lf 3293455)) (node (lf 4228128799) (lf 869299194036617376) (lf 59380406698052) (lf 3219847)) (node (lf 11611185285) (lf 1794243) (lf 69826438324327) (lf 15302099044))) (node (node (node (lf 1368199) (lf 15302516836) (lf 1368199) (lf 1368199)) (lf 132504104607919) (lf 9076798001593970114710) (lf 69827243663455)) (node (lf 30238650343447) (lf 549473242755448858) (lf 69825498701911) (lf 3309861)) (node (lf 14966841503) (lf 55530505183301) (lf 16175128805) (lf 13422878792)) (node (lf 12282355879) (lf 15906611405) (lf 17248952497) (lf 16107536428))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 417811) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 6715326495144419672198) (lf 8523341879) (lf 53332690051105) (lf 3211591)) (node (lf 106113677893785) (lf 56630687899719) (lf 7449960491) (lf 16912449543)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 2023603) (lf 139650191573046))) (node (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 279253966913945622) (lf 1810525) (lf 3195139)) (node (lf 972878685320454280) (lf 35738356260913) (lf 9445746396616225063072) (lf 3244381)) (node (lf 6644097059) (lf 43985364615176) (lf 139104396091627) (lf 125354526933016)) (node (lf 33538124849165) (lf 6107586579) (lf 16577781975) (lf 1695939))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c2da44d987aa13621acc33306b116ce1eb85b28b6f0f5c2db41878672061a26dc3d509b5135e1ea84d686db0cd41b64369866a0da22dcc3d70b710dae19a836a92a30f544a84137807a04da509c2e90cd20c9a4f6c4d109f11c361fa86e9818610ba34ec69d00d519fe33f800283cb079410646b3891218a2111c09704451a2e2e585208d03181c314424b891227b44d04239849608e403e450d8006143434586d70e190bde08280030d021aca17ac2f700ee0bd2369c3910b4a1ba438f87108d771b4c38a86ba9423180c06e828a88e311c42368658941f0efc1e0820e941b00f401f87650bfa0a422b3c5670cb206fc2f28288941719c41944a0981ae10da503c3b5077e1702502c05101ed280e02e88b494031e7c4ffc54b0f4527f626384c5119127ee4f5841693f31eec4fbc54b0f7d1ae635c806a93eb177c21f46b98d2e1c7435c49f380e201bc17d443d80ae03fa21bc4370bba10f234ec7150d390d6e199835a80ab015404d492d8bf61344223892d0cb127c61b3843493df0fd420b49ed8b8a18a24f5c5c90826148a4f4c0d108712466145828901a624624f3c59d0c8d11be237846d086923ce1918329027a23ca4f2c2e705ca01f24f1c4d30cb5278612688f28acf17f432d865907ae17942b38289038216d24efc0f7050a07524eec2ef05e201f24edc0d701f927661fa835f0861275e40b83a48b37152c2cd465d80a2026a32dc65d0bb6196a4eac54f08ad274e157832893a3153c3f249cf8ba219524e6c2e90641272e2ba862e939318b44e3c5c5082d27161fa8430938715d443b49c1849a0ca24dfc6070c5926f605c843893770fec25c842c9373181c324467b8e3a19ec00146dd8e361b724dbc21504f923de15188f6936b10ec21e840909b126ce2138421080611624d8c2a904d51bc63788390935f177420f49238bde110c49149ad8962108a4d5c4030886108a4d4c3df06f923e6146828b045223e24d3c60d058618b24d2c5f7084a17a413944298bee09c42f48424884310842eb84289347142428588a29343122420c499f8b8a10624c6c5f51319267605f80bb115126061a089809337030c13f499986be14da34cc69900d5265e2818532827704ec087499583820a224c9c1c7051926461fa8418931f19bc442498d8346262e154826c931325cc43d498781b60a32375c6eb072126162f285d3130709bc0e882729303140c28f497f81ae10ea4bec14b01d125ee29185c9083525e61a088e892ef0d0420e491f81ae0a2a447c10f022918ee30c881f109e186c2e987a7111e18ec30c881f109e247c2c6888492eb18644b9c54b110925c607781d492df0d044b6c927106125ae0de82888ddb1c04343c3910d0e1bb24b4c063042109d606b828c84d709ac2ec827492cf00d401b828092cb14842e1862a8dcf05a412686e692c7034c03e496185ae0c2a11ec23d00f9257e2f0865692bb153c3c9423f84a608fc03e46e7855e0c9a33ec67d0dce0e424adc5030a4125661b6854706d1255e303862a92ab021c042831092a715542ad851e92a304ec23b84d8929f0fd4217494d86f602241bc494b8c260ada4a4c5c70c91251e42c866d10a5251616f827e8c6f18dc2e9863a924712c449149438cda23b24a0c6030515230e33288c2927f1ba41c8493d84ae0b2c15c493b90e20b1c3dc49398be224de130826e926b17f414549338a9e21ba498c663125f13442fd8658925b178c21c492b89121072494c2970625249e2a78884924b12c42f789238806108a490c4bf0c91247648e8792923f186c30e83a4923b153c3d1491b85d60bb403e4919837e01f248bc19904e524560cc826c922715ac23f8630922317f4178828a921f186431846e38e2a1b8a486c54f0eb91406280852292170a5c3ed49098bee09ba483c607120b15d431549038c1a18b2480c8fb0fc923fe0de8267051923de0df88f705ca23f62ef828e91f7153c3f94223844623e6099807c91ef0b9414348f18be223c247ac54f0f7d23ce11d807c91e30ab413748ef832a09b2476c58f0c6523ae202842291d30fd420d48e78bf610e2358c71f0d6123962f8826e91c7175c05748e18482067415481d491bf237c12082450fe5237e3d5824f0f7d237646a87bc8d971c7c36548db8bca18e246cc5f104d9235e2fa826c9007200c00b48d58a06148a469c749106601f2448c7fb0e7e2242468c54f10b11b3635a87150d99233e22880fa919b17c42fb885a8d8b1c5436248cb85be1922464c06b07221a6438f86e8918f129421148c5896218d2461c6190c6523062518422917f100c21d48bd84ca09ba45dc54b105904de09b80ab01bd22de20184348d1f101c211404980d6012434b871d0d1d1b9628188b68d431b94346c06b0d1a1a8245cc2b70c5607cc18548b78aea148245ac211041e060c0f548b382960c32458c1a304e122be1f784fa915b017410848ab85520c8228bc2970619061e0c385169153000c035867f0e3e1a62341c0030d031a0c34048a7881210fa452c06f00e20bca451c00307221a0438d86ea9143128c318489f8c1a18aa44ec0030d1a1a2a44dc60d11330b0c31548978116225603582350d2e1c74368489382ca055403e4891832a068400b43a18742005a447c49f09660e92063c0c709820b54446c42f0b9a09fa445c5d104dd222639782970e65) (ReplayFast.packedGroup 6 0xe82578c0b9096e204a577c5e908452bb60d189b095d718343ee4ae985aa2b9e0a3830c95cb050407f423d84a208f2571c36115c31b84375480390060ee44ac49638b8e191a0e1c2a513ca0a2414581c312c52b7e13082a1051922a61fd83fd114502f606080bd11512b7612c825b0cfd2b6e16b864895b309241924ad7897e1912501c22b0492246c2d48a0295ab09241944ad38a3e172420b4ad185720294567c2b70572156408286b70de12b36242862c959709bc135826504c606a40d686fc9593156c2e74ac785be2902562c2c5137d2b0e244862c915b21cc418886907d6111c27f4247848e22b2560c25b0b9d2afe08e812909c9046e167811b0619201e12e8806957b097c1fc85ce8237046c15c4abb842e1b4a55cc5050a3d2ade12b80bf05b92ad62d4861f0ca92ace37585070d052ac612e82bc9533134454c4aaf84ae1c3a556c2df0c8d1c3e16f82be8af715ec1c8c3910e1d2aae139826504c6005a554c3f7082d2a9e2d08646954b052418946ed8dda123a49ac2e912692a8e09182b8954309943a44a9f865e0cac20b4a9d92ce1cb254dc83d101a1d4c4644a99888e13e22f5c4090bd52a5e2f8863494f7255453d4a51853a0ca45288322952b05243444a938a1e14a2548c5c50c2a185c53486f0951f17d443c42dd85ba09fa546c84b002a002c00987908ff720cc3fd4a1f8c3a186c3bb800b143d2a2e19d8528951317b42c4863094632a0c5184a8787ce13ea542c58f0b2e275a541c5890b26275e42389d6946321dc41f858d002a002c5184a8187d613ea53fc7a30b121e7a3e4c7c90f5529f6130829d04d929ee0a480ec943f1ddc30d861d143d297e52f841914cf29a45334a79842e191a53bca5904ae1f1a53ac48109c900ce01a803301d529ce130829d04dd29c653788850cda21ca537c6630cc221ba1d5c3ab07521072536c337067217aa44ec6f10cfa227436c825d100e0d321e4c3c9079a139a535c3b1083929a620c83af0835299e343870109211bee52f86970d3a1bec38384c907ea23a420c83af09212996197832b0835298e0a182cf0619263e4c787f70cc21fca4c7c665131d29860a1812901d1297e1fb845f08310bde23582f694bb047c090864885ef029417b4a5b879e0f343224a59865e0cc42e74a57834e09aa52ac2d10c91294e0f7894a94a30b9c11f4a4f8c36160c31c47fb80161fea526c4b7085d292e0d780b9052128b63f38a2c943b002c50e4a4985b20b6c3444a478c260b444904a4582961e72521c7cf002a002c00987489483184c4904a3f84c209b251ec9210fa50f6e1ef83db146928ee37083629473140c29b4a378b1e18da51ac4bb09862322519c7b30f7e1634510c00b144128c60098714945f0fe420c4a2d802a004c00587368f9318d430e86370b2e161c3f38a23002a1f22515c46b02091b3608286cd03bd28a6235810509921adc3854a2780d61c5c2d2491584c62452512c2630f211b3e00186cf03bd288e31a86370c3618742cb800a9443004c00a86fc943f00540098770943b0054009871a8ff700543fd4a1b896e139250cc99b0e1a0b2425b865886870d0c20e46a187961a841b24a1785821e224acc5d30bc6108a49fc80910721d3c454481f87de199c27f481b8c0e26e4186830b0c5a048422f84c90116205e346870a902710dc21c85ff06d5203e1df83bb084d202e025809a880312ec25f86f10d0e100444e88078a0e173a2f9c5f30a51200e2e985e308491ffe2ec85e9084d1fee00987268fc70ccc21347c980261cda00bc75d002d1ebe3a887c88f231d843d747718e461dc23a4c72f0f211cde39987368e4f1d24401471f8e9a1c7a38ec7590e391c6e393871a8e2b1d5438a47098eca1c2237ec72b0df91be639f86f88e8b0f4c4ac473b8be2245a1d2c74507491b5e01886d6866b010419a436d87a60db21b4c3d306d10dae1e9836a8def1d1437b436587960d921b1c3cb06c50d861e5836086cb0cb41b24363865a0d8a1b0c32d06c10e9639d83a4802b00541d2400b80160e92009c0130749005e40b80168f93202c00b47af9036005a3b8c771002d1e463e480168e6f1f8c00b471f900e005a38ec813002d1c6e3c880168e2b203c00b4709903e005a37ec7af002d1be63fd80168def1ffc00b46d78e6e005a1cfc39f002d0cd619a8016866f0cdc00b4395872a005a199c333002d0ce619c80168dab1b5c36a46c98dae1b2235bc6d70d6d0e46384839080d71c2403540038e12000a342c7150d091b0e38d86c28d5b1c6c35646a78e361a9a370c71b0dc11a6e38f869a8ddf1c7c49f467f8e3e19fa36dc71f0df91a9638f86da8d3f1c7c35246958e3e1a5234bc71d0d2d100637c84008d371bdc20043918dde0e42035c69f00d51a5e34b806a8d131a6c03540038d12000a342c685000523ce01e88f292330a9c48c499d806a2672369c3cf0da5268e19889a2809300cc0244959866a256248bc263122d251612b8944836b00dc0da40c9806a03220dbc037036d06e601b81b888030cbc20045a7879e169a1f0c3c907c10d36195834c8b4b0f3c2d244cd879a1332264c3cd0991132e1e684ca86970cac1a540478066011a1b2c03906c90d8e01c836286c300e41b043e387920f8a066c0350199032e01a80ca942b17dc45e43f187a20fc2070c03d01c1037e01e80de8b6b)) (q (ReplayFast.packedGroup 6 0x43c5e5845d08f62f143ee87df0c261f3439687c705722edc5a0895704be1a0c2bc86ea88f3044408c802d022a19bc33486710fba1f7c3ea860713c6290c23c8bcb14072b0c3e885f7084d278e0888007022a0e8c087498d8222045409c824f05520c7a25ac24f064911ce2bf8636862b1ffc13941118e5e1f3c08886710952059c5eb8473047e09241298315096a16a44f144b5978e1f7c23982490f5211fc56244738222059c3388bd8822304443e88bc70c461cbc3e787d5131a1f7c3348bdd17c22f8c18b891b15d611cc56186b3058a15ac50187a888e71f543e88623140e12d4239811300ba2f7c3d44be38cd20c945a385af0cb611b450384b497c3188c12487a915d62f7e1628ac297bb19a45c48bdb02a608fa4c6cbc708fe26c40d08aa113192b660308210931b1a040ce898d15b12a861318aa097ab192410f864495b31f5c2ba87a882232f1c23f81110cd21f7c38b826304ca1d245e589be8e2f17dc2d5c2a904dd083e0358716822312945ea849d178e11fc39787cf15b2054c5a38111047e16ac10787de97a706843a4420f937e1a04162856b041e1ea22d5c5ab0c3e0bac5e94ad98e5e1f3c56c82a917b70ca4191825312352b663ef8bc708fe2f6c56c8ac50f512f6e257872f0f9e2f6411f824904a60c5618a813904d6044c015806497b30aa41944bc7978e1f72107c1e3041d2f5e24c84a914852f1e24f84b3178d2f56257849d14852f4e5b6865b0bf6135a5e8c2a9179f06841354bcb97961f7416287a9034e26c25e6c09f01d52f2e3378bc9979216342bf8a430c3a127c54b4bc98cde18dc5d2849f178f290c30d8bc58cde17c454b8bc38c662d3424f8bc18afe290a5dfc57f0c6527a620589e8977b15cc245862e94b32e441448189044a0be235cc6b9029d16062c885811519100652c840094bf299452f4ae3865a2b8a460c40311812eee24489be88030f34200489d86562272368c2ff0da11bee1e686fa94bf0f3452f4a0387ae280a59fc667167d2e561958b9487b70f341ed4b1f879a2c7a05ec035017927f61e689fc946b0f3451a4ae3879a2b8a5dcc5f708452e9e1518ba6962b002458a48a9865e22a247ccb8111f12ede12e8bb692d316444b44acd8c162b32460c5ef11812db63348b6c96fb17f45be4b438bf62d0a4bfc60312fd2b2e2fa8aca973b099413946a180721a82519ca83146523f630188fc950b180c5ce4a4f8bda293a541c5871509160e2c18a8294431ecc510453b807e14ea3a2c0410e890db6020836c86d701041b54bb78c1a076415f4bad909e002c5d64bb58a060d042914bb3834209c25d8cb5101c12ebe24a84a100292eb6427801500261c2257ecafd08612eae21f838108712b8e25f84bb15c52ea63028638974f2e8457a89e486d301041b44ba5896618da5d1c5e908692e86190832304762d1a5cfc40b01b60a3414580af037e04e417c4b9d8816036c21f4b9b87be05342744b998a062662591cb5b16452e5e4838784972b0cfc1a288a2972712fc49085c508592e46146813d05112e3e09f843e971b254421f4b8b8c0e19125c4c32906420bac5a3447d893211f25c3c407170a17a41384b85832a068419b4b83884a108c1dc8358970300f401f828c96ff09941384b7d837e0bbc1444b7b831609c24b5c26712d52de60e0828c8a73140c30388c90d1215b42cf85610d8614e40bd81b496ef0b642d1864696eb06540d0870891df098c4774b7388fe2a5a5b8c2c7120d1b5636a86f096df1fdc14a87de96db0bac2d7865696d7099439b4b6987ae0f5432a48c18882230250ec4cf0c42196229dc53b06d5261e133833491fb09a44c347978f2e2872143c8fd050d2d9e03c807b05f517ae31085fb0bd52d9613282ab04dd2d8e1cf871f066a00f42fd88a696c30e940098015066e0cd438f84d10bf610fc21a844901bd07962c081e496bf267c31449cd8cd227325aec5f704e52d6e304856d0c552d6620d85c90a3d2ace2828ab2851f0abc126823b13ca01f4069828e96af033c4674b5581ae180c22288be838718040e14b53854e034c07e4b5181fe04c407d48a18bde22825a7c217042a14d25a6c4b30b1a18e25a5c211041616040f54b4782c62d1a4b4c24512d12d26156826a968f054c03e4b45822a044c1e08064963b2c743154b4389a2199c32a4085811202142734b3f8b82196c1f784d300f91b4616982d50d1a1a5c3688b3f0906122c3788235168318242b8862a967f1a5c368862d0c5e182430588c90af208d259ec3770a3d2cee0a5831296730d7c2194b378e06132a59ac48309161bba599c2810a6e02e41ae843a9663134421a84370bc6102c06f813d0cb12cbe24484e4965b17342184b2b81862762594c0b1016619fa593c3a911912c96241860b0c592c8e316862b0766120c3754b2186160c4c57482d3029a232258fc4c10972232258ec5c30a3d2c6e587851e96330b6416d88c8962f0cec2134b15833e0184108820b0aca07aa589c09f01912c4623f862c961f170c3144b0d858e0c2a585c6350b7a18e24afc5f90b5a199c4af853c942310dc21d89b50bd204fc5084b09833a2362349c6970d260162580c60f16012c1e1fa842c960b252413e4b038806107a580c61111912bfe05c843695fb17242994afb8936108a57cc35308492bde1af853295eb058c4e04af38342) (q (ReplayFast.packedGroup 6 0x125624a84a08a2316c4288853c981f13745384c0d90da15144374c0b893e12cc5214c098a8a1f6a603c6610c6930162568bfa980710343f387fc9423045408b8131012605da4c3c269130d128625084411422002c0098335116d3006009801697ff111c27e4bf58bda129c5fa4bfd8016004c00a871e97f7004c00580150f5d0d561ab8355074a2fe6009801506652fde009801500161c725fac593121d2fce2d68b4293e3111c4f84bf18cc6199c4414bdb86a610825e2c03d008210ea5d7c5af00f92eb641f84f8974f00f401f8286974318ec4624b8990d626044364b6990a612ac3cc4b61835e2d1e1648286967f187c5464b31829603aa4f0c70b099901e603c89e094a301e45c44a2380f22f6a508c079175d0a3e03c828e93cb01e45d049dd80f22d824dac079174d24e603c8a10923f01e459f491b80f22d1a0e1c079038508f603c823c923301e4528400b80f2002a009c079002523e603c8a22802b01e400a48f380f22792111c0790445236603c89dc912701e448d484f80f223ca425c079123108e603c8238908f01e447c484380f226d211fc079047d01f603c807c907f01e4449483b893e161c5d648378f8a02b6056878a90431ab406647fd90b61e94257849d15191f9e258849b095a1e5a3e7c29705960c2a3d9c29913351afe01783588007000c35f81908eef0d7c216474180c2045a33ac4bf129d16fe59486fa87af17c40cc43d380c204621e8c407066d0f1e23f8842873b02e4219439b84c20a841384393819e0a320ccc26117e101ee301891e80f30f1c425807b00f2211c336839b073a0e4c3cb84ab0c6d01ee42383c710961f9c03c83d1033217c403d884f03d71864330863280f717c442387cf07ae20ec14b807907a618cc2df807b073a1cec0f583d5833a08321e9c3d307aa178c2ed8605124220dc598894487af0f541eb82c905ae213c330865a8333211c42586750332213a33ac5fd16d10666130884b10760f4c1ea8a47106e2a140cc829f11b10f463f387b305821f9c1e3884b07a20a4c14b89390f9d0f4641d87e7078e212c1e8814b0cea1dda1e8c079108e0f441eb8313061a08bc2e0866105a2213a33ac3c70cea212a37bc7ff04dd19d62f882ad11de09ac45e86f6878f1f9c33a883b107e1f3c14b82c30ffa1d041e38821109e181c16b89610c92191c4ab89bf061a155410b83b308be297404588c8907f19d43f388471076152c14f883f178a213c5b882070f652f1614f826100f2211c1e883d70cce17045e281cf0ba609b25f8c2a104dd210e0a084fa904301e442383d107aa0f5c33385c10cb608bc164830a8ceb1f9c33a8820906705343464821908e152c2a2854f107e210c41088330f9e0a5c16185030ffa1d041e38b5b15d22fc4241848b16421bc43778b4f0e061c4434685a7029a023c29984e706be13325f8cae916b6140c3fe8741078e18bc3168b9b0ae6182c4648b4f16412fbe2448bed86822722419c2610c1a0b0c315862d0aea12243d98833033a2d7233ac4dd0fce188c17e8079108e0f441eb863d0cea17042a58245107e2dc43d947e7908e152c2a2854f107e210c41087e717d62fb44194ad9833e2b625f6c5f7055228544d888ef0def068437b4beb868223545f4c18b136106660cc81a70ded2f9e2fb8a7297cb0d042934b31817210fa2c5c5fb166101e6423807907362a0c2c0858b0ad6227a5f1c19d1361162e423807907362a0c2c0858b107e1514421856b12b6062c16189b10fcd2f860ce8bdd853e09aa2cdc233119101e63d9884700f20e741c9859a97af0a6c1854b678dde08c4119869880f3211c2a2884307360e745188b6717aa1f3c2b585bd00f12da630c866116d12f562f88937853e24da5e5c29f04d92f162fe8b6880f31f9c160807b00f20f541eb827704ae0a5c16582f30cb6213c30982b7061607bc4ad4b678a8a210c2b5866f049e17c45b385e50b552d9e28188ab178a177c1308b6916cd2f161548bc504d9278e12b89e297930aa45e3c5f111dd172e2e5827c978b062c2904bb783322d7251eca3d0fa90efe31983bf0c69236e46d8272945f045408b809300c9278e16f827c876f02c451740ad815a1f6a18bc4ab130a18d2056c0ad13c60c7418b8bc9076d2b8e5718532974b15ac31549e38552278a5b6c5e516d9280e1ab87fe93c702b43e7872f02a608fc190866f076f0edc3ee498d8fae1ea423dc5750d650ede39787cf17ba1f7c10387a9058a2bb41db4207833a09aa088c36b087d02b608880ad04921cbc3e782a917ba0c7c4f9872f0f9e046408a826b00c6018409c820703320824550807d0e9209bc115810b0baa174c2b48a42815b02b43ef87cf0e5e0aa45ee40ad815a094c154863d13e60c7a23cc19504d50c661a08b58815b1ea4088872f0f9e046423c83c306321f740568bdd08f51526127831e88f70b143ef854b076f241c3eb40ad88f2044408c83c306321f743d482c501590c663378ba4815b044408c8479076e0f0c1de8397022a1ea40568139096a18341d387c70cd219c43ef87d514062b0c1f987d108061f4c4df84bf090610b456b8bd5120e2d0436987d706be15243e540ad8c1a1cbc3e7823f00fa043c0568319064a19c450187d486330c6411585c088f3044408a810102321ea439787cf00ca001c00c898d047e11e419282c91236) (ReplayFast.packedGroup 6 0x31f60a6823306212b8e307863f15c526f612a85e9137a09fa0cdc19b035a1c722bec6ab01950e464ad88d5068e0e442be4ba38bbe2e8a602c49b180920ce0a3883298ef271c3234035806a00dc1414a4f8bde312452785e30c3a0d542134c6d805a0d622e5c8d50b95311e34286a9016925fe045897e987f0f6c1bc45cb8682149c4fd8523076612042e185050a0e172c3758647043a1b0c0db4ae1885630ec61e892107960d8c307861115c21b7c24386ee953b098c13285e90bbe2a8419a8613087e12dc56d4a2795b62524325860f153a0f3c5134b8d8f760d043d84b358fa22eec3ee4a598be2236a114c40b171a02ba027c2290c8a013a49ccb410c5a2cd434c404f809e24e442e4987976a21ea49cc04f10e608a43d38261054e09dc07183d714ea221c4348489130e013402b88311626220430081c115be296449c4b1387ea0d7c218842d0832105c094809f004a2c4c05a869f0d55261e13082a70eca318c07f8b5116ea057403e8271037e17440ea8223051124e606787088c8b098415383d118c6314a027c04f0fda0a9c1148645130e30fa322c04f18ee1fb2027c261054e08a4027803b009a01441e886450c02261c0e0884b15be2e44067807d14b2311a1e8c057009a00ec2fb8271032a068c1e88b828c8b31f4027805104c20a9c1148645019e211c07c464584520a9c027805706d624e40218c7b0c8a21b4429882710be21ac1af834106f51916028803b0c8a098442582c9148119161538c66809f0984153822918c6314c0278c6b0a8a21bc15382610c0207044c38adf01720a24631864518ca075411180fe98a717dc07d8271176600f40ca8b8506661092027cc6d0452013c2a7886f18a6216456883d7110531b66368c7d8ba20662637c4bf054e3132636c36b04520a9c49c8c6d10da214c413885f06be31bc4e24c6d84520a9c1b5893918d931ee13082a711ad31b61538c6301f602e46364ae595ca0c3263cc2c3177531de3f88c770fd60a9c25f8c4d120131de114804e8c8b12fc21785c50c8931d601d80fa98e7253c219835f104531c619d852698df02e407d404f854e013a635c07300ea0be45d34c63819e03ea630c4bf189b0d7c5b0c39d16c124e606b8938930f0a841308a74809f180c06b893914ea03ec1b5804f130d29d630180d7012b03ec07c8095108d25fe04784e6926712ec53a49278bd2261c4bf45b78b1e0842114c933054e16dc440822904c2249c4348873109a2074418845506be17dc138818b033a068c3e1887b0a0626ec5cc85330a46256c10e833f0ade1bbc5a3c7110b4d08a6225836b04521e9a568c4bf189924ce1538b4704c22b4406b80cf18ba09c42fb893308a92b465a385b712662b4262ec19503421eba568c261054e0dac63082a70c0623fc5688bcf0f5d315e186830b011608c435c4c2d8cfe1b040da4b47854e098462b8b470172035c06787eb097e31743f485f704e206540d08736968f315c2db87f118c61fac25f8b470f1a0a9c02b8c2c968f1fac13082a70fca11541af85f704e2068c3f7842d147217140d78b470c91318e2db844b06d608a43c648d78346235a62bcc570172035c06782a718c611446354c6d854e31ae633867518d309ac0ca81a10e4d319e1358c65832a068438f4c5798ca315c63384bf00ae0a9c616879a98cf015c22882a7185a0f5c3cc8c4d0f4930b6130826f01ee17446164c6598ae318e13082a718c3242422a4c5f835e2e6262bc261054e16dc301844b17020a2c1b5822918ae12dc21f8a850bae2e141384c5785920f5c62b422984c208a262ec94f0fd52d8621685c50b9219245b085369833013460c4c5b8f46163c3c447e3866e1f8a2dec5bd0ced31560288c5498b302e44a74c1981ee05460a88c1895a309a45684c5793721e9262ac15d01ed314e2a78864946b191c5bb859f146930ae28181f30a412e3e30986488453035c30182a717020a2c1468c2b15a206f411480f7009a014419b8b8f00f9314626f830c989f0efc437857f093e2fea626cbbb0912312e4dc830109c931262f686390c6a162433b4c2f8cea1eda579c35f0f2516de300826105422e040e08adf0512035c06785451892128411585b7185e06545794c2f8c02070456f80d7054209846174c498baa144c5d98338988f0ce411584a0988b219c33a885a98870b0c620c60d158530fe3f586130c892e862f78ba08c8b12fc0e0860112421914164859d0512179c2504ae785b62b9a61ec4bf160d30ee1968b93100930e601a8039138a1d2a570c4bf12422e4c4f784e30c1e18441b183a915c130de523879a986730cc31a4c35948e219a619c6390b1e19da4fdc34113f625da618c14709c930be13885470bee11522ccc80f0b3130ae0798c2a985b03d4615c15d108d2b4620580db015e25445424aa395462b42614c5f704e2309e0d08b8294b30a7c0e082610a26065452c4c258a8a1e0a611c37b129a011a60dc00b002a306a488c61f0c4200522f9c47f09c90d5e0698910851f070414741ab86ae06ac2f9415782d2055c03e4c218b2e287a60fc0291705307622289249837004c3b84c1982ba01f24eec00b13b9305e24c8a8c982b2e0446c884a98270b242ce8c11896e196a55dc04d01f5072e0e580fc9077155455d47458c6a0efc31987a710761f0a2d8c6190cc61952250c7450a79)))) (q (q (ReplayFast.packedGroup 6 0x5240a1893f0a76191c32486fb043a168413e85cd14bd14ee2e385c516ce09f4534853b0c9524fe05980b101ca09fc14185c704b2191c10e893e986f1f5416b829b186b0b041864a6794ce267a4dec1f101960a6c02785f10f7230d43ea82d70c26095c4a28649133602e442f819d070312dc14d82730bbe17a44de843f0702116a61ac1f113061ee25d4c1a1032a005a5cfcb91047a0752571c2d106192a9e64a8a2683e30b440f841b9853e09ba0c0c4170a6617340dc818094f3163c0ce88da9307098414f8b08882b085c44a41f1819607c433b814b05360c34019841508fe2a5c31b861d0c361bd61608a32882b052c14d830d05820eae14d814b071330c464a8613170d07c6065829b03e2032c0a5830d0582052c1888c9508fe152c2408487006617c430986490c8e130c10b889512aa03b405980b1082a0eac61987ad07110eae2f885e513050e2661986390f7615ac559852483e3032c53c814b006632840a583111166139425f84e9186224cc64a83b7153e1bd41c483a90756105c05985cd0b8a1724323821715c61a241ee804903e21ab434180eb030206c40664a798196052c0198b9b1862325418683110582289e3098a7911291bd61f086f50de61bbc34b860f154d032e0658293009e1df42e5c2970b961daa508c36704d9172e13085f104e20d9c30982d10c9212fc3bd8603173d0e4625982298b1a18da065c04f0f060b44027877d0be21c843b78775019611fc3b3854b0efe0e443c0822906ce09ac14f876b0b96151c3b94367832a06843b84229809e1df43b7877504ca22f414f876b144e172c3bd87730bfe0d9c114813714210e46311895b072215ac5d4864881971c843b78c3518361dfc0ca81a10ee20274132826f053e1dac62380ca986b068c60dc26b04e60a7c12a80cb0ed5086e10d85348b372d042cd4c0987ee0fe40824bef8afe306a5c3cae30c8d2d9e2e2860f14bd2c8630884bb0c912bee5748b671641013e0278afb15c317dc5704b75852e2ba45a0859b16412bee02787f710e62bec443885d15c217d443d8b3517de25b259ac2ad058e081c3e14b018316149a57dc04f15cb17c4570c2ad127722f4077cb7504d5013e0778ae10fda013c3ea829710e2181c16b874f1072038c32382ad12762584186808b042e297435c493b840e24ea570c0ef055a291e2f888bd131b317413540ef931a03bc2fb8a3d855a3262462c5ef080a2bea29dc21d160103be4c6804f01de14ec15689ad118a2cd461a49ad8bee0b0c1358a1511de06843c848c58fba181c1688a3c902717dc5c3453b855a11142fb8403084a09ac1378a1511de06842ef8bc506650f462a78882826b0f446298407185103be0278c8f052e26341568a47009e26b464782d701de015c57240ef931a291c07788c5186d03be15685ef0806249421284230936302409a881318ce177c1318ba308722f1419980ef03422be4570853b03a9319e15683d118a5204e0068812826b04d426c4c2984e2068c6144c09855a03fc07c803b009a0f440688c8c935b17bc156826b04de06742f489ad142d231625885ef055a3224462826b04de302433b4a47931a11145238c66918b17bc46285e511e130260d085e50ffe2d341ac4a9d98121f624c6c04f153a26343e887e910b62cd4628c2c71877325c3da4b35852e3142570c0ff16a2025c0ba498d953a013c570898d166a322c16b82971876289c43382ad177609ac163819d0f6d322e59a8c97052e0b5c01a80e319160ab402b8c9109122eec54f80cb058e095412d8c4704de17d43dd4c9184d603ec0ca81a101a21e4259ac7c50fba0ab4135819d0f520b1c59a498d931a2b863fa8607055a32642fa826b0fde067423d87aa931b2634648845506de325c14b8ae110ce2b0c3db4c918896325c6454ac38c0e0b1c5614c8b855a09ac14b81a303160b5c6458bbb058e321a645cc95103220bc2e58878931b1f7430382ad04d606740d1898c953b2a7463bc623193d2a7664d8c91052e013c16b8c7704fe02e454e842b1876289a61ecbcf0e352a7654e8c6681970b5c01a8c3d019531de2f88c76987b289c19589ee8197328461880ca960b0c4461e84e8944f0b5c25f8a271609032e13e80cb04fd311e2e682590832105c1a48c469863130c6184ae3862213a410b8ae2987b08545714a2785ae325401a84bf19162b840638c3d0c9605341af821d144d32860a68311011e13a264fc8cd193b0ab4634c8bd18d1326e15685f1193323bc45e8bcf0e6d325e156820698cf0ab42f888bd18cd2b8616b84bf15c230f432589490a6209f263bc2ad04aa09ba54ec2ad11e209ac0d08a9c9163068c5a4469f855a22c2065cc95019610642e28c850c8e1abc10e869c8197325404f80cb0d561abc34f869d016a08740128c76992b0f3c1e6864a8b970d042e545418a96150443e4c938f7a15143df4c91809e323a409c2ad0816034407d80571025323e1568bd38be209ac45e819517a52bc65788648991b098c1994c8b897e0a5c16b8adb0b8e1714307861104fa031c216864b09ce087429883dd8b4a1b4c38c83dd0d1932262588a4e990f0b0c3e04c518c0e0b5c4df8c5115b532161fa83f90195320e06a8436990315fc3fd4c7f842a085c4b1827c95c7023c44a4a3580de01921c8c503097623541a0834715c6191c51a859f0722) (q (ReplayFast.packedGroup 6 0x1c6a08ec11d14ba171c13f48db84ae184c46d89e282470494091894904fd24ce186830b011624ca2cdc2310b35299e1638a66937b17c44de41358bee04d25c8c5fd1721166e163859a96eb0b1c5ba49fd8c0e27f21eec3cf07b92e7e5c08b9e956717dc61449bd8cda26f219ec2a1067904d6156813486630cc45594bbb854209aa2dec2ad0b792ede0028c1897230a9c60a428f8c020a3a511c6691445036613480d8970f0ab45d94b7b8c32301a5b3c4a3180917e63318bf48a2317e42884b61855609aa2c0c58f0b012c4e1318bb695a30ef46364aa184c22a82561c05103a92a9e01e80dd00f92a5656e827e912f225c4414a5f88a6297a44bc815108a1d6c168881b8586131e30386470dc6032c26e84c70616085c40d44c7937e121424686070dc626e4323830b061a131c10b859b112d299e64b8c8694bf015c3574a5397c21da2508c29f141f068c13549fd8c1e18442e28a668b4312342d042758c0609d21bbc14306ed279e30e8a328b2f165c4ec49a3942e165c4ec8635134618ca4ecc61b0c3a1e5a2cbc4a70b2e18da4dec58f128618dc2538a1e9347161c4cac4970f2d25f610e86d29267048435c490b82862a5246dc2b702f606da414c32b0662147a410c0b901ae276443346e38536023206cc0d9020e02ba362c4a70c611abe0b080fe811b0234357854b12151abe357863f052e0a4c5e946af85260a5c3eb838196e20e02355c2970f9518fe14b87dc8a830a5c3b5452f80a203fa289c5c30c7e2d82046c52f05a202342a0829304c2032c31e82fd067a1aac3578601038231ac144828d1722033c28984a104560be2357c3d710fd1aae17e863d01960cf41308607019218040e08c6b051a033c28989e70941144e2ea85e10a261a7e5d98a6c819321d45b882070f790236297808d01921a7a352c1950f211a7e1eb869d87a220ba064c08d04c214bc168829301960cf406485cb8bea1a7a19ec261089229d2064c26104ee30e42e583f5189a0d7c21880b9067a03242e1863f8c7e14ca064c4c7098a0d7c1fa8431192a191c5bb859f01910cf62e885f115be317c43c40c986be2ecc138818b032a2ed44068715013a0cf406445cb87ae219a19ec6ab0d5e1bbc34e833d129902362978293011a172c2a688ba8b97032c1be845300ae318c2a78539975209aa1bec82916e2081c3d8408d84c20a4c46b852b06de0dac303852f04ee0b4414980cb192a26e43238b77096e167c2e58c390a7205842ad83f506be10c458980b9091a03dc021837b06fa0cac1a089fd0b7a08cc04682c7061d156e2ad88608a731e7c3c7879b068226041af84c5098e15cc4a685388b97112450445bd840e1eea29dc3f50eed14be2de87830a5e14ec3c282610f0617c42ab829306822dec46a453b8a7616f661287808a770b4414987830a7617d43bf85570ab70d0416d88d48a7714ec2ab852b04c20dbc1b589b9096e2a14508453b858614ec2abc54f0ee514ee3bd86070ede1c84626835f0c8e2ddc316859f091a27f44a683410a5f152c3bf441583421c6a1f0c9810f250eb6300899487570a4c1354381840e1ea2066c19d032a068437e40cb819a18f417e840d07020b441d58871019617c449b87d50582095c52987ce87570b441c080cd0c7a0bf4027877d10121d3c41c82c7075626fc2468485161a0c3411881430b350eae14d877c871317d44354381819a18f417e840d009e1df43dc819d05360e241d588710be2260c3ea861304ae251432487b301720e0442f43ab819a18f417e87b9009e1df414d83890e9e20e430386470586298c185830d011610521c4c19d05ae2f743ea437782921a62066c63d05fa033463c82d106ee0a6c1d685f1029600cc0c5827304aa17941d580b1016632541f08933071211fc24384111866184c62485cf0f5a2acc3dd43ab87560f860a588b303f20c421d6c14b0066062c40c830d062224cc0fc83ab04d60dd41c484870822184c323821704ae278c2e7852f0ab61b4a1d5c14b062203b44aa86130c92130c553437798f203340c5863d05fa013c3c285f106ee306c139847f0bca236c2de863486ef1e1431e82fd0526172a1bac29f0fb90d3614d878485b7062c13540cd8c7a0bf420680cb019a0a6c0278c790f0905fe16189be819b013c065817f05920b5c0668ac30fba098414f8181188a02e4445828a83030a7c1308603051625ac06d8bcf0f21033616b83ab029600cc29d84890c0e052c16c82db05ae2eec3598a5b18962b4454f83b70c8603342448820819b052c27483ad12660edc54f82d905b60b5c2bd85570ab20dd40448b9b01da03ac05980cd0d561abc3528b290d8a1b8c1a6836103010dd61db8a9f02960b6416d82d714921a5c34c86ad0d861bcc06683e101d625f41bb837503022ca229dc2d70f822f843ee43ab8ed22f843b5417f82fe0eac286c14b18690eae561878482ff26f40a5803302fe181c2448649079a14ea0bfc14b0066206442487c10756067424384810c26191c324831109862a9c04380ed016602c4208826b053e1f7412b89e30b9e05fc4d1855b156614324decc430f09208649984e9137a15cc2b680890dd6208407549bd8912181c49985a1119224fe2b686288b4315cc314453b98622e1a0f8ca0f0782281c11388b4819707c4065829b0e9e202441c8623137a2f543ea82d7186e) (ReplayFast.packedGroup 6 0x18b42468acd108a20542cd86fb97c21efa0f2c3510c1a0b0c14d862d091a00cc4228acd102a166c130894101b607921a8c60d058617f41308063141a038c33386d5125e196432b8a1d096e16b42d48c390c5a18ac23f856b06a20f161e58b0710690d461f7807f081a1bec0b280930f1e1e6c3d08797020e14ec1e2879f06a21e4a37dc9d5103d1b5633386590cae134c5d7405d80ba0b2c62187d4871b19642dd865e811f052c24484e905362cec566862d1392023c3048b2680bb0b2436a8c390586183416682cf05962b343168a770f9a1e2c24687db0dea1ea402e85df0719017633386590cae2874269805c8deb0a6c5a0859b154a232236ac2c9125e199c367c2cb0fb5165e14f828a80bb1cbc2d785a9047201f4521805d0b2222d21d8c4b70cb20ec432f405588ae08f402a449181b625021e4c83902960f221d8c5bb0cf10e362e88203833a09ca02cc48d046900861028203004201621c3c5fd12d50bd626589c50e061c1c19686ef091a078211ac5790c5d041e5668b5b020e232210bc4b70e190786566862d0c5e272454f860907621a1a083c48d068e2722080c7a70f3a1e8c3d08bf30f35018e11a806305360b4418681430616022c08381e1019613743af88190c26191c32482170202242c1bb80b101661a0c358825d14560ae211ac06305360b4418681430616022c08381e1112e181c4df89570c8e121424682170aaa08d45b8854b153508d644a82350e6a1b52104c29f0f15079614f8bd483c3296c303884882130cc42914107853617c41688107006a24dc396410780c60a6c168830b01960c34045814309ba041c0848231192a188c1bb86db020207841c3838d09222a7a0f0cb2904ba07644a54101992a29940804109992a17c40848729144d042633689430212165a083c08b192a17c431188150eb6184c32382170202039449b89450fb504064fe86fb0c91018e06580630f460b0c3d285f10cda268a031c29b0196041c2f884ab03c20b4416086130c8e1efc0f280b10166018c080819d0eb62054139893704aa1f6c13e82bf043a157c0bd86ce80c71cec2f88741022e005c0318b9d041218e430d861d00250796065810703c20b043df861305360b4432486470eb6188c26e8a61130626f43ed41e1895619b454b863708e6187437a41098956206a083c14f033a0a6c161861305a2191c2ce86490ec2053c44b80cb09ba0bf41228a2911c6053c44b89690586091417e829b0196137416886130c92191c2ce810703ca2a34084849903c1041e122876104d60bd458a8b4b0f220174083807c91c70a6c161861305a2191c2ce86490ec2053c44b80cb09ba0bf40ce824511c628a641f826b05eb184c31e8375053e095c4f18945156e0bd43d981af017608b40eb8a29057d238e0a78897033a25a412282c30536032c47181e5151a126408a49bd93c608744de48e384d6044c1ba8061128a1e4405c826511c62e720f0c263001e067413981190baa017403e81e10376062252ec19504e526f653d86fa87c3153c1f049b78ba609ca40dc66d146d053e1608c86811b023460c84dd10360b44309814e9037023460c84dd05a20c2c64a82310aae1d6c4998b8e8ab7187424b855a8d77152c3c146b98f06155e2a5820780861de463b80430ef2216c62880430ef230ec0218206870307bc615420790b6241c42a40c98a9e208a021c2d118321374046804301921f5c43b879f040e21e433684ab146e1eec160881a840f1dfc35d82c70b790326064820705a2155c1608bdc81930e041688c1909ba26f40468035192a0c2c186808b019204742e389b70d7126f61c082d1011a306426e881b806a3254186811d18ad081e1c082d10aae306444b82070a9e20bc60a8bb503162d22103c2c309ba1aec046830d0ebe212408e82ad18ae081c3e046bb811a137435d40c98116191c52e821701911aee3038035192a26e432386bb06150e0616880430aae323c3ee82ad07011dd62428aa88aaf30643c185570cda1d9c25584c7952e131c31b45578f0a1c843b7877510350f5e05c8b788087010c1eb804305a230643bf8783011a26f43b482c1061615143c0855714a726040fd8bb48d77085c499414f8c8e0c2c186821701162974064c2350d76053a021ca530542010c44b8c150542032260dc54f105d30562a2887e94a71dfc3c28c1514a52e5e00680050ee1294e5cb8a52819315140644c198c7a0bf402780cb0ef12cb61d6887e80f70984150807a95e312342bd45f3896e17ca41dc957137e0ecc22f883a951315e42b886f094bf2b4421346978d2e1bcc1f146e381861b8a46bc2c70f5120863098af112891b8e596899a885b117c1fd842c8ab719b45444513805e0cca263c58d143d0df602b804d17050cf61d98ace8193098446b80c8835b06b4138404384c2032c263837d0f4a0cf40b08a5f10ce20bc1af882101ee010c1bd834111ae21e21bec4c7112e152c06588970a26299c19e854f019613743718a5b16ee0df461c855b0a760b4449945138c0e0cf4433854f105e0d7c28946a583421a9201cc039006e14da263c785098e30561638a52898f1dbc3ba872105a2131a603c5730a3d0eb614f83ac96f30a7c3008b78837317c40dc4941853e25024b1c96313353016223836a97eb002c00a8a6c97bb23c4156826517ab0334135494991de))) (q (ReplayFast.packedGroup 6 0x126602e847d07d32d3c1f4447d959a170c28185090c5a2bc4315447180960c321f4c04b061a0c2c0a1814900ba22521d8c7b310cd079649b81e4874f09840ce8bca871b0a7c144438b8a1e2a2a0f2c1e507161d7c42488190fba030c025894f0f660a0c186830b04b208540a18149029616fc1bb438b83ca10ac025806318720c341858acd028605240a5822f04321f1c3e6878b00ba1ea4575862b0ad62b64550820284472a0422b84f8843310ac61c80c30dc61c3414183cb0996085440b41e5874e088c02588b303ca00d6306804b04ae29dc01a827f04fa2adc15c82b7071a0c2c566862b017608640bd838b0761088e11183a78ebe212440c838d0fb90ace1d384d10bf61d8432a822b0b520bcc41f8139056611c454643a78bf624bc50e892d167d0e3612b804b04fe09f455b830d061602ec072821502920ddc34686b115220ae40828c0908ca1062111c04b0c1a22cc11187d5101220e41c642238c1a0e9c310861f08fa194432983e90e5e1e2c521862b0ad61f6c15983e70446170223ec3a70c3e18841f487d30e5e1e2c52184d111c61f6a1d3c60d05fa0e9c1f487d30e5e1e2c2fd84d10caa08ac179883f027a18b423f87db15322fcc2d482b306d6229c5214471881211f21f4c2570c1a012c55b827f04fa0ae415b830b159a18ac05d821502f615641d8c1f30d990e9e306804b125e20d440287d3071b095c13f8acd0c5618b41d98aa2862f22cc4384301809622ca167c6550b520444159c4a9150d0ac641f88af09321cd42d489dc83cb1f540eec6670fb50606185805d80b22b342cd404b80c6017402588870be206020dcc2c10e89060649b804b00c60b2c3ef408f8b1a1e5a02ac9691105012e14d804b04c2177c02a808f0c9e0e9a025c055011e012c2b183168097012c02a81b90be20f3418082c905820b2c0c085fd0c9e07720c0c5f1130a0b2423881810c9e260c3df41b98be20f344c285f1059229bc43786350d9e127c2fe82cb059d06063308b7b0be61962047c08f0302098418b418180aa06e418b808f85920154165818104c2023c3e94181859206e42f889850fa61cbc2fd81e50fb5015602e86f503020fd402e804b05920bf402a838d0bb217442fa887905620ec4386405580ba01543d242b18fba0acc15885cf0a062cb202ac05d0592038c02a83e88deb17942e982cb06ea09ba0c0c3e900ba219c02e82c903010e3649b83e880970e340254597810e01222b1c5fd130a0b242b18659096e316413085968ac719843d144718cae18d423883bf0ac618ca367c5f10cae2a5c1df8633093e158e2b18110871b17c449b838d0c9f1984367438d85920e3416581dd930a1f540a58b7309ca1e2c25b81dd0cb50e9e4c282c90cb2195c25b870d130a07743c5438d80de0c5e165878a859f0efc5e0863282230e9408841dd8be22a5c3198563181501be2f883168097012c02e87a5071a187c02e8621151a0e9c16782cd0c0a0fa42fe881910921d7c164806f10e2052c189864f129e03a407584b90162021c46486990d620772037c61f0c422a3444185fd0ec22fc447184b718b2098413b806e871b017444183e90bfa0b24327894f096e0e3234fc35f105d193e130827700ba0b2405c806f86ea0a2a02ac8830bfa1d84215840d0daa2fc4037816507de195c50e85a9151a12a402a43e980ba0f1616587dc81371a94139404b85960b24025809b0fa60f1443243cd8cc60c5a1e2c26100c628342fe89850f3617c40f2409b8136012a1a8c3f70831026e16482cb0136023a0f2c661169a2dec32b84710b5204460098bf4813709840318a0d0be226142fd8941053e25ac06d869e811f261449885fb0fb61f54330814b0cb22dcc50d404b80ba219c047805d05961f74310861f151a0b3c16682c90095016e3d284a910e1012e44182610bf61d844a0829f12d62df408880dd01b61e445538141047a016c02583e90135023e16682cf0596023c0a5805d0fba219c164811191060984424875f12820eb414f8b7d154e21fc03f854f062620bc44a854b14a621e2047c05d10ce0b244388bf1125d017e1e683c480ab017c02a881e80bb018c0f2805d011e0b341678350811f0b0c16682cf05961f343e3872d011e1f5202ec05d12860444161875b102a211416682cf0c9e0e9c56686f50df5193e30f862100162444600411180ba0b2416181110cce17940318a0d0c3e1884302840d01c60a7c5be862d0c5611fc2b5864f10360f9c1f5879708ae2eb240dc66713aa13da327c4d30c9e08f448f41118bca018c506866709a2196c2d785ad02222a9c1f780db0c3e188430285db053e25ac4d187971622206a4d1c5d30bca24b420a827092871b3c02e861f0c421814164866705860b3416782cb14861f3439787c70e5a0e9c1f3878b159a18ac47186f50ad6134c32787a904721702496c66709a2196c47185ad007a0442471c3e70952206a0eecb29020a0774558481b8cb613ec2d7883e8e6b20fc25488ae822313442ed85e3125a044202ec06300ba079616682cf05961f7c031860d058620744268763159a18b424686f500c62f843e1405d8592017416682cf03ca0d4630682c3159a18b4244848d107220243a786f517c21ee20f2c1e502920d4430682c3108a1d6c40a868d159a18ac54486fa83cb0b0c14d831306a2183416181e51872) (q (ReplayFast.packedGroup 6 0x4dc06f813102250266097817700c701c41218b1480bf11044f64055813205c2025c85b0aea215201ac4af093a2fea019c29b006600d403182c3110e17c449b8063006600d41618887130a17c417e805505821f0c619847f10e6052c426876300961f7c12b8ab7160a09f202ac063006600d41618887130a17c460781b880670a6c01a8033142e01544c285f100bd00ce02a85f1126e01544c285f1079a00cc0a581e08067015401a85f1079a2614025818103c200cc1e48311056620541608257156e1ecc13f827d017608540bd8894856719845bd8633093e0b0405e421993061e2202fc05f0f4507862f88a6f152e313c31941818fb62dec3308bc280ab00d40f086210c3e053c0c08a8d0f4a067402a41e1806a078416187a483cb1e842a287a283c300d40f08be1029d078601a814f0096060442488190ebe1f7412b81e110e2052c55b87b304fa09fc18880bb02f6095c13e82150ebe212455b81ed112905ee0a5804b0622018c650895512fe121c24080ed099a02cc38287030d061ac4377817b020a185415f41e185fa06043ee825700960ec44418bf1056506061618034820f175c2e88041087e1d32080c8d70fb9039635282c7019902f65418a330afe1efa02fc66111d900d614d80350be2018c02f888500be018c443805f00c600d440e884d0ec6012c2fa887b017a11c408087c302860524072819d020e09ac1858215053e0a0c3ef410180c6017c01a85f510f620744268763078e2204180847102862b345ad821907c6150c418403580c6017c01a8887060221cc3d38a7100dd00d649b8034817b018c02f881d109a1d8c02584710286060201ac05f00c600d43ef405f853604040f283e9017a07842c1830100c612a4238814300be2b345ad821901ca0bd44a7421987ea29a44bc8a650dd61bbc370870306c6132c58341e18bea21da05ec3010432079408085d10baa0e2405e880910721d3c2f88871078e21b42d681c1094102f61c483e907ea08640f281010cce078405e80c10cce17442e985ad0caa17641eb8a4c818317c443f40bd87120fa408084990be202cc10c81010cce0fd4281831705de079461c805f03c2174c2e8804b00c6103407188190ec21e941ae807f018229340728309017903063b0883f0cce2ad41118735182d02f628183f5018202f43468699100e1c6430a86170dde169c1a3853502f2235224cc10107d20e242f889790cce079460d81e186020fd403180e308e205040a1805f18722b345ad81e1129e2c1c072832d14d225e41e38a3b0dd50e261808101071207941f481010ab2017c238814302820c0410c85d300c61034071866703c2253c072899108fe12642b1853f0a861d5422b881f06b9158e2fa887489330fa4080855908e2038c03181e5060205040a1805f0cce07844a780e509310786566840d096e132c111870708fe078224cc04b0616079461c805f08e2050c532849887d3079408085170bea218443281e5100a20d43a583c707d108660f281010432158a2c1c5f11105158e28b85f10fba012c2adc257133515662f88a8e8a2f17c4433421983ca0c04080804b00c611c40a181490bea017c61c830b159a145c10c87d70f8e0f1c54e451783ca201443083c710ca0fa643183e30a86209218bc5d30ba2196432b84b70b3a17442ec842f149614d2158c54f1055079608085f103ca220c08085f103ca0ac42e985d100960c5c3b0866709a22d0c1ae8ab50b5e0fbc3d281650e6a305c27d41e583ca0fa4180886e87d304040f285f50856134443b84a910fa0fa440a884507c620b2254c5030072205442283c683cb04042fa842b03ca0c0440488390e9e21ac1e3886d07c6150c41343e38602012c1a08acd139212341868b5b02921bac33e86e10de60d941f18378878f012c1e341e5856204042eb85d30ba213445f981e50202174c3338b430b5e13445538471028222bc23f890285630ac408085f111060ac401a87da87d3175c2e889f0856304042f883010bea0ac4438854507d10ac608085d3009617442eb85f10bea2fcc15843e986021564025880910721d3c43583c78a060fa418542b185fa199c5a1892f05620acc3d242b18b5e0ac422384a9178a050441f85170f150ac62d784d10cce10ac1b5843f007a04f403e82b107de1e7c3c587930682145c1e389c88ab30c04436440985360c321aec5fd11b21b52184cb4f061107960f2843e85e710fc5d5836a822324c426885fb0b6208ac55a8bf30ab20d7417984a9027a0dac21f85e9081204422acc58d0d890796602843882030a6c08081e50096291418641e5820207942ac804b116629ba2acc985152e127c4c283bf0c66012c459850f97f615fc43743778b0628c42bf887686bb04cc179410183ca198c037835d0f460794331806f12ba17f4031866300de261408083f504c20a7c2a582710f3e062c1a08be51226105a080c66309ba26143cd810109a22ad42ad879f130215ac31884a713290d760f2866300de1e8c03181e50cc601bc3c587950e4a1e3c26e89850096038c2ac879b020217ec2688b43156a16742ad879f0a06143c2998535016202cc1ae81b30362162c594844706ee1e4c1848bb514a6000a2adc5f90ab61e5a287c6630a1e140c3c98533088e0d742c545598096095c3d9450f86820c64489841c8953199c1f584d117fd) (ReplayFast.packedGroup 6 0x1fc42cb87d9022621fc16582570f66218c3d08441124901760cd87f10b2e1f6408980c110fe0a5c16582571182218c02e899b0f010176251844f0d1e108c2f48c66805b066c3f884dd0b2e1f6408980c110fe0a5c16582570f4200b442b80cb130a220413f848308fe127c2598abf17ee16243de82c10f9e21f402e8bbe8b13066c3f88033192e1e02241c19b0fe2165c3ec811310fe0304241402d83361fc42cb87d902261e8443f80c1096200b4440848396f621f2016c19b0fe2165c3ec811310fe12c4016818b09ba030431e8a4f10ea2b1c431840318e2109a0cdc2a9033511ee30584830c51073630988ca833707340cd44118b1218cc31b84a7081f187430d8bf6839b073443f85b108220734207887e8823073443f85b1039a21fc208861d0c362fdc25987a088230734060887f0c66170c0e6887f01820efc5fb849f0f41103e54b86370c3a186c2df8bf6839b0734366885685e7059c50541cd8f4207342cb87d90c9e0bcc244886d02ce11ec208840f16b215d43de887d0ce22b5223dc485091a0a6430682c9108220443ab82570b9e09fc28385050176228c1a480b308350bce2cb87d9039a0a643d0864f05920bcc135818b13d611ec2b1c25704f911ee20b82f30166183416488110eae11ec44086810c8e10b428d821d0b4a173c56e871088f71d64175891b0ac50bce14c860d059220443ac89910832107443183f30b9a0fdc1a3827f04fa02e423d88810bf6224c57a864d05e511ee323842d12f907363d0847b0f02057c5b08329039a2bd442780f688f71abc327831d0eb211ec4408563944621f223dc6510182181c2fb88570f02158c64b847b0f7919463c08b650d89158e43a856316ca194a327c64f0ca21d6434f891b0f411a7e190826b0d9e1b3442b8651033a06840ca87bd0e3a1a7c0b388bd10da0304368c60d17bd1a7e03b80710d3e05ca367c65102be1e82366ca150bee1b164778bcf0e39066e2b1887504d622f40cd46af90da1a7e338887c8ca7066c1354651863e193e127887c8b6319bc43e45978b2e16c40608a728c2b0ca419182e700f116c630685b1033a068c3de8875058a24122d8c9b10b2d166e16289068b2f1fc42cb80c10ac60c0442b80330f02166c43685b108a620ac1a08c970f7a17e616385f38aea2c722d8c30110ae1fc40198781054216c42cd886d04c22e4402886af0f41165e3f8830110ae00cc2cb87808b8715fc43e45bf8b1a21f22d8c7f10b7e22042cd886d0fe21e045088207089e19122cdc7f10b36137406585b08b3722043f8859b0f0216fe01985b08b371e84150859b04d516c618088568b370cf40ca81a10e39165e150826104da22f45c381950e3911961538267037a2b0c5c8433d854e033c1348c551721017642088110eae017443e866110fd044e4208811014b183416182cb04ae0a5c13f82b9023618ac31680a508ca0cf2016c26b04ee00b41568780805b21fc3f880e30066215c5ae85970962177c2f285e904ca2ee454b87ff0e3a0d4c016836b022e044c08c813b09ea10fc22c459784c606545ae40fb85320d7c07d458b961e14822c1cb4100b22b34375413b88ee04ea014cb83084a001c01443fb87fa0fec4548b95180d15a61328ab2899717444d7434f86a60d3c5fc441f874a0054005801306660cdc20f44af85be2082254c6131559128632b82250ad112662468416892b18342e74491896e2ce21a1c0b3068511c62d3853481f7030c3718afd182610ca014c02901f510b6304893e87d3181c4dc864710760c2a1f1c6bb0efd0e76317848b0dd50266030874101320462148c4b10c6d028e2fe86570bca0e7414840a181d203ac00d80b7014602842e743d784c212421e6c4230bd204d207dcbb101f50f2601e8c74878f152c3ae43b191ba1eea1c4c6190c710da62fb86f686bb113421141f3822a04640f9802b14690cbe097810e829f053c3fa82c50f550c5e5ad8b410f750c26130829f17650c062fb893685eb1fd43d587ef04b30b14109c575113d07ce2038405021d078630682b702360c2c315821303e622520eec44f01fd05ee0b58157009d0406130829d0511015602a81e102021ea40ee817a83c3053c02a81e105ea199c3df420f8bee231a02fc3cf041e169a02ac05500be1f7412c887080bf015402f87a9020205ee3ea8b3b046208cc3e6872d0f8e2bac0bd42f5836e1ee202fc05500be1ee412cc14f036f0b2c459405f858e078202ac05f0fba1f0402582fd01c601540a7886701861d7c42482f502821e9425282cb06161b8c4cd8283111a08c412c84b7121613e4361844d0d3e06da17ac86701861d7c40c8849062603ac074830d110608cc118801b05920b5434486990b2e2b741b7828106d206bc4af887f06be06c421883fd0d050ace196832f0861017e025805f029e0acc3df81e10fb50ace15987a90f6e0b4e12b82cb0f650ace26e80330c1a07843e387cd0fa6153c3e58b410c5a18ac2ba85790fae1bb429f842d06be1f620f0c60d04ae0b2c45c41b985a608c4586405f85fa038c02ac44109a2100c47385fb178a17dc4638055092a187c4978655114a04f4115807c80ab1104268840311ce017c27b813100a90606429866710b105ee5318938809700cc42d87b5058e183431588590a96012a0b8c2c7029624a411986d1116504de50a80cc8227))))) (q (q (q (ReplayFast.packedGroup 6 0x1eca083c0310cd600f43a6806d00ea01cc03288d30bee07ac007816d172e03ec1ae873e81d30f240f5403d80da01d4039806511a600c40f58041007a100c2208bc5086e17ec25b83c880cb00c40f58041007a01943a680e900661c8c2248437096e13441e440e980ca00c40078005001a1ccc38d8167020e18f40f5827700ea01cc17d80e8820f059c3a68041001e001401e800d0e1213442fd866b020e2d8c21f85e90bc60b3c3ae40e98eba19c425a4065801e003400280650e6e00cc3918031007600f438d8161042901960188005001a003c38d80e900ca059c24181eb001e2e5c38684b70856103401882230eb901960078005001a1c6c0748b9708fe27bc3ae80650a9e1cfa032c1eb16560d041ee8758806307ac13b80651112003c002800d0e6e0ac40a080310e560b2c61a4031992e00c2158c031007600f410ac2ad01ed03a60af803b007a0aac07b40e58a8a1042032c005001a003c018803b007a0aac158403180ca0f0c0184065842a0f1c17c807300da05dc2fb80e90e9a00c422181eb001e2e5c14c8005001a1ebc072871b023226cc1de8ad103520192072c00f001a001439b8403172e07ac020803d08fe139425b843f0bf61d9416b88b301ca12c438d42f980e601b41e38177001e003400282f90bee03a43a68403042a1ebc020803d097e11fc2728273096e27d225fc00f000a0034039888f0e350f1e17c8215136212fc2fb80e90e9a00c4221840300e6010401f803d0316162421f84d90eba26cc19d83c70eb216b429f853d0a021d521e3c18b11aa0f1a2c4c18b001a176c2ff802d034603343aa895b0ad615d431c8760897f003c002800d0f5e17dc074874d0806010401e847f09ca12dc21f85df0b550be60078005001a0be424e871a85f30e5c17c43c783461d5217cc0050bee03a43a68031088626cc1e38358842b0be40a0800f172e001400687af02961ccc38d803108b603a410a874c85f3003c5cb8005001a1ebc0a58733007e00ec00682a905f207542a78ba88787243422d42f9849e1d7210ac5f7080601b4020803f0076001401e800d11c20aa45a2826f027627d2074c0310856243422c408992b6009c28f4031930a00c43a68005001a003c3d7822b172e0be4020803d086e12dc272871b02961ccc0a08073011217ec21d85e90bae16aa044c95109b211b408a403185f207ac007822b172e0a64002800d0f5e1ce43a1803101860f0c0a580c701d203ac274801b011212fc1418a950622085434c44bf859607aa1e1c3c30e650f7629f87548787003c0f58005001a1ebc1e18ac70ec90f0e036807500e60f0c469800f05f2001400683dd0ec2183431682c517c61bf2208c35f00590f762fb88c511860e9425684108787003c1158b97000a00343d7800f000a00340f582990e1a12fc38480330e660f0c1ee8a190b0f177c2e885aa87bb095c0f543c380661ccc0f5800f000a003438684bf0e1219a43ae43a58cca2a5a17cc1eb001e08ac5cb8299000a00343d7847f05f21d341ee89850b0e0e942ee84230785161e3a6855b03d50e960078005001a1ebc1158b9703d60be43a683dd08fe0e9447583c38e4e00cc244870d0e661d8425f8a970cca1c221d2c00f000a00343d783dd08fe01b42c48597081e046431c83c3074a161c0324597801e001400687af03d608ac5cb847f05f21d34061807309ae162416483dd00ea01b43b084890b2e1c6c469873708420b5c38486590cbe19e42d48119077a0e922c4c1eb001e08ac5cb829905f201cc26b82c9000a00343a680c300da05dc4a285888b2f11fc03a807300da003c002800d0912234c21183f3085e12fc2c4c7090b121d721eec07500e601b41ee85f711a51626334865887bb12242f8876085f3010401e82f90ba2175c21d42f988fe003c002800d0f5e1624393803309121ccc3b082f9178a176c1ee4589808200f421b84b703d622fc2fd83c9839a1d9217cc073008200f42ee85e310860bce332863484570ab41e441eb8e5e01d411585fd00e607ac17c829f174d07ae397822b0bfa1d94309803d007e07ac14382c90eba103c301874d12421d4412782f2890719c43ae4411874a15fc3ae440f801e0014006871a87bb18d4337875c856303dc0af871a84571cbc03a807300da00fc0078005007a00345508adf17022e5c14e873700660c04469408d806602320f5c2a30e5d066e11585b88223015c06b811111ee055a089c15701e623da088c44b13b5032e24d80bc81830a8c1278669142617f4373815716da2e4202ec57517c9010e244862e805b066c3f885970fb2044c43f80c1005a15ac021887d00ba215c06581eb1101017643e819b0fe221b42b585970fb2044c060887f052e0b2c12b88110eae01740378881009e184c56d87810976130c0a5827d0c8e08742aa86d307ba0ecc274406f8cc2243a02ec19b0fe2165c3ec811310fe12c43d0404390fa066c3f880430066120c42b404383361fc42cb87d9022621fc016856b0182010c2088874808719b43c0805d0086215a02ec8a1089e200c20740438a3219b42cb819b0fe210340218881130a243c08882b107ea218a016c19b0fe2165c3ec811310fe00b4436805d10ae00cc2c480431102198c03787a0856311fc20b834105611626016886d03361fc42cb87d90226030443f887d082319b420844838336) (q (ReplayFast.packedGroup 6 0x12b421341c5945a004c00a800b009d02b63b480330f5502762688449086901d604e80750552165a03ac075013b0ba4056407587ae02b41e583f50856122415482610bfa24d45be8101037a02e40d78c39129e0acc4d08417096e12e40128a7304d6174c0d081c50cbe0c7c2ce8075028214d42a9833709d2142c04e83a91145165e334824f06410f5e0568597055221941eb85388b2f0aa412789cc8b13056c03e458787da05bc01a40f181e209c22a8c1a316fd0a56251863482e30a540b8411f85be236a08ec11f023900de01b8c2c84830abc120453d855e14f21e3c169078d001615180048a8f188c53343cf889a0f3a10ac669042905ee038817a8a8b11445ed44dd89462da222ac4dd08a9116e26e845a82e713740b9417589ba05d20bbc4dd02ed116626e84588a27137433b44fd89ba19e21f8c4dd07e1136626e84d889af137426b403589fa00d227dc4fb006913e627c803489ef13dc01a44ff89fe00d20b5c16b006905be0b7803482ab055401a415982b200d20adc15b0069125e24b803482db05b401a44ef89de00d2220c441006913d627a80348893112401a4447888e00d2229c453006913c6278803489e713cc01a43ef87de00d21f6c3ed00690fae1f5803489db13b401a44eb89d600d2269c4d30069133e267803489a3134401a43e787ce00d2253c4a700690f961f280348a23199c01a44a5894a00d20b0c161006905960b28034895712ac01a450f8ce200d2227c44f0069128e25180348a0319b401a44b58cd600d20b3c167006911362268034879f178c30d84b48797211401d83cb0a0620f42a5884487970f2c1e78532873b2d6c1ce42a58c861392032c0650bd5090e33482a4846f090c11b807c890709a41c9c0cf132509060ab81bf12e223da0eec241115500d60ee803517c61fb201ac0350efa325c0ee409984d20e4a01ac1dd033a0bf4071803310a61e740ee886f048a07745ae851300c2026456c820b0aca00d20eec50f03ba1fb43dc82c70906084c435444384c22f2a0eecc0d0a1e1ee428885f510d615d4280885310de07742214511855226c4288826e8a030aa4280454384c606544c5453f886a196c01e806c892b095c24a453d82d214ba25fc18b097d0e7e28f850300750a961cf832102d20b3a02cc60704ae0b1416f894512ae2b3402c8aa282230a94088452b843e169a289c26304ca1eba0d6c2a104c206b2287c50f055a144a287c77d0a7a0a7c3ea853f10be21bc29587ed0066214c438850f01860a6c16b86e312c60a0c298803a8a7f14fc3ce450f94e218ec43788710be221cc5388b7b0c660efc24d850e8a7f14ac3f6877d0066214c201853d053e1f54437829b10e217c4258892316f6109c2a5887306762b4443582d70232050418683110a7e1794585453f90e21fb43be803310a617c45ae820303161ee40fe85268a7b14ac3f6877d00661404429452b8552144e52388708a23099462e4501942a263225fc95b007512d62f78b67084512be0ab80fc8907152c43744438a9e209a129c2af049e094c19082e502ad10be17c832681830ba40604253854a0c8c194825305f10c6e157831b00f210460698286881f034c03e43dd818625121e4c56b1386003c4414221808a26a204bc323044204c404b807c878f093432e4005800a1852088c0050221044e002811281830014060417b800a05ea1a7c005069d054600281508787001425743bd800a144a1d8c00510250eb600287e283d700140f54157800a055a1d0c00514a10e7e0028a22872b00144f24377800a2e121b6c00513690dae002891a838700140e1423d800a08f21aec00514d90d5600289188673001419c4351800a0e7a19bc00507410cce002833685f700141ca42f9800a23ca179c00511b10b3e0028892856300144254239800a08e211fc005047d01f6002807c80f3001403c428f8bca013c4c58736845700143a48aa10bfa29b2027c00505fa05fc3b8863d009e0ce41ca8333073e0e842f882b10e4e081c0468519002e0ddc33685290c6e06a42558a1682ff08ac0bf87908457001401987270bee1f8c23f89a682ff00141d080330e4e05fc3f380330e4e17bc147870882ff0bf40bf80330e4e17bc115417f80661c9c2fb80050f2200cc39387e308fe05fa158c4dd089e2d9c20f428f8c320bcc115c73700661c9c3118223800a0e8460187e28147304405142158b5e0bac32d419b8a56066a107c52b076100b61d6802c83d70a3c01641dd8a562e220e1c1c3005907060e0802c830f151c01641078c0200b2074c543005901d629585b480e714ac2d9406d8b5a00b2032c52b030d0106295836c807f14ac2a8403d8a560daa01dc545005900c62f88632801f17c4461400d890a0d42002c06d00ea01cc03288d300620014391844f0455001600281eb007a0b4c3a64005807a1d340f5800f007600c4036807500e60194469873303ba2e5c0618299000a003401f84b7081e12940b3811504ae251408787b30e12188416485870cd6196201fc03d0e9a07ac007803b006201b403a807300ca234c0ee8b9701860a6421785cd111a0b241f980e90cd617dc020803f081e083c25281670232113408384270b0e1d645688a1d0a220d520eec16d05560772083c0310cd600f43a6806d00ea01cc03288d303d600ec0078107055207741918b970592) (ReplayFast.packedGroup 6 0x81c22784a30d1d149623c850d855617c445e8bc9082a26c223ccac70f4a143414982970f1a14943cc816d087a1e4c5e78478887b114c21e447997c61e2423c871b03ba1e7c2ba854386822c04135452582da113c2fb83b101fe150c0418569009a1c6a286c7a50a1a1494161878c8a4b143456382ab02da1e8c2878ad5058a1e22286c6070f1e26fc4ab83b305be095c4a281cd098a176a276c2af0a91126611d815688df124c272444786ee09ca041c05708a203fa040c0810106139a217c50f02da0c9a1d0c76706ab113c32240ef8bee245407742b78546093c15b850f06410ade28783a081df285452b871a80bb0d5415b87870066217402e829f01dd10762fb844286ab017414f826b0fee0d542fa887b0be2221c0ce82590f850ea6287842e80bb017442e83a9088e1fda1d4c41d07521f7a20ec41d10d20adc3c3805d10ba111c3fb82d30fbd1076443805d10ba111c20e846f14e2152c289446f910e107453888870fbe107402e885d088e1fdc15b878716de052c28984030bee0b2c18683110f4e0b0411784b112461f0c2138ad1033a16da20ec05d10ba1074223c2a901df2854077441d8fee1f7c02e885d083a0ea4443441d97421e9a1d4c81d014901764c4896f00ba1e9c15b878700661fdc154876306aa17c44438775075202cc058826b17c6062c3e185750a4a172424c833087531074474847f0912059c442850f1159017615b878700661fdc15483550be2221c1358be3031601743e143578a1e2b521aac2a912750b6e1af8503068214ec4e28b990a662534094821d12a6017a15cc2db0b150ade4b682b715ca221a15bcae110ba25cc43d8341056e1fdc59a8c970be61f0a15bcae110ba25cc43d8341192e1f0c2ba8be90a4d09b62f88a7c848716945a3423d889e108c01480ff09da2e8a109c981007503660678c5501b201f20eec5f5055a154207dc5ef094618c2064c23d0b81027604e8858806b111c01a409d8a962164032803a806b0fac2688587042a162401a409384c20d5a032c8590192024c3da8855013a23342ba895b031601944d887e881d70b1444f409d80ca1fa41548c6880cb01943e880fb10a20dbc01e88550a06216404987b5052e02743bc81dd10b6233434b821308fe03ac3368633029615ac59e84e8813b215403287d1052e0dbc01e80fb10a2024c3da85030e8e2004071820710ba17ec64e85d7119a0b1c2ba81b90c56147c305833f0c020272075c7790c6619b4349845b029611b457f80ea84270bf431d861b05a2143433841dd8f6a188c5b8805510b9019614f885501261ed40ee87e900ca0376163821280cb03ec428826110b6233406e885d0c76216413686330d2615fc03240dd919a216c0ee87e904c203ec428836f007a215442c82070d2e038c136818b12b615ac319861b01ba116c33840dd8c0611bc31e85e30c3610ec21a867101ba13620eec36d0f3103ee42a850301f6077442e85fd04861fa417482b70201090e07d81dd04c2215404987b5053e090a15bc1af1331090e42e85fd06be0dbc2818747173206bc146828901720b241798533058231cc218807f043a17342e282b9056e04940ed805e83bb03ec42a885901261ed40ee87e916e2216c34b829f18c213720eec0fb053a318442c83550752077207dc85501261ed43e880fb10ba090c3bc859b193d090e1af836f0532030c3718afd0c8631ca07dc8550fa2024c3da87470d1206c407d877904861fa40628c9e8bc3063c1a28522818b0d7c28182c70aea147c3158b5b0b8a182c2f080c50861090e1568859049e090a344cb9910a90fee28183fb163e1dda33ec2ed059e01e40b7832887430be40b7800482b70aa40ad41dd853a056e190832302b601e2049c8590126216c46683a10ad618cc31b861b0c3a1a7c3fd409397c21f4442c8801012602943f4409383ba09240ce83a10ad6024c1548ad487430e8442d860d17c619f2049c211041a024c099868887430e842f886330c6e186c30e87fb10b21a7e12281f087430e8442d858f10b10e861d088588cfb22643f443a18d3e2174122860d0c561e6433e82a907411a7e4ab8be30cf908e611c85c08d33056c0b7807c8d2f216c54b885b0c3a18dc349c58d19011a3614d88b28cdb21644a386330c6a0efc2bf866c8cef29bc33b43cb820e0f2a279c3ef006910be1f784f3085d1a26112807c8d0f17ec26886588cfb0b0c3f44679876615542bd467789ba18d2338c497094e0712336c4970ff510a62fb82ab184e03fc60f84288cd70d2c36e850a874b18641d24667939e18ca1e5c0cf15bd0e761e5839c80b30f2c02c40a5879602921fdc3cb07f5160e1e5858283c30f2c0f0447d879611f20b8c3cb02e1198e1e588a28ca70f2c34b410987960422328c3cb1631193e1e589328c9b0f2c44a461587962bea300c3cb16e90cc61e583308bff0f2c41945eb87962c8a2f0c3cb172917761e586928bb70f2c55145c3879622a22dfc3cb159d16e61e58a488b6b0f2c46445b3879622722bdc3cb0af516c61e586ec8b5b0f2c33e45ab87961a1a2d2c3cb0ddd165e1e586f08b270f2c346455387961a62035c3cb00d5142e1e586ea87af0f2c34443b987962672024c3cb00910a3e0d1828e875305bc17c428f8bc217b414785930a520ee452c428f92ea187430d85ed00260054005828e8567))) (q (ReplayFast.packedGroup 6 0x15b44fc407582260a8c03a40b9891a29aa03ac0fd022602e43e182e9032e1f040bd87bf049e01d401d40b981ee02e4135817b019a036c61740f784c2044c083863d11ea05ec206828b051a0b9c0cf87b70012070422d803d01ed067e47a87b118c20702083c8f50f62041c3018c610f6d065e2f88a7281fb044c15b87be80a7114c02980fe812f025c190407584c209dc03a8b7d01f9064e2208b02830b14cc29b821d0369060e1d9851e8227044c0bdc3010f6905d60e083ca82d3178c30d861d069e0acc51040cb8c321efc3308b7b019618ca0abc5110d0d04fe2288644822723d43d880ad04c21eac0898033081a172c1034113815a0044394811305b6324a089c0ad04c2172c3dd4111880e0332086c61b13cd03f62878699064d03de21d843708ea136206cc17b02e9025615082610129035e2fb85f5040d034e0b5852e80e7169459b4067856a171c15d40118022035c30180d30896019c01e81c115bd019e0088067013209a415388fd037e01ca033c0990022035c30180d9087e04fc06082a711fe019c1a884d90e36315417940678022035c15380f7176e019a07bc01101ae180c0df8ade80cf004406984450f32019c0608261008231043d240d9802217a42eb840b0c060a9c06b88ff0bc62e1c1ae40d3854e004453a801101ae0a9c55d892681830264008860301ae0a9c22480c1124e09d40df81c101a6211c03e8285027e00f450440d380a205ac07e40c18022112406b82a71575026603d801080e70a9c06b840b01b202bc542813908ee0432033c00900ce28f42f88be1029d019e16182c117ba2f843e040418be22e1a008c011192e1eda008c8650a9e209401d801110c201044288bb50316019a020c2a7018217f4008886110ca00ec2a780730132034c020871e81a70a9c06085fd0132319401f4073904a071c033841d10a1019e4c085750a2e110a008c0c10bfa0a9c039801104ce06f40cb8067173e2192039c07303ba1c7a060c0090fd621a41308c9718f623c43db886116e2219a033c04d00a2019c38f402b805600243f288bb01c6034c10380c11061034e01582a71429030619e879280e717d4184406784ce2e42020c5f7061100fe133846504a22e42015c891177500260e9800901ae03da004c0090056073c06782a701a603fc0af803f034a1c6a01fc02b054e03fc0af80670226073c05c81c301a6062c01f854f0182064c3cd403f805614f415380ff02be050420780d3039e033c00483bd00ce044c0e1804102d2044403c803f070a0f641f8839707320bec0cf807309ae199427484890f4901ce172807303d208b2004c1130056070c0208169054e044403c8067081a034c0048183030a065c0ab854f081e14f41728b7d045a01cc1cc835b07e20e120abc0d3032e060c0158169054e044403c81c3007e07242dd80ff02ae0c7411641c981a6065c0e18253007d064e0c98c61130d064e33a8830822700ac153816d01fd00ae08984990055044e033840d0326034c0cb811302d20a9c0888079038600fc229831f05920ba412088648057044c0b482a7022201e4033840d0386034c0e485b7034a00ac1c1845507de00fa0e4c71f02d2019c0e181cb017227141af81c883971c7c153828705920ba43848a41056e005a015c02b1015064e15b854f08a905a60e380d282230b9c20840678386034c15381c700ce04442a7804103260db42288b5702d20e140e5853d05f20fc417d83b5099625aa0e5c1c3022201042288385054e2d5c0b683ed07ca0be40e584f1099625ac144833706a2176420f41cf854e0c6a0b4c2a716ae153406981c7039e0cec1de8183075205a4174838682d304440e180d303160f1c0b4815705f208b42ce88d510f621843098ad6878f0a9c04143a9854e17121b6c8d100cd064e020802f10b211442a285c50a7a0e141da83f080cf034c0e381cf03860a9c26d84af0ace019c0d2802b007e03dc06080d710ba2144630816d085e03fc17c83a90cb9019e06981c7039e070c1538727030a064c0cb8275007e2144060885d18c205b4217850f05f20db41f78067078d159e0e182a704d2033c47e893510a2217463082b710b112be24c85c90bda12bc38480c1002d135e2fe82e901820a9c2b3832709ae05b22f6c499038600f45aa84db01a6319415385c518de070a2e4c1a101a517160b6844f01fd136e0698499095e068437c44af832a034a24cc0cf01ed0f06520844e863723dc25740f7854e23dc0ab80f683a7074c069406780ce0f0426d428580ae114c07e424194822212069c0d3000a126412041cb854e0c9c5a9807883930cdc1a882fb0df2153c4eb40d3863606fc0e482a701a601e40ab8285063d07260e4831b037e055c15381ca881f055c153853d081e03e218dc2a7063609040ea80510b6f0be418f41c98392044c153831f05f201444ef41c983920c6a236c46d09ad07ae1af89990b9210c20e1c03b054e041c0e081eb04c2070c1468051019e2ea40ea458b894617bc31c45898a6e061a2c3c5510fb505660b5815900f9154640a80a48667101c19942958bde0a5227dc5ef0bda081a22bc4fb09f20fac22b411585560c8c1948115027208fa27fc44d07d613fa26dc39707ce13ec09f84da88f311e43b3854985320f72292c5010f4511e656380e308f217c4292878d055a2f1c13581a3082a) (q (ReplayFast.packedGroup 6 0x20622f84e680430b04010406782560b542738371030900d60a3814d0aa50086023832b067e031c1a085030072040c2b785030072011c1958341067e031c081855f0b3e00dc1a2895b031a020434a86db09262e6c0108035028e019c2724035973600e4195867f0b3e164c1eb870b0d86133427284e3060e0c0c1b8818515ba2a540548034810300e43608703024a13342a98081046605341ef8085012104960a3810d030a0dc4273806782560494033410d852e2ba2081c5a50b56040c38887010466169c2498c310b69031e0f685190aea2dc4163847b062e090a01bc047067e0cac281803906be2e6429989bb043a00dc2ba8601058e256c1ce818d0d86061201bc5030072011c1958341067e0d7c29989bb173208740d2856f12b606341a2810d033e00dc26080c70db619fc24983fd173600d412d806a818f08743608553036a2e6c0a6829709260c4437f8279030e1a0a01bc35f0eee10cc1fe867f006e0a5c063827b18fa154a0d2c5a50b56165c38887010bfe169c24982a51725067e0fe81f912b504365cc850306be14cc10e89bb008e0d1419f8341065600e40868233033e05e44ad856f0b56165c58f87010bfe11ba0cfc35f0a6608744dd803900d60a5c06386150aa619fc56e818787fa00d2035c35f0a66087401c8185006e1b1c1fe806b02f710c40948776821b2e64281835f0a6608744dd8047068a0cfc1a0832b0072040c2b7855f12b608140c6810d006e0ff401a80a70861043614b80c7125205342ee41038b4a16ac2cb87110e0217fc2d38493061e2e6c32840478a0600e4291851f0316063c0c681fb040215d42b78577021a040c0a580470b4a19fc1ff8169026e0d7c4dd41698902105a09bc16902f61dac09b829712c105ee0bd87cf0f1505ee64f817b0f9e1f720bdcc1d0f9e1f4a023c14b029a051c01c86910aa6308c023835f06fe138408a830b05260a5c091812d02d300440a2c41d0ef104de3c187850ef21e1c3b38661174104b65e987dc8247105c1fc83f70cc5045610f821a8207140c28f856f0a4608040fd818d061e24a408186c10e220b4416681b508e1040e28185230a3e08040c7818d021a15dc2b781f70072169433f861704be040c15e4099869a02643ee410d8aea15ac281832d0656205440c852306f207ec10085f1021a11fc270806f061e043e168805c821b140c1958523031615d440c856b153e1e3c40084b114b1038622083c281b717bc2f1861b0c3a0d3c213400d884e003421040bd884e1ffc203837716b9001e05e8006801b100c22c40078f82001c3d5800d0f6a0aa409b89b0817b001c3d580bd0cde1efa012c14505c6009205fc5db128902f63c485f1017e127c2598a210c3602f431940bf8c6e043454b40ad880e100c07040838bee2be2022c3a3017900d62ae8ac8804b02fc09184c30259007e1a58025003e03b2003c007006a1f0200ec2ad0105001e3c480ad13ee00743b484b1000e036c3db4007896217bc49184030f62109c0228ad107320e8c08c811706b204bc003810e803b12c4206801c822700cc6508abf07ae1a9c3568c85082e1064012809f0169041e019820681fb140414a40cd8bc60f3c1478a5e815b0bf43da8bdd0159007600e87b108a203342fb80fd04e503363da85f7019a1f0425888c502d218e4210842307760d4c2038a2f065e07ca066c7b50c1a188c2fb80cd080e0994211871708fe053c31640fd934a098c13283530df903de2018441084501d6213880f0d7e09ca022c0750f5200743b4829913ee1eec206836f0f5a1ca412b8ab701b61edc20180f70f86184c4f18945095207341e180bb088201141a2833f0802167c6494045843a254c1ed837f06f2011429886a081ef17bc1c48b7b0b31036e03a87a90532030c16989450f860e943d540cb8bb22bba00ec7bf01b61edc03a87a9003a17bc06587c3158e113c28088c5017a18da00ec5f701fa1eec3e080db0f6e01d43d487ad0e5203dc01d850317320d7c15681b3036214cc1d884270676148c28f837b129a254c2b9801d07f503de2fb836f01ed03f61568aca81ef113c1e640db888a100c5dc40d38c12182c285400d801a1eac01ac0750f521eb4052400d93ee1eec154800d00ea1ea43df826b0316095c306803b0a06083c20985ce801b003412587bf081a00d43e180d30f5602b401988b1040d034e069850f049e2f62069c1670f1100d603a87a9006a1edc1fa80db01a61a640b682150ed212dc37440d3806a1edc288840d00ea1ea40698769132211fc10b845681a7036c1278511055e0c9c16780d308a603da06dc511001a02b45af847f0f12058406d40358a2200342688035015a11245af847f09f205843c440358a2200d407bc7b1001a0c642a587ba81b71e243df80750f521eb405281150f5502e60b0850f0229003606d87bf0a9e03f420680f7001a1eb405c857b0a32081c3d58769055e237c3df8b8d1256143c0b6832881fb03f424487ad0e52003405c892b13422644285857b06820d2428d83f90dc21ec434183610b1201d43d481b1030d03f607e8625133d03f63d687c3001a02e42bd80f70ed203f403a87a904ae1efc28887ad01d2140c05287ab006a173c1fa87b681fb146403a87a90f5a2e344bd80a503162d843d540f781b600343df80b90f5a15ec01d80e3015a153c5f587b081b7) (ReplayFast.packedGroup 6 0x216403581350157166c442406b8c1a1aca00bc8150eb6325c00381a5002e02ac3ed829700d502ae0d28c97000e0b1c13581a3175221dc19e89071109005e0d28623002e113c42c8551112e1f6c442833d0a710136327812b00e5005e00b8a0f10ed005e00b816101fe014402680f9192e09ac5a280ab1751005e00b808190b206041354017810203fc0268057105a0d0464b8007002e12242ba8b1a802f220c2f888ef117a005a040c40d0a3220543ad815f02a21fcc0838885192e001c0c387db052e02040d2c8830be2062645e8538830f09845be4181942a2ea20bec5150376079c0c4417b8cbe195416784fc82af082c00341478bee0f4c5898b9d075905160b682ab06ae001a09ac4b5026904de3b38a1f0f0619bc1c840c5818a1db209ac67d02b504b63c18501098e12ac3b3410f84ae0b2c14b82c3061a1f3c04581e082070d7c4cb40e18352001a06bc347138e1682062c6b9018a035c3c284fb01c20b4435d81030ece12c4520830d0ef60504201892314be0462081c0d70f0a13ec14b89370ed5038616080e081f715fc2c681c481c3035c3c284fb018a1ae431e82fd000e1d9c2588a790a260a446108a9681af0b0c06b8607018a1c843b78b250c5a255c0708ae30606137c32440e189160c2c189814d09be19442aa8b8a81af0a5c3b580d705860e9c0708006818b03ec00380c502060a4c14b876b01ae067451f40c5818a0b0c3c24103818a1e1430387210ede03f4168864f0c9103f63038b7705b20fa207dc0c50f0a0b1c070c90707c5031e3e7825704660782062c0c7143e03142c68782818b1ae425180c50c6d031e3c180fd0d7103162808782818328dc00340b988fe02e43cf40bf889205b42018428815302a42458ac481530b1416f82570c1a0a640758b25017d029e00a800b00260cd2051c0330efd02663bd803310a1024616187fc80b70244253805a81232a342558796810b0fac28884f681030b1c02185790ae22c9430a406b858e2c940dc8601091608d2034c25705be252a033c0b1091a0cc2032c249000d017e4778a151879015620180e08097140c2f085030a460d7c4a68b9906be140c299821d031a00041af8503007214cc28f837912a615dc2e1817b0ca5011e28180470bc22e641898233009606340fd882900d5012e189822f061a011c0258055173206bc281835f0a66000417e895b0dca23542b5833b00be01942888501110e1f741ba806680bf011c02580550bee000402f87db09460a7c37b4065859216741af85c107ce01943ee837501460174033c6431899019607d861b0c3a071431d405f808e012c02a85030bc22e6401c805f062608cc44188150aea25940c680c500d5017e000829705361f6c1aa878280ab000402a885d0302027202ac0010a32241c42c885b0a020192025c5030072103404682da808f0004281804b081a0d04019808d007217845da8a5313020634189830f125215ac2ba856f0aee0b24023809902462614538847f0be218c2025c00106de017c186806700962194428805505a221a202ac2c9000207b42888069010217f414a805510cd020628885030cb2195c267859d0b522ff429a81af0102163407d408183da219c02a8261071901a630c825910cd012e164800106de00f40f6810f0bf6134403488590096144430c868680d3110445b4067807a019c03482c90102021416587d2810b11242fd84d1116e10d442c85e302ad020604082d10fbd020616b805c80d30b243b587790ef601a43c182d708061e1c2fd84d10a2214fa033c0c10ef21dec0348403053e0984559405f807a146414982970536019c02f80c100d31de4220877a80cf1dac3e987d1080611142fb813506fa08f202fc2930182051406087790ef60d9c2018568808f1f1c060876e806f15bc2bb85a48043140c01c83d70d86164c38585b50ade256c0c681b5173214d42cf84cc8003011c19d8341006e00041188503022a00840a58069068a0cac01c82590206017c008803503660a0c13e80a715ba15f202fc7850ef21d9c25885ef017900d63b582ad02590086188830f058e040a000c037008e0cfc1a0832b0676140c01c80210a6614d41b8837300021b0401a84e90102017c24981030e0216ac2b7895b031a06d4042819f03fe02a404880670aa5021601a892915d208cc2a9405f8aea0b1c4b28601031a06d2000c0470a060084299837306e214d401b8345067e0d04195833b0072017c00086c30d9202142e7817d0cfe029c06385970102051c0a683d68103020427440c78a0615bc2b0895b03ea07bc0c58b41026e040c59840858a06031c2d2856f03b61582000c5030072011c1958341067e00dc010853306e2017c29a8345010a173c06385a50d3615bc2b0800112b607d40f781b503162d0409b814b1251017e36d805f0b4a1824307849309d2138c0a385ff13c1031e233846109c502160be8add0369017e234846309c50086023832b067e031c01b83410676140c01c8021071e040c0428147029a017c092c4bb0c222952042c047010a0c440cf830c82070a4c14b829b025a00443c287790ece12c41b440a985820c3a042c085071e140c01c80a90d86040c02f86430c820b5c27284e708c20dc42e78a3902fa0612081c503097a019c27284e708c611841b885cf02fa28e2054c7130b72169a042cb9b07be)))) (q (q (ReplayFast.packedGroup 6 0x12433f8bcd01d9017e01f878d03ca27fc3cf801900821e9c0008793010e024c3b3814b0f322dc43d285ef06220b5c104805e803f1e340498767029600644ff879f03ca00043c98087007e15dc04f801f11aa08040fd8312813f27fc3cf80190ade15dc3c680410f4e1e3c36c81250b59024e4ff879f03ca1e3400c803f00021e4c3cc804108a20ab400e805716a20362020c01913fe1e7c0f2878d0082000448e4041808200644ff879f0f1a00fc3cc80530f4a17bc30c867680a70b1c4e5404188fe0104029809308fe00644ff879f03ca140c3c6803f0f321e3c39285f70a42147c044818d06760ebc04781930b62123c1b7879b0dfe2bcc57b86c30d0606142ae83fd1581024e00c89ff0f3e0794281878d007e1e3c00085210a3e063c047c3af069619ac36e86ff09260b1c5a0405380a61e8a043c03f0f320a6c14b8767027e1e2a020c7a308c6117423f80190f1a014c02087a5058e18aa020c6610081014e00c89ff0f3e00fc3cc856b0aea1e942f7806e808300fc3cc85ef121e15fc0474019807e1e642fb804100321e943c6878f014901060df878a8033316c00c803f09ba149431b401980a61e340208767029600fc3cc85f70392024c0f289ff0f3e140c3c787250f16070c12b82cb04ca09fc188827d0e3602ec5a781b100320ee433d89550d4602dc076405380a608643d240538f1a0b0c0294041807e1e642fb804080a72c9401f87990bee27fc3cf81e5120611fc043876700a6062c0888b1711a9014e01f87990bee1e343c7839b00a5021e3c78903091627fc3cf878d01262d6c2cb86b7113e189406986a7007e1e640f285030e4a052c4598b3b01420454093864d010e018c076809f083a041449e878a812700fc3cc82970f160236031841c810b0ebc2d8407b92ae181c32389b908be19e2039c2970f1600fc3cc829b074101461f381d2807f00fc0f2404180c6010201fc0c10f1a00cc3b380510f4a00fc16080630be201061568b7f039e252201fc04101821e34165803e808303043c6803f052e0c34185856301821e34020814d0f4600fc0868725036619342a7854b0f26294c3cf40418f4601042b580c10f1a103404687a700a21e9401987670afe163453f87971302125c267879308a60212020c0510f4a17c4060878d081a02343d38a6f130a18ca01fc78b01821e3401987670542103404687a70bfa00fc0ca8483082900fe060878d00661d9c3c58261081a02343d380510f4a010415085f1130a2dfc115803f0f450146060878d00a2226a029c0a50f150146060878d00661d9c2a3890302661214246848901821e34206808d0f4e00cc3b3878f00f60a4c14b878b0022018c0c3809302b201f40e5805103aa06bc0298793133214ec0f58509025201ca03dc78f08fa03043c68625090a12342b580330ece2af403d82550b9a097412b878b054202d408d841b004623543cf85f501c209c208dc01906760d243cf85f501c214a45bf8a93067102d63b382a1090a12342b5878f0e4a198c342856d0d521e7c05a85f501c206b420d8b7f07161c6a03dc0c10f1a00cc3b3878f0236173c2df83f505920b2c3cd807b0f15016614c8058818303043d2806b01d604ce2ba8a00818327fc3d1866f049e030415181730266003c31b83210c36066c4ec41738f4616344ec813381821e8c337879f04da2a5c0c5847f13f62572060c7a30cde030454b86370b1a2762060c79f0f4603042b583e08183003c3d1850d049e19bc31182a90be22f64190863313e604cc30e861b02e6016a003c0ff0be218cc30d861d0c76179406081a9038a020400341a9855206a2069c5eb177a034a0cdc19b140d07863b980331045005600a81e083d3095c55f82dc83cf1f143e880330ed5028e051885481670d24059897a83c71ffc21381dd8392077413941e18026002c0bfc17f0ee1077605583328147028c3f7400783e2001a0e9c239000d03be0778006835706ac00341cf94ae001a0e5c237000d053e0f6814e8393245c00341c783da0bd20e1c203000d07065f08006837f0e9c00341bd992e001a0ddcad9000d06d62c0800683532c2400341a79696001a0d2cad5000d068e47c8006833b1cec003418983c6001a0c0c585000d0186030800682f722d400341518b2a001a0a3c20d000d04d610880068257164400340ff8b1e001a055c1a7000d0206122800680c7067400340178f46005c3c180630fe600cc040406380c601ae5f1800680c7018c09585f1110617d4055887680c7005c3c180ff10b200cc3f9806b025604d42fa85f11106183403182cf0d6615ac1e48007033a091a031c06b00c6005c3c180ff10b200cc3f9812b0be2220c09a831f0da2237a07fc40d0101018e0318883028203fc3f9836b02ce058c11d8081165e12dc09585d10ba605ec113860d18821acc162856b07aa001a095c06b03110206035808081ff005c3c1875b00662164180810f0fb5018e00b87830c4603fc17e80330536018c46689370fb503fe31e806b0fe6263c1b582eb072901ae15482930eb61fcc14f87db00c6043c4414063802e1e0c3f9803310b212c4035814b0596018c61a800680c71fcc00b8783006621642fb819d1556051c3a08063025e05da035c0170f0600cc42c85f7094a03dc1698864802f0ab40d280170fe6325c5b0800715da2ea443b89c3142a) (q (ReplayFast.packedGroup 6 0xbc0cf85f7013601d414a80710bd2101c2234071884e108c568807080eb17942f180748137067c2c5863712b20334038c4f5019100be013819f0bee0bf403880c5005e18e42f285e312b209bc21380f5037500be013819f0bee0bf401785e3080a18d407d819c805f17dc2138423101e2b441ac80c9005e03d413540718296038c013819f0bee0bf44598311058208bc08380e115a20324007812f02ee01c404d880f01fe0d640ce81a2813718e430d817a8117254c2c9859707b630fc27486a10a5a060a034c5f7033e26aa02ac26314b9013e2fb88ef142a2f3c0274047807e0362016c0270bee0bf40168293069a06bc06f813d07360044227882f0d4a31840ba402d804e17dc1e8802d008e0b5c1858311135a050415687850296026a023c375135a0b44185402d87a220bc43c80270bee015417f82d7005a0c0c02381bf0fb901561e888790ebe009c02a8305011607140e587dd022a04741eb85530d861b2c4f180690952047c0d8855f0702077a0e5c645078200420e2c02710f20f4402a8305028217dc3c288b3013700fc04d842703772b440644055905e20643af830d135a0ab41ba8785022a220c0dd803b00322adc4f184a900aa19342988220837707e411981fd0a4e148434583450a0e0ee413f409b8bee17a4203809a827b0d3422880de805b0b2416b802d0fb9037e17e8645035d029e163862e8027004c05380b5024610d421f8449030a04f400a814d01bd064e05a8123032506ce287824f003e0ca20d7c63f0fe9059e0b4816700f9023e04785410ed9005600a8a2c80b321e440680590efd06b612782af02be0ca20d5c613057e0bdc324405b8fe6016c3fa40e581ca1b8a0d4c03f084105862b2813481cf039c1bd41178ba21764158816100f9040e2ce810300d9003e08b800e82ab0554007416582ca003a0a9c153001d0186030800e82c7058c007415d82ba003a0afc15f001d067e258800e8217042c007419d8c7a144a0cdc63d09b1017632f805c8327195402e41878cb201720c2c65b00b90606269805c82e712d402e416985da01720b3c2eb00b90586177805c82b30bc402e415189aa01720a6c2e900b905262d7805c828716a402e406d80da0172099c66900b904a6330805c824f188402e41258c3e0172091c5fb00b904862fe805c8237186402e4119953e048a03ac5f700e902e624480b8822b0b8463f40d7891a035a086c32b0cd5041e2fb81e282030fdc0b440cd8bde0332077c333177100b6130802c811f0a6c0474027820e009a04bc0270fd1023e14c87c4810f00cc01380e3035605440c0801480f70a741308101012e0a2a020c08700b9009e02080170076005c42a80ef00f6017440081150002009c086885a804f0b1c2ba85f912ca014c5928027011d045600b807b00ba144404e40ef81de30ec3bc411180c609aa077c07b00ba03bc42d8017021b198404e40ef802e027403d805d0a22052c14d82c3061a0b2c0e087d080f701ec077804116e2215203dc07b01dd03f602d801681df03bc160800f119a216c0318b9d002e020407f81bb033a013a077c2d101de1a3417e809d0c7a03bc2ab851281df02744a3885a80f7188c077807b05860b444008747061a03f40a481430c9a2f5a03dc613058618b41688801040e146403d40ef85fa027431e86730536155a076c51100b902d6268805c813f02d404f877e816b1f5c21582990169027e05b824f0a1e027a070c5e903b903662fb842301960772069c5e5136d032608c800e818f127c00740c1893a003a05ac86107ba1f5a02dc50100b6125c30e8a9680df07640ed866280b701bc02e805b0a0202d40e28671045102de3f7810710a9016e02d80b5801e1404255847281430d041a383490b65024e282856f0a41016e04985010c46016c31b409f82da274a049c03b146215ac5f4895a80df140430c8a9700de125c311805a80df186428085a90afe199c2bf85a90a02134c06484d30afe186428084eb07de01bc03e85d50ba21282044c03d087d021e330801680e7095c26487030d621694082855f0e1d019616580c680bf153c00b40498076005a020c54b002d00fe252800e80430584007401f82ce003a00cc7850ab6219a007c7a3001e00643d2866f007e1e642f7801f0c6618d42bf8c02803f00643d2866f007e1e6430d89d9180608a2007c9ff0f3e003c3d3801f120e018c010401f803200fc00f8798804300fc3cc89ff0f3e003c3d385f70c26006431589070ad6019453e81470f16075c034400f93fe1e7c007825900d60062007c019007e1e643d2800f18060e92007c0190afe003a00fc2c5055203ba00cc78d003e01cc3c689ff0f3e01043d3801916e21e9400f87a30a02017c01f87990042192430282948043079402087a7010e168c00f804902821e344ff879f00322dc43d287a30a0200fc26e879909fe1e4c3c784b7024213e4220844f0f361d9c23c804b098a052419f8020810f007c02481410f1a27fc3cf80410f4e00645b887a503ca1e8c280803f09ba1e6427f879300be140c3258af7096e1e6c22084f880bf1e3402082d10f4d01263c6804906261e34160801880931e344ff879f00821e9c00c81e5033e2b8a00fc78d00821e9c00c89ff0f3e0794281878f0e4a00043c9808701261d9c0a5801f0a4202240c6805f033e08c41198ae70aa6) (ReplayFast.packedGroup 6 0x1e140878002808b0114009404d8bee070a009c0fd002500ae0d886628027000c0158005012e004c019805f00420192015c013012e00ac0268123089202d44f482ad0d4a09aa026c02b0856004400180050042019c00b402b800a000c015869d0097219c01ec34100960122015c003000a00f4010802a807b005c156854f00420b1c01988250f961cf43fc86ab01ae06e45668b5b0b0609ac02686e103162c1c372836280430d042fc40138006004c0e08051012d004e002800300b2008403d8449016a005c2a7801301060524036807d007a015a010c05900f6025c05a84490a8e008403884f908fe2fb2041c16b09e501c600b842b0022019e2a787cb0e7a043a02cc097006606f43908099002e00ec16d805880cb005c02cc54f03c10146019805f0e42043c3b5402b802e153c015400381fa001400187f50aea016402887f3097e1072028c07b00b200fc028808f0f8a1db400287f30bee03dc032844d09fe23ac2118421019605540b2840706ee0d4c1a7807d02fa03ba032c7eb01861f940818083030a0b240724059800a000c028876d012e2404398805b068215d43ba8be506322b4c28f818f00cd014647d8051003b008400e4051812e016c001805900a21f9202cc0050aea084c3f9400380b6018c00185f7008e113c220841d04e601c402c80d30eda1fac3e282550bbe13bc03287b28107124401d4045808a005a001c00300f703b400b40038006008e1498110800700143f988df13a2025c0318b490eda1f841a0800300461dd42b5856d0ae616ac0a386b503ae183403d81c10f8901ee12b8ab7057a302408280b10835000e04b834100c62d243b687e10e62008c2b9862713de1fac09180b50eea0edc1a1841701a6061c08480030b9a0704164817904fa079a011c34115a61dd4246802280a30084156843c802701ec22480b50246064c2f18127087206d400980d500a101ee09281430325017e0968784808b00fc01080ed09fe0072011c3410632149c28f8ab90046141c2d686bd032100a63068628803b00fc227805e800b01143f7800510f200741548bd111ca099438a401d800a21e40228bc90fdd001643b80450fde00143bf808302da01ec15580090122218404f85f7003a113c1d88028812301143f780050efe020c0a282c500f6181c2a780bf10aa02e43164083808a1fbc002877f055616f41358095142a020a03dc0050efe01143f781330556057c191832902d208fa002c0450fde0aa40024071808e00fc083844d037501662fb8047007e03842268070800b01143f7800500f601643eb80450fde01ac02287ef17ce020e368885480b301143f7800500b201ee287887680b3001402287ef101a21dc09980a90221001603d811100b220340548083008a1fbc3eb82f902c60012041c0450fde0c84191815300f101ee0888059008a1fbc03d87d70532020c190832301d6054c11f89c28107203416482c50c1a095c0758b2504fe15e42ed407b829a048403d4059808a1fbc02c8083034a21da041c045003e1fba02cc0450fde056c04187d701c6188c02287ef010e059c02c8855142a02544d8408782de2702041c0450fde0adc43b40658592061a022c2fd008a028c2fb808704e6074402282fd014617dc043826e808b021c156890905fa021c1568083016e024403287d701560114067826b012b06840ca8714808b0ab4145809502b20114502811681570ab41388b87032a0e4c38a40838ab209ba032c29701061d4c163806481230ab4445808780161dfc156826304ca2f3c38a4083810617dc03185bd04e6002c3bf408385fa16f405140078252001a02bc4490302320a022c0f302ba211a020c2ad00ae04fc00e854d119e11442fb813110f202b42128083067600b446a818b01e100b61328a2480170984016847f01b2002c02082fd029e0a6c18689a707890106066802c80170bf4019809701c6098c132817f005a179c00580c1010d002e071826304ca05fc01682fd0066025c2f285d90122188c256849b005e002c02280410c650246071826304ca05fc05580df005a098416180d9053600cc1e2809106220184117816102ad037e016847f04c2037c48183c481bf00b420480d985fa00cc04b814b007d00b606c826305fa00cc04b80e304ca05fc501826101be098414d82fd0066025c071826304ca05fc2f485d9084600b450187ff06a6036407a83bd15a20cec08a80fb0bf200bc3ee81b701d903ee14d80fb061a0c4c165822f0fba226c2b58134822b0b0404040f585fa13f4220858700321f7206fc0f510f1036601682fd0066025c071826304ca05fc5018623005e0102016c26305fa00cc04b80e304ca05fc50187ff06a62b442f485d9084609842f285df04aa036406f802d0fba0b2c3d988670192003c220813b025e05dc45281868103020409a856b073d03ee0a080c881eb203405287d681bf183416180df04ca098c17e8033012e1ffc1de80e302fe280c1a98ad1002e02045d2813481bf036417e814f01c6098c132817f0066025c3ff833b0bd217642118a0304c20a6c12a80df0fba0b2c18687b30296110443340df85fa053c14d85f90ea601943eb40d98bb2179431a40cd85fa00cc0cf80968033006416587f48137000401d405f837606a2027c5ef033e18d2017c027005a00bc149804e805f00b402f82d1004e))) (q (ReplayFast.packedGroup 5 0x2b4400780c9025e05040bb807f05be073425489e316420874045400d80760a640008005004a1cc43f08503000e004c0c6818f05be2c840064013800a0004003850305321cc43f080930166004630982df157a278c590802a801b184c12b82df157a251403781aa8013003400487850be219bc09b8a97077e00c40638bee801300340008011055609ac0af8009006a2b1c01d886717a213b4352802d081603445b280af01f2174409c810b0896066c04440118cde06b2006c001005e1fd464d80c4800f121c2bb80288003000400b81330552001c126807902ce054c191400786420ca40b181668007140c4ad851f03160cec18a40018006000400b85f1023604a454b83bf0c66031c2bf80148007000464d80010236188c00380030be20ab40cc805504de09ac45e82c117a609540d083510dae0bec19b82970596088c3fd801702522a5c13f87cf08fe08c40894001800e000c002801700260004006809b0d3900362ba8011001a0dbc00c840d00760b1c2ba86e50c56029c0c7860b0c12122c08685f88033025c0f38489053e0ae2006c0190bee006402985f908fe0cec0064019812e00840f04011858e15d40218097052e0b1c2ba89650c56062c2e3801912ce20a40b840018006004c00b8007000a00cc0008011008200ea008c09b105d000601980050006001c00b8013012e00043ee8011007a306a000cc1b052e20643af82ad01c60d04000804b020210ac2a185770ade00dc30a86df0d2208041b2897b06f6006c6114033800a001c06e8013838e001e0098007002d00a61a38ad28027004c01480330016025a014c029037a1e12014c013000600a40de8063003100a6621809680331dbc20e80a50ed5004e00180050fea004c00c88df002e038c2fb8063009a034c0e4801f0bbe01840d3808102ae04d403b81490312089419d812b00ba041c00a815108d90066001800500c60eac04b88df00c6005c24487310052035c1db842d0ad607040a387c503ae183412b81e9003200fc1fa870d13de12e4050403f8fca095c30687e101d2140c24a83f70b4a165c36f87110d6e0d8408289970a560afa00fc05516d609ca00cc097091210b406b80e30fc21cc41b7834113f625dc1a1845b0eea27bc20b81190a3a16943f583f302f21b7c091828116660d940734013837a1db2001c0170032000c127817300250066001816702e6021c15480028027007c192400381fa004c001805106021f72001c00300260114071829b00a200fc2fb80f700310146022801300060014005840d058e15d4315860b00a62d0441480850bf1002e005804c808b004c022805106021daa028c0450e42) (q (ReplayFast.packedGroup 4 0x1fd2004c40d001200360068015012e2164287809c801b001c011800702220a7c000800d000e005401381bd018a001402d80d70c0e237c03187e103ce006c314856b028e075c0e6801908d62aba00dc00d002a001c0008027037a079c062800500b6035c30387e1090a00662a48ab7128a073425480bb00e5005600b854f003a005c2a7800d002e0064047801b007600040628005000e140c0058014803711040038046802b1f943f587c506be2bdc06180148033001c046400d801a005a00ac4330c861b8a008c00700d50026003806b002212240008017000a009c003801300c600241b7834104d6116c149829f13de1f1420b87eb07e60f0a009c007037900460008027000e01ac00388df002e1fd407f80630be2003e09a8061003d0026000802713a1001e00b8007001a002400b8007000200bc02d800d855206ca003c017001a00140038be90dca00ea006c0070013188c0008005029e241a003c00d000e002442d82a904d6285435240098cde02740cf804f0c6e036c03a4007807600345f48007000a2ed460d4007801a0024000802f032e20dc5f48299000a00042818039000e02cc04988d506560042006c001005e1fd42f88009001a24dc41b400d8002001414c8025158e1fac2f887310fc2038c0068097033e01a405e87e50676) (ReplayFast.packedGroup 2 0x5c2a580090022025c00680070002000c311819f0bde00bc3e4819d01fe18e42f2804c800701240058005002200540008009012e17dc340847f0005002e00080110016004c062400b8022002404b8007001600442b58009012e001c46f85f700c6003a00ac001005e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h29 h44 h56 h58 h59 h60 h64 h74 h84 h90 h93 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4085,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1094,Z2086,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z336 7),Z4161,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1365 u59 59) u155 155),Z2330,Z3321⟩,⟨Z599,Z1609,Z2488,Z3746⟩,⟨(R Z833 u145 145),(R u116 Z1852 116),Z2783,Z3955⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1161 71),(R Z2165 u74 74),(R u121 Z3143 121)⟩,⟨(R u1 Z395 1),(R u90 Z1423 90),Z2366,Z3390⟩,⟨(R u7 Z714 7),(R Z1654 u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3895⟩,⟨(R u90 (R u84 Z904 84) 90),(R u101 Z1899 101),Z2821,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4122,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1219 84),Z2250,Z3226⟩,⟨Z500,(R u29 Z1502 29),Z2389,Z3500⟩,⟨Z758,Z1726,(R u116 (R u84 Z2677 84) 116),Z3918⟩,⟨(R u84 Z952 84),(R u101 Z1940 101),Z2909,Z4015⟩⟩,⟨⟨⟨Z290,Z4141,Z290,Z290⟩,(R u121 (R u90 Z1265 90) 121),(R u37 Z2281 37),Z3292⟩,⟨Z545,Z1571,Z2450,Z3645⟩,⟨Z797,Z1787,(R Z2722 u181 181),Z3936⟩,⟨Z1050,(R Z2034 u56 56),(R u121 Z2939 121),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1121,(R u121 Z2102 121),(R u57 Z3110 57)⟩,⟨(R u7 Z341 7),Z1389,Z2341,Z3325⟩,⟨Z629,(R Z1627 u160 160),(R u57 Z2499 57),Z3756⟩,⟨Z859,(R u37 Z1876 37),Z2790,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4108,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),(R Z2169 u74 74),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z402 1),(R u90 (R u84 Z1431 84) 90),Z2370,Z3417⟩,⟨(R u7 Z723 7),(R Z1658 u94 94),Z2592,Z3901⟩,⟨(R u90 Z908 90),(R u37 Z1906 37),Z2834,Z4000⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4128,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1223,Z2256,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z514,Z1553,Z2404,Z3506⟩,⟨Z775,Z1732,(R u116 Z2685 116),Z3922⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z4037⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4146,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1277 121),(R u37 Z2290 37),Z3299⟩,⟨(R (R Z569 u44 44) u140 140),Z1586,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z801,Z1813,Z2748,Z3941⟩,⟨(R (R Z1074 u69 69) u93 93),Z2053,(R u121 Z2944 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1128 u94 94),Z2124,(R u57 Z3117 57)⟩,⟨(R Z360 u136 136),Z1393,(R Z2353 u14 14),Z3352⟩,⟨Z693,(R (R Z1631 u64 64) u160 160),(R u121 Z2525 121),Z3820⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 (R Z1888 u5 5) 37),Z2795,(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z88,Z4113,Z88,Z88⟩,Z1184,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3205⟩,⟨Z444,(R u29 Z1448 29),Z2374,Z3443⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z2613,Z3909⟩,⟨Z932,(R u37 Z1911 37),Z2843,Z4005⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4132,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1227 84),Z2264,Z3252⟩,⟨Z523,(R u29 Z1557 29),Z2414,Z3545⟩,⟨Z785,Z1750,(R (R u116 Z2694 116) u124 124),Z3926⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u101 (R u71 Z1988 71) 101),(R u121 Z2930 121),Z4041⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 (R Z1338 u74 74) 90),(R u101 Z2310 101),Z3310⟩,⟨Z578,Z1598,Z2475,Z3670⟩,⟨Z805,Z1819,Z2762,Z3947⟩,⟨Z1078,Z2061,(R u121 (R u90 Z2979 90) 121),Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4099,Z35,Z35⟩,(R u7 Z1141 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u71 Z369 71),(R u60 Z1404 60),Z2359,Z3384⟩,⟨(R (R Z704 u74 74) u94 94),Z1639,Z2541,Z3825⟩,⟨(R u90 Z895 90),(R u101 Z1892 101),Z2802,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,Z2219,(R Z3209 u94 94)⟩,⟨Z493,(R (R u29 Z1470 29) u157 157),Z2383,Z3469⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),(R (R Z2620 u59 59) u179 179),Z3913⟩,⟨(R Z942 u20 20),(R u101 Z1936 101),Z2858,Z4010⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4136 u56 56),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u57 Z1250 57),(R Z2274 u124 124),Z3260⟩,⟨Z531,Z1562,Z2432,Z3632⟩,⟨Z791,Z1761,(R u37 Z2710 37),Z3930⟩,⟨(R u29 Z1028 29),Z2011,(R u121 Z2934 121),Z4045⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4156,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1352,(R u101 Z2320 101),(R Z3316 u124 124)⟩,⟨(R Z595 u74 74),(R Z1603 u93 93),Z2484,Z3703⟩,⟨(R u1 Z814 1),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2773,Z3951⟩,⟨Z1087,(R u57 Z2074 57),(R u121 Z3036 121),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1098 u150 150),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z338 7),(R Z4163 u56 56),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1366 u59 59) u155 155),Z2332,Z3322⟩,⟨(R u29 Z618 29),Z1614,(R u57 Z2490 57),Z3752⟩,⟨(R u65 Z843 65),(R u116 Z1861 116),Z2784,(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4105,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),(R Z2166 u74 74),Z3158⟩,⟨(R u1 Z396 1),(R u84 Z1425 84),Z2367,Z3412⟩,⟨(R u7 Z716 7),(R Z1655 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3896⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 Z1901 101),Z2824,(R (R Z3976 u14 14) u56 56)⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,(R u84 Z1220 84),Z2251,Z3231⟩,⟨Z503,(R u29 Z1504 29),Z2392,Z3501⟩,⟨Z764,Z1727,(R u116 Z2679 116),Z3919⟩,⟨Z961,(R u101 Z1941 101),(R u57 Z2923 57),Z4016⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,(R u121 (R u90 Z1270 90) 121),(R u37 Z2284 37),Z3293⟩,⟨Z546,Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3647⟩,⟨Z798,Z1788,(R u101 Z2729 101),Z3937⟩,⟨Z1053,(R Z2035 u56 56),(R u121 Z2940 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1123 u94 94),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨(R u7 Z342 7),Z1390,Z2343,Z3327⟩,⟨Z632,(R (R Z1628 u64 64) u160 160),(R u57 Z2503 57),Z3757⟩,⟨Z864,(R u37 Z1880 37),Z2792,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4109,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R u90 Z1432 90),Z2371,Z3424⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),Z2594,Z3902⟩,⟨Z909,(R u37 Z1907 37),Z2836,Z4002⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4129,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1224,Z2258,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z515,(R u29 Z1554 29),Z2406,Z3519⟩,⟨Z777,Z1734,(R u116 (R u84 Z2686 84) 116),Z3923⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z4038⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4147,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u90 (R Z1335 u74 74) 90) u94 94),(R u37 Z2291 37),Z3300⟩,⟨(R (R Z571 u44 44) u140 140),Z1588,Z2463,Z3665⟩,⟨Z802,Z1814,Z2753,Z3943⟩,⟨(R (R Z1075 u69 69) u93 93),Z2054,(R u121 Z2945 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),Z2126,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u71 Z362 71),Z1394,(R Z2354 u14 14),Z3372⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1632 u64 64) u160 160),(R u121 Z2529 121),Z3821⟩,⟨(R u84 Z891 84),(R u101 Z1889 101),Z2796,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3206 u94 94)⟩,⟨Z455,(R u29 Z1451 29),Z2375,Z3445⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910⟩,⟨Z935,(R u37 Z1913 37),Z2853,Z4007⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,Z1228,Z2267,Z3253⟩,⟨Z525,Z1558,Z2418,Z3548⟩,⟨Z787,Z1753,Z2700,Z3927⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u101 (R u71 Z1997 71) 101),(R u121 Z2931 121),Z4042⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4152,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R u90 (R Z1339 u74 74) 90) u94 94),(R u101 Z2311 101),(R Z3312 u124 124)⟩,⟨Z579,(R Z1600 u93 93),Z2479,Z3689⟩,⟨Z806,Z1822,Z2770,Z3948⟩,⟨Z1080,Z2064,(R u121 Z2980 121),(R Z4075 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3136 121)⟩,⟨Z386,(R u60 Z1413 60),Z2361,Z3385⟩,⟨(R u7 Z707 7),Z1641,Z2547,Z3854⟩,⟨(R u90 Z899 90),(R u101 Z1895 101),Z2804,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1213 84),Z2220,(R Z3210 u94 94)⟩,⟨Z496,(R (R u29 Z1471 29) u157 157),Z2385,Z3472⟩,⟨(R u71 Z746 71),Z1712,(R u116 Z2630 116),Z3914⟩,⟨(R u84 Z944 84),(R u101 Z1937 101),(R u116 Z2890 116),Z4011⟩⟩,⟨⟨⟨Z286,Z4138,Z286,Z286⟩,(R u57 Z1251 57),(R Z2275 u124 124),Z3261⟩,⟨Z535,Z1563,Z2434,Z3633⟩,⟨Z794,Z1763,(R u37 Z2712 37),(R Z3931 u56 56)⟩,⟨(R u29 Z1032 29),Z2022,(R u121 Z2935 121),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4157,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1358,(R u101 Z2322 101),Z3317⟩,⟨(R Z596 u74 74),(R Z1605 u93 93),Z2485,Z3742⟩,⟨(R u1 Z823 1),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2776 u56 56),Z3952⟩,⟨Z1089,(R u57 Z2076 57),(R u121 Z3037 121),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1100 u150 150),(R u121 Z2096 121),Z3105⟩,⟨⟨(R u7 Z339 7),(R Z4164 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1384,Z2335,Z3323⟩,⟨(R (R Z621 u5 5) u14 14),Z1620,(R u57 Z2493 57),Z3753⟩,⟨(R u65 Z845 65),Z1866,Z2786,Z3958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1169 71),(R Z2167 u74 74),Z3166⟩,⟨(R u1 Z398 1),Z1426,Z2368,Z3413⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),(R (R Z2566 u58 58) u178 178),(R Z3897 u14 14)⟩,⟨(R u84 Z906 84),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56),(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z159,(R Z4124 u56 56),Z159,Z159⟩,(R u84 Z1221 84),Z2253,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z509,(R u29 Z1509 29),Z2394,Z3503⟩,⟨Z765,Z1728,(R u116 (R u84 Z2680 84) 116),Z3920⟩,⟨(R u84 Z997 84),Z1957,(R u57 Z2924 57),Z4035⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4143 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2285 37),Z3294⟩,⟨Z547,Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z799,Z1791,(R u101 Z2736 101),Z3938⟩,⟨Z1056,Z2048,(R u121 Z2941 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1124 u94 94),Z2117,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u7 Z343 7),Z1391,Z2346,Z3328⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1629 u64 64) u160 160),Z2511,Z3774⟩,⟨Z871,(R u37 Z1882 37),Z2793,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1177,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z431 65),(R u90 (R u84 Z1434 84) 90),Z2372,Z3425⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1672 1) 37),Z2606,Z3905⟩,⟨(R u90 Z910 90),(R u37 Z1908 37),Z2837,Z4003⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4130,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1225 84),Z2260,Z3247⟩,⟨Z519,(R u29 Z1555 29),Z2408,Z3522⟩,⟨Z778,Z1735,(R u116 (R u84 Z2689 84) 116),Z3924⟩,⟨(R u84 Z1008 84),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z4039⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u90 Z1336 90) u94 94),(R u101 Z2304 101),Z3304⟩,⟨(R (R Z572 u44 44) u140 140),Z1589,Z2465,Z3666⟩,⟨Z803,Z1817,Z2758,Z3945⟩,⟨Z1076,Z2055,(R u121 Z2977 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4095 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),Z2135,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u71 Z365 71),Z1400,Z2356,Z3373⟩,⟨(R (R Z701 u74 74) u94 94),Z1637,(R u121 Z2532 121),Z3823⟩,⟨(R u90 (R u84 Z892 84) 90),(R u101 Z1890 101),Z2798,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1205 u20 20) u56 56),Z2217,(R Z3207 u94 94)⟩,⟨(R (R Z461 u14 14) u26 26),(R (R u29 Z1468 29) u157 157),Z2376,Z3446⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3911⟩,⟨(R Z938 u20 20),(R u101 Z1933 101),Z2855,Z4008⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4134,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1235,(R Z2270 u124 124),Z3258⟩,⟨Z526,Z1559,Z2420,Z3551⟩,⟨Z788,Z1755,(R u37 Z2703 37),Z3928⟩,⟨(R u84 Z1017 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z2932 121),Z4043⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u90 (R Z1340 u74 74) 90) u94 94),(R u101 Z2313 101),(R Z3313 u124 124)⟩,⟨Z591,(R Z1601 u93 93),Z2480,Z3690⟩,⟨Z808,Z1825,Z2771,Z3949⟩,⟨Z1081,(R u57 Z2067 57),(R u121 (R u90 Z2981 90) 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4101,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z387,(R u90 Z1421 90),Z2362,Z3386⟩,⟨(R u7 Z710 7),Z1642,Z2548,Z3866⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1896 101),Z2806,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1215 84),Z2221,Z3211⟩,⟨Z497,(R (R u29 Z1472 29) u157 157),Z2386,Z3488⟩,⟨(R u71 Z748 71),Z1723,Z2646,Z3915⟩,⟨(R u84 Z945 84),(R u101 Z1938 101),(R u116 Z2896 116),Z4012⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R u57 (R u29 Z1253 29) 57),Z2276,Z3262⟩,⟨Z538,(R u29 Z1565 29),Z2435,Z3635⟩,⟨Z795,Z1765,(R u37 Z2714 37),(R Z3932 u56 56)⟩,⟨(R u29 Z1041 29),Z2026,(R u121 Z2937 121),Z4048⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4158 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1363 u59 59) u155 155),Z2325,Z3318⟩,⟨Z597,Z1606,Z2486,Z3743⟩,⟨(R u1 Z825 1),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2777 u56 56),Z3953⟩,⟨Z1091,(R u57 Z2080 57),(R u121 Z3038 121),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1108,(R u121 Z2100 121),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1388,Z2340,Z3324⟩,⟨Z626,Z1623,(R u57 Z2497 57),Z3754⟩,⟨(R u65 Z847 65),(R u37 Z1874 37),Z2788,Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1171 71),(R Z2168 u74 74),Z3178⟩,⟨(R u1 Z401 1),(R u84 Z1428 84),Z2369,Z3415⟩,⟨(R u7 Z722 7),Z1657,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3898 u14 14)⟩,⟨(R u90 Z907 90),Z1905,(R Z2830 u56 56),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4125 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1222,Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1515,Z2401,Z3505⟩,⟨Z768,Z1729,(R u116 (R u84 Z2683 84) 116),Z3921⟩,⟨(R u116 (R u84 Z1000 84) 116),Z1958,(R u57 Z2925 57),Z4036⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4145,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1276 121),(R u37 Z2287 37),Z3298⟩,⟨Z548,Z1585,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨Z800,Z1799,(R u101 Z2740 101),(R Z3939 u14 14)⟩,⟨Z1062,Z2051,(R u121 Z2943 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1126 u94 94),Z2122,(R u57 Z3116 57)⟩,⟨(R u7 Z344 7),Z1392,(R Z2351 u14 14),Z3351⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1630 u64 64) u160 160),(R u121 Z2523 121),Z3816⟩,⟨Z883,(R u37 Z1885 37),Z2794,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z436 u74 74),(R u84 Z1437 84),Z2373,Z3427⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),Z2607,Z3906⟩,⟨Z917,(R u37 Z1910 37),Z2841,Z4004⟩⟩,⟨⟨⟨Z182,Z4131,Z182,Z182⟩,(R u84 Z1226 84),Z2262,Z3251⟩,⟨Z522,(R u29 Z1556 29),Z2411,Z3524⟩,⟨(R Z780 u14 14),Z1749,(R u116 (R u84 Z2692 84) 116),Z3925⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u37 (R u7 Z1974 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4040⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4149 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u90 (R Z1337 u74 74) 90) u94 94),(R u101 Z2307 101),Z3305⟩,⟨Z577,Z1597,Z2468,Z3668⟩,⟨Z804,Z1818,Z2760,Z3946⟩,⟨Z1077,Z2057,(R u121 Z2978 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4096 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1139 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u71 Z368 71),(R u60 Z1401 60),Z2358,Z3382⟩,⟨(R (R Z703 u74 74) u94 94),Z1638,Z2537,Z3824⟩,⟨(R u84 Z894 84),(R u101 Z1891 101),Z2799,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1209 84),Z2218,(R Z3208 u94 94)⟩,⟨(R (R Z465 u14 14) u26 26),(R (R u29 Z1469 29) u157 157),Z2382,Z3449⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3912⟩,⟨(R Z940 u20 20),(R u101 Z1935 101),Z2856,Z4009⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4135,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 (R u29 Z1248 29) 57),(R Z2273 u124 124),Z3259⟩,⟨Z529,Z1560,Z2430,Z3613⟩,⟨Z790,Z1758,(R u37 Z2706 37),Z3929⟩,⟨Z1023,(R u101 (R u71 Z2000 71) 101),(R u121 Z2933 121),Z4044⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4154 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,(R u101 Z2317 101),(R Z3315 u124 124)⟩,⟨(R Z593 u74 74),(R Z1602 u93 93),Z2482,Z3699⟩,⟨Z809,Z1831,Z2772,Z3950⟩,⟨Z1083,(R u57 Z2070 57),(R u121 (R u90 Z2982 90) 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1149 7),Z2164,(R u121 Z3142 121)⟩,⟨(R u1 Z389 1),(R u90 (R u84 Z1422 84) 90),Z2365,Z3388⟩,⟨(R u7 Z713 7),(R Z1653 u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u84 Z902 84),(R u101 Z1898 101),Z2817,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4121,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1217,Z2222,Z3225⟩,⟨Z499,(R (R u29 Z1473 29) u157 157),Z2388,Z3495⟩,⟨(R u71 Z751 71),Z1724,(R u116 Z2674 116),Z3916⟩,⟨(R u84 Z948 84),(R u101 Z1939 101),(R u116 Z2903 116),(R Z4013 u56 56)⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u57 (R u29 Z1254 29) 57),(R u37 Z2278 37),Z3263⟩,⟨Z540,(R u29 Z1566 29),Z2439,Z3644⟩,⟨Z796,Z1773,(R u37 Z2716 37),Z3935⟩,⟨(R Z1046 u5 5),Z2029,(R u121 Z2938 121),Z4049⟩⟩,⟨⟨⟨Z334,Z4160,Z334,Z334⟩,(R (R Z1364 u59 59) u155 155),Z2329,Z3319⟩,⟨(R Z598 u74 74),Z1608,Z2487,Z3745⟩,⟨(R u1 Z827 1),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2781,Z3954⟩,⟨Z1093,(R u57 Z2083 57),(R u121 Z3039 121),Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
