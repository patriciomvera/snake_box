import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2369356 : Store4 := (node (node (node (node (node (lf 1204357) (lf 139103322218701) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 139104396091627) (lf 12819095703) (lf 12819095703)) (node (lf 132503030833297) (lf 3506533) (lf 132503030833297) (lf 132503030833297)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665))) (node (node (lf 84122371432581) (lf 1585320401323032608) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119098552483) (lf 1657386792662171728) (lf 95119098552483) (lf 95119098552483)) (node (lf 1360022) (lf 1695879) (lf 1360022) (lf 1360022)) (node (lf 1712335) (lf 109964048269376) (lf 1712335) (lf 1712335))) (node (node (lf 945840594210685075) (lf 1062977070778040484) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11745435815) (lf 1711436585126035516) (lf 11745435815) (lf 11745435815)) (node (lf 68723839311917) (lf 14362542104) (lf 68723839311917) (lf 68723839311917)) (node (lf 186923151433796) (lf 14228774996) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 14429642899) (lf 128108608659657) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 3449251) (lf 12819243183) (lf 12819243183)) (node (lf 140750441922720) (lf 94569274638376) (lf 140750441922720) (lf 140750441922720)) (lf 123709622509781))) (node (node (node (lf 1597587) (lf 8265136760400524181660) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 8855504637150434525356) (lf 106113677910173) (lf 106113677910173)) (node (lf 132504104607889) (lf 3449251) (lf 132504104607889) (lf 132504104607889)) (node (lf 8560262138234951729288) (lf 14362705964) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 92919001391241) (lf 9445746397716005191840) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436579) (lf 9445818464107210014928) (lf 125906229436579) (lf 125906229436579)) (node (lf 434201) (lf 16107233392) (lf 434201) (lf 434201)) (node (lf 62128917192777) (lf 123158187999296) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 99516071190675) (lf 128108608643271) (lf 99516071190675) (lf 99516071190675)) (node (lf 1384489) (lf 16040845503) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 131951596797976) (lf 1564735) (lf 1564735)) (node (lf 990909030104334484) (lf 16107823216) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 84122774184073) (lf 128108608430249) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 3522881) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 13087604776) (lf 1728707) (lf 1728707)) (lf 123709622509721))) (node (node (node (lf 13221568645) (lf 15101321431) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893777) (lf 1957999) (lf 106113677893777) (lf 106113677893777)) (node (lf 1482900) (lf 3473789) (lf 1482900) (lf 1482900)) (node (lf 1794255) (lf 116560312827956) (lf 1794255) (lf 1794255))) (node (node (lf 927837191354318982) (lf 15369789603) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 125906229469349) (lf 9445818464106941382832) (lf 125906229469349) (lf 125906229469349)) (node (lf 12752216234) (lf 94568200896536) (lf 12752216234) (lf 12752216234)) (node (lf 132506252353737) (lf 138551351017536) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 99516071190661) (lf 131407143526567) (lf 99516071190661) (lf 99516071190661)) (node (lf 1044931881915957384) (lf 15973728446) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12953575583) (lf 102265050841116) (lf 12953575583) (lf 12953575583)) (node (lf 122609976631447) (lf 131955623329876) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 972861642219094152) (lf 16040960235) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106114751783085) (lf 3490133) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713432342661) (lf 14362673192) (lf 112713432342661) (lf 112713432342661)) (lf 14967070931))) (node (node (node (lf 1122439) (lf 8265145767599913156766) (lf 1122439) (lf 1122439)) (node (lf 1017906985415508131) (lf 16040943847) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 12819161239) (lf 11275395112) (lf 12819161239) (lf 12819161239)) (node (lf 15906513101) (lf 105565599039546) (lf 15906513101) (lf 15906513101))) (node (node (lf 11879587985) (lf 195720318328868) (lf 11879587985) (lf 11879587985)) (node (lf 125906229436549) (lf 208915598770268) (lf 125906229436549) (lf 125906229436549)) (node (lf 68723839311931) (lf 13087473688) (lf 68723839311931) (lf 68723839311931)) (node (lf 14295916691) (lf 1884355) (lf 14295916691) (lf 14295916691))) (node (node (lf 117110136283269) (lf 1044962122311188646) (lf 117110136283269) (lf 117110136283269)) (node (lf 1053944579064430763) (lf 17248952545) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1581121) (lf 116558702215196) (lf 1581121) (lf 1581121)) (node (lf 999917878962176150) (lf 1884374) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 990879889489035404) (lf 68727060930661) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 132504104607919) (lf 3514795) (lf 132504104607919) (lf 132504104607919)) (node (lf 7822338331541218279556) (lf 131952670539816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68725987057693)))) (node (node (node (node (lf 1335429) (lf 123709890863261) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 139104396091621) (lf 14966841503) (lf 14966841503)) (node (lf 106114751733905) (lf 3408241) (lf 106114751733905) (lf 106114751733905)) (node (lf 110514274869385) (lf 13087637548) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 92918464454789) (lf 123710025212121) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517145063587) (lf 1657386792662171696) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362510377) (lf 14228185172) (lf 4362510377) (lf 4362510377)) (node (lf 1695943) (lf 13893107776) (lf 1695943) (lf 1695943))) (node (node (lf 1220629) (lf 1044961022799544484) (lf 1220629) (lf 1220629)) (node (lf 15503532199) (lf 140754468831452) (lf 15503532199) (lf 15503532199)) (node (lf 68723839311901) (lf 123155503644696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1531274456545656852) (lf 1753295) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 14429708439) (lf 128108608659625) (lf 14429708439) (lf 14429708439)) (node (lf 16040468655) (lf 3514795) (lf 16040468655) (lf 16040468655)) (node (lf 1153027620231053472) (lf 98967321215016) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 119311441764553))) (node (node (node (lf 1597603) (lf 9298154428528259072156) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 9298240007368015970476) (lf 123705863954589) (lf 123705863954589)) (node (lf 8855301943827497320592) (lf 3391869) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8560262142083443769480) (lf 138550008840236) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 110512261177481) (lf 9445746397716005126304) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413531813) (lf 9445818464107210014896) (lf 99517413531813) (lf 99517413531813)) (node (lf 532521) (lf 16912539772) (lf 532521) (lf 532521)) (node (lf 114912724066449) (lf 125357211287616) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 99516339626131) (lf 128108608643239) (lf 99516339626131) (lf 99516339626131)) (node (lf 792726454291169416) (lf 17181819102) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12953575611) (lf 138548666662936) (lf 12953575611) (lf 12953575611)) (node (lf 122610110882003) (lf 16913129596) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 119307280507029) (lf 128108474212521) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446957) (lf 3391829) (lf 62126769446957) (lf 62126769446957)) (node (lf 1859779) (lf 109962437656616) (lf 1859779) (lf 1859779)) (lf 119311441666201))) (node (node (node (lf 11074183301) (lf 15101321375) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 132507192090855) (lf 106113677861009) (lf 106113677861009)) (node (lf 12148048020) (lf 3506557) (lf 12148048020) (lf 12148048020)) (node (lf 1925327) (lf 14362771508) (lf 1925327) (lf 1925327))) (node (node (lf 10805715081) (lf 15772475619) (lf 10805715081) (lf 10805715081)) (node (lf 125905424130181) (lf 1859795) (lf 125905424130181) (lf 125905424130181)) (node (lf 12752216218) (lf 98966247473176) (lf 12752216218) (lf 12752216218)) (node (lf 123709085524113) (lf 1695939) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 117110136316053) (lf 127008828350631) (lf 117110136316053) (lf 117110136316053)) (node (lf 1044931881915941000) (lf 17249050865) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1564859) (lf 105563585773596) (lf 1564859) (lf 1564859)) (node (lf 118211661586583) (lf 138552693194836) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 981871590655615122) (lf 15772442795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 132503030849709) (lf 3539285) (lf 132503030849709) (lf 132503030849709)) (node (lf 125907571875973) (lf 123156577386536) (lf 125907571875973) (lf 125907571875973)) (lf 1810525))) (node (node (node (lf 1237127) (lf 1843297) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 16040943791) (lf 1351717) (lf 1351717)) (node (lf 12752044182) (lf 11543830572) (lf 12752044182) (lf 12752044182)) (node (lf 14832738501) (lf 116560715481146) (lf 14832738501) (lf 14832738501))) (node (node (lf 14027071633) (lf 195719848296484) (lf 14027071633) (lf 14027071633)) (node (lf 8412490009117514285188) (lf 208915598770236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 109961363914776) (lf 68723570860077) (lf 68723570860077)) (node (lf 14430134419) (lf 16107724912) (lf 14430134419) (lf 14430134419))) (node (node (lf 10268893331) (lf 1071984270166769830) (lf 10268893331) (lf 10268893331)) (node (lf 1417261) (lf 17248952513) (lf 1417261) (lf 1417261)) (node (lf 11806208975238779502624) (lf 14362574876) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 972895731106496662) (lf 16107880560) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 10805829783) (lf 62129722662957) (lf 10805829783) (lf 10805829783)) (node (lf 97318390276241) (lf 3391845) (lf 97318390276241) (lf 97318390276241)) (node (lf 127008023060679) (lf 138549740404776) (lf 127008023060679) (lf 127008023060679)) (lf 68725718556701)))) (node (node (node (node (lf 1597573) (lf 139103322218653) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 139104396091597) (lf 53328528777241) (lf 53328528777241)) (node (lf 132504104607913) (lf 3441009) (lf 132504104607913) (lf 132504104607913)) (node (lf 128107668906181) (lf 13892943916) (lf 128107668906181) (lf 128107668906181))) (node (node (lf 110510650499205) (lf 123710025212113) (lf 110510650499205) (lf 110510650499205)) (node (lf 125905424130211) (lf 1657386792527724592) (lf 125905424130211) (lf 125905424130211)) (node (lf 532533) (lf 1753223) (lf 532533) (lf 532533)) (node (lf 1827023) (lf 116561118134336) (lf 1827023) (lf 1827023))) (node (node (lf 46731190542357) (lf 1062975421309026468) (lf 46731190542357) (lf 46731190542357)) (node (lf 15503515811) (lf 17181941996) (lf 15503515811) (lf 15503515811)) (node (lf 68723570810909) (lf 125354526933016) (lf 68723570810909) (lf 68723570810909)) (node (lf 186923151433748) (lf 15302516836) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 7895918115861830975622) (lf 132506789404873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226791) (lf 3547567) (lf 12819226791) (lf 12819226791)) (node (lf 1614019) (lf 102265856147496) (lf 1614019) (lf 1614019)) (lf 119311441764505))) (node (node (node (lf 873787397950718084) (lf 1826911) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454623) (lf 9298226494919463764140) (lf 123708011454623) (lf 123708011454623)) (node (lf 1387141674136010772) (lf 3416479) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1695949) (lf 105565196386356) (lf 1695949) (lf 1695949))) (node (node (lf 110512261243017) (lf 9445746396616225063072) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119098552453) (lf 8892402629997261095088) (lf 95119098552453) (lf 95119098552453)) (node (lf 532505) (lf 85772107743256) (lf 532505) (lf 532505)) (node (lf 132506252353741) (lf 15436611648) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 117110136283283) (lf 131407277777063) (lf 117110136283283) (lf 117110136283283)) (node (lf 1044931881915957412) (lf 17181819070) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1581247) (lf 92369446043676) (lf 1581247) (lf 1581247)) (node (lf 119311441748167) (lf 14363033684) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 720660063086346376) (lf 132506789159081) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62126769446953) (lf 3424597) (lf 62126769446953) (lf 62126769446953)) (node (lf 1613893) (lf 13892911144) (lf 1613893) (lf 1613893)) (lf 1008925627771322520))) (node (node (node (lf 13221666949) (lf 14967070935) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 16175194347) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12148048020) (lf 10201653272) (lf 12148048020) (lf 12148048020)) (node (lf 1925339) (lf 15436513332) (lf 1925339) (lf 1925339))) (node (node (lf 11879456905) (lf 15504007331) (lf 11879456905) (lf 11879456905)) (node (lf 99517413499013) (lf 1851602) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222026797) (lf 102264782405656) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265082710607389065360) (lf 14228676692) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 99516339626117) (lf 1071984270166999238) (lf 99516339626117) (lf 99516339626117)) (node (lf 837765199746654370) (lf 17249050849) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1564847) (lf 13087506460) (lf 1564847) (lf 1564847)) (node (lf 122609976533143) (lf 15034138720) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 981886983952629915) (lf 1071986469458690218) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751783081) (lf 3408225) (lf 106114751783081) (lf 106114751783081)) (node (lf 117111747289221) (lf 125355600674856) (lf 117111747289221) (lf 117111747289221)) (lf 68725987057749))) (node (node (node (lf 1368199) (lf 1585320401457348688) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 16040911023) (lf 55528357437477) (lf 55528357437477)) (node (lf 1556646) (lf 12886007872) (lf 1556646) (lf 1556646)) (node (lf 15906480325) (lf 138550948364346) (lf 15906480325) (lf 15906480325))) (node (node (lf 14027202705) (lf 1603340847750348836) (lf 14027202705) (lf 14027202705)) (node (lf 11342766243) (lf 208915598639164) (lf 11342766243) (lf 11342766243)) (node (lf 68723570860061) (lf 13892780056) (lf 68723570860061) (lf 68723570860061)) (node (lf 8043744303020015894674) (lf 16913031292) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 10671562903) (lf 1071983720075411622) (lf 10671562903) (lf 10671562903)) (node (lf 59926672416805) (lf 17248821441) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115624206496) (lf 15436316700) (lf 106115624206496) (lf 106115624206496)) (node (lf 999917878962077846) (lf 16913186940) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 12819112095) (lf 68727060930605) (lf 12819112095) (lf 12819112095)) (node (lf 106114751766673) (lf 3424613) (lf 106114751766673) (lf 106114751766673)) (node (lf 7896134315035445444742) (lf 98967589650476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 139103322218715)))) (node (node (node (node (lf 1335431) (lf 139103053717709) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 9298240007368016167084) (lf 53330676293661) (lf 53330676293661)) (node (lf 132503030800529) (lf 3482023) (lf 132503030800529) (lf 132503030800529)) (node (lf 8560226109437932765320) (lf 116559775957036) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 110512261111941) (lf 9445746397716005191888) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517413499043) (lf 141303419347177) (lf 99517413499043) (lf 99517413499043)) (node (lf 434217) (lf 1884295) (lf 434217) (lf 434217)) (node (lf 1958095) (lf 14362869824) (lf 1958095) (lf 1958095))) (node (node (lf 46732801187861) (lf 131407277777123) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503581351) (lf 17181941980) (lf 15503581351) (lf 15503581351)) (node (lf 68723570745373) (lf 15436283928) (lf 68723570745373) (lf 68723570745373)) (node (lf 186922681532436) (lf 1884367) (lf 186922681532436) (lf 186922681532436))) (node (node (lf 1253401) (lf 132506789404841) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 3424565) (lf 16040583343) (lf 16040583343)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (lf 123709622509769))) (node (node (node (lf 11074084997) (lf 15101321435) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 9298240007367613317292) (lf 106113677893785) (lf 106113677893785)) (node (lf 1482916) (lf 3441021) (lf 1482916) (lf 1482916)) (node (lf 1925325) (lf 13893009460) (lf 1925325) (lf 1925325))) (node (node (lf 7379382255801213173892) (lf 15504023779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517145063557) (lf 9445818464107209818288) (lf 99517145063557) (lf 99517145063557)) (node (lf 335897) (lf 92369177608216) (lf 335897) (lf 335897)) (node (lf 132505178579089) (lf 131954281152576) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 99516339658901) (lf 131407143526599) (lf 99516339658901) (lf 99516339658901)) (node (lf 1044928033423917192) (lf 17181687998) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12953575599) (lf 98966515908636) (lf 12953575599) (lf 12953575599)) (node (lf 119311441649815) (lf 125358553464916) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 972865490711134356) (lf 1080992018976014504) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 97318524526761) (lf 3473749) (lf 97318524526761) (lf 97318524526761)) (node (lf 55531042054213) (lf 116559507521576) (lf 55531042054213) (lf 55531042054213)) (lf 14967087323))) (node (node (node (lf 13221798021) (lf 14967038111) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 16175194343) (lf 11208532131) (lf 11208532131)) (node (lf 12148048020) (lf 10470088732) (lf 12148048020) (lf 12148048020)) (node (lf 1053962173398220994) (lf 131953475846196) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 14026940553) (lf 195720318328900) (lf 14026940553) (lf 14026940553)) (node (lf 125906229502117) (lf 2072701) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222026781) (lf 105563317338136) (lf 35738222026781) (lf 35738222026781)) (node (lf 14430150867) (lf 1753283) (lf 14430150867) (lf 14430150867))) (node (node (lf 117110136348821) (lf 1071984270166999206) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053937981860438178) (lf 17249050817) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1564831) (lf 13892812828) (lf 1564831) (lf 1564831)) (node (lf 999917878962176198) (lf 15302574180) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 1286173) (lf 1941613) (lf 1286173) (lf 1286173)) (node (lf 132503030849705) (lf 3490145) (lf 132503030849705) (lf 132503030849705)) (node (lf 125908377182341) (lf 15436415016) (lf 125908377182341) (lf 125908377182341)) (lf 53332555767837))) (node (node (node (lf 1630343) (lf 1585320401457348640) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 1974385) (lf 55528894341157) (lf 55528894341157)) (node (lf 1556630) (lf 1597575) (lf 1556630) (lf 1556630)) (node (lf 15906611405) (lf 13087801408) (lf 15906611405) (lf 15906611405))) (node (node (lf 10134659219) (lf 1062977070778040516) (lf 10134659219) (lf 10134659219)) (node (lf 127004935774371) (lf 1711436585126035516) (lf 127004935774371) (lf 127004935774371)) (node (lf 68723839311925) (lf 116558433779736) (lf 68723839311925) (lf 68723839311925)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981))) (node (node (lf 14429659287) (lf 132506789404901) (lf 14429659287) (lf 14429659287)) (node (lf 97318390243469) (lf 141304224686305) (lf 97318390243469) (lf 97318390243469)) (node (lf 140750441922736) (lf 138548935098396) (lf 140750441922736) (lf 140750441922736)) (node (lf 999917328870719638) (lf 138553498501216) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 14966595743) (lf 68726792429613) (lf 14966595743) (lf 14966595743)) (node (lf 132504104607917) (lf 3457381) (lf 132504104607917) (lf 132504104607917)) (node (lf 8486466157489704943750) (lf 102266124582956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 123709890977949)))))
set_option maxRecDepth 65536 in
private def p2369356 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3421f0c16f0381 0xba21f1c2670186 0xc1c17f42e585ca 0xf96186830a85d3) (w 0xaf2171c2e305e1 0x13408842f183f6 0xfa60db81da87cf 0xc2c17ac30d05e9)) (q (w 0xbda10fc21f0617 0xc2417e42f785f2 0x1060dc804085f3 0xbaa0dcc3b50019) (w 0x88611082f585ea 0x43a1dac0490221 0xc3417d43eb8146 0xa9411e82fb8606))) (q (q (w 0x3d607a8030847b 0xbae175830d0605 0x38403ec07d0061 0xbfc18382ee861b) (w 0xfbe0a6815c87db 0xc421f8c14d0599 0x5ec0ed4307860e 0xfce14b82cc8623)) (q (w 0x43a1fac0c3019d 0x8bc11f43f7814e 0xfe60608030847f 0xc21fdc14b023d) (w 0x47a0a7c14f02a2 0x2c4089415182a6 0x4d609a839c87fb 0xb121cec17b03bd)))) (q (q (q (w 0xc2417643ff85ae 0x5f2201c30f0803 0xc20bfc17f04d2 0xc2071c03901c6) (w 0xfc207cc10901f2 0x30c12b4405852e 0x3dc0184407852e 0x102602e803081ef)) (q (w 0x5de05981770485 0x1fe03f80390061 0x962205c0b3019d 0x1036117817b04c2) (w 0x5e2207c05f0241 0x904121819d0022 0x460bb80b3019e 0xb9c170830f057d))) (q (q (w 0x5ce0b9824282ef 0x47a170c0c3081d 0x5bc0e142e780be 0x104613d82388387) (w 0x4820e1c1f70385 0x97c120441380c2 0x105e058810e882b 0x71220cc0430389)) (q (w 0x2ac087441b83ee 0x107e061811c883b 0x44202bc0570221 0xc1c17f442180a6) (w 0x3f4078803085ff 0x3f620181c481e3 0x7d40e242bf857e 0x100e20182bc860f))))) (q (q (q (q (w 0x48408f80e500f9 0x39614b825480fb 0x108e083802b01a1 0x102a212c0c30241) (w 0xbb40e04027804e 0x472176c30f0612 0xbf411c440b82ae 0xc2618782fd8612)) (q (w 0x582213c14d02bd 0x17408f4429829a 0xeb2216c1570857 0xc2170c3a705c2) (w 0x3d2217c15502ae 0x1741fc40f58206 0x82a081c11f023a 0x5ec0ee420b80ee))) (q (q (w 0xb6c14b82aa87f3 0x1ce03981328863 0xd9a099c29704b5 0x7408d443385c2) (w 0x17c0ee411b8036 0x4a4093832e83bb 0x10de02f83a6886b 0xc221cc063023d)) (q (w 0x47a079c10101e6 0x47a080c153086e 0xe4186443780c2 0x8e01180ca861b) (w 0x69c0d2814d05a1 0x10f60bd82548877 0xd340a6841f06b9 0x10fe0ef83c286bb)))) (q (q (q (w 0x58e0a682db02c5 0x8620bec16702f9 0x5a40de4219834a 0x19600d8064837b) (w 0xba0dac1a10369 0x5940bc40198032 0x1fe0d2807e805f 0xb42071c1a701c5)) (q (w 0x59c0bf417982a6 0x108e136842282ff 0x32008c0050021 0x594006416b82d6) (w 0x5a60b4800c82cb 0x320b3c1670019 0xe0c00643b38766 0xda61b4800c8707))) (q (q (w 0x321aac3550019 0xedc00643b98772 0xe7e1cf800c876f 0x3219cc3390019) (w 0xeec00643bd877a 0x260048196801b 0x65a002c005032d 0xc7c0cb400b8016)) (q (w 0xc7e19083b2832f 0x59a0bec1a302f9 0xc840cb4167803e 0x5fe0d1817e832f) (w 0xda218dc31b0705 0xc5c1aa43198632 0xc8619383b8862f 0x6e2192c325076d)))))) (q (q (q (q (q (w 0xc741cf41b98646 0xc5618a8338863b 0x32191c32b0779 0x240dc400d8652) (w 0x57421580f0864f 0x8cc13a40f18296 0x674017415d8532 0xa920cec2430482)) (q (w 0x2c193427581d2 0x2c0048316854b 0x24002831c864f 0x6a411e43298016) (w 0x106a074c0e904f6 0xbec151423d808a 0xcae05a810e85f7 0x484040803f00c9))) (q (q (w 0x27411c4065823a 0xc9e00283268103 0xa92194c3a30651 0x2d408b42a5800a) (w 0xb5c16983ae8673 0x5a40b582b486ab 0x12c02a831486d3 0x15609583368097)) (q (w 0xe0e1948285075d 0xa921cfc2830585 0x4bc19f42a58782 0x1400483228767) (w 0x47a191c3cb0016 0x53408e43b7829a 0xeee097834a8773 0xcc41dec0b7021d)))) (q (q (q (w 0x10d4199441b868a 0x10d60b781c68857 0xbc2220c2950595 0xbb415c42f1827a) (w 0x1840dd83108887 0xc3c20083e08623 0xb32222c1f5057a 0x31c204429b8536)) (q (w 0x53e0a7811d023e 0x3da17dc2fb046d 0x8bc12c40f7820e 0x8dc1f681c0820f) (w 0x102611982b487db 0x8720e0c2f50381 0xaf217ac2b90616 0x1ec08f421f843e))) (q (q (w 0xbee13c82fa80f7 0x5840af807b01c5 0x224018430b829a 0xa4c119843c8113) (w 0x22604880888527 0xfa2048c25f047d 0x43a11fc05f03ca 0x70410e425f8152)) (q (w 0xc9e1ab83268383 0x2cc052816704b1 0x7e410f40a5845e 0x33401a80ce8167) (w 0x87e0fa82bc82cf 0x34a15ec0c50241 0x69416540d38056 0x52c0af4357834e))))) (q (q (q (q (w 0xe94075838687d3 0x111e0f982c6887b 0xafe02281fb057d 0x472224c09b0225) (w 0x42a225c0c102aa 0x482085c0cd02ce 0xb0200ec01b003a 0x77a17fc23705fe)) (q (w 0xb32226c2d10232 0x1840ef444f82a6 0x1140e144518376 0x21604281f70442) (w 0x660b38019019d 0xd8a0bec01f02f9 0x98c08341c38252 0x9e1358026820f))) (q (q (w 0x472011c0ad0045 0x30c08340ad8296 0x44e05781128443 0x7c0bf426b80a2) (w 0x12e027804a803f 0xa4a048c2830121 0x4bc0e1417f84ca 0xa4e11784148387)) (q (w 0x1ea011c0fb0045 0x98c052407b82ae 0x460138010814b 0xa3a013c01d00f9) (w 0x96a03ec287031e 0x3a20c7c1a3034e 0x100418340e9813a 0xbfa143c2b9061e)))) (q (q (q (w 0xaaa147c27f02de 0x3a217fc2b10332 0x67c16340e982de 0x6dc15a4415858a) (w 0x4ac093838c88a7 0x7cc18482b888ab 0x115e16b83568613 0xf1a0efc2b303bd)) (q (w 0x30c1e3445984ce 0xb4408c843e88b7 0xf1c072818f0566 0xf240d181a5034e) (w 0x394153835681cb 0xb6c1ab40e58792 0x13c088418f8792 0x63e0c783a2854f))) (q (q (w 0xdb221fc4590791 0x63e0c7843f0256 0x77a21fc4510785 0xf1c1e1825500be) (w 0x77e0d181a5034e 0x77a12ac05b0241 0x4141d141df831e 0xcf4097812d06da)) (q (w 0x69c0c782ad03be 0x39607283c90342 0x63e0b782790885 0x7720d0c051022d) (w 0x69e1e181a3034a 0x4ac1d184570795 0x77e13e82ba83bb 0x68e0d181a5087d))))))) (q (q (q (q (q (q (w 0x6960938111071d 0xae4187809b05f9 0x14c1e081fb04f2 0xcf40d2804f064e) (w 0x64c093838f025e 0x3940ee818d0322 0x646093838f021e 0x9140178185034d)) (q (w 0xef4118828b0482 0xa7c0c883c50152 0x14418f80e5056e 0xcf40d280530346) (w 0x64c093838f025e 0xe3a0c2c1dd031a 0x112411c418d824a 0x48402f83c28323))) (q (q (w 0x12418f80bd0327 0x6440c2836d00a2 0xc3c17c812d067a 0x63407282790576) (w 0x39420b83c481cb 0x3960c6818506da 0xe120c2c18506d9 0x4fc0a0838f083a)) (q (w 0x64a072c18501ca 0xe8a09fc18508b6 0xe8a072c0e50876 0x4fc19e82d7025a) (w 0x39607283cb06ae 0x342040c27b0101 0x62068c037007a 0x98c11780a50022)))) (q (q (q (w 0x2960fa818e8023 0x3e2018c0e50061 0x39401340f981ca 0x3ce07280f2804f) (w 0x10ba081c0e50205 0x394186413f81ca 0x3c607280f0830b 0x22005c0e50015)) (q (w 0x394002400981ca 0x3de07280f6800b 0x2220a7c0e5029d 0x39407a408981ca) (w 0x3d614b825681cb 0xa1a0c6c30b07e1 0xa041c1418f83ea 0x8bc15a4191875e))) (q (q (w 0x68e16d84048327 0xc920d2c29907e1 0x69e00280090016 0xb1a0eec1bb0569) (w 0xa44227423185a6 0x95e06183b88483 0xa1e14c823304b9 0xc2099c2670265)) (q (w 0x47408f80c700ba 0x40a145c01d027e 0xaaa081c01d027e 0xf8a01ec2a9007a) (w 0x2418a42ab81ee 0xc2e10a82ca855b 0xb42186c4530681 0x114c19f431f8232))))) (q (q (q (q (w 0xa740aa82d0867b 0x53408d818c853b 0x2c156411b85ae 0x95c19b418d800a) (w 0x49c094832f024a 0xd5e09283a6855b 0x1094093812506cd 0xab6156835700be)) (q (w 0xdc406183b906ad 0xedc1b34357824e 0x4a4197805f024a 0xab2093c357024e) (w 0x49e09380c30772 0xedc09381250759 0xf64094834700be 0x1641b44127824e))) (q (q (w 0x5c0c342ad809a 0x1240dc400f801e 0x43c05a80a70222 0xbc00b829286af) (w 0xd8a017c0910506 0xba141c1250256 0x50c059402f8336 0x14418e40b3810e)) (q (w 0x44c0b541438092 0x2bc192419b846a 0x2bc0dc42938146 0x2bc18e436d8146) (w 0x3ec01843838146 0x28605080cb01de 0x1c40378033004d 0x1c2037c05f004f)))) (q (q (q (w 0xa92038c04900b6 0x14419c40ef8502 0xe2c09c837e81f7 0x6e41b681a08673) (w 0x45a0d0c3eb076a 0x2e408b436d8086 0xbc048437f80a2 0x2bc18a402f873e)) (q (w 0x6a404240918146 0x6ec03081d8810b 0x16e02d811e8377 0xd8405a80a70631) (w 0x28c057831a814f 0xc5a053c0a70156 0x1ca055c34d015e 0x26c1b64073832a))) (q (q (w 0x8d41358368815f 0x6561da80a6816b 0xaec1878401038d 0xc20e3c27902de) (w 0x34e13680f701a6 0x3dc06980c10199 0x18c01840c184da 0x1c050401b8036)) (q (w 0x18e13c82fc800f 0xda2050c195021d 0x8ea005c0050016 0x13418a40cd81ba) (w 0x5c0b240d380b2 0x37602c8316802f 0x4d619c81410269 0xf7a0a0c2eb0545)))))) (q (q (q (q (q (w 0x2a0b2c35f0406 0xad2004c1970012 0x54c08e400b83e2 0x65e0938394832b) (w 0xdf20aec28102b9 0x30c09941d9824e 0x7c61f380a68267 0xcba11dc0970239)) (q (w 0xbae09682bb8256 0xbac1b3812f066d 0x2e4054816885fb 0xe0404e83668153) (w 0x7c408741698756 0xce6133840683e3 0xe0a003c0bd000d 0xbe404040bd809a))) (q (q (w 0xbf21b0c30f0103 0xe3205ec053017a 0x2f605e836d824e 0xe1608e8423027d) (w 0x8f60fd84030479 0xe2e13e81470581 0x8f61a9813d0479 0xe2a1c7c1270725)) (q (w 0x534173438b83f2 0xa9c06482fc872b 0x8da1cfc127071a 0x4ac1d643a384f2) (w 0x28c190437786ee 0x43c1da837704d6 0x28e1d6812d068e 0xd1e0f2805300dd)))) (q (q (q (w 0xdde087814d0475 0x16408943ad8146 0xc840a68436877b 0x43c1d680a30026) (w 0x45a051c3d90222 0x4ec0ef432180b2 0x77e13e82748277 0x65a13ac2d30585)) (q (w 0xb5c1f840a38146 0xc4e18982b8832f 0xb3a01ac03500d9 0x28a036c14d05ae) (w 0xa5c05141a38346 0xa1e14380a2852f 0x28a117c22f0145 0x92c05142338466))) (q (q (w 0x94612880a28497 0x28a123c2470145 0x924051425384a6 0x96612c80a28493) (w 0x28a12dc25b0145 0x994051425d84ba 0x98613080a284cb 0x28a134c2690145)) (q (w 0x99c051426384c6 0x30e06180a284cf 0x28a11ac2350145 0xa64051424f849e) (w 0x93612680a28533 0x28a0bdc17b0145 0x2fc05140c5818a 0x31e06380a2817f))))) (q (q (q (q (w 0x28a1d6c40d0145 0xc4405143c18862 0x53e0a780a28623 0x28a1e1c3f50145) (w 0xfcc051417f82fe 0x41e08380a2878b 0x28a1cec39d0145 0xfe405140118022)) (q (w 0xf2621280a2878f 0x28a0c9c1930145 0x95c05141a5834a 0xa7614e80a284af) (w 0x28a155c2ab0145 0xaf4051428b8516 0x66e0cd80a2857b 0x28a017c02f0145))) (q (q (w 0x107c05142218442 0x2d605a80a28797 0x28a099c1330145 0x3d4051415d82ba) (w 0xf6620480a281eb 0x432051c3390145 0x7ec023814502ee 0x43600e8368808f)) (q (w 0xc20a2c1e303ad 0x7403f4031803a 0x3e600e80f880ff 0x3ca071c01d01c5) (w 0x7409f40f3803a 0x5de00e8184827f 0x5aa078c01d01e1 0x7407b416b803a)))) (q (q (q (w 0x53e00e814e81ef 0x392044c01d0111 0x7415640e5803a 0xaae00e82aa830b) (w 0x2d20cdc01d0335 0x7406040b5803a 0x5e00e80168183 0x2a2156c01d0709)) (q (w 0x36c03e401d803a 0xb3401e813e80fb 0x2a614b8267007b 0xf5219cc26704b5) (w 0xa5c165436980be 0x7960f2806e870b 0x5f2147c1fb051d 0xb609982ab005a))) (q (q (w 0xea2099c369076d 0x30c1b981330256 0x4cc1b481208267 0xdcc12b83a88267) (w 0x4cc1a1812f025a 0xd0e0a583ca8267 0xa8a1b4c03f0791 0x10f41e842418482)) (q (w 0x9660bd82588547 0x4ca16ec2dd0265 0xb7c09942d585aa 0x88e111813285bf) (w 0x4ca102c2050265 0x80409942d985b2 0x80e10181328403 0x4ca0d6c1ad0265)))))))) (q (q (q (q (q (q (q (w 0x83c09942118422 0x84e1098132841f 0x4ca112c2250265 0x6cc09941b18362) (w 0x79e0f381328367 0x4ca0f4c1e90265 0x7f409941e183c2 0x7fe0ff813283fb)) (q (w 0x4ca046c08d0265 0x8b4099408b8116 0x89e1138132845b 0x4ca114c2290265) (w 0x86c10c41338456 0x6d610d81b48433 0x252104c21b0411 0x86c0f640958436))) (q (q (w 0x86e13c831283db 0x89a115c2110595 0x51201dc2290076 0x541fe414582f6) (w 0xcc409683808627 0xdce10883848663 0x884061841302f9 0x8b60d6822c8443)) (q (w 0xe0610882d90881 0x4720a2c1b70289 0x7f415243a9818e 0xf5607b82b0854b) (w 0x6e21efc211059d 0x6e61da837f04be 0xb5416384150549 0x3be14280ee84bf)))) (q (q (q (w 0x103a079c0f3055d 0xf3419f82a58186 0xf8e095812d06de 0x10741b783570765) (w 0xf8e1f183a486af 0x1ec0af80390129 0x4b41d28429029a 0x22201cc33f00ee)) (q (w 0xe94214814d0752 0xcfc01c8359025a 0x2261ca83cc8073 0x6841b740958072) (w 0x2541d281a18256 0x68419f40398072 0x39204ac3a5025a 0x3960af8161011a))) (q (q (w 0xffc12f827107e1 0x18c18741a187a6 0xdbc04e81a10276 0x5341ab838701ca) (w 0xf3c1e88039012a 0x18e0a983ca8073 0x90204ac0390736 0x2541b78081060a)) (q (w 0xd5c1c3827b0546 0xe41cd83d1079e 0x1ec071844e8103 0x2040a583e902c2) (w 0xa6a01cc0390736 0x7bc077407b81c2 0xe41188385058a 0x17c016408187a6))))) (q (q (q (q (w 0xdbc19f842d0792 0xdba016c12b025a 0x24c0b1409584ae 0xe404ec14f0212) (w 0xbfc0d2828c81df 0xecc1b782670782 0xdba084c297056e 0xd5c08481050766)) (q (w 0x20607780810072 0xe4040802d0749 0xe61078384805b 0x90c0c083130339) (w 0x206058822f04c6 0x30c0678183020d 0x2c411782630486 0x2060168081077e))) (q (q (w 0xdbc01681b90765 0x102c155402d8102 0xfc08840818186 0x33e1cf83528163) (w 0x3be19f80570659 0x2fe11a80bf04b1 0x862082c13f059d 0xa4081410783de)) (q (w 0x954149838e8213 0x40c01480c30786 0x8c00383248053 0x95408481030816) (w 0x26408640078186 0x4941c9826b0526 0x26405a838e8133 0x954225819501b2)))) (q (q (q (w 0xa400f80c3050e 0xa9412b8007074e 0x7e093834e800f 0x87a014c0c30825) (w 0x7a4037409985da 0x9940be825c816b 0x6f206cc0f5052e 0x2e15a800b0396)) (q (w 0xed408880510635 0x43c1c4840f012e 0x2fa04bc37d0662 0x49c04b40bf84d2) (w 0x3d604680f8812f 0x57a07cc10f03b1 0x3d616d816101ea 0x444009803f0635))) (q (q (w 0x8ec093837d076e 0xfe07c8097029a 0xcca01ec2970079 0x7841a0409781de) (w 0x8fc1b740ef867e 0xc5a07cc371065e 0xfac1f380ab0642 0x38416640ab8192)) (q (w 0x40e09f811c81c3 0xcca07fc0ff007d 0x7d415c4109825a 0x8840618010821b) (w 0xc8c10283268277 0x58c100816482c7 0x5960a382be82c7 0xd120b5c23502d5)))))) (q (q (q (q (q (w 0x81c13a417d825a 0xccc00382828307 0x2f40884195825a 0xfdc01f40bd821e) (w 0x59c0078314833b 0x9a408180d10826 0x3e0bd80c3017e 0xd0400783b905f9)) (q (w 0x3461bb82fc817f 0xd040078311062a 0x342081c1270666 0xd040938333001e) (w 0x6860ee831481a3 0x8e2068c34101a2 0xbe418380af815e 0x9e415c830f0802))) (q (q (w 0x65c17e41b983ea 0x9440dc834b037b 0xccc00780d1017e 0x79c0f1833f024e) (w 0x682068c3410206 0xd141d6822f018a 0x61a068c34101a2 0x9340de41038356)) (q (w 0xd04007817b0312 0x61e0688025017e 0x61c00a80170229 0xccc06880030002) (w 0x9840b94003824e 0x6e41a280158172 0xcfc00580030696 0x84410b803108a6)))) (q (q (q (w 0x409383330682 0x606880bf018e 0x940d9824d0315 0xf1c08c801b05a2) (w 0xe063817b03ce 0x6e41a5806d05f9 0xccc0078015068a 0x2fc001833f024e)) (q (w 0xd04000814501a2 0xe18f839c8003 0x1401281710205 0xc10b82150062) (w 0xacc11982510496 0x34405f80c70002 0x86a000c34102f6 0x81c10e834b05ee))) (q (q (w 0xccc02c81c903e6 0xcac01f4003824e 0x49c199833f01d2 0x419d822f068a) (w 0xa002c0c3065e 0xd14159800502ea 0x8440d4820d045e 0x8540c680010676)) (q (w 0x1d2001c3410466 0x15c026804102a2 0x5ac03081db03da 0x49c19982530006) (w 0x85c10882b30002 0xd02001c341042a 0x24408740058826 0x474164825b04de))))) (q (q (q (q (w 0xc002812103aa 0xa7c09383330682 0x75a001c22f0002 0x59c0c2824903da) (w 0xc5415980910226 0x1400082fd046a 0x6c09383330772 0xd04001829d0242)) (q (w 0x94c128844c800b 0x4d40e3400b8566 0x44c011834b0086 0x96c165826f05aa) (w 0xcdc1a2833b053e 0x3e09f81530772 0xaec00ac09102cd 0x75c077800f048e))) (q (q (w 0x1411782b30002 0xc00583b9066e 0xc5409f81270666 0x3e11a834100c2) (w 0x3c124801505f9 0xc00583b900c2 0x4fc09383330682 0x3c1e482ba801f)) (q (w 0xc00583b9066e 0x5bc17d400f8682 0x3b40eb834b01de 0xcbc148824f05aa) (w 0x3c1e582d107be 0x2c1dc8005066e 0xacc11783450006 0xe000833b0682)))) (q (q (q (w 0xcbc16782dd00a9 0x9e420d40058796 0xc52007c2a103be 0xccc21b83770656) (w 0x25a00ac341024e 0x9f41c582b903ea 0xc0c1f28015007e 0xcdc036834b001e)) (q (w 0xa4400281a90256 0xf2c19780010676 0x1616881270666 0x9ec21a82910281) (w 0xd1412e80eb0086 0x440e9803f022e 0x30c1e4841d0122 0xad419f82fd0676))) (q (q (w 0x53419b81dd08a6 0x49c1998341000a 0xcda002c0030002 0x7441e482bb0236) (w 0xd040028003056a 0x91405b803e801f 0xd140b6827704fa 0x7d405281c105ea)) (q (w 0xcf40d481270666 0x834108800f0696 0x419d8003000a 0x104c0cd40018682) (w 0x834197800b0007 0x68c19b80b30256 0xc3411a80d3065a 0xd04000834900ae))))))) (q (q (q (q (q (q (w 0xdca002c1270666 0xd04002800f85b2 0xcea002c0010692 0x2640b782fd055a) (w 0x2c0bc83350272 0xcdc1178345052e 0xd2400781f50346 0x1419f83410002)) (q (w 0xd240d182fc800b 0x30c001400b8002 0x2cc196804b0016 0xcdc0078005041a) (w 0x49c19982350346 0xe00083490682 0xd2400180a305d5 0x68c19b40038002))) (q (q (w 0xe00083490006 0x4ac13b80a9065d 0xf8417782e9046e 0x604017834502de) (w 0x161698447037e 0x5fc01e82850319 0xa5c169830b04ca 0x63414281828017)) (q (w 0x1419f81b707b2 0xc2c19b800b0676 0xc1a582d3032e 0xd040008349052e) (w 0x30c13481668003 0x1601d81048007 0x32005c02d0721 0x3e13583eb076a)))) (q (q (q (w 0xe5c007812d0691 0x392007c3af024e 0x3a008c2dd029a 0x4bc1bc400f84ae) (w 0x4ac1bc4015801e 0xfdc0064017801e 0xf6a006c3b501f6 0x5c1d78349072a)) (q (w 0x36c06a4015802a 0x6e06d80d6802f 0xa22011c0db0175 0x37c01f402581b6) (w 0xbe078803e805b 0xfa01ec0db0215 0x36c0b44041883a 0x156079803e8097))) (q (q (w 0x8f2006c00d007d 0x3c1bc403f825a 0x11e13f804680af 0x1860ce81430221) (w 0xd3409680070659 0x7bc03640758256 0x58a036c1bf0412 0xadc03681fd034a)) (q (w 0xb5c163841505ae 0xd32036c07506a6 0xe541ad4075800e 0xd4c09580748123) (w 0x441a640758122 0xcb4096812f06a6 0x4bc1ae401180ea 0x4403a832d007e))))) (q (q (q (q (w 0xd32008c06d06be 0x4b409783530686 0xba01fc01106a2 0x4c404980730036) (w 0x16c06380c500ba 0x52c05683fb029e 0xfc196801106a2 0x4ac031834c8037)) (q (w 0x441a8801b06a6 0x4405583588023 0xd3409583528037 0x37200dc01f0036) (w 0x4440088359009a 0x6c093834f06ee 0x6e04f80468023 0x1a400fc2bd0631))) (q (q (w 0x1bc1b8402f8092 0xbf4010802f007f 0xbf4145828302b2 0x17c1b8402182b2) (w 0xfa017c319057a 0x84038802f00a2 0x86141815905fa 0x103c0e682530569)) (q (w 0xdc4010815905fa 0x26c20880a6805f 0x124035801e807f 0xbf4141837f0222) (w 0x56a00fc02102b2 0xb9417480a1019a 0xf841f682f305de 0x4dc00f837502de)))) (q (q (q (w 0xdac0a4815106ca 0x17c07c808703ee 0xdc40f481eb05ce 0x56417e812d005e) (w 0x4200fc0210506 0xbf400f8021854e 0xd9a00fc28302b2 0x38403f402f819e)) (q (w 0xa1410082af045a 0x89413a404785be 0x113c00b40498502 0x1541c080d9018a) (w 0xa0402482af00f6 0x9cc10982df052a 0xb7c14a82cb02ba 0x7f41008328802f))) (q (q (w 0x13616f83848093 0x146026822304e9 0x83c0288285034d 0x13600b804d0422) (w 0xb7c10781fd0009 0xb7c0024051809a 0x5c0044005809a 0xa5c023400980a2)) (q (w 0x2410081ad000a 0x49c1b14005809a 0x5e05a83a68013 0x3d2023c0590045) (w 0x1e4008404d829a 0x1561ca83d680a3 0x202cc1250329 0xd1c17e405b825a)))))) (q (q (q (q (q (w 0x7a02ec0c908aa 0x1c09d401f8256 0x1a60a3828e80c7 0x42027c04f0021) (w 0x7fc008406b811e 0x1c6101801080db 0x42039c2050021 0x1dc10440118116)) (q (w 0x1de13382b080eb 0x8a401d80110061 0x8c1b4831c8023 0xa41c140138026) (w 0x10c05a811705fa 0xe3418082e3086a 0x5bc09383a70746 0xe32011c3ab014a))) (q (q (w 0xaba014c127017a 0xbf201dc285035e 0x13c00b4079809a 0xe405e820a802f) (w 0x5c0cf800505b2 0x1e400f836708aa 0x20c1ea4017809a 0x99c16582cd044a)) (q (w 0x5e14b82d9002e 0x49c005816f07d9 0xe60aa82cc8017 0x1360a682e707b9) (w 0x45a00bc01700f9 0x1c1ba4079809e 0xdd203dc17d0256 0xeac0a6812f0796)))) (q (q (q (w 0x1541a2407d80f6 0x15603d83ab00fa 0x1ce16a8073058d 0x8aa03dc01f06cd) (w 0x12602483a70532 0x103c03780c50285 0xdb417e83a703d2 0x21e0ab803080fb)) (q (w 0x1f2045c1230329 0xae203ec07b0256 0x9e40fd804501fa 0x23e170807c808b) (w 0x1f4020c04106d9 0xca414a82a88123 0x2440368071002e 0xf2c0aa803c802f))) (q (q (w 0x6ec1c182690186 0xe341d3821103ce 0xa7c01183a10252 0x23c19b809100fa) (w 0x554008406d8762 0xa5c0f98339039e 0x2c06183c90796 0x89a005c21104fe)) (q (w 0x9b40d881e7002e 0xe9c108800b0742 0xec4048807d00aa 0x2e1f1806d075e) (w 0xc2008c1570871 0xe0c008844b0006 0x79c0dd8129071a 0x8c1d083a70422))))) (q (q (q (q (w 0xec400582d9001e 0x23c19b83e300fa 0xe0a001c02900e6 0xe840f380c10376) (w 0xe9c108801100d2 0x6c1c68045075e 0x1241d8400b866e 0x23c00183e30016)) (q (w 0x4603e80550122 0xe0c01981770195 0x30c0cc84130266 0x441618271004a) (w 0x55c0188127071a 0x84411582cf01ce 0x2c1d88005074e 0x24403e805507c6))) (q (q (w 0x160148003011e 0x594005c02907c5 0x1416a83b104fe 0x24404783370006) (w 0xa5c03b400380aa 0x460038000800b 0xe03e8003025a 0x5840af808d01c5)) (q (w 0xc0a682dd059a 0x49c02c838c8007 0x17c0f58026802f 0xe8418383a70086) (w 0x4f418784450802 0x4041cc401b85e2 0xbc1d883370036 0x7c1f1800300aa)))) (q (q (q (w 0x14c0f283a68037 0x22c00d833706da 0x8c210801a8047 0x108400480238002) (w 0x2600d8023065e 0x2400dc06705f9 0xcdc010836c8013 0xdb403083368047)) (q (w 0x50c03f8034804b 0x17c03a82bd0076 0x55c08381ef0062 0xa5c01c82cd0596) (w 0x7ac20c806e804f 0x8e418082e3074e 0xcdc13d80e90742 0x8541d3402983ee))) (q (q (w 0x9c16582c30322 0xd541d781bf052e 0xa4004800306da 0xcdc01180250096) (w 0xe9a004c0550006 0x7c00483e300ba 0x104004c07b0036 0x4b400880088037)) (q (w 0x2200dc01b0023 0xac0434007800e 0x7e04083cb0896 0x324219802100b1) (w 0x4a011c05b0012 0x24088810f07d6 0x8c093838d0036 0x2400f800e8027))))))))) (q (q (q (q (q (w 0xe0c20983a6803f 0xe34061844b007a 0xcdc134829f0252 0x6c004801f05c2) (w 0xdc040401f8022 0x3dc00282ff036a 0xb4c1e282cb0106 0x16007829704ce)) (q (w 0x30c1de809b0031 0xc3c1f182f90472 0x51c0fc82c100d2 0x99c00283b104fe) (w 0x3c0038127071a 0x154009801b0012 0xc008801f0742 0xcdc042800a800b))) (q (q (w 0x7c1d0800505c2 0x15400480130022 0x95c1b140058006 0xe4a003c127000a) (w 0x4bc199814d05ce 0x1e0028127000e 0x12004c11b0009 0x10dc01f400b84ae)) (q (w 0x10c0a682f9022e 0xdc4086818f061e 0x43c0628046801f 0xdbc0a6811d0222) (w 0x9fc0d18057001e 0x154004800b06f6 0x2e00380050006 0x3e00a81a30009)))) (q (q (q (w 0x2008c021000d 0x440058013825e 0x2402683ba8023 0x660058015800a) (w 0x6400883610715 0xc02a800b001e 0x1412b837a8017 0x109a004c0150012)) (q (w 0xd22007c2db01fe 0x140d1800d801a 0xfba008c00b000e 0xc240284015805a) (w 0x1e4035809b002a 0x4413c8001009e 0x2c003800500aa 0x108404440118012))) (q (q (w 0xbe405781c4802b 0x6615c830f0802 0x2740068279002a 0xc008800103f2) (w 0x2c00380550012 0x7d400c4001800a 0x340f88094801b 0x154007805704f2)) (q (w 0x1400480070016 0x6000812f0006 0x7400040038172 0x1e1d68000800b) (w 0x2004c1930001 0x4241c6400180c6 0x95c0e1842a8017 0x34093800a801b))))) (q (q (w 0x534173838e8017 0x192005c0170016 0x30c0008111000e 0x1e05883188003) (w 0x4c0038003021d 0x53408f811d018a 0x2c00082fd0002 0x43c1da80048003)) (w 0x580010012 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2369356 : (runProg 5 (evenMask 217) (s2369356,get4 s2369356 0) p2369356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  intro h28 h44 h59 h60 h64 h89 h91 h94 h122 h125 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u65 := Z2
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u59 (R u28 Z3061 28) 59) 60)
  have u69 := Z3894
  have good : Claims4 f s2369356 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2369,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),Z2781,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1224,Z3782,Z1224,Z1224⟩,⟨Z1818,Z4002,Z1818,Z1818⟩⟩,⟨⟨Z178,(R (R Z2461 u44 44) u64 64),Z178,Z178⟩,⟨Z891,(R (R Z2880 u52 52) u64 64),Z891,Z891⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z3920,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4067,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R Z436 u89 89),(R Z2589 u122 122),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z948 91),(R (R Z3184 u58 58) u64 64),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1515,(R Z3952 u43 43),Z1515,Z1515⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),Z4115,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u91 Z535 91),Z2676,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u71 Z1163 71),Z3333,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1655 u92 92) u94 94),Z3980,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,Z2250⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2377,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z2802,Z787,Z787⟩,⟨Z1228,Z3861,Z1228,Z1228⟩,⟨Z1868,(R Z4009 u43 43),Z1868,Z1868⟩⟩,⟨⟨Z184,Z2484,Z184,Z184⟩,⟨Z899,Z2906,Z899,Z899⟩,⟨(R u60 (R u28 Z1410 28) 60),Z3932,(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,⟨Z2028,Z4072,Z2028,Z2028⟩⟩,⟨⟨Z469,Z2623,Z469,Z469⟩,⟨Z970,(R u127 Z3257 127),Z970,Z970⟩,⟨Z1553,Z3956,Z1553,Z1553⟩,⟨(R Z2168 u122 122),Z4125,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨Z574,Z2683,Z574,Z574⟩,⟨Z1195,Z3619,Z1195,Z1195⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3986,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2256⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z2414 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z798,Z2806,Z798,Z798⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3877,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1895 101),Z4025,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z2523 121),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z905,Z2910,Z905,Z905⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3941,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2054,Z4077,Z2054,Z2054⟩⟩,⟨⟨Z480,Z2633,Z480,Z480⟩,⟨(R Z1021 u92 92),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u127 Z1589 127),Z3964,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2209,Z4136,Z2209,Z2209⟩⟩,⟨⟨(R Z596 u92 92),(R u101 Z2729 101),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1210,Z3713,Z1210,Z1210⟩,⟨Z1751,(R Z3991 u43 43),Z1751,Z1751⟩,(R u101 Z2313 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2430,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z859 u89 89),(R u127 Z2843 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u91 Z1384 91),Z3900,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z1934 101),Z4050,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z2563 u49 49) u52 52) u58 58),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z910,(R (R (R Z3179 u58 58) u61 61) u64 64),Z910,Z910⟩,⟨Z1504,Z3947,Z1504,Z1504⟩,⟨(R u121 Z2100 121),(R Z4094 u51 51),(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z486,(R Z2644 u123 123),Z486,Z486⟩,⟨(R Z1073 u69 69),(R u127 Z3298 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1606,Z3971,Z1606,Z1606⟩,⟨(R Z2219 u123 123),(R (R Z4142 u43 43) u51 51),(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨(R Z704 u94 94),Z2764,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1217,Z3763,Z1217,Z1217⟩,⟨Z1760,Z3995,Z1760,Z1760⟩,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2370,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z2790,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1225,Z3827,Z1225,Z1225⟩,⟨Z1848,Z4004,Z1848,Z1848⟩⟩,⟨⟨Z179,Z2462,Z179,Z179⟩,⟨Z892,(R (R Z2881 u52 52) u64 64),Z892,Z892⟩,⟨(R u28 Z1405 28),Z3922,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4069,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z440,(R Z2591 u122 122),Z440,Z440⟩,⟨(R u91 Z952 91),(R (R Z3205 u122 122) u125 125),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1516,Z3953,Z1516,Z1516⟩,⟨(R (R Z2139 u41 41) u44 44),(R Z4117 u43 43),(R (R Z2139 u41 41) u44 44),(R (R Z2139 u41 41) u44 44)⟩⟩,⟨⟨(R u91 Z538 91),Z2677,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u71 Z1165 71),Z3337,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1657 u92 92),Z3981,(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2251⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z788,Z2803,Z788,Z788⟩,⟨Z1232,Z3874,Z1232,Z1232⟩,⟨Z1869,Z4015,Z1869,Z1869⟩⟩,⟨⟨Z186,Z2485,Z186,Z186⟩,⟨Z901,Z2907,Z901,Z901⟩,⟨(R u60 (R u28 Z1412 28) 60),Z3936,(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z2050,Z4073,Z2050,Z2050⟩⟩,⟨⟨Z472,Z2624,Z472,Z472⟩,⟨(R Z1017 u92 92),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u91 Z1580 91),Z3958,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2197,Z4129,Z2197,Z2197⟩⟩,⟨⟨Z576,Z2689,Z576,Z576⟩,⟨Z1197,Z3708,Z1197,Z1197⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3987,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2258⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z2418 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,Z2833,Z801,Z801⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3878,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1896 101),(R Z4026 u43 43),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z2525 121),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z906,(R u121 Z2942 121),Z906,Z906⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3942,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2055,Z4084,Z2055,Z2055⟩⟩,⟨⟨Z482,Z2636,Z482,Z482⟩,⟨(R Z1022 u92 92),(R u127 Z3292 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z3965,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2211,Z4138,Z2211,Z2211⟩⟩,⟨⟨(R Z647 u69 69),(R u101 Z2745 101),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1212,Z3715,Z1212,Z1212⟩,⟨Z1754,Z3992,Z1754,Z1754⟩,Z2329⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2435,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R u127 Z2847 127),Z864,Z864⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z3902,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R u101 Z1936 101),Z4056,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z2565 u49 49) u52 52) u58 58),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z913,(R (R (R Z3180 u58 58) u61 61) u64 64),Z913,Z913⟩,⟨Z1509,Z3948,Z1509,Z1509⟩,⟨(R u121 Z2106 121),Z4096,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u91 Z522 91),(R Z2645 u123 123),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1076,(R u127 Z3299 127),Z1076,Z1076⟩,⟨(R Z1630 u64 64),(R Z3972 u43 43),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2220 u123 123),(R Z4143 u43 43),(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨(R u71 Z736 71),Z2766,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1220,Z3776,Z1220,Z1220⟩,⟨Z1799,Z3997,Z1799,Z1799⟩,Z2348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z771,Z2793,Z771,Z771⟩,⟨Z1226,Z3828,Z1226,Z1226⟩,⟨Z1858,Z4007,Z1858,Z1858⟩⟩,⟨⟨Z180,Z2463,Z180,Z180⟩,⟨Z894,(R (R Z2885 u52 52) u64 64),Z894,Z894⟩,⟨(R u60 (R u28 Z1407 28) 60),(R Z3924 u43 43),(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4070,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z453,(R Z2592 u122 122),Z453,Z453⟩,⟨(R u91 Z958 91),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1519,Z3954,Z1519,Z1519⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z4121,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩,⟨⟨Z541,Z2679,Z541,Z541⟩,⟨(R u71 Z1172 71),Z3339,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3983,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2253⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z794,Z2804,Z794,Z794⟩,⟨(R (R Z1313 u25 25) u58 58),Z3875,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 Z1889 101),Z4019,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z187,Z2487,Z187,Z187⟩,⟨Z902,Z2908,Z902,Z902⟩,⟨(R u60 (R u28 Z1413 28) 60),Z3939,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨Z2051,(R Z4074 u51 51),Z2051,Z2051⟩⟩,⟨⟨Z476,Z2627,Z476,Z476⟩,⟨(R Z1018 u92 92),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z3960,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2198,(R Z4132 u43 43),Z2198,Z2198⟩⟩,⟨⟨(R Z593 u92 92),Z2692,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1200,Z3710,Z1200,Z1200⟩,⟨Z1712,Z3989,Z1712,Z1712⟩,(R Z2275 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z2420 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R u127 Z2834 127),Z806,Z806⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3896,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u101 Z1901 101),(R Z4029 u51 51),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z2529 121),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z907,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z907,Z907⟩,⟨Z1502,Z3944,Z1502,Z1502⟩,⟨Z2059,Z4086,Z2059,Z2059⟩⟩,⟨⟨Z483,(R Z2641 u123 123),Z483,Z483⟩,⟨(R Z1070 u69 69),(R u127 Z3293 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z3967,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2214,(R Z4140 u43 43),Z2214,Z2214⟩⟩,⟨⟨(R Z649 u69 69),(R Z2748 u125 125),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1213,Z3759,Z1213,Z1213⟩,⟨Z1756,Z3993,Z1756,Z1756⟩,Z2341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2456 u44 44) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,(R u127 Z2850 127),Z877,Z877⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z3910,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 Z1937 101),Z4063,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2567 u52 52) u58 58),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z945 91),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1510,Z3950,Z1510,Z1510⟩,⟨Z2112,Z4100,Z2112,Z2112⟩⟩,⟨⟨(R u91 Z525 91),(R Z2646 u123 123),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1089,(R u127 Z3300 127),Z1089,Z1089⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z3975 u51 51),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2221 u123 123),(R Z4145 u43 43),(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u71 Z739 71),Z2768,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1222,Z3778,Z1222,Z1222⟩,⟨Z1813,Z3999,Z1813,Z1813⟩,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,Z2801,Z774,Z774⟩,⟨Z1227,Z3830,Z1227,Z1227⟩,⟨Z1867,Z4008,Z1867,Z1867⟩⟩,⟨⟨Z183,Z2482,Z183,Z183⟩,⟨Z895,Z2896,Z895,Z895⟩,⟨(R u60 (R u28 Z1409 28) 60),(R Z3930 u51 51),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4071 u43 43),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z459,Z2621,Z459,Z459⟩,⟨(R u91 Z961 91),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1520,(R Z3955 u51 51),Z1520,Z1520⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z4123 u51 51),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩⟩,⟨⟨Z546,Z2680,Z546,Z546⟩,⟨(R u71 Z1175 71),Z3566,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3984,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2254⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2411 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,Z2805,Z796,Z796⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3876,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1892 101),Z4024,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z189,(R u121 Z2516 121),Z189,Z189⟩,⟨Z904,Z2909,Z904,Z904⟩,⟨(R u60 (R u28 Z1414 28) 60),Z3940,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,⟨Z2053,Z4075,Z2053,Z2053⟩⟩,⟨⟨Z478,Z2632,Z478,Z478⟩,⟨(R Z1020 u92 92),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u127 Z1588 127),Z3962,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2205,Z4134,Z2205,Z2205⟩⟩,⟨⟨(R Z595 u92 92),(R Z2699 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1209,Z3712,Z1209,Z1209⟩,⟨Z1726,Z3990,Z1726,Z1726⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z2427 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R u127 Z2837 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3898,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4030,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z2562 u49 49) u52 52) u58 58),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z908,Z3158,Z908,Z908⟩,⟨Z1503,Z3945,Z1503,Z1503⟩,⟨(R u121 Z2093 121),(R Z4088 u43 43),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z485,(R Z2642 u123 123),Z485,Z485⟩,⟨(R Z1072 u69 69),(R u127 Z3294 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z3970,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2217 u123 123),(R Z4141 u43 43),(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨Z652,Z2753,Z652,Z652⟩,⟨Z1215,Z3762,Z1215,Z1215⟩,⟨Z1758,(R Z3994 u51 51),Z1758,Z1758⟩,Z2342⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2458 u44 44) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z2859,Z882,Z882⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z3914,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 Z1939 101),Z4066,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2588 u122 122),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z947,(R (R Z3183 u58 58) u61 61),Z947,Z947⟩,⟨Z1513,Z3951,Z1513,Z1513⟩,⟨Z2117,Z4105,Z2117,Z2117⟩⟩,⟨⟨(R u91 Z529 91),Z2674,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1114,Z3304,Z1114,Z1114⟩,⟨(R (R Z1654 u92 92) u94 94),Z3978,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z2222 u123 123),Z4151,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u71 Z740 71),Z2771,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1223,Z3780,Z1223,Z1223⟩,⟨Z1817,Z4001,Z1817,Z1817⟩,Z2359⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369356 ok2369356)
