import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214362166) (lf 155653) (lf 155653)) (lf 15503646887) (lf 119310502125765) (lf 67076786634802)) (node (node (lf 9961593105864873607174) (lf 1966159) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 46734814781461) (lf 141304359002305)) (node (lf 118209782145171) (lf 9076626847213796245654) (lf 69825498701911) (lf 3260743)) (node (lf 10625756950164884619280) (lf 35738356260913) (lf 1974473) (lf 98966247473176))) (node (node (node (lf 2483134469) (lf 12885549120) (lf 2483134469) (lf 2483134469)) (lf 1342130966160039970) (lf 1925315) (lf 9224480056518695862450)) (node (node (lf 5435957257) (lf 16107880534) (lf 5435957257) (lf 5435957257)) (lf 12953460881) (lf 9076798002144061571270) (lf 3293443)) (node (lf 972865490711134344) (lf 101717107974297) (lf 9371954918371161129118) (lf 3318163)) (node (lf 123708011454609) (lf 1153027620231119024) (lf 59930162339885) (lf 12080873524))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 59926672416805) (lf 909391) (lf 1702429936633856090)) (node (node (lf 5570224147) (lf 17047617662) (lf 5570224147) (lf 5570224147)) (lf 12282388643) (lf 1008925627771322520) (lf 3326223)) (node (lf 10805813389) (lf 137450900242586) (lf 7181492323) (lf 11543085063)) (node (lf 1351717) (lf 55531042054213) (lf 9298240007368016167084) (lf 98967589650476))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693858444) (lf 8265082710607389065360) (lf 69827243532351)) (node (lf 47830433718291) (lf 134152768102564) (lf 15101239501) (lf 3195179)) (node (lf 10671579287) (lf 12953575583) (lf 61029808365639) (lf 14362001415)) (node (lf 15369347237) (lf 56630687899719) (lf 9372026984762366017742) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 13893025846) (lf 1204357) (lf 1204357)) (lf 1368229) (lf 7969930299079227113608) (lf 2007251)) (node (node (lf 1695889) (lf 17046683727) (lf 1695889) (lf 1695889)) (lf 11879702701) (lf 5704810516) (lf 141304224686305)) (node (lf 7896026205551422750854) (lf 35737953558581) (lf 52232909938719) (lf 3293515)) (node (lf 106113677910169) (lf 35737953509409) (lf 7315742763) (lf 13087473688))) (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (lf 129204227498147) (lf 7315529805) (lf 16443547861)) (node (node (lf 2951695242168969035784) (lf 126458870415456) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8855301943827497320592) (lf 9076798002144061472918) (lf 3211529)) (node (lf 972878685320454280) (lf 12953526453) (lf 6510329888) (lf 3211631)) (node (lf 6644080675) (lf 1153027619828400288) (lf 132507057873069) (lf 1597596))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 2213825486369090469900) (lf 1958095) (lf 2072827)) (node (lf 945853788618670227) (lf 1482805) (lf 1827035) (lf 3211543)) (node (lf 4228128799) (lf 173726931255340) (lf 15772475619) (lf 12214255623)) (node (lf 29140078338053) (lf 55531042021381) (lf 1957999) (lf 13087637548))) (node (node (node (lf 95117487743109) (lf 16913072200) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 6107603027) (lf 69827176415294)) (node (lf 47832446984211) (lf 30239992635415) (lf 15101173917) (lf 3178813)) (node (lf 14966579351) (lf 140200686117047) (lf 56631426072614) (lf 15301640199)) (node (lf 99517413499013) (lf 127008023060679) (lf 17248952559) (lf 109963242962996)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 1368201) (lf 12175328519692063703106) (lf 2023635)) (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 52232641470487) (lf 1157564759124345056)) (node (lf 252215324504653832) (lf 4362543159) (lf 123710025195735) (lf 3244369)) (node (lf 106113677893785) (lf 292768064398032928) (lf 4501501009324950700074) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 16913006656) (lf 13221601413) (lf 13221601413)) (lf 15771984035) (lf 1679557) (lf 17114783975)) (node (node (lf 14026940557) (lf 126459138850916) (lf 14026940557) (lf 14026940557)) (lf 3557187603) (lf 119311441764505) (lf 3178765)) (node (lf 10537361555) (lf 864792845495992472) (lf 17248821471) (lf 3252619)) (node (lf 3615787041520735256611) (lf 811075) (lf 132507057823949) (lf 14228357204))) (node (node (node (lf 9740205138888510980100) (lf 1966275) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3984766962290204639244) (lf 53331750363153) (lf 2056427)) (node (lf 29138736029701) (lf 270246767524986900) (lf 14967070931) (lf 3178785)) (node (lf 4228112407) (lf 69823350956087) (lf 1876069) (lf 1105987)) (node (lf 10773348923200854310916) (lf 117111478853765) (lf 13503516619794991923246) (lf 116559775957036))) (node (node (node (lf 95118293049477) (lf 14362001487) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 6107586579) (lf 9445881521099734106334)) (node (lf 84023517546408279781031942) (lf 252231819058266134) (lf 16980287645) (lf 3309885)) (node (lf 35736342749209) (lf 12819292319) (lf 16175128805) (lf 1966087)) (node (lf 56628540137507) (lf 1646665) (lf 17248952497) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 139650191573046) (lf 873787397950718084) (lf 873787397950718084)) (lf 1515697) (lf 1925325) (lf 2056371)) (node (node (lf 2214731789) (lf 139652204838996) (lf 2214731789) (lf 2214731789)) (lf 16174686381) (lf 51682885550102) (lf 3195139)) (node (lf 119307817394327) (lf 3825639449) (lf 140202833862815) (lf 3162463)) (node (lf 123708011454621) (lf 141300197744817) (lf 15772442795) (lf 16107372568))) (node (node (node (lf 73735) (lf 1695939) (lf 73735) (lf 73735)) (lf 33538393350187) (lf 1695823) (lf 16577781943)) (node (node (lf 7674638256168252833928) (lf 16108011622) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482931) (lf 123709622493337) (lf 3211535)) (node (lf 14698111123) (lf 104465551409306) (lf 123709622460577) (lf 10200743943)) (node (lf 15235063971) (lf 1859779) (lf 139104127590605) (lf 15436316774))) (node (node (node (lf 10268778629) (lf 17047249022) (lf 10268778629) (lf 10268778629)) (lf 792728653582860428) (lf 132505178579089) (lf 1153060609606975724)) (node (lf 10182836929063844724740) (lf 1098979476296319140) (lf 15101288605) (lf 3211559)) (node (lf 10805829787) (lf 69823216672799) (lf 59380406452260) (lf 1105999)) (node (lf 99517413499043) (lf 7822338331541218279556) (lf 132507192090799) (lf 126455380754476))) (node (node (node (lf 918820095555379332) (lf 15301640271) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 14698602707) (lf 9445881518900173848766)) (node (lf 100615985504407) (lf 135801968320663) (lf 1826911) (lf 3178821)) (node (lf 53328528744465) (lf 140200551833775) (lf 1892553) (lf 17046683655)) (node (lf 10847144912193109417990) (lf 43985364631620) (lf 1007667) (lf 16107601972))))) (node (node (node (node (node (lf 286739) (lf 13087719478) (lf 286739) (lf 286739)) (lf 127005875298467) (lf 14564270279) (lf 2023669)) (node (node (lf 1187975) (lf 1966287) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 5704925252) (lf 141304358904033)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 53332690001951) (lf 3342663)) (node (lf 88521357631641) (lf 35738356260897) (lf 131956832239816) (lf 100065759117336))) (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 11745468587) (lf 1925339) (lf 16980549861)) (node (node (lf 3288604689) (lf 16913186902) (lf 3288604689) (lf 3288604689)) (lf 16174817457) (lf 8191327264458147414166) (lf 3326211)) (node (lf 972878685320454294) (lf 12953526455) (lf 1843297) (lf 3342687)) (node (lf 8265006124671624773776) (lf 1153027620231119008) (lf 13429720636300764741676) (lf 12215091254))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 59927477755949) (lf 1712335) (lf 17114833147)) (node (node (lf 3025491222364862709779) (lf 17047715966) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282388627) (lf 1794139) (lf 3178773)) (node (lf 87971467575436) (lf 1126004372394033306) (lf 6913024035) (lf 11543830572)) (node (lf 29140078338083) (lf 46734143692805) (lf 8855504637150434525356) (lf 100067101294636))) (node (node (node (lf 13490135177) (lf 125357748158536) (lf 13490135177) (lf 13490135177)) (lf 1433647) (lf 8855446076609906966672) (lf 69826438225983)) (node (lf 30238650343447) (lf 1499191) (lf 16980386005) (lf 3178801)) (node (lf 12819095707) (lf 17114341567) (lf 61029808136231) (lf 14362402902)) (node (lf 12148056197) (lf 98530627489893313900199942) (lf 8855513644349823500462) (lf 105565196386356)))) (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (lf 12416589991) (lf 876621) (lf 2007219)) (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 16443449557) (lf 141304224686273)) (node (lf 1253401) (lf 31339772813337) (lf 69825364418591) (lf 3342667)) (node (lf 123705863954585) (lf 292768064666533936) (lf 7449960547) (lf 109961363914776))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 15772000427) (lf 7315497029) (lf 16443547829)) (node (node (lf 9731940489) (lf 16107962464) (lf 9731940489) (lf 9731940489)) (lf 1466419) (lf 9076798001593970114710) (lf 3227913)) (node (lf 1269787) (lf 106115288703129) (lf 53332622835744) (lf 3285391)) (node (lf 2886000675) (lf 565315) (lf 139104127639781) (lf 13423050824))) (node (node (node (lf 40133852209157) (lf 15435874371) (lf 40133852209157) (lf 40133852209157)) (lf 3984766962290204688420) (lf 1712209) (lf 17114816747)) (node (lf 29138736029715) (lf 31339638464533) (lf 1794259) (lf 3227927)) (node (lf 6375612447) (lf 1564735) (lf 15504007331) (lf 12214919222)) (node (lf 55528894341157) (lf 97926090784102505085681668) (lf 69826438324327) (lf 109962706092076))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 5704933395) (lf 69826371108926)) (node (lf 47832447049751) (lf 34638307581975) (lf 16980385949) (lf 3195197)) (node (lf 14966841503) (lf 140200686117039) (lf 60480052314150) (lf 15301927012)) (node (lf 125905692565637) (lf 7896134315035445444742) (lf 16175194289) (lf 12080242740)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 1450149) (lf 1695949) (lf 2023603)) (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 51682885648454) (lf 1157564758318907584)) (node (lf 252219172996694024) (lf 3825655833) (lf 140202833862875) (lf 3342673)) (node (lf 123705863938201) (lf 292766964886405152) (lf 16040960235) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 15906480325) (lf 17114783959)) (node (node (lf 10805715081) (lf 16107995236) (lf 10805715081) (lf 10805715081)) (lf 3691405347) (lf 123709622509769) (lf 3195149)) (node (lf 14698127515) (lf 12819259547) (lf 15101321377) (lf 3187075)) (node (lf 11208532131) (lf 1614019) (lf 139104396091597) (lf 14362574934))) (node (node (node (lf 84122371432581) (lf 2064451) (lf 84122371432581) (lf 84122371432581)) (lf 97318390292645) (lf 12396576851988690042896) (lf 2056411)) (node (lf 46730922074117) (lf 252230719546621972) (lf 14967070875) (lf 3244321)) (node (lf 6375596055) (lf 69823350956079) (lf 59380406698052) (lf 1597575)) (node (lf 11611185315) (lf 125908377247941) (lf 13503584176538449985582) (lf 117659287601196))) (node (node (node (lf 112710479093893) (lf 14362992726) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 102157552558725185994768402) (lf 9445881521099734106302)) (node (lf 87421443301523) (lf 279253966913847318) (lf 16980222109) (lf 3326269)) (node (lf 53328528793625) (lf 17114325175) (lf 1892581) (lf 1966215)) (node (lf 56628540203047) (lf 44535120453701) (lf 9445818464107209818288) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 828759099600830600) (lf 1794255) (lf 1859795)) (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 122610110882003) (lf 3227907)) (node (lf 119307280507017) (lf 4362543129) (lf 140202699612375) (lf 3211615)) (node (lf 106113677861009) (lf 141300197744801) (lf 9224444023324234498218) (lf 16912678936))) (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 33538124898341) (lf 663631) (lf 16577650871)) (node (node (lf 1204243) (lf 16913317990) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 119311307448473) (lf 3244303)) (node (lf 981871590655615122) (lf 137451705614506) (lf 9445746397715736690848) (lf 10201653272)) (node (lf 11476983971) (lf 1613893) (lf 139104127590573) (lf 1966236))) (node (node (node (lf 110511187370117) (lf 13893173320) (lf 110511187370117) (lf 110511187370117)) (lf 1062946280693907620) (lf 132506252353737) (lf 2089087)) (node (lf 10182981044251920580612) (lf 134152768102578) (lf 16980336853) (lf 3227943)) (node (lf 10805829783) (lf 11732696719070564040734) (lf 15906676933) (lf 1695879)) (node (lf 125905692565667) (lf 8412634141899923931268) (lf 140203907735783) (lf 16107536428))) (node (node (node (lf 918828891648401540) (lf 15302516836) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 14430134419) (lf 9408965512754617893054)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 53332690034775) (lf 3195205)) (node (lf 53330676293657) (lf 140200551833759) (lf 16175112393) (lf 17046757502)) (node (lf 12282290339) (lf 40136872591368) (lf 811091) (lf 16912908340))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963377180726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 14564270277) (lf 2056437)) (node (node (lf 1302673) (lf 2064463) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 5704925204) (lf 141304358904001)) (node (lf 6715326495144419672198) (lf 9076653868811560468630) (lf 69825498701855) (lf 3195211)) (node (lf 106113677910173) (lf 35738356162593) (lf 1925227) (lf 105563317338136))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 129204361732267) (lf 1053962173398220994) (lf 16980549845)) (node (node (lf 5436088337) (lf 139652339056726) (lf 5436088337) (lf 5436088337)) (lf 16174686353) (lf 9076798002144061571222) (lf 3350935)) (node (lf 972878684850667656) (lf 106115288719513) (lf 53332689952801) (lf 3309933)) (node (lf 1335331) (lf 1153027620231053472) (lf 132507057873125) (lf 12886179904))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 33538124849165) (lf 1695943) (lf 16980599019)) (node (lf 10403111059) (lf 1466531) (lf 6376087635) (lf 3195157)) (node (lf 1302559) (lf 35738221977645) (lf 7181459491) (lf 12080021511)) (node (lf 55528357404707) (lf 55530236715013) (lf 9298226494919463764140) (lf 105564659515436))) (node (node (node (lf 1207006482650996740) (lf 126457259802696) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 1728595) (lf 69827176546398)) (node (lf 47830836387863) (lf 34638441930775) (lf 15101239453) (lf 3211569)) (node (lf 14966579355) (lf 106115691372719) (lf 60480052543558) (lf 15033171975)) (node (lf 15369412773) (lf 98531217785703672605851654) (lf 9372026984762365821102) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 1450151) (lf 876611) (lf 2056439)) (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 1098997070630109380) (lf 141304224555201)) (node (lf 18143619768341) (lf 3825655861) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 123708011454623) (lf 292768064666533920) (lf 8255299691) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 11745452195) (lf 7315496973) (lf 16443416757)) (node (node (lf 10805715085) (lf 16913268832) (lf 10805715085) (lf 10805715085)) (lf 3691421747) (lf 123709622509781) (lf 3293449)) (node (lf 87421711769747) (lf 12416622745) (lf 6510215200) (lf 3309935)) (node (lf 3422871587) (lf 581699) (lf 139104127639725) (lf 1278031))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 3984712917445207425036) (lf 53331750395977) (lf 17114816731)) (node (lf 46730922074131) (lf 33538661720085) (lf 2056411) (lf 3277079)) (node (lf 2080595991) (lf 35738356211759) (lf 15772442787) (lf 12885426183)) (node (lf 55528357404677) (lf 97926681079912863791333380) (lf 69826438324271) (lf 11543371820))) (node (node (node (lf 112710479126669) (lf 14227767375) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 6107619411) (lf 141304358887647)) (node (lf 84022336846697872777953286) (lf 279253966913945638) (lf 16980287693) (lf 3244349)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 16040911047) (lf 15435874311)) (node (lf 1368103) (lf 8486430125394151096454) (lf 17248952557) (lf 13893009460)))) (node (node (node (node (lf 1597587) (lf 16107618358) (lf 1597587) (lf 1597587)) (lf 1515685) (lf 1679555) (lf 2056419)) (node (node (lf 927837191354318982) (lf 16107864148) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460909) (lf 51682885648406) (lf 1157563658807279808)) (node (lf 252219172996677640) (lf 35737953542169) (lf 123710025195679) (lf 3195219)) (node (lf 106113677893777) (lf 106115691389105) (lf 15906726059) (lf 125354526933016))) (node (node (node (lf 882795696314450053) (lf 13423370312) (lf 882795696314450053) (lf 882795696314450053)) (lf 1417261) (lf 1941709) (lf 17114783927)) (node (node (lf 11879587985) (lf 16913301604) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 123709622509721) (lf 3244301)) (node (lf 10671579283) (lf 12819194011) (lf 17248821465) (lf 3195259)) (node (lf 11476967587) (lf 1630403) (lf 139104396091565) (lf 15033663584))) (node (node (node (lf 9731907717) (lf 2064579) (lf 9731907717) (lf 9731907717)) (lf 95119232770189) (lf 12396644407632502292496) (lf 17249050869)) (node (lf 46732801155093) (lf 270246767524872212) (lf 14698569883) (lf 3277089)) (node (lf 6375858207) (lf 69823350956063) (lf 59380406698020) (lf 13422878792)) (node (lf 12148056227) (lf 125908377182341) (lf 132507192090855) (lf 123156845821996))) (node (node (node (lf 112711552835717) (lf 15033172047) (lf 112711552835717) (lf 112711552835717)) (lf 11745452199) (lf 14430150867) (lf 9445881521099733975230)) (node (lf 100615582834835) (lf 105015642742935) (lf 1135030266031145164) (lf 3277119)) (node (lf 53330676293663) (lf 17114325167) (lf 16175128777) (lf 2064391)) (node (lf 10846928735012479320070) (lf 44535120453641) (lf 1007715) (lf 125356405981236)))) (node (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 1925327) (lf 1859763)) (node (node (lf 2214731785) (lf 125358687682646) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 122610110881943) (lf 3252619)) (node (lf 119309428072601) (lf 106115288719541) (lf 140202699579551) (lf 3244383)) (node (lf 123705863905425) (lf 141300197630113) (lf 1941613) (lf 139648178307096))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 59927477723179) (lf 647239) (lf 8523833451)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 123709622395033) (lf 3260687)) (node (lf 10805813403) (lf 137451705614490) (lf 6913040483) (lf 1277959)) (node (lf 15235113123) (lf 46734412161093) (lf 139104127393965) (lf 2064540))) (node (node (node (lf 13490004101) (lf 116561655005256) (lf 13490004101) (lf 13490004101)) (lf 1062946280693907596) (lf 123709085524113) (lf 69827243663455)) (node (lf 1237015) (lf 1098979476296319140) (lf 14698586269) (lf 3260711)) (node (lf 12819112095) (lf 12953575607) (lf 9003074083391570215076) (lf 14227767303)) (node (lf 12148121765) (lf 8412670172895966150788) (lf 140203907735727) (lf 16912842796))) (node (node (node (lf 918828892453707908) (lf 15435874383) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 8043744303020015894674) (lf 141304359002353)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 69825498701915) (lf 3211591)) (node (lf 53330676293649) (lf 9371810785588483047582) (lf 1974501) (lf 10470227992)) (node (lf 15503515811) (lf 43985364631560) (lf 811059) (lf 139650057355316))))) (node (node (node (node (node (lf 1106053) (lf 12214460470) (lf 1106053) (lf 1106053)) (lf 11879637157) (lf 14564335817) (lf 2007267)) (node (node (lf 1433745) (lf 2064591) (lf 1433745) (lf 1433745)) (lf 1369121227842879504) (lf 46734747664404) (lf 141304358772929)) (node (lf 7895918115861830975622) (lf 1515577) (lf 69825364451415) (lf 3244363)) (node (lf 123705863954589) (lf 35738221944865) (lf 7449976939) (lf 10201096216))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 11611234467) (lf 5436448837) (lf 16980549813)) (node (node (lf 5436219409) (lf 125359358771296) (lf 5436219409) (lf 5436219409)) (lf 132504104607889) (lf 9076770979996205891734) (lf 3178761)) (node (lf 7969822190145161576584) (lf 12416639129) (lf 6510329936) (lf 3162479)) (node (lf 2617548835) (lf 9445602264933327044768) (lf 139104396091627) (lf 1278019))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 59927477723173) (lf 1827023) (lf 16980599003)) (node (lf 14161240211) (lf 1466515) (lf 8255168603) (lf 3277077)) (node (lf 2214846487) (lf 173727132655660) (lf 15772459235) (lf 12080701492)) (node (lf 55528894275619) (lf 55531042086981) (lf 9298240007367613317292) (lf 11543273516))) (node (node (node (lf 86321394720901) (lf 16107765832) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 5839167571) (lf 69827176546366)) (node (lf 47832447000599) (lf 34638307680279) (lf 16980385997) (lf 3260721)) (node (lf 12819095703) (lf 106115691372703) (lf 60480052543526) (lf 15033491552)) (node (lf 15369281669) (lf 98531217821735768159698950) (lf 9372022478413690945710) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 1515687) (lf 876635) (lf 2023651)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 1761367) (lf 141303419248833)) (node (lf 252219172996694036) (lf 35737953558553) (lf 105785658223678075989245982) (lf 3211601)) (node (lf 88521223381137) (lf 292768064666468384) (lf 7449960491) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 16107700288) (lf 11074117765) (lf 11074117765)) (lf 15772016811) (lf 1712333) (lf 1135041811574325428)) (node (node (lf 11879456909) (lf 139653010145376) (lf 11879456909) (lf 11879456909)) (lf 3557187619) (lf 119311441764553) (lf 3326217)) (node (lf 10671595675) (lf 12953526425) (lf 15101321425) (lf 3342703)) (node (lf 6644097059) (lf 680003) (lf 139104396091621) (lf 1695900))) (node (node (node (lf 9739988966106397196292) (lf 1966147) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3984766962290204688396) (lf 53331750395921) (lf 2089211)) (node (lf 46732801122323) (lf 270246767524986916) (lf 1794203) (lf 3326231)) (node (lf 6375596059) (lf 35738356211743) (lf 8634112179769926238370) (lf 12886007872)) (node (lf 55528894275589) (lf 112713432342661) (lf 69826438291503) (lf 13892943916))) (node (node (node (lf 112711552868493) (lf 14228774996) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 5839151123) (lf 141304358887615)) (node (lf 84023517438318590189256710) (lf 279253966913945622) (lf 14295867549) (lf 3277117)) (node (lf 1318945) (lf 12819292335) (lf 9076870067985174806694) (lf 15436144742)) (node (lf 30239724199971) (lf 8486466157489704943750) (lf 17248952529) (lf 116560312827956)))) (node (node (node (node (lf 1597603) (lf 16912924726) (lf 1597603) (lf 1597603)) (lf 1351817) (lf 1794253) (lf 2056403)) (node (node (lf 1187857) (lf 16913170516) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 47834259308566) (lf 3162371)) (node (lf 88520954929289) (lf 4362543157) (lf 140202833862871) (lf 3277139)) (node (lf 123705863938193) (lf 141300197744825) (lf 16040943787) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 1695811) (lf 1105927) (lf 1105927)) (lf 26941055131685) (lf 1679501) (lf 16577781975)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 12282405043) (lf 119311441666201) (lf 3162383)) (node (lf 14698143899) (lf 12013887643) (lf 17248821457) (lf 3219847)) (node (lf 12013838499) (lf 1728707) (lf 132507057627309) (lf 15302099044))) (node (node (node (lf 110510650499205) (lf 17046683715) (lf 110510650499205) (lf 110510650499205)) (lf 130303739076749) (lf 123709085556881) (lf 17249050861)) (node (lf 46732801122309) (lf 101167217918116) (lf 16980386011) (lf 3260709)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 55531914428452) (lf 1695751)) (node (lf 15369281699) (lf 8412670172896167502018) (lf 140203907735787) (lf 125355869110316))) (node (node (node (lf 112711552966797) (lf 15034081376) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 14295916691) (lf 9445881521099197104318)) (node (lf 118207768879251) (lf 135802505322647) (lf 1008926177527169180) (lf 3350935)) (node (lf 35736342700049) (lf 17114325151) (lf 1974503) (lf 2064519)) (node (lf 10847144907794593103878) (lf 44535120437257) (lf 1007699) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 58826892337187) (lf 1794243) (lf 1728691)) (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 122609976631447) (lf 3260675)) (node (lf 828750302635278472) (lf 12416639157) (lf 8265145767599913156766) (lf 3277151)) (node (lf 123708011454617) (lf 869299194036617376) (lf 59930565189677) (lf 11544002604))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 33538393350181) (lf 778319) (lf 8523833435)) (node (node (lf 3422740499) (lf 2064624) (lf 3422740499) (lf 3422740499)) (lf 1499315) (lf 1008925627905638600) (lf 3293455)) (node (lf 10537361549) (lf 137451705548954) (lf 6778806307) (lf 1278087)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 9298240007368016167116) (lf 17046929534))) (node (node (node (lf 10268844169) (lf 117661166649416) (lf 10268844169) (lf 10268844169)) (lf 1062944631225090188) (lf 132506252353681) (lf 69827243663423)) (node (lf 30238247673875) (lf 134152566751396) (lf 16980336797) (lf 3309863)) (node (lf 14966595743) (lf 12953575599) (lf 1892455) (lf 14228185172)) (node (lf 11611185285) (lf 1630279) (lf 140203773485287) (lf 139649520484396))) (node (node (node (lf 385055) (lf 15436734566) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 1744981) (lf 141304359002337)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 53332690034719) (lf 3227975)) (node (lf 10625612834976808763408) (lf 1581121) (lf 1876169) (lf 94568200896536)) (node (lf 12282355879) (lf 43985364615176) (lf 679987) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240e20889030e351a6634c800494ef015410d427386ba0e7a114c22904b502d605a827294eb03541684a738bfa1552538c10105fd0a3614f828d012929be113833a8e0b194419d46e78822174438287370e511b56373872b0da929b631d810305fd133626684c90ce929ae02180450ef618d41824a1b8086286a534c09514cf0afc021804505f5299615f8a638ca208ac19d4a61885e10d42f94a5f8382297606a89e694b719442c9859514b619ca527ca4f146d296e309833a94b315f43dd4a578a16141c4824a558902120a529c7d714a315f43ed4a4f8c9e0d8c1498685134604bc19c833d0c260b145058672949329240404a4d8a4e0fcc2494a4b8e561b9a0bfc08102fe292635b87330da112a603181288947128c30884a8948f18dc1f484a8948b0cbc1cf46bd8e561af2521c42f08c50cfe2ce826086730cfc30c8338948310d427a4a3f899a133c19e4a3d80d6050a51dc30d06321e0a51cc0d50ef90f761d983dc946f0d8c1d24a35855a0c341684a3388ce120a518c167019128be03881df04bd12062fd84810aad255e17f82fd01f2255a265c4cb09921282516c0dd092928ae1b38365012924c615089309453047c17a821a86f70de41bd8094944f03f40934a2588ce0f8424b4a2390a210922e2c57d0b8919e602f80b88cef19e4306867694430cbc1d44a1f8b02207a50ec6030ce1286e020811e94330da41d04a178bee120a50ac467092d284e15083a8942303742524a0f905615f44174a0d81ba13e42524a0b8b2e08ca504c227037d281e23684fb09251a5e39986970009281613282ec9407037424b46ab8e621aaa49ac3231269280625384a908f214824ffc43700f127964f282d093fb0ca416b470b8e1610424fdc2b905bd27e615682f093ef11441fe493786020bfc13d893693eb0c6406a811493e7183417e49f18bee12124f7c0e301be1a724f6c2ad05a527ae0f6830093d30c5416a49c38782270a4f3c2d313cb17fc24249e381ce0bba4f0c3e10ad10a2e14d828b0129277e18a88328d731ae404049dd86320b3a4edc53d0ac927660e5891893af16f44d649d58b0221aa4e9c20105f927461048300939f119c24249cd8d1623024e5c10106011c1e383841093930b6c4e3c21505bd27162bb88c0938714f42a949c182f6043a4dfc5570bf6121a4dec3c1125126ee1e08488937303f419382fe936f035424349b5863226ce06a82d2919b190c42c888b0c8a23343df4117822e086a4d8c96310d526be0fd82fc935b01dc13048f38456097a0c5c18b11e50b8607e830085af0b5c30582e0935700ec01e82f092b71964218895a9353035416a49a7857e0d7419e49a183360a844d046f585720b621adc08106b61af439586f4934b057c361c0b50129036e00280db0d2e1ccc3614291852202524a7c643129d268e15382930129268619783a6933f03f41f484a6933b14f42aa499b85de0bb407481f303e21a724ccc7370d310fae1f7857907d5265e19e84d30cf5265604f809d0721264e2c3858b0aa526460b284d30a41263e233849487f30fec05083f8931b03544c5c2d10bfe121a4c4c5f90cd1261e44a8689111d26164bd8095130704bc1b8833c92f7088c4bd49818c760bfa480c681120125fe1f484aa92fb1c14208497b86de0cea4bcc579105925de15b82da92eb18d417f491f8572247a46bc37511ad25ce2c088aa92e319fc4b7c5170c6619d24b6c07704b125ae193812492d30c441c94967844e0d024b2c34b06a2258419e49638b0223024b0c6490c9e230a4a3c2bf025e0dc44a346a58d9e1044352870a927b0d7c49e495f8a0219a24a8c33d068205744a8458986e60bfa128c1ff06de0bea110c24904a21624110495d92b21eaa4adc6450c8e10924acc5810f75255e0ff809492ab089c12d4953868a1f724a8c2770129253e2ed86728e031cac380494d8b021dca4a5c62d05b525261f48637094d251e17f89458c1a0cf249cc939103d250e0fd82c1060125061b486350ce524fe156830d05a524f61b08094926b07fc49a83650607184c181493b83f60b0417d49398b0220ba139c273126f057404a493586ca0bea497c627125d24ce2c087da92630a3c04a492f865a0b6a496c1d505b124ae2da86589253119c24349278c661292492c62705b5248e4918295053220ba491c7c505461f6a490c6230b761962370c7370dc1247e31382d8923b0cb419787e2923718ac16c483d907a006248cc53d0aad245e3af886f0129245623b80c89227160444a49118fd2243e2c087f8921b12ec092490b8c4e18b444b49098afe224236ec72b0db9241e0b2813a920b020420886b912071cdc38249018c86196247fc475094d23f615e82da91f7192431048f982c2031408248f78a0214a247ac475094123ce0ce809491e3020402886b70e661a9a477c12f067923b60f282de8d83020435286c091d7072c16748e986e619d2473c17b071923960f282dc91c70a94470c06b04c106e60dc854e8d3b001404086990e6e1ae234dc0050d3a1a6a46fc2ad05a1237606e82ee91b70f1c46cc00508221a6c39887068d47001435286a291af0ddc04a48d581020a1c35b87330dc5234e0cb8187012923461e08482919f06d4119842188420062466c4df09e61092465c0eb0a060d3c464c4950bfe0bba463c60305b523163a583110e9d) (q (ReplayFast.packedGroup 6 0x2ce631e8b38967b119c2494b3b93120bb259cc63f12092cde06e84a2966b0124140821a966717ec2b24b3187a21232597c3e10ac92cb630b8658942706545094b2b83c61082582cb050ce12ca60ed81eb08412c9e1a78b2582ea0e32591c1cf05a52c8658f878914df0b145374b1f858e04c419e4291854a0a4258ec2ad06a20bba58dc1dd0de91bfe37f8706941b043c5068528907b10c441e4b198bf2199a58bc2b706420c0258ac46d08de2362589c231037d2c4616082c307652c3e38385090d412c3615982b50d312c2e07382f2961318b44fd4b0786a219a2582c5c90ac92c0e28086649603154c2fd84828b17162c300429b8536238257fc46b090d2bf60a381530a512bee23586008e4b17ec2b445a38bae192c33844118b4610443924af988d2120a2e6c5cd0ccd25d61b48974887710ec21f852695ef0af43a94af5875e0eac2414af393561d22578c879108e1da4482447988f218824bfc63712fd2bbe0bb86a08af715ec1ec442d84960924216806495db01c401a4aeb8c5622d2574c887002e003400a8788900721bc4014a9b95c62a6a573ca950b6620ba572c5b50b7a288a571c5af0b72288e4418a22953722cc43d85b3002e003454d4ae18f7616bc3db4adf8c8a191c54b4add81ba0bfa56dc35906ae1ae256cc151021d2b5e134866695ab00ec01c811295a70adc18e82da95a32b3c4608689115d2b3e33f867d11552b36213848895970edc1dc86208de300143784ac9887610fc2954ac7956e1af438f89cf0a191a36346868b11552b1655b850c95870ebc1d5848695832734419867d105d273634089cc957f1a6438d850c957b05c40a9810e9577119c235899901e1052e0a4814b0cd12ae624383c90d311b3e3678452956f11a424246cf8d9e1c4a401c00d10052ad627c849495670ea41d1836705152ac60f680dd06092a564118a94951f00345474aaf86a60d543504aad8b7216ac54bc7ed152d044606e81109557164c2f14aa982f61ed2553c809002e003400a8752954b11442268a9e95471a8437f83e4954314f42b449bf878226fa54fc4fd0a0a2412061c46b01be030a54ec7cf0fb616cc548c00d15212a6e00a8726953311ac2424a97802e00540068734952b005c00a800d0e6d2a4e040872d0ba12a4600a80170e312a3e00b80150e55200e00b8802951b13e42944a8b82c203140844a8980d60962534c297051229a2543c2bf044e074c0fd81bf0c1e0c0417e80f906de025402f8297043503ce07a80f3023e094402f8094948b0a545224a7b844e1c1400b4a4f858e298c00a497d8946129431b83ec928b151c3104859858e0b1420f4855855e0ac434d4851857e0dcc327833a909b015405c48498c262512079c2c708ee03cc09a80c8908b24f404a812f067121061628340907b181430b848c90730ab41774835855a0bb240ec86f044e08ac0068803802a1cfa3f3c223044e1bdc04a47c98d0a293a00cc77300311ea63b387e68f131ddc3e4475f8e761e223a9c74b0f511cde3a787368e6b1d1c39a473f8ebe20f2399c7630e651cc63b787308e571cfc39547278ed61c9a390c77b0e411c663a187188e2f1d5438b43eb888a0faa212c75b08490ed602383b487df11141f743ed888a0fb237bc75b0ded0f9e21e83e687cb10f41f243e3887a0f8a1f3c3ad07cd0f961d683e487c70eb41f144258ea6109200bc017084900360068424802b0054212401990a200623f3c84500311f2642a80188f131e2400c47a99006006239bc81d00311cd63f380188e67210400c4731909a0062395c7a900311c9e42480188e43216400c47198f92006238bc83500311bde41c8018883f107c00c43b5876a00621dbc3b70031105620a801887670ecc00c43b987720062379c6f70de51b3e37b86ce8d5f1bdc35744118e421042040c7210101001639080048d5b1c84356469f8e561a7a36bc72b0dad1b6e39886da8d971cc436546ff8e621bfa320c7370c811aee39b86ba8e2b1cdc4be46998e6e1a6237dc7370df51bae39b86ea8d8b1cdc36246b38e6e1aca35bc7330d6d1c2639987268d7f1ccc38c46418e6a1902239c71708e51aee38a847288231c2420840818d7e020235bc6b701011a8635d8080800b1a84002469f8d3e0012527ca7b149d255e193895693df00ec4f74985857e2612373c4410dcd256e1d9895a932f194c4cb48f1807223c253dc29d14f523ce2d688f287d70ed41f5497b857e25ea128c2bf04a107d601e81f481db00ec07641f7807a07da0fcc03d03f111ce1d784728ba711042e944538876114a1e6c3ab0799174622085d08a1f10fc287450d887e14321e5c3ab0795014601c8050809f00e402743e7807e0f9a1f2c03f07c90f8e01f83e288ab10ec22a40f1807603c2077c03b01dd290e2218a4294f30dcc53c49a5888e2692542c62d11f90f661d983d888c3110c23044638886118a083c043020d04260218108820b010c08245e38892178a102c04504091486223852088fb0edc23e43d787660f5a1edc3b307b5178622485e08bcb11242f241b9877206e22a7c3b90a9d147e223851e87df0ed41f745e78892179a1f6c3b507d9282e13c8a0a9323111c4c848f9808623e2541c3690d0a0e9a540c53d0acd29fe23380e7092929f636686bd8d7a02024ccc00513321b2253dc685146d29e631a864f0cf5) (ReplayFast.packedGroup 6 0x220c43f841d08261712612c31b071521fe441857710fe106c20e8c251535216e1e0885a970b190c33e8b84985b189c4bbc31f12ed30ae18f82d8984b167429e8c250fda30a615c8c278c4e308410a82da984b072c2aa4c238cb60df2610c62705bd307e0e5899c983b13cc26f801697730ca4313892c9427284c49e8bb898370ab418482ce98332eb45de8094982f095c008800b012a2d9e0978b66982b224406a8794981f0a342db825c8da71b4c0c04a7b8ca2193c2f2496795ea033c34c42578022002c4b38257181e2f8c45f4257844e095c0e9825e9333035c0678999167d095e008800b12ce01dc12b8a7a9827097412c859d03821552420c8410721304615689e2908305ec3cd4257844e00440058967058a01dc0358017127a235c2a688410ca2058c4c2837d170209f412b859a981f16f42d68016981b10d432c4c0b85720b6a4b3c1330ca621644b34c09819a2a62149c2931029301e30c8b8c980b077416b4c038bae17ca5bcc3c116f1179e2bb85e69803072c16a4bff85460e7a5fdc07104c12bde15d8af697eb19a4138866497e30ca416d4a3b81021cb2230c35f045e0cea14dc1e30ea50a4e40b868b09d613cc5f884df154e2fd43f08bfb0c46204414981c103961f0c151825b0536165c2f9858108c10a4e40b84f110162fd43f08bfb14761a2c14986050c16137c2798aa70e9620245ff893d054e2d925ffcb1f067608c43a94a3b94761e0a5fdc68b09be13cc5f88bfb0cb115ee2ae84310af52ff615183a897eb137c2798bf517f7191455348418ca2210251dca3b14b92fe6111825897ef194c5f6c13306792fa61948bd583c60b5a382c5950e090a4e345800b0e9620243248be917ea2fc432c860b0c4a188c5ea8bf705262fb25eac19517a92fde3f087c31022072c40583a9060e29745b2878297eb1a2c3138bf38cb22fc627984df17df169c5534bed8d16268c1538361025e211419e82330c162fae2d3865897d316d414e807109e6137c12e822b154d00ae02082d7150a18b4015892d08412f9e45b835110212926524818097cb07640f4878894130b142a581d3141120f641e8b8297b30d040b58bd897c716dc2d48ae88bab08ac2d485d50b352c4e3288595068503ce00780f295770ebc55d4a8780222a1a4cfc63b133d030e06680c28b8f153458945c18b8210642e34ac7887e2b1a5b9cac916e52a9621f8aa497c30c2c41c4b0f887e2c3a52bc43f14ad03ce19380f2953f10fc54f4bc186462f021e5c3ab07952c561d78b14957700ec55d4a87864e2a1a53dc2c514f524de5d08936933f12dc4cf4bdf861a2dea5b5c5b716d5030e15a80c294ef0a5c53b4b8d8d0a2e321bcc63506f12d8e3198b6296270b145894a9d95ca2a723d7c63b0f5d2ede31d8bb695cb16b45724ae38b562b8a548c7cf15212e0e3288b8287d7011c1f543ef808e0fba1f6c04707d92f76306860f04ee09f42cd4bc9911600345e44bdb8b6a23025ecc27706f92f5e111833a97ab04f44a84bd3868a1f7a5e8c53d0782155a5e7c1e305b904260ad8108979b08ac1a04bcb878a073c2ab4bc99116005c00a872084a701a4004802b04a60cf405c813d02752f1e0b584d10a412cce5998496978b0d7415f82fc94ef077c53b4a6d8b3a29b25e1c63b0c992f065dc8a1314552efe2d58658977b0afc0ff836f05f92eee30f84a097730e841d1828f16d12ede23d810109552ed6228817d0a592ece29e89e0976311441ff4baf8a02257c2fb8492975b0c040b382fc975705ac2554ba98c9e0dcc3394ba780ce050a5d2c6730ce205ac28f4ba383aa078c1db43db891a10c41ed4ba1808601141804b9f857a0b721bcc1ff06f20bf24d7c2c1135d1c963928496973b08041804b9b83861a6a326c0c50c992e661a985cf0ccd2e5e0ea81e30e4124b615d892c972b282c33d4b938c921b0a187c833061e20625c8c35d07412e3e2ca8232971b0dac5c5c5dd0ce52e2656d86b90a0a19a2172c501131e0b944af49df93be1ff25c3c2bd0e6d2e1622484470ce1256e31185af12b6196430a855c8c9b058408345138a26193433a42038582080c1804a8f85820ed24e5c31507191ebe16189ca8d870ae419e43038f5e2a3a17dc30305f505660ac86c2970719243298ae8970309dc13d81be88f31934319847896ff0af419582da96fb109400a8017076e0ed439985170c6612ac25084b502092dee15682ce845316a41144a198d0a28625bcc4870bf6154a239c70708e618f4300490d81ea24324a0c0fd0c7612c447f46f98bae25021e5c6970df20f2a5bbc09f06b52dd619380f9024d056e094815b02492dce133852d0a52029c0aa86a096e309a41328566929f19f4318894e96df0b3c2fe855696db071c34d4b69832a2da25b5c29913592da60c2809496cf050c21b807a96cb06445104b638a2e1a0c338409d81420274295498d878226325b0c1c316952d7e0d382ce96bb0fdc2a94b5b82f60e4a5acc17b0a512d5e2ff849696ab039c5124b53819a034c34c4b5182fa0e4a5a7c16902112d360b7811e960b13e458249e993d20b3c068885496971ae4350869910aa032c1684b4994e60b3a05bc0b708112d1e1a9835512092d162338b4381aa12125a0c1ed0ad52cfe05e80ec94db0eec2a94a018946129c500861f02d629b2358c6b70d6201924f5c2ab13d5))) (q (ReplayFast.packedGroup 6 0x18e44af86650696172417e861d07d530f631c8201062e15e42b9832702160afc42d82fd02360d2c1c58cb70502086c0e082cf05aa17e42fe82af0562257c3b0885f187a2272648c317064e080407e87af1922080c1a5838d02de047c2bb8059003132a665d8cbd197632a42788cb0997b11fc6544cbb864e080431c80fd10b52c961aa8b2499732cfc07680bf05a12cf62808b3c954710f45514cb7875a2ebc41f4cb5807600fc50a87608dff14044af8baf1466149c31e863f07ca109c37f4cb3856203b2658c55f068a221c43b42038c72080a4a9c9530ff529561e08a5513750f0e1e18482995f05d42944cad85ba15e431684be9957192432c4ca98af212fa652c1191949329e01a84f307ad32960c78936976f11ec08080c913222eda651c62d05ba078c1ed4b85858611ec0808b850191328609880c8993f15dc3cc4c9d87f60fe40274c9b89da32360068017191932662de8c5e992f13cc0064c9580a6063c0904c91864e3242649c64f163d10c621884f49923080417d41898336062404a4c8f80b22bb2646c0150ebd322e0c780949913003400a80170e4d2df60068b7c990f13645744c8597420dec4ab4c8386961724640c4f90ced31fe029812880c3018463ec18f025131ee02c812498f308440934bc3868a303432c87bf17861f7a2efc4f10f7d15be321867f0ce10fae1f5856e8a93177c2a4856e98ef15dc4554c758af2207a639c4df09e62a9a638c5ab0ab931be2be88b098db15dc4504c6b905a31a62bb882e98cf13b462e4c6586e60afc1824c6388fe21cc43b4c6183fe0252547c2c3151d317e0068015002e1cca62ec015001a005c3d443d588a6149a1e9c3d507a6109400a80170765316e00a8017001a1cc262cc5db16c5162615f858898af19fc34188be95cf20bc2d38ae698ab0dec33a86730a3a314e2ee809498a3223c27587b0989f22bc626c4eb0f7d312e2d68c4989be200a623c151022531161338b4a988707b41a582fa9873147c33a4c1d8e46143a5b0c1c916c102260448c1c942702245094c198112306260bc089182d303e0448c0e9263022449842578112095a0acc08902b1256e044895a96fb02245be4bc181122f02500c08914012da60448b68852302241484ab381122aca006c089001900560448014949f022452740f3811203ca145c089051529a60448a68950f022454348458112211200bc089002d28ae0448a2a816b022405a437b81120dea46bc08911ad1f2604487c892af02244ab428d81120a3249bc089126d268e04489a2831702240c54951811225424c2c089130924f6044893c812b022404a48d38112234a5e1c4df0b5a2f225c2c99109492dee4a98830948b022451f8015001a109456549e789e221cc115879e9373035418a89c0922b1ffc149c2930f4517562a486510ba9222e21184db10ed221e32888bb0fba22fc2a485d49107205c405887b89e21e8a43bc8970f7a13bc26e8ae890e713c426d84ed060521be06e885b857e0c0241bc3c1136d208e31d82bf1371202618989e28fdb1bcc1a347cf8d461c0a3c6c19114891d6e0738be08eaf0f8424946f7834e1a72367c2fd17860bea352c32503220e7a2e2c501131d11265a98ac6888f189c0ed444588ee0eda221c2b9129510e629f81b0883b037424c441b856e0c8416e441381ea0c020edc2b71885024e09f83408113221c044841b083a104c2758302812307744fd4089910e19243ab88830b8a110c2248c450826106c20e88231106221c181875701120dfc2e28093012217c433e837d163e29bc5fd86f68113221c22284470f9e1fb404481c108722edc31d81db10f61a943c6894101fa21bc25584a308ca12dc42d84828d4b0c5c20d841d0826297443784f10605076e0f581db0ded10e6044888310ee202444582e310e61404294817b0871186e182820f05fd10e643b88730a02070420e841b08260c5c294817d02ea0c0c21c85ff0bee0b3c1c186688873149c0e0849509e221bc4f38a33167e109c52686ce8113220c43b880911160afc32482e30b8a02244398501087217c432c86230c4a21ec43785290a4e28cc4e78467131e2d0c0be817507820f1c3678b3e8873106c20e84130606171412d822704c214043248883106e10e403886f702622c7c1a5895f0bee18f431f849501ba2d6448a80c910de186c304857b090a120c57e887b167e0f1c35240898b8a1d6c222841b0122022420e844708262edc1818b8504b62dec1304b858532220a5bdc0710fcd1f3e441888710121f3c44548098c6a2e123e7c8870c4e21dc22284470f9e14a42808873176e30e44fd47cf856e05ec621878c8eaf208c441888706fe171404980910f9e1d5c3f686270c92196433e8809185a0df2404c2b90126107419d8233036a0b7a3abc877106e1d5c21c844708920c5c1a28b7b101215f443d81cb059e0b542fc85fd14e6155c2d0859f14f2009444588550e0e13f43348c2f955e2d461428b5096f70d1418b8b7b039630ba622c2990be5310e19082da988305f43604c3f84aa050a411c5c51106110c2248823054617cc345888693fb07044fe4bfb83be2fea61ecbcb01b530ee25888f4987307640f486f6986f0f042ac45c59106171420d8be395ca2f8a61ac1dd13f930ce18f82d698630c7c58d4c2f8afa21ea43fc309055a0d4417645c58f9e) (q (ReplayFast.packedGroup 6 0x27640218a08913f32fc44f84f10c761834687850100c62bc406e898f1211227e2788cbf0c76344c449889f10ca14045e94d139a26335e02f80410c761834309832713060254128836f01ba335c2808d109a2718ec3068327015a343c2808d071a212bc619380ad024e063c0b7863b0c1a184c4c18af09a23263c24c83e110b9343e44e84df09e6317c686c5ab0cb2342e2be8692997f32fc685895899ab1ecc28087b1131e037466a81269a1732fc03183271a0602b4030815b1a132ef404a4d0781ba049266cc0dd0b02263c44a4cbf864e02b41f68a0119b232fc3d94cd9864e02b46818cd893b3227c4ec87d29a0b1fdc3f48cff0fe1336619382bf177a192463ec983012a017c63e4cbf864e0afc2808cd901ba0bfc1a58cbf175d331666287b280b70c9c02d4d038086011442d4d0181ea049267fc50119f30f8462143d999ee078427885bb12421854322864709e6157400683d899ef1924606865909be16ac5568345152133163d88cbf1679310e20e8c42940303f45004c9186420adc4b144d589aa11f25e9c467149a28ca5e3cbc70679282615f8963130a282463e4a8f825e331202dc63b01fa28044b1812507da016c54740b3857e04940918c9101660252504c98504ae014c39949638c7603f40928123016624da4a8c42b0795101e27e852882372e0c4a840ad815a0c9c50488bd080e046c3fe82b712c62294457888910ae21ac25f83e10c5a0b740e081dd03ca1f7c45b853d140e2ecc2b28557133a09bc1df859f0e2a1ca42e9411b815a20cc5048407114a33e467f8317117a226425d886b07c21dec19380dd01ea03e408d84970bfe17ec2b481ed1a0207045e982cf0e420d1467b87de9a031dec10d829111812f4e18b81c103be2f4c1674cff8f7e1dec0794cfd88de02f424b4cf9815a101c23f8963097d33de0e9821b19df0a24645c2970129183e3bd8c8a880f1efc31d80fd080d173e0ff821a880f0c9c66982bf04a2173c1b88ba1012902b619380ad080e0adc30780fd01ea338c16e862d12e612fa307c0ad1412101c4b9860e99c707540f187a88c1f0adc19383ed19c60c9c31d8943169a2f543d44407815a282445487f319de037407e80f501f2046408d889b19ee12ec4478467131e142c3da8829080e0aa615f8829062e1d9c3b28875064e0b8c0858cf90f5207ec54387d519f60d2c1a989af0c1e183467e821b037e0a04148822d07260aa404b8a4899fb06d419d4cfb871a0e2c0518283149133e63b28843003633e41a986630cc215fc453853d0c02159c15782b119e133e63b28875071a0e2c051857f1492229c29e8b70880f1d9c1a288ad0faa19244c2806b052e101c05c4cf7897e33d63da8cf389e222b213dccd304f533be67787b496830d2c3318b4105f533c634c86d903e933be3b380f299db07540f187369237079448d4ceb864e339c2e28ce985ae07540f1873e99cf0b5c672c1d503c61cca671c94b097d33760f68bb29887124c2fb85fb0cd2310c2b44bb780b22eda13dc183012903ce1938cd304a2173c1b88094815b02b450480f304f6337406e80fd19c3338445d88a309320f844344cdd81e63372670c501114533763de832719a609442e783710eee02522e7c32719a6251c2e740f3815a282407980dd01fa09ec25f84f119b214043d94cdb8afa1fe266cc7b3197e1262079c0ad01e609ee25d891281e702b4079827b0a0233743d9427b81e613e450483ed19b618ec255861f04f503ce0568a0901e6224c1dbc4f10f7103ce05683b719ba12fc0798cd899bf1eec2da879e81e703cc66ac16f19a933661938cd9069624ec395805919bd33661938cd919bf047c0b7852899b30c9c128804100b2017c04a837112761c5c66c873299bb12c43d843b794120fb41db8cdb89e212fa66cc3e1175d334e02f8cd299170c9c1288bb7823e2eae0c18c8a969b0b0c5db40ad815a2d3425b80dd1755335e19e833b026608bc2798c5e994b171444f4bab994a263c6304b4d815a018c25b832717562d3466ac8f70f65334e0c7811e97570c9c05680631756047a652c50118c316044504bab815a12dc193816f031e060c578c251012a003c003801111ee1cca2e7ca6718c20bea056c2bf015915063338b990b962a7a056c32708fe12fc07e863b060207ec0f68a0907da2edc5d5872b00b2047c0b78937012e02b43dc87ab0a5214b427c84fd0a0a1134255846509060eec1f983c1006a15a42b581e70a82173c5784bab88fe12fc1f683b7857e09ee07e863b064e2e8417f8301194a2edc0fd827b023e016402f83b717560252668cc0d199f22ac2d384df18b933361468260999702940bf4cc9870614a2663c3ad075e20fc2808492998b060c0a14cc389be325a660c4f3179132fe3dc8cbd87c21eaa65dc03b007e1262656c285072532461b782fb04ea0cea51ec00f026228f404a4c698b662a5a0ddc30503760cea595c5bb124209841468692941318e450482b706422e841008b1705fa03f407a857718d20fac13e85e5192207545954c918c72080458b80fd06420adc6564c698c0e152c5e783b8987b228c2e2889690df32c42fb886f092928266348c77192232a461e8327040218e41a2879f057e216c5048ba1183203d453b872a99233244654c5770ff132466548c3d938a15e464884bf08fe30f2658c5010402) (ReplayFast.packedGroup 6 0x26ac65b8581110231ea222c48f021611143e6c34506120d44156838d05a205d406b80cf126e2c7460d80ef0386072c36488470d31111608584450ae715f42b988b8888b123c2be834506120d44156838d05a205d40be80cf126e2c7443f80ef03e6220453e4001900e042c3e287410f9a0d4443f8445096e1f2c64886230fae29540e38be7091e0c2458e887f06a20002648c7cb0f8a0d44184887f088a123c58e8a110fae29540e38c9094231f2c3e2879f06121f343a087c70c9221fc5088b1c888b12fc3e983f10a022cf422286fe9923123c3e687410f8a00045f3c7d90aee1f6a000c1f300012846508850509be13cc54c8bb5152203bc2d586cd0cb21af434981f30ae21f62403c05b10162f9c02d88070f461f0c12b8ba30ea6077c03888f318e509ee08c811d04f631f61448bf897cf1f84196829a96a30cb43e7429b8c4e0b5c47e81d50535201e3ff880710021d2418b83450f462c943248c7b06a631f45f381cb059e0b5415782b101ae1a645a886b898fb188c6868c7298f70d14592838b05060a1435086b913ca035c4b38c7790aa070c1674c41867631041a0472f8a020c441a88b070bf217dc31e863f05da232c249866b0a5609bc2b186e78ba21b9c397844f0d8131b60f4842098cf119c23580ee9533033c54c4c4182c604ea5e3cc0d0cb2137c5ddc5a710052e8e32482c702622c7c1a0822b044605740a1807709be00525a0c2c702622f3400a41eb89be13cc03881eb11e6003259fc26504d22c641764af1814e23524aac1d912a92bb61be815d010a01ec0a14a1186a224dc335844114212a4e0be82850721285e3098a0894230d4433489890cd617dc31e863f05da09bc29385290906109c4a3870a94130aac30f8a1105dd0f0e49b8bb500021ae41778b0d0bfe0f0a500c6c901dd252652389491322187c5e349c58c262eea4b5c4db18cd251e0ba8c409287285c3334937807600f417949098a52332c2934263858e098a3e7c2b91249098e07b826287cb1f3c1f248fb858e098a0aec15d06f91b1e34f86c701b1227e213848280032ed457e86b90d42197c365800101dd21be15c88fa8b7716ec65546ff891e32dc59e843d0dfd1b4e0388ca6899f2c1c4c4866b0c7a2bcc2208a92886301c40a18035099e10c232fcaf50d322c3423582ef017a1212307c7d707821f2a2efc6010cbe159a2e3c131163e185c06444458ac619aa131c47b194101861ed80330919016e030826300b50f6601181a701b50be615782b101b5098e2ef88c280b7018402d889884072f4445b40ad8d8a1b2202dc05b00c2271202dc061115e1efc193877b11121de405682e3021622f402d88a508ce080c024806310d60f842498a1507fa140c06e8451090a2cfc09186cd04f6098c35e420380c202b43df805b114a119c45e860f01ba125c1f089b0816b07ac57640b3856e0c9c0798d0107a5018603082b7064e02b405a804100be03cc059863904023062079c06300b2010431682dd03aa079422283da8167018417c80b500be018415b8327015a02cc07a8937024502ce0568327016a018c1f68a010092018410180b31152223c430889b114e0f841e083fa8167018c02f8059008203cc15b832701661cc40fd8c18816714041938cf90e2e02cc4a140f3864e339a05ac061056e0c9c0568d0107a603cc31c8d030aee22ac19382b70c7208046488b1701ba0bf4680886f19ca086c05a812887a718b409282dd179e010c0ea8ba307661232079c0f300c2160422388be81e7018407982f98c06076a154c501064e33e2079c3ed015a0c9c50080f31152223c430889b07c2341c50a40f3815a0c9c1f68a0101e60182101c2b7064e246a079c3271a020494059c0dd19d501860598c77016622b405987b509e202b402d80b3113622a43f98829064e223c23380f30a16080c030806312d603e41938d01055101863b383450faa19240308984840702b405988290fe6223c079850b08ce0c5c19382e3021621841f0849701ba2d044b5804907f60ff41e088a704060e3465c80a50d961b4a101c6231052342c1ec40f3864e33e44b98860816702cc05680f3113e0c9c451820301ba21ba101c2010c720c9c101830118f60b0c3c440f381661ef40568a090c061844484848d09ba251c020805900c60f6c1e980f301ea0be41d981d70b8d251e193812502520bdc09e8848921302cc4848327015a251c020805f00c6338406e8251012a060c0914947816624244a38327015a0492504c0b312120c9c0568d0314122bc407c8c6d00be3422636caf101f20c9c094818f1a112bc619381250246334c02c89370c16187c588848c9413228c2808327117633e4434806312d6251e06e8c3c921302b402d486f8a0212542fb8cb0816702b4059889f040218e41938c6d0a0221ba44fc2010c720c9c07e8a010f5e250c63d83b4816702cc31186250c06182c19380ad113e1edc4848cc500c63352484c7b90a7a03f4500830107be07b42b4489f81661814301860b015a0c9c5d08bbd18f902ce059889f0f7214041938c4307c2257244fc0b3197e18ec3d940b3997e13c444f80b3121214040318cd915e1242631d8c61016718ec193860d015a24244498ca501ba251c05989d980820492484c9090a02344406e8cd715e1242631d83271a0a1834056885f111a335c1e08d0115e2)))) (q (q (ReplayFast.packedGroup 6 0x198237fc4b70d451b5e1888c05016b042c3d087450fca07442ff82b504c6095c24187350d8e0eec02c80b50fe91a8e3fd83df05ae1fec0f281c110d2295445a43df865a1fea13dc7bd0cbe1a8c267800700b201c40ef827b07bd1a8e18484bf07e2198637f88a287bf1ef432f83df099d197e184835110a61dd44428c7b0fb9133e13182570f110f7e0ef84308787072c459400592262172000c00513ee201c0008005104a0f0c280831106a221b441d875d00b61fbc41c872f01d605f443f8baf0cd60f3e2b184ce878727dc446831106a221b43ae810b0fde0ab458e80dd0f62098c1e187d1068a29f405e82d08787095c39f800700b2077c0388c95024206be0b78183072202541408bf8800b001448e8005100e1d34410800102160f0c1ac8357035e140448441af800a201c00083c3069606bc3e2864914de1e9458f865f0e6e077c02c87a500e200d447983df079e18de26f8a9487bf077c02c8071006a0f5c5b5882e835f0f0c0858c911056072c413835706b20c34156874d1042242427c86630cc206bc52a82f1103e03741ef41af9532209c18682ad0e9a206c20281cb14aa207c0d786a30d321c0c36c83e313b607da0d7c1f1035e20b4300863707d2119425043df8946291c1ef89db10590f0e186874d1042042c41a883907861404075866b04de24221e1c30d107220d408583c30f8a1b5c3e2830d055a1d3440d87a50cbe284441546d7834e07c436b8c7510590f0e413830d1072037441a82ad0e9a206c0858ca11922207c41581cb080a24fc0678c8f03e219244a4882c800b2d4400241d186a224dc1e187cd075628ca002c8070622016c08581d10fca1f343f8800506221f943a2892f0fea2f6415a86c697b30d441e1cb2319620f0a59dc39117b214b2497c92f0f411f361a885010f9a2cea002c48f06a20c443e08a930fca1d140858cb107860ad436380050fe90f0e17683c305dd1b1e2ff82b3090a120c1e486c6800b0c442bf8004996314146574af1872214b41348af097b309945784a7d87162c9c142828314fa03ba1f3cc8f01de07bc53e41d1900e0c441a8805b021624dc43f8ca707ce32dc63d87cd03a21f4a3e6c351194e24dc280872f0dfe232c59e866b02fa0f84267c26f099d0f9e4038311163a0374000805b07ce182c30186050c1212944c88bd906790f9e24788070622016c08583e703a307443e68351194e21fc58e893715ea2a6457e80ef191e1b340f786bd164705f41c880a70a591f3606b8cb1127d0f9e247880706222c7406e835110fe24dc156800102160f9c2bf87cd0fae1f1c32489490fb207c4508c4051532323a202c0d716450f9e1a88311194e21fc58e893715ea2a6457e8c7b0f9628443eb89bb01ae0f9a000c001080a32e63f789f79216266e196897991fa33a2202c001080a247648e87e30c4e239649688fd17aa1cda202c8e5100e00041888405097e0fc437f89430fe11016472840512870cb4602440580021e8425b80010fd2239402d892f0fea29540e0840504ae2e8c39a492f89e62b7c24348e5900e0c44403800111ca12fc1f886ff0fe20cb431388fd19cd1bfe1a885010dfe2cf433589890ac60bb2472c807000212dc00246c5865a2392002c48f021600141a8893715ea2bf436283c305da17fc15982b5090612140128c8e8d8b05f45da8391050a1f2a1e1cca7078612142fb8c670cce1b3413786bc8787329c05e80ef0d921b3436286bd01b209bc0128942800b0d44653848f05e60bbc15585f905662624333850504de042c57a83c3125e1fa2000c05b000200143d8825717461cfc02c81df00e207ac01a88f313ee0f3c624440580b21b4a002c001100e042c20288210e9a0c344bc830d0e9a206c11a82ad00b6042c24784b7103e1b5c0e0899b10560f040e381cf0f4a2bfc0028c8f0dbe20e4178835703ee095c5d189c30e6e16740388ca59246098257fc0cf15fd323e34f86cd15fa03ba4cdc65f0f491b5e3d2865f14aa20aa32fc4df09e62a5432284879a162482202c487097e0fc44038351055a0c244d5800100b632dc653857f0cbe24fc65884048cbf0c241a88ca7196e0fc415689ab01ae1016202872f0dfe232c0be899a880b018c3d9825717461ccc0ef8071080a00d2243c4b7091e201c000805b0216074436b8cb1194a0704184887f163a042c57a865f0176033c235848707760f043db8257191e1c9a658c01b039e1edc12b8ba30e4d197e1a88ca70cbd1b5e1a88309194e21fc58e84b7091e0ab416980d7019e1b5c6524ca7888210fc3354ca58f56095c5d1871713ef01640ef86d28daf042c32f83ab0762155c423465f86a224dc57e83e781de1b2436686cb0d321c040f781f107ce1a844ca89f683a30c2443f8b1d06a208d41568551194a069c32f82d1164e035c06780ef03a21b5c366465f926e0b3454c8afd091203bc013865f0d91329643f8309163a0d4449b82ad05a6035c067843b15fa03bc36486cd12ce07bc35e817d088b0e44578852c8003201c156810b000220943ae883b0fa20c241a282d1163a306c05e81c30392036a000c8070216000422288210e9a0c346528979897e209c2808b3d131e03ac4bc8357121125e628088350cd6158c4bc4ca5896e207c650cc911056072c52a4c918c461e9432484df09e6343454a4445888a12fc1a882ad0612) (q (ReplayFast.packedGroup 6 0x1bcc38545cd88a61c3c38687150d6e18f42e64a1187a628443fc4a2f803e1aba508c3d3104320844ffc5810fd127a626f89ab89e62a5a410ca550e7315f43fa41d183a20c1c00083d30f9e1e020e8c3d300021e4c3c0862703a11b1e0ea81e30ebd074639c87870f0220841f3879503aa078c3af80bb057a0b6c18f87830d8e074242cc63b170920863c081e507cf1e0416b82df063e0aac0e8878287a70f9c1e988309037194c099885906790f4e1f388250002208440d834b0f0a035455b848918120f4c46dc6370f491d36136856687a719243a6860b0c460f4c19d482187ce209400089e914ba1e1240dc3e7000227a44d5882500021e1406a8ab7090a122460485f70cce172440d87a48d5f1224296811501422b341fb845300a21abc389481b8c92137c31b8ae70e9a181c311859b07a720ac11583d28e9b009c1dd81c10e9a206c41085850dfe20ac0e388da8c6f13cc31b49e986321e124d5c3e700021e1452e882492fb027408948e391c626124b9c649178d2476606891c9293192412b876718ba2d044798071084124be2d6822b04b5247651f84f690870f1c24443e787ce225c1f3800110861e6c484c315111703544f2484387ce00043cd88ad02f60c5406a8115110a210c445835506a6007406a84890a5a0fdc05088f0911722143ba834502f60c545a18cb10bee10ea421c31514b91c76132899511a91bde2ff82af056220dc34c86a900a110ee578866687cf000418b83e70f26223c06a843b13c9143608a8b35072110ee0008793062e03543b28843181229745a189cf091217dc23480270876203c43f8b1d01c62c1c0d38abe887707041a287d50f6a19243b38765108621d40008793057e260c4c2809700d62cac45381c70d361c745578669157a14321f3c00107ce10ec3d883171472279221dc317000221b437b843b07ce2c94445878f02f6239c32483930a5a0d2c1a8835305022dcc053844b10160afc19e8133125e1f445b089e891170c5c000886d0dee10ec1f389e51532035406b891d1212070c34d888a923b0f9c18b800113ca035437b886d0876035c167885511162426484877e91170c5c6178c7a8f9b215416743e780020f9c3be83170f6226e406e80d502f627d43d68cb114ba2d0c2968529139e122400e84650bee02841fb84f90f661eac478897f17321ee2243c1a713dd0f9e1a28001062e21b437b8cb111160b8c1a8887f163a2c8c48e817b0f1e2a643e6848707cd2476658843b16750f9e156843b0f2a10141f3488b80020c5c658888b0f06202c0bd89f5137229745a18487003a2aec0e38810911719241a282bf1306222c3e8897b122e0a5c035891c925f0afc324898312f6245c12b8a65163e0cec401873f0b7a094c470491d89e6137c401881d0b5a0972445c31719620d140008a99090e222c48e817b13ea26e406a8a5d168614b400e89cf09122aec56680f107ee071c36486fb07992476000890984ae192427984df168232343af85ad11cb08ac517488b862e1dfc3eb817b13ea26e452e8b43003a071c55d44878c92121c31182c91a1633da43dc63f09fa19a2436c3af075620ec4db87868def00ec3ae89b90e71016e0118839017a1bda000c00100b6230a40fc0bb02621b1c46e80c880b7000402d87fd100f189c196870391fa1b5e5cb82d680b700043df800100b60c26278889880b7000441988af00b6206418482ad1112215c3bc86490f7e1c0c1688b271836035c06781c10dee0d2c1a68b1f0e5e1f7c12b86d70e411cbe0e186990d7205f414289688def0c241c5838d106a028c13286f68e0720cc1a287df04ae2e8c39081df0daf01c4479869d89be3302000c001115a000434e84f10f691a76000869d0fe60cb4369c6270dad1a76000897300b60004407882906220d443b28875021620e443f869d068a1ed43ea8ba304ae1ea402c81df03d61b4a37fc54718e11b5e15c892d11fa2f3c3d4469d87160e3413280a3028e292205ac32d11c9000605a8001106110c60e58bde8003000405a83d989e21e921e9c1cb0f8902d600080b50c5a10c21e7c1e30f1102d605a805b07a60f3c3fd43d3816a1fec000805b016a0f4c40b869d07b11a8e2c088be87b311fc0858309055a0b44429877507b11a76184847508fe1ef45bd877704ae098c3c4805903be01c401a83d1163a0374090897d11161a721e9c7fb09620f3e40b83cf114503ce07983d308ee197a34ec15f0a41197e16e81e5194510c61968c0a816b02d421884cf96a21e82218c4f1000102d621880b50002016c2788309055a0d44168887f163a2bcc6538b25071a0e2c60d80bd0f4e05f413281a700461a72218c00100b60d1427886250f3e136c27689e710e616b465586930532096c12e81d303be27fc3958087010a0df452743d990fe2c7460d80bd07b10f3e2808351055a0c244d58cb710fe329c39788cb175e19ac0be83ce87bf072c5a440b580b621ec000c001016a225a13dc281071502d6000805b016a20c20d7c6050c16181c1138a6f06822e040b1837c816b09ec40b80b506a20c4465b87cd114502d640b831107be06bc05a832d0dad06be18883510f7a2c743bb84cf01ba016403881df192a06bc21843df8cbe1a8c3fd83df00c60b5c09281d503c603dc3c4427b84f620c2330c07103be329213dc81704f61bfc25f83f10622) (ReplayFast.packedGroup 6 0x16ea4b5c4e312d51bfe31186fe959b18d463245898c6a16222a4c6310a910cae19582d6957f0adc57b4abb80be086a54fc4eb09ce135c3cf8a65060529f60678a7b85620b4246fcb0d05dd173658e838d11be173460d43cf897a0f3a523c9430fb90f3e03183ce947313a436e42e18c760b82517c5b5195508e60b88238944b0ab453a45b98b722a42504c64909d628222dec5bd154d284627587a09413196460685ab13d7135c18149e980a602e24e9c335028523460b88aee8dbb2e0c5f68ae88d9b009c42a461589b213a42f2cb410ca200522e6c14700b5152e06e80fd144a228a096c4e9001903fe07f812d01910f3e0c9812881db03b41e783110b990f3e0c58311060e0a6a0c5c311102d03b607683cf03150fd602f8128879f0c5c654418b81da0c5c48880ed031618ec1e78467062e1fe42be88d10fe9062e076831703161fa418b890e83170c5c07687f70e8e0fd418380a10bca152c1e780fd057e062c18045e5862e03b41fa8307014212d41e7854b88ce0f842838a150ff203742a5873887d714f41f0846705c618041f58aa117320abc36686dd03e9141e2fa85071885152e29e8aa113d618020c5c1ff0316048a1f5c46705c6310c3008a150a1632ca076c3f501da0c1c15b80a10cb611fc16e86150c72080468182fd060203d42a583eb04fa15dc2f28a7b084611f431086c58c4e22fa30ac4471175152e30386150a962f3c56540ed87ea03b436241e583ca247a4b1c59d1339231e0ea87888d8b111c0edc6a310d103b615b83f503b60c1c05082dd01da197631586c485bb0adc25a896281db0adc1718cb511da119c67c83e1092e037416e80ed0bea141e32e856481db142c28383e108ce125c65386671732172c07642dd8c06189c58b8cdd116903b61f08bcf05ba07040ea8bd1108e1c9c05d88c701d923b622388a2918f1b2436687150d7a0ef41fc489f83a20b5a2b5c4670ead0fd61fa84a9993e1e5a1fac3170f020c1c3cc8c0b0c561e5422d83c107ea246222dc5810f1507e62be879483b70d440ed85cd03b607e418b834b057e208c18384a905fa18e41f782fb01ba0f3c05087f7113e1fa425e80630ad60704463845b0ff1231e204857f077624643fa456b80c60c1c17d80f914ce15aa44fccf907c2198c599456b84360a443fc44a98696208c1e7830714ce02840f6820103fe12a418b87f70ad61fa2254c18b060e12f4254456b99f20f84331856a8b9b0c5c3f043cf862e1fc20fcc3170f01076e1a8830703b61f3c40b41db86960c1c2e6889f060e07e415b81db124a180c17e81b3079d227e3e7879a9043078c395471393861eaa380c63913a5173618382d6881707740ea81e30e3107e615b80f511fa180c17f40a183f20dfc32d847f07a61fcc456862701420f9e0e089fa847305dc35c41f98cb60dfc23f83d3000208e41f387810e8a1fac20585cd02f607e41c645cd87ce196c1bf847f07a61fec00087810f420d4c0bd87e50e8a14a429687f90b021fa4552858513d1102e18d878087cf196c1bf847f07a608e420583e7063605ec56a838d194e07e62e681f88dd70a6413045cd82f6239c11f839083f307e42e6852c87cf08e40e0865b06fe11fc1e980010f36189c1f3879b0a8b0c1c3e7444f804e1222205c23908160d440e082b9184210fe18f881688170d441a581c108fe247c205443b86361e6a1fac1c105ad08e632d837f08fe028411c831b00021e6a11cc00107a602841fa823906960d44205c817056e0c7c2018c3d01ba231c17f4403863e0adc31d82ff135e04045ea878884731e6c0bd8ad5057208e452a88b50c5623b20fcc669087e07e21fac8210ff107e6658843a8143028450881f9185a08d43da86270c9213cc15c82df19c609360f18131163e0d0413b8aec83f3028450881f90fa9087e50484ab080613020fcc2b90f6a1d9c313864904ae13cc26f82df18ba2d0463641d183c6075400c40f1975a0a4410d40a183a20c6c37581d1081605ec56a835306aa0d4457a8c091592101c294852d0a02198c1fa8bb5089e0a14050809b022a044c06980f10d921b3437d871516a61b74380821f0a8a0f8c126859f079a07e21fac17b15920d541a986b915ea3024294850106a22abc36580f113822d4c06981130d821c4c36d86630a5a0fd422688f087eb2bd454f821f0a8a114c1fb83f503f3120c2b285ff03f206c2375c1d102f62b5420583d302f614a4280852d18120d541a8889f0142029c089839301e20d2437586c8913f05ec564835306aa1af4377834911aa0e4a379c115145e12222a0c26911a9102e20587bb03a205ec18d839115aa102c3798283050a1e9c18d8ca702f632c4294852d0472113459c85770a821ee2379c1d102f60c6c56a83d30de5102e50881d107a6102c349817b0c4e0c6c56a817b06360e4457a85290a5a1bcc1418239154a295432484df0b0a2a6c32c46f3863605ec2968cb1194e0e3421d85cd95ea17dc44f86f28817074418d81d1147205ec56a8239964605ec1c888e70a5214042968cb1080e329c6048af50b9a102c2138acd0906034c2ff85f70bf6199c1348af10d421b9c47882390d961a6c08981b103e203c251cc1d102f62b541e9852d089a14a45da8cb1194e0e3452a839115ea28e41418aa50b0a15f426f84f3191128e63798ad711a91bce31e863f0692))) (q (ReplayFast.packedGroup 6 0x2ba42ec822f0aee166c45d859d138630f20b1c163067608c451c416397020df20b0c1c1133905160ea82de8273301415c80a10eee04e408dc14309d2065c08d413980ea1f743bb8a05116a1dd44298885117e301415c831b0272002c00d802f00ce01cc16b8b83087e0cf41a0835104ee025411981450b0a05840b18391021a0bbc1798b0d047217e4137866682c7090c11f8581186e21a20b0c0a10a4627c44e7848509122c1c5628469078e240a09cc075140a301445a807986fe196c0508079038222fc2c088690aee2f4445d407985720b7c16b8605063e0cf41a0827706fa0214274807a80eb22fc0c3807900e904de55e854080f328143db859d0aee1ee42c0871280eb061c45f8c050cb60dfc0ee829904c2096c111822b00f201d40b0800f026a04e404a806f060501d6003806900ea025409b830280f30a6460281dd04b608ac1118261140a1edc050837f02c6089c007807900de025415c89fb04aa1824518407983ba196c03c8303010a194c3618c3306f9058e14c81dd04b608ac1118261000e01a403a89fb04aa025418186030c1214540b385810aee1eac1f6844709561eca0b0c72b002207644aa89fb051a180c30281af02c2058c0dd425585721b0c19c860504a9097e3288bcc844f0ae4395822703b2097a0c3c8bf0142061c2d485b7190d097e1a0860505bd061e11a88bf180a281405086150816061c09f86ea830f02840c380a10c2a08d420584e909b2095c1da87270532096c470822b13f61094301860918161f9c0b581670956317c2c084470e2d07a612b8ae917ca1e24115807104bd061e038818703d1302e15c86c30672181411182df11a630fa12ac25505bd07a6003807103d23332602c0a1180a302c1a28c19184130be12b812f026200640038cef17f530664f584eb0f3d27ae14c89eb03822bc2605ca110141301605088bf12a61ef460284d917c5301612b829917f6302a0c3c187028528165028bb78afa22fa54fc6670cd209bc5634a05940a0282524c6891411079619681e48dab1b540768bb7140b15f4610481f84ae1f0a36ac181117d0b7606b81c905a906062be80ed976e03b43d884eb01da225a0a7c58110b903b65db80ed0f6e13ac45a40ed81da2edc40f8a9f17b2053c610892d030228420a7c34516a22842076c2dd153e2edc2918c0501da24dc653838b071a028c36a814f0bf228145244c0585ba2a7c0768bb70a4624dc653838d029e33ea40fc2dd153e2f645db88bf180a1ef440f87dd053216044348c2f13862f442ce81c104c201c412b8c0b8c2a1e2240fc0ed0f7a1dd44298235068a254c19682b905b60b5c30481e303aa207c3c44c058a4603b41c6877510a622142e687fb029e0cb467d8c050fb91b560518667029609a436a42dd85ba2edc3d184eb102d2f665db8bd90f351b461a2854b8396306a223c3c114650b765db82dd1816152c16e8a9f176e1b4422381818302160460c418181da0f0457f81810903122424182cd0901060629184eb0f4e1cf40c049eb89ce24bc27589ea888f111c5084bf98aee1fda2a7c0dd0a9d2eb632c8c0d0dc7169c4f546d1976e308416e418187160e345b780a3038e073c0e586970da21b8c0c0807f050d152e5fc82dc87d7270c1208bd085bb22d43cd88bf153e2edc16e82c90f7a064c19383eb12a6095c30a85770b021e2445d886900b2152c08f43eb81da0e2c14081930eee0b2445f80ed07d60dbc1b8809508be19e403587dd0b022eb21f5c327057e22fc41185810e02228c1f588688dab0a1c36a818085bb1fec3cd832105ba30bc45f4c3d8b0221a2617c57711752f1e00780070ebd2a7e5db8523178e31445e38351176e2a7c27587a2900b16044024a9f976e2f1c54f8c0b89d61eda431c58110c52a7e5db8bc71816111c54f8581184313ac3dd4a9f86962edc5088c21068a2a7a610c0ed176e30840e58a9e98432dbc1e08c1989d61eaa605cbc717f32edc5ecc4eb0ef92f1e44b8351102e22d445f85810f360d2c43483c11466208c4514bb78cb60dfc00080a10f1d0fae1f588ba975b21a43fd83c103962dba283c3e10a0e33e25d1c2ed05de07cc0f889ee97431f6412b85e50e612e763e182570bca1d4a4a5c2bf063e252a5c2c06b13a62a225abc6b70e1a11524f1c0e716ae278a48dc0330765141e331856487d70f8428383ea87f713bc26e85e4879f018c02c83da85bb0adc050879b0f7a0b740c983cf114621a41f0854b023e01241fd83c1123622d2463c1e3118d00fe01f803d0ad12d8645180fd0f352d0631c820106092cee18f87008a9f0c7c31c8b9c837b16640de854e93030c7c4c04b199632278a26ac4b307d9031e06384d4966b003400b8aca9637188c31387f4829f051c0a585f905dd05360a7814d13120bba496c2b90c4e0cb45768b1b11fa24b438c42cb83920b2a02dc2cd00b5094e20b825292cf035c4b34a098c462822079c62d01e52c7615f8b1c95e30c6452e472f8c6a2bc2165c3450e5d016e165805a8def00e437b4253810a094a373c4410dcd03c65d080f08cbf18b432f42dd86420b72079c32d01e506ee16081ba965718d462a4b1d974230624b9c4f112e52bde0038bb68b8f0b1c2e34af1864e321207fc2c301fd2a8e01f8aa293070afc4c14aef89762cc2576c32d179d21be313886e95af192419e45bb8c46) (q (ReplayFast.packedGroup 6 0x19241a580cd026e1fc44b887f30c660e0c10ec7f9034b19f44aa41378572012c1a58137034a07a623f8649120e1f9a0d2c34b034a18cc2a088a0834b012c1a58649019a0e0c15c8903159e0ae419d8bf70872189c2cb86e2826f19244b884eb0f65012e327804b091e1fec1a5837f034a1ef42e18603026e205c301860b06962fdc4c1851f0cea07a433d4137826e29fa0d2c7bd091e0d2c085851b0c16180c0d28817067a193435e41a5869629fc27c833b034a19ea025c64f00961ef20f4c2e30c5622d4305834b06fe0cec10e81e90d29087630581a58b2e28e2025c04b11461fec1a5840280971fec06688a3043a146c31588b50c12182c42988850eee1dd41c1834b0216205c1a6834f06760cf4095812f11f2030c366866d04f2025404b86b70d721ba41a482351416069434c8b53039a0f2408a8919009622ec4bf88688d9b0d2c319867b09f2145c29488ac843b228c31980cd069625bc33a88ad09f233220f4c817069608740f6843f05f9033606681e90d9a1fac47887f302f624743f086350c920d2c4aaca8d0ce923c606681e90d9a1fac3f086350c920d2c33f85130ce61fe42eb84e7152d1fae06681e90d9a1fac1a6834f01ce255431887f714221fcc0bd839316aa270408980d3013e23c24aac0cd03d21b3407386490696263c27c8675123b19f43fc49078cfa1eea2c9c673099a30342c986589207189c3398c0d0cb2137c2c9c59309ed1b36313897700ea1b32371c4f309ed01d633e862706961eec15c8c9300e91b36324848f06961b8c36686130e722346324847f0fcf189c48e47398c4e196426f8ae509be189c32c8b9306761c1409780890a3e282c33b46cd8c920d2c33a867309f229fc32486cd0f451c7e2cb82790bc51b8e371851589ae184c313864906961c4c19d8c0d0cb2165428a47138c4e04e2375cc0d17de1962371c649069619d4339851309f229fc40a85d709ce2a9a27bc42509ed1b3631386590b2631ca0f4c0cd03d21fea10ec5c90bb62a0445d41e98c9e22fc10e863506961b344c784f903d11b3615b82e30696037435ec43f05fd194e45f863518ae19cc28985d70bf313a4574421d8b86180c40b864f01ce0d2c45f810d18ae22b40bd810f01a605ec40b82b90c9e0d3c1a688850eea0d2c19e812b018608722e1c7bd0a370ae41a58c93118e0b7a086c10d0ce914565718ae50b8513de00a8b3488a71ef427488ac8377196452d8a96819b03340dd88bf03a330b43fc41bb8696150431a864f06960afc0dd87fb0f4219f45fb85f90ce506ee15f8635037619f431386750ce6303432c833b0a3617742eb80170b6a08ca0ddc7bd063e06ea066c34b019a22fc3fc82b90c4e0b7c3dd8c9303a103361a585410c66111c327847f09ee194c0c38453019a034c28a87fb0f4219f433a86730a3617e62eb89aa8a2b061c329834f069a18cc1a5847f057214540bd821d0cfa189c33a8673181a17e210ec2b90f7a2fdc64989690676087457485d708732a3433d421d843a214c46382df16d618ac3ee88b5050a1a8435c869b161a071421c857703e222ea329c76502f62b522a0c64f11461fc433e86270572303432c8a3f0b4e317a229c34b088e193c1a5847f09ee2b0c22944f78c66205c3f0867d0c4e19d43398c0d0a36175c63984f688a70d3c1a685410fe6114c39c4541869e0d341a585150a82114e421817b00ba25a408a8ab7013e1af435b890511aa1c7c386859f0a1e14ac5bc84528a830d2c15c863308fe15042be88b50cfa189c33a86730bf3146c2eb8a45011213da2a0c57d116a19f43138c0c8a2b18cc456867d0c4e19d43398c0d0a36175c62e44478c9e315c4b788a30fe222843138c0d0cb2169c26b8c5e86fb035418a82d084ab0594269851e84a701b422c876704ae0a7c60785b7163e26b412987a8849f094c470420f841e2b32125c14915b1089e34186750ce6146462941e98cea17a433d413789f219d409b867a83b304044c0418790ea05ec564416389a6241a032c23100c904de2f486948237077416f406589d2005a010c24f04960084032410d89f229fa03cc7bf0f6a1eec3dc8c590f65017618d8187110a01740ec838b071a028c0b880790eea1fec11380d5050627c409b4079830e017418d81d9071a1ef442987770eea0ae40b8838b0146221445f80a10a462edc45a81e90fba0a0c0b1823901a6043446f843f05ae078c463813100f2046a0f4c7bd03ba2dac6438615084616a40f441d986aa0d4c0ec82278636061c442805d0eea1fec42980d5135229d44c582af004e089c5a588d10726027c4fa42278d9a26a20ecc3510696061c3de8817087e06ee4bb82d70c0a2c7c46341af955e23446564197813e1fd43f587f707d626740e688f0830f061c02e831b0142222c50841878142189c09c8c2082c727c4563866882731a243248659181a13ac37141378636199c09b866880bb3014050805d0c92189c09c87bb0d122eb209cc05d09d6028203ac1d105bd01763de8075180a281418d8139026604bc09888b50fba231c45f82b90142196c1bf82df05ae181c302843f063e0d440b18789030e01740b783910aee090c11f899d1175017630286070eee0a442748ae9032e02542ec822f0aee166c45d859d0a7a270c2a988690776017401a419788be21320c3c6050c0e1ddc0338073012a) (ReplayFast.packedGroup 6 0x2e603a804b0092100c086824b00ea012c2018049021a164c3ad84d501aa02e22c9c04b00ea100c0868a251019100e0668049080615be31388ac8adb09941c5410d80ea012c086820b917e189c3fc410d8a36119c3028603021a189c3f080e704161fdc2ed8ab50add082e5aa89fe821b1a0c233881701ce04344e780d3041622ec2ed8ab50ce1082e073877710a622143ba804905e6237c5aa81f30d5208e446b820b0225150658d8aeb0ff5146e3f886271145145630286030cea19cc27c85c90c06182c24a8ab10acd0d6e2c08864817326f4402407580ea02e444587f880eb222c03a424f812a235c5c5407580ea02e41ad40758172123c02586050c06145c3418c5916c619d42238167094a0dcc03a824e89ab205c3118810894b28443fd44478c12180c22340b98096189c45f804b0c4e180c02480b90d06145c2d187bd09d2321a201c80f08061fca224c5e914f1089e31a837b044d111e25584d50949012e18d804a887318d41b982bf0b25012e445804a88071d6c44d424f944a1e8a125c24b1029012e127804b06b703343f9404b849e2844025424f849e0d6c0248aa907190d6e127804b06b601244738ace86b7137c3248c0d0cb201244738c5d0b4e22aa187cae31536169c459424f809613ac3dd87130097012402587bd0172093c32783730ca5093e3fd8a25102d092e3ad88a08417025c02841bb86e60bf20b8cb531571012e4bb804b0eea2214429881701ce01244c7880905e60e341c582b304ca05c40bb817b089208e2025c64f009502e647388ac8097012c02480b9071a05ec62b88ac819b012447340b98f7a01241c6817b06ee228c45686330a2e19c445f807589b213a42eb8b7c809701241c6817b0592111c456404980ba012c461804908ce01d43138b430ff901d6025805d009203345a287fc8093017402588c30c92215c3bd888906960dfc03a824b0c16180c31386230ffa277c45b80d5067a0cec0dd8383068a27d408787bf0fbe012406e8bf7163e04bc537822b04462f2420a809500da006c0d4824f0d262064469845705fe0c1410580b88377012c02e88c304960dfc31389df00ea06ec3fe424b8096017446180750cae092a0ddc05d0096230c51281bb15a1092e025805d118619241a580cd0ffa092c1a287bf0fbe13cc26f8b1f14de2f2447287208497012c02e824b019b012c02e88c30c920d2c15c87bf163e2e5c16f407580960174461834b00ea033430586270ffa0c3c1a287bf0fbe29945fb8cc0861f012c02e88c30c4e0c3a0ddc05d009622243bc81ba861f012c02e824a819b012c02e88a500ea18ec4618649069603343fe830f068a303432c87df14de16b415f8a44837705ec0dd430f80ba012c066824b8ffa03541bf89df13c903364bb807580960174461864910ae1dec444837f061e206403a860b0c4e188c3fe88b7019a035415687bf05a20d143ef8405049d01d602e804b118619241a5847f06b601d43fe8bc300ba012c40c847f0696230c324835b00ea092c3fe407585722e4c3f38133181a01d432c435b80960174136cc4d1185092e1bf830f144901d63828bc88097012c03a420f8c920c5423386350cea13e424a80dd0c36035415582d0826f18d415f861a80972d140254075826e192402580d5062a0d2c1078383049619fc4b8807505a2203415586350a2619cc19d859709ce317a125c34b026e0174107838302f605dc0b8804b01aa0c543b2887505a217f4156835b04e209b42b388a9129e22aa107c1370c92012c06a83150696083c12583450f661f4c12b8b1f0e66043c06e8403101a18d415f8a6508722fdc64c440386962c7c12b873300e224fc0e088f309e6137c62f424b841e21c43b0804b00ea06ea107c1370c92012c125820f068a100c1a584b30f760d2c25984df069620543ed82bf15ca30bc19e44b38c66069221cc2bf05fe2b341058bfa8807092c025831501aa24fc1bec9f5003a1aba129c1df11e5093e156834d062a0d2c4b2833b025e088c04a809713de071c169420f8496083c025831515aa2b240dd424b869604dc324897100961d9c125824f068a1ed43ea8983130a299415f8bf718ba094c455424f85c60d2c09b864912e221d43b2804b0377035418a805d0375092e1a581370c9225c402580d5101e083c1a287b50faa24fc10ec1c109e6137c4a4420f80ea012a0d4c33d025e0cec111809517ee2f8c1468459049d04de3278137057e04dc30f86130556012c06a831506960dfc40b834d019a0bac16382c50f120b441c18b7b127e27d43de81c10036039c45180dd00e207a445681a90d2a0a642f682608353214c44286750ce613e42e4809d13de071c0d48567116a22fc2b888ba83d3145c33d84ab094a12cc2b683ec826f04dc02580d503d2242402541e98c6a0c541a58383021e037410782fe83770e4c133824b16ee27d209bc7bd102e012c15680d5062a0d2c1bf82d116f60cec115893f0dba07045b588be819b035418a80750706043a03ac2ad06f9012e18d80750f4201d41a580cd0706012c324813709d61fcc309821c826f0d2c066804b0c9204dc03a87f3070606ec301821c837719245fb87f90cfa13cc0dd413789d6012a03ac2b9009601d41a581370a4607a209bc6270c920d2c56785930a2a234203ac04b026e13ac2478649069601d439c41378096))))) (q (q (q (ReplayFast.packedGroup 6 0x6a2062c04b00ca0afc1b98bf700f205ec082805d14d60154324812d02e2043203cc0550c92019403c80c50f75034e33f84e70a2619d45278162818b0afc1b9833d0c6a19f433a8163018a186a03cc04b00ca0afc1b98bf7020a017402a864914d618d403c813701a6043653284f3152e288c57881c111c5034e5fb812b0cfa19cc27985d7152101e611a812b034a04b2032c05d00aa192402480d300ca05dc0bd8aa90f4619fc504810d0f4206fc608883503e601e2086c62702190196032804b01a6061c0d480550c921eec33e89210f461ed43d081110f6d06fe3d387ad0f461e843db8839055a035441a89ed080a121a032c0550cfe012c06981870352192402481bf00ca1e8a0dfc65909ae2b92032c7bb142201945f041a98f3e065e1a287a0830f015431380d30c92061c06687ba830f0154324804b00921e7c1c8823f04861eec33e865915c2267452a87b90aea1eaa086c1390f75034e02a804b01a605ec0868187101e1fcc06a834513da08743ea418789d601520b8cae50259043632484eb0c4e2b3c086416d8456175c2cd412d89d61f541a287f281a7041456a8049072204b411a80d30ff22054440816c81a70154082812d046a034c311860304ae01241c8867d09d616d427984df0bca061c06a89f5091205c400f86af101d05c61408170830f1fcc54b852909f2168a0b8cbfb0e6a1ea4393811181aa0ab420286ae81a72b54024839100aa192402584eb01a604440c387f902db2f844fa883501c61c72096c10500aa1924025812b022213ac09687c3068a1f82096c04b025601241c88187025a03543e08541047e090c4ce8bf8825b0154311804b02562b540248391021e04540718995025a1f0446a8265106904b61a2823f04860a0c2a08197186e1452095c7f9068a1f6a088c67d09e6137c32c81370b4e0d1454b410d99a21962083c6270121041615c8c2700a9034e40a867d17e5015632780550f79030e3dc85770f75019606e80e70f6631640df4055809601543bb837f16f601240858065115a05ec42089b9050203740618635057e0dcc4bd8a6516822fdc590800d17f606a455586950ce5030e06a82c900920dfc0858817066202e641a89ed03da07042864065809601541bf8b7b00ca0afc1b98a6517ee04b45904065809601541bf8b7b01aa205c032877706ee0dd44f681c1020d019602a82c906fe042c198804b102e2dec0248b2103be01c463e87771072304441a80dd114607b431981e914ee187c113405580aa02e40b6805580aa0dcc58f831f118e0b5a02ac065046a0154102804b0092017423f81dd01860dd41bb8777102e22b41a4809502f61bbc3748097052e238452586bf0722290429484c3050e01fc1328b0b0a1d030e30586c306762fdc097822304561ddc5908ae9012a01c403a84330219019602a804b115a05ec0248391040a18ac3ee88b5047e090c4ce8c37080615e4434405580aa0774619805503ba185412b82050c56182c08582d700ca0dd41bb8105020e001c01b87590ea20114023876b0e9604441a0812b0266030c0698549084a08644b640d380921cc40df873308ce039c4048b5505e60acc0f981710d5208e4087811301a6265402841bf8a2e111a088c22b09d213642124107812a234c14b8b8480cb081402a860b06762fdc11585f880ab0814301810b00aa0c7c2c4837313062c7c4d781070a2e087a02ac2050c06182c40b820b00aa004c09883411416315c33840558eee08143058603102e082c10788d30c0e012408588c700aa305c04281050222228c07382f303da06fc26c80648223182c30384d9088e01940fe81be80ab231c3bb86030c56182423f8789043e0ddc46b810500ce015401a84e907760f5c51981110a35087e301860b172a0cea105c4f90a2e29fc45142058416092c05cc7f30096254c024847f0216081405c82ab0c26187c15f87e110120bbc5ac87f101ba13e410f420582f6012c4a98257046a1f943a3874500920dfc085837506e6235c19887e1012e0a5c03588410de6034c13680dd01ce1fc447d873503be01d453b8bfb1512156c10284330b2a15dc2df426d85e6237c13286e5050d092e105816d8096254c02484d904ae1d1c30a873500e2077c63e88d30496235c4c2809501721f8428c812f055623740b6424b83be01c414b88e1109a2a242ca8457152d089e4778094841f0dd419d82790cf5082e15c89c8826f2b9454e85a70fb5044649384010955043612b8b1f06760cf420a8223025e322c5fd40cd8cfa24aa05cc2570e8e2c7c19d8bf7067a1cd4111822b152e04bc0388095052e2fec219807580aa077c01a404b8636017402580cd04da22ba025c31b019a043445580b906e6012c05c8075021a22fc33f86050221043605c837300960434164847f026e1544317867d00ea083c05c4137819a012c09b88a70c4622b209bc0b906e6012c30280b90d0601d4088c4670c06182c33a84f9145a186a03ac075114201d402588a30c46227408680cd11361d8c30280b9044e025c41f80d514ea26a40e786f706e6044409b410d8096082c066804b021a15bc3f9410d821a119c05c804b0496100c25286830c0618142ed84d50ce114562ba87e889ab182c2a78ab4880722ec31387f684971a0c125810d08ce02e4025853d06e61452125c5410095043603a851b0095) (q (ReplayFast.packedGroup 6 0x61c4628011000e003c3d487370e5610cc39f8121008e1d443ac8037008205bc08e80430e86022c1a6834f0f9e1d1c156834514fa0f92045c38d068a2d443a34043824201040b7804505c623140088007001e1ea439b8759006e08d44a18747008620e441a839104ca2c8c57e88d480870484020816f0022001c00787a90002022c1a580430ee504f609e83388087190c066867d0966137c3018c38808304840208043023e011417188c50022001c00787a90e6e10cc39f87510eb200dc1968747055a0c143a1834505a229f41678b2700b60d341654305860a1dcc5b5829909be24bc2124305824201040218215023d061e003800f00221cac090832f0242064450d4121808e10cc4a684c0811b0ca43e7408382f225f2023c01102422f1c04580470086020c3b184a3011a1d1c22380470022001c021800f11fe129c39f846516850236003800f00221ea40908bc7008e010c25184f90a5205ec3a7808b060a18cc253861f0c122fc2041c08d0116020c0c3891708671ddc2788438834718b415c8bf0830f00440908bc7008a001c00787a90106011c020801f139e035453f8a330e561d3c3a3850107761c843bb8627120213cc26f84250b4e16ac521876b08120f043aa41778d0a19d2090c04100860484008800f000e061c39f87a9008e0104021816f0a5214b427c844b09461d8c51983bb08121d541e08176830f01040218121030e022c0418433065e068a223c633060905de0bb876a88730044003800f0e5504e630686030d1624aa022c74b0272011220ec01f0da90c162648520808b004400780070e561ddc041808d011600440078007057e010c022830506ba1cdc20e8bc7003e10e220ec043008a0c9c42d41398e96010c0228acd083a0d743bb8011001e001c301872b088e04e43b944478ef6004400780070e6e02340458083014210e62788916883b1d2c5338323083a004400780070e56004400780070e6e020c046808b003e245c219c4f10eed107653383270e75100e278872a88030cbc01683a3054224f208ac8bb0f72045427588a88663018c07e8331126a06221edc35d057e0cea08cc189023224d21dbc0d71316009c16a435b80f21c1a198c4b7144d045608a88b8856704bc56b416d8c9e182c3018226822b0d6c19887f70ede0454416816d18de0a8c14387970566224c1afc0d513750ace1db88ba850f0cbc016416d822a20b434588ba82a30c8c1518685150618d44d08189180e1cba08ac523022a0cc43fb88bb068a1ee43ec86490b6a13c444980a1117a033426f84f30c0e05b462d4115822a148c1bf865b00020acc3cb4115850e22f40a88797003e224c45e81151025054614388130a461ee445d83730c9e0afc31a867d15ae19d45fb882306bd045632788bb0c4a19f421c409f87761bfa00ec31705a20abc16a817b021e04541c6839302a2027c00e8c44850f0f6c19887f7062e21f4425876d050d0f6e1ed88bc87cb0b2c16743db8f720f6c44983310fee0c5c59382ad10fa212c3b684010f2e239c5ad89dd05a20d3414081c101960b2c3ec840309ba0f92200c3db11260cc43fb82ad080215f42a588b088030cc43fb83170fb2100c20081c1059d100e3ec876f00e201ac03b8ba111ae206a200c76f09ba2a3c14683e584c216dc2d48c5a87b70cc43fb8317164e0ab443e884b0eda1ee416880cf1836070402d834b069a0b2c3ec825719261cc445d807111e6137c2798c5a866322ec1db8331105a224c00f879716a222ea1afc1650a3d0cc645d835f11760cc4323864518b613cc3dc43318592100c45d8659066222ec1648403181a316c26f87b887af0a3c1d043ad8c6619ca1afc68b11710d261d483a306ce24c2198c5a71171012e5a6804b10b10c7619382c103f62aec39742fd8b4a16c400642b38f72007c44984f111750a1e1a885cc843f0c4c1f0821e84f3032c53d40f788f603dc253402d87520e840cd893c80130f6c2468009005909b617882ed02a203ba127c2bd0cbd09361a28c00849709dc2cd42398f4a169c31b422791ae093c33a81650679087e07389e31666320c24c421d87a620ca084c2350cc100b601681088433193c19d871f0ce5083e278877c84172f643be84f10f3506ee31a81ba840b1814305835f17ad07f626d8c9a83d3233432183d283c308c450541d98ca231020dfc467131e124c07483e48367125424980eb1545069631a86730c3210741824125856e0762084c1090249061e02189d882ef15f43b94171856e0c7c5e74149836606dc17e412d82a620e2095c19d03120002088c2b7063a0bf2086c149188d041e21f8442820b110451d85d281a70eb41d78496818b223c34188948173007c44b406589e6312c32c405d8c3219ea02ac2c314e1012e25783ec8093037427c8498803f0c6c02e80551186313c0bd805d0096015403287fd11860d143ef86490f7e1dec0248985052e025c4fa801f17b6238200fc0d510ae07040f082d3116e17fc37b801f136d012602a805d009601943fe83450fbe230c024817b115e27ac460404980ca0dfc085833100ba015440c87fd01aa012405c4079839e2db2032c05500ba1efc02e80551186189c4bb805d00aa230c083805500ba230c313896105720dfc27982df049a2e5a02ac31b00aa192402580650c6a0afc1b9833d020a01e40628aa901a6) (ReplayFast.packedGroup 6 0xca421c40bb8176034e1b4829281770494149804b08ce123c19482b70c6a25d41bc811103f603740f68cb5131e034c242848309f213ec0128ad305ae18140f182070cf60e7c2e4826502de159c2c284210a5a150c05d842711b110e634282a30741003e1948681001e0e841d182a3051e13a421c8676824b0a4c29783291142049444f452f86520a8c50c4523807a33c208bc32f022d0fd619783f48a43066c2e040078646001a185c30b144904ae043812a8a3f0c2462840018d16000228cc5230d2112fe29184be8983148c26044f58a4613d228bc5230d251456291869488c7148c23145118a461482275c5230a3d028629d80a0833b067405041a1834202820c6c18d0141139e28880a089b3136405044d789ae02820cfc19f014112b625680a0896b12d405044bd897a0282272c5370141138e29c80a088bf117c050445d88ba0282270c533014112e629780a0895f1464050448b8a2e028223cc5310141112e27080a0888b139c05044418d06028221ec4e50141064e0c980a0884b13ac05044118d1e02821f4c53501410f4e25c80a08613138c05042678d12028212ac687014106660cc80a0843b023c042855a802314540cc86850aea112c3278b8d0c26065431785dd00220952000c67d0d1200020ecc68b035f0a8c143404b9102011c025853d10f215f4440404b887a11042b24001800220c41ec821c800306bc3df81af014210440bd800108f22b2456a801f05920f4c3de862504ce06a41a284db10e6279c47b8cb10b5a1ecc6558693084a012c441887f06a207cc222404b857e012c0ec4267835e1e9c050800108f21044473835106960f4c0d787bd0f4600743cf8a6510e500760bd839311ce099c5928ac915aa00720d7c0a1082205ec000847915922b5418488c310a60fa41a28b2511ce0e4c133801d803a06ba1f4c3090822007c44b84dd07d213bc57443e98612104400f88970002230c2578629116a1824301860b0fba028423c817b07f6095c201807115aa08ac531825f09160d2c4c888f70a5a14a442089cb1146194c1408a0d11ea21a412e82cd12c60fa2257c0a108f205ec3ee801f112e0fec12b840309ba2b54328800d11ee14b429488a308ea194c43484af1661194e2c28853154a221c1a98b99108217d45b84651803e13bc44b464d89de2e0a184c411003e0c2427883d28c8f198c294401d82f60d141c9828515922b5400e80d118ee2d2a208c00104161e721adc35b082111e618c83170f09051e0a38478852f0a5c14480948c730b0c07a89d0822f06240ff81171269086615f83730c6a086231bc3270c6101061568c1b05a20104177463181ea1622209c2c30825186e15b8c2a8bf30c145e24187894219dc045818687eb066c1fa4331857203ca192c3250661170e11780948a27061c33840a18b8602843f9832d0a251756073831b06a2278c58c82f30ac6011a2e1c7b50b8620a43c9801f19e6223a2e1c0a10fe60ca4289c6d311590566191864917220d744d383a3051e056219ac54f0a25049e0c48126844f18d45d440a199ea02820f4c3170499028644785f910520284457801f0f2622b42ea81e90f6a0cd432c86070c16180c26f84f318ba089c45543358f6a22b42e18cce844f089c2eb818f0ce62e942cd8263066a08c45d387a88bf317e444785d5115a22ac30d880f0aee1ed2317c4d50679186e06a893f0382256c45384890b020f0443045f98baa1e4c2fc88aa854f0cbc15182a707420d940c446158a9e0e9a2fcc2a316ca1ed20a8c36902a117b62ce8caa854f0c941d183a9054e153a2f1c623177d175645685d50d1a20a21ccc32f073212cc2f0c0f905f5176e1cf833d025e12ca2eac88f115a02845684433864e10ca2e6caf7093703e404a405b89363252020c04100b5170e2d988aa8b830a8433c45bf846a17022dbc4b3073d16c627887ba869313b426d8a22800f001c1a44401800e1002198c00706610466003811882db001c0b64287800e0a1a0a8c00702a104ae003812a844f001c11345a5800e2eaa2c9c007123500b6003802c8313001c0c44583800e2caa2bcc0071425056600381588aef001c5e04575800e2da22b8c007162115be0038b288523001c148455f800e2aca145c00705150ece00383b28773001c1dc441f800e107a210c0070841105600384148ab7001c422454f800e28aa1bdc00706f5152600388d68a2b001c3e44513800e255a146c0070519143600389a289d3001c4d244d5800e24f204ac0070129130e00388ce8967001c4984447888e0fb2252c4df1445123640f87a2829714140a58528890f001c3a98abf0c6a2b2a22bc00708061d7c1bf84210cb6000422b837f08061d7c32d800101da292400c440386fe100c3c444578a4625aa201c737003e100c39f41a599020692225c5dd06d619da025c55f009506f62af81bc888f157c38f42198abe086221cc55f1555045659d811488671c0408a44258baa04521f7c99f02290fa61f481148403080408a43ed8c6204521f2c57902290c1631c811484cb157c2f141b98abe17820c3c5db0229051e2af81b88243157c1f7411d8abe160a045c55f07d9011e2bb8114806f15c408a401186c6193c1d6400f8c4e2402003c011000e003c01b872a808b0a541d24043865e0e8a01bc03709d61dda020c147071900de3bb804505c6))) (q (ReplayFast.packedGroup 6 0x1dc40e1869b07de05d41c68b7307250fbe32484f30c46007c3cc847f0ee214ec1c58393069605f46498293069a205431a82bf1046137c27b847d0cd90f7e3dd84e10fb508663dd831704a60d1410c86590b3a137c1ef830e8433007c3cc8563118215843dd82530c16182431188b30da2072c40a8a5510ce0dcc10c89830b62111c1f784ea8b630dcc5fb456388fe10722b0c4250f75151630186748a770a14141829284a71eec12987db117e138612b81eb09e6137c2f28018895313c445f4253917e1f6c3dd825709e2225400f879901da2304226801909be01c41298c96889b193c58f854906ea0ddc0c78a3c87cb189431180ec87b31fb422b409b8a0207dc18682ad0106042c04d835106b20d5c1718af307b1039e19780e70a320e8a1ecc0a502fe14a2178c8bf01cf0cbc5ff408383ee0c3417182ad15e603a404d835706b214043cd80e714fe020c4fc8495093202042fb872d1606158c43b85850ba107de28082f114fe026c0fb835101d20d2c4c780dd10621ef43cd85c7118e0caa178c1f701d2026c1a882f08693110c3c742f19062068e0d1889685cf0fcc29341f781d21fea0d9c28f031103a604d835101d231ac04d80e903ee12a41ab83590a0232ec2478cc703b2149c05280810e5a07f444a83490b0a174458185f70a7611340d941fd814a119c2418a4d03650296052852883ef14040738313013607f417880e9092a17dc581835706b232ec04180810e5a1b7c2fd81f7034e17442c385550ae6011c45940e981361404074831301ce07f424a849905e217dc2b18b0283fb17fc173849481d303a4233809b0a02263c59e82e705d6177c2fa8561160503a604d835101d218943c7882503b22252074c0e907b21e3c3cc868b1956169c0fe43d983b20b962d8889481d30f64412409b8cd6026c07485010ad6076a04dc54501360c4c186831105ca1e02074c09b061a03a418886cc85cb1b0c3f140e98cd6026c1868313060e14041f282e50bea18fc2a2879b10a61dd44348493148e15041e0898f137a155c2a980e9004613822a2c54501350b9633582e50135124e47e84928cd719ac485866b01360c343f786250ff519ae335809b06220c34366c7e306261e043fd86c383b21fe2350c063097604a2335c66b01360c4c350809b060e2a12335c09b060e1f3c249c8c70de9026e280848f126e331c464895f0cd6262407585f70c7e18f4176849304de158c37385268133026404d852a814b029429346c18822067c1d346bf862e0d4402046bd800228ba349c32305461a4c20883a08d27104434945f9864608042fc46b989aa0e922d7c5af00021a7633f87fc8b5f1af43fe85af119a13c432c88990d3a188c35c88b68b5f1af43fe89d50b3a16bc2da88b70fbe072c2788c3711311af6466862717d61a7235cc5a70846106435c87df0532095c2f28bfb0e411ae60e58a5513611ade00085168d4b0d744d386a50d9d1ac6316861a89c7104427146898afa145a33fc67f11321a2431682b9138d1a2633f8899150a1b5a341c4b3054204bc317467f8cfe1e7400f88330d06189c461468386521c0a1fcc3e10a7a0f042b58a15176615941fc815304de264c08244e18b42167c270467f900e230a2eac26f020913860e2865080130f4c004812909c2271216ac9c3008d009e013802505a913260e5834516dd0b661a6838a829f22542be814e843f06141b083a4829f2254023802d912a053c485802d104a051e19489788227025c306402d8206202c016888d07e2022c448853d112a0c444fb878f112e242c32481130cfe19640bd859d16ba14b2089c78f0cb219fc34484c102f6132459b811282070c7c016888d056e225c48581031132233444a82d90cb21a242d381468207242c44b821f104a0adc016888d07e2022c44880ed02160b640e0899d0b3a1964322810309821a0a081c63b0996196c30b8645094e128434181030a21087e2bb87b0805b00b410f82b711220c7c44c8bb303da06ea10fc02d112e0c7c67f851e805b2254405821f11321754412832905461abc016878e8d5f0f841f8831301ce278c59986631a2117562ea80ec843f202c10f86a193ee1e3a34ac1cd078a155a1d6c3ad09d51a4e2a781a1000d0db61b684b28d23011c44a44478c9e19d419d84470ced1a3e0c681a101291a262d98bba823704cc08d467f912a261c32c8c0d0b4e19fa08dc11b0fa2225c1a28c290fdd046e08d87ef112e1a3c324860b0d111a3e12f868e82370ae408d468f89be13cc401468980ca000444a411b9216046a1adc30506b5028622f80a08c2b06641d244e388be138c30a46878c66122c33a468389ae11140f1467f89ae200a289c4d30a210fb61f685128cdb192c4a24661860e0c5c14dc29b0fc1194e50e86588b7b16b42de435b81ea2c5a025c04b06b5010602580408ca3012c46c462980962d5a306c04b174517060258b468597012c165455b8096235229dc04b167114e6025894682ff012c0bf4473809611ca29bc04b171114d602586b08a67012c58a453180962aba297c04b15b513ee025890489d3012c38a445780961c2a21cc04b0d810cd602586b88103012c04042e980961c1a149c04b0d41099602589ee840f183430c833483c72a5400a8017001a115a092c5fd05d22782088c77f003e1f12069c48b096a128205dc0d30176) (q (ReplayFast.packedGroup 6 0x2a642c287c70e8203545788ab7091207041dd86ff0fae210c03c82e881ff0c6407a40fd89e21f7207cc6490cb2137c2d585b881eb001c3bf40f188221a3c1d340b7894e128c268851080fb1b3c424407589760f4405b8c7e80c3112433a405d80ba01d40ce805f00c2004c3f78467064e1fe402385810fd20f84501811e80eb01d466d810b00c203b43fe863500ba1cbc1bd86190ce619d425780950bba1fe203accdb0216018407687fd00ba11043fc406180ba0c243fd405d99b6004c02e87fd0a02018406e8327092a17dc33482bf069610cc67f891080bb243c009865b0fea018407c80dd0e8a0c9c3f487f9008e0a445d983e103da2ccc24c85c909f2140c02e809700be0e6410d858702c1017631a837b00ba1cba030c32700ea24ec17d81ff0f4201842d283270026123c03e4061864e1e840308af7012a1cd423b80fe80fb048c08f8063097d01d61b7832706e2018404a4013802618ec19380fd10460dc45de809500be1624093406199a61e82009c007064e209c0098061068a1fc43e788a280c304ec193858901f2018431b8733057e1cbc32783730fa62994534806903be1ecc1308bed086a317a030c13b064e0182009c13b064e004c030c2c103f606ea009c061027618d41938013082601f42c988a1043618d415280f10bd617c41bd86190ce5004e03080f50766006c2c9820100ea0c9c630801305ae1fc2009c013023222720a8c62715d903d631b813a80eb04ec193863100c2164c1d987d31142018401883bb0026227414c80470a7a0cfc2a94061827618d419388a100c21f4c0da80750412077c209873280eb04ec0da813b064e03d403e87330f66045c038807502a106d60e9803280c322842c0885f008e004c44e8061111a2f440e081b480c30c9c09d8635036e104c0dc80610e6506e6193813b058206ea030c013113a22840238581003601843f88119839604620dbc1ff03f6084410480f50e661ecc01a806702a106d65e881cb0a36186c3f841198026227442f8007104e20fc3b0810b062e07a41678bd105f1004e09d8635064e046400982c103f6075c03e80f11141046608c80f50e65046608c87f1000e04d44134151864e173209dc007104e23b43f88151027505c635b842482a31ecc0038827114a042c2a880ed09e2228a09dc89d026b15f4063412b8882031a03ec05900be01f4399411d84de148a07ac2c3025603d41938251023a025406483710c220bfa095c05f01ea0c9c31b81278256047a08ec13504a2025208cc62b02e1045e14485ce80fb0b0439740618c5a05c2019c2c1063a0a943974007822e001c07e820c800f06d408c812701ea0c9c0038129032200cc0f3872a806704641938129032200cc109812701ba17e400381c100c216040a882030f65018608c83f5040e0c9c0948191000e049c07a81b50b26084c2fc812100fa018408e840908c6105c09d82bf0c5d06d610981190bf2048403e832700c212cc019847f000e002c0da81b703ae085c2c082e507ea0d941bc827f037210641ee84630811085e00381d7036a046403e832700c212cc2fc811d042e17a40948189073609fa10bc00703ae17e4153811c8407085c67f8202842f1714435421382320c9c0cdc19f0251046608c807d064e0184259827280fb0824003406186ce1782019c5f9000e0c9c03083250b02048401982130976066c204821707ea01f210bc5f9064a048425d8409033e11742a784e504a5049e193812683370c9c48680070b2615c40da82170336081c2a7833a842f0c9c350421392260182019c1210066225425d82f507ea102403ec42f08c501860038209042617e41938061042e0aa403e81e7005e0474106815101fa22644468cff033e1b04094854f09c619e203ec0070412084c2fc83270e7e06dc0e981d705c204744468151113233fc36084110a9e15dc22f807d0a410aa62fc8327058603d43d78975111a226467f86931129085e10b82f705520f54390815100310f562fc800703ae04740a883d485530bdc10b85f901162504030800705521ccc0eb811d11461a2c2bb87b285530c9c17a82a90bf10bde0308327041a0bd42fc800703ce04740a882f707ab0a9c4e688c287331c942ea8b3285ef17e400381e7023a0c9c0858cff03b22d8217ac19f07a604a2030c00710ba085c17a871703ce018217ac00703ae018210bc0f5041901860038213064e085c3018611041a018417b8119073d085e0038209064e2f12093c935024d083619389350312047a08bc217000d01f621b807c800f083400381b3022d094e19383a716ea12ca106c25303fe083419380f90966062417a839e841b083412981ff03120c9c63c42e583120c9c1fa849b0245094e1938399022e086c02f854f073d08361068119064e0e7c2a7805f145108361068398843313c444a40c7917e0b9445f8253018e22cc18b85630f7623041a286d111d6205415585b1043213cc5114219818e22cc18b86490432158c56886d1102a1eec4c1834511d60aac460837306760b743b8884f10aa1c440e58a550b2e08bc2648a79012a0f1c27c809707a9031e18b86490432158c56887bb1182007c3cc847f0c460f7c1a282dd14fa13cc1f782cf18360aac40a85b10c6a0dcc42889831446324c56b8597046208bc3368a7900320254063805b893e016a1f7c345109e) (ReplayFast.packedGroup 6 0x26740e2824501521b6438d80c1072206a419a850f013906a60aa834f0a560fcc0d440c182ea05f419a40a98b960eac01f8699176a03041c181750a720a4c39186db0a1e02a429340c18a520e440aa843918390266183831103a500860a383ab077e14f401f82010b3e14f401f814707560f041df82010b1e172c10483c5183e26740e280990d662ed401080c102ea0834107852881832ed401f83ab0d32172c21c82930e461b6c28785290a4e0e241c280a987e606a458688df0182055a04cc03f0db21c6c108850f066a0264142817d013b114404e80a8842305d410681a907e614ac107c155071a0c1c0e9c31b03a607a2106c311164d080627482010e520a142e98cb109f5082629e803f028e0eac1df83e10aca281c5d9826f0412167c4ce81c5078a0834281820f0d3211bc5da8157056a0202107c26f176a0cd2106c3e10eae126423786990a460c4446582eb15260cd2104c4e908ae1ca429c85d30c8e2eba103c243047e2672040c3e10aca09bc01f81a90a461b7c2378081092e054c3ab420189d2115c39485390ba60e3c0b9cbb50b81051e29e803f0aae154c0e081cb039a071412082470b3e16840a3817302f60804274869908e2120c101c1fb0406133c3de4203997213c458487fa840305ec0be8175007e1aa419a8c9d07c206cc1c583070622075c0f4801303fb1e3c358878083f71e6c107878e83d30a6c40b41d7890611ac234865083a70c1c00983490f0106ce138874c82e714f42ab8553048e09041c98969039a071418d817307c2074c0e581c10365074e21d8013102d06ce18d83070cc2247c009878082e706a464e86ad0dbd051e4298af50f4e13c441d4055875a19da002c4f10009004602a87e2800b001401184f1002103c627980831891004641280110fde189c0a340118022202c078857682230c8c0e9835d057e176a008c01101e31a2c44a401187e215e4197842509be13cc26088030106004444840838c8a178a008c4df09e6200c2128579065e0fc40e58011133a1a42008c6450b3a196444a860b0c06182402380110366022c44c84a10106223202ac001105d008e3ee879f02221f140eb87dd0f3e008c27887d080531a3430a4023804603543ee879f12661f2c08887c50fb61a2c07889bb0fad008e3ee81110f8a1dfc0b989330fba1e7c08887c500521f4402a87c1004603c43eb860f0901075e3e0817303ad06ce3418461043e15d451b851081fb06cc20040238fba04443e287db0d16248c2c087cb0f3e008c3e181e90f820c3407e87d102221f140788b650fae26343bf41e98fba04443e281e902e71a2c3ed40f982e60d6407c41e98f3e075e31384df09e62a4432281370cb1066e25e819a80ab04443e2862716fe102c08880548377134c0b2c16509d505fe2118136822304443ee41578b1a162a0a6ca990d32259c227893e82932bf41a782ee8223052400f847f0c92008c3e183110f8e1d043ed8a510fae03b43ef867d02220ab449987cb0c1e101457f879f14aa071c34c86a905aa167432c816d09be13cc04b84831522013c23485850376012a088c14906fe044449687c0829303f43e840f981c605342828156817b007c076402b98ce14940fe8485017a03ba014c32f0052064407c812301f6037409480230f8613742778a9100560c3407fc839069616da014c19101f2048c06e812900462a2c26e84ef152200a4015c02b0f8100a601187c3061a20e41a58143073e13bc057802881f30f4c25880230f861f4c04d87df00221f6a07ac30d023e037441c4029805201ea078c62301f102ee0b28512816f0ad457d405586561f12011c023064607a401180b70f8201543ef836902fe1f6c15180bb008d02de078877f004603d40e0817f01fe297202ac02303f62f1407a81d7029202dc06e89330f9607040bf85c50fa6015438c820103ce2f443eb40b792661f2c07a81c102fe02dc16182c10e3229540f387d6816f008c0fd865b126605fc23f82ff06020d9c10187d3000e0804260808b016d080e49987cb19fe08020fdc9330f960c1431d8cff0fa507a601186930fb5063620883a3031a0e8207ac2d7004605fc23f80f4831b063428641d387b60afc1ce857504ea1a92078c007004502ee15b82e3017603c20bfc1d302fd03c61bc80f083af0d7401141d38fba1f6c00080230aee1e7a0ddc42b08520ffa0dcc6850c961be20dbc625000225ca011c0230fb906d60da85d28047008c08887d109e21e7a0dac27104d230920d4c5650ad209bc0fa411984f2148c1578b5e8047008c5294027859e2dbc5a482af0562009c4a84023836a1544009832702160afc3e281190592008c5bd81a903722ecc0f681b683730c9c08582bf040206de0dd87df09e203b2011c11900260b8c3e380230bfa0abc1588bcb17ce04765d9811d165d008e08c80130f8a0c5c17187c705a20b3c01181c1038e06dc29e8bb307c22cbc67e811c836f0c9c15f87c502320c5c182820108662c741a5805f04f6086a0dac9330f9503f607e879e82ff1f444a587c082331f0408c894b0fa10586100835a8297029c2ad413b88821a1a08cc9330f821f2c08882b70f8a046400f847f0cba03b208cc11100261d0408c83f917cd046608882b70cba1f5a07ac7c10fa21f743cf84df09e62a4408c80f4824f13f431f840717ea02940a5817e8233)))) (q (q (ReplayFast.packedGroup 6 0x12a444a80d5060e0c8c40a82ad05a607041bf8397163e195c27984df091203d451183bb00461bfc1e14029917e03a419487f9009e1e64254889501aa0c1c1918815055a0b4c0718029074a05bc1be40e381aa0ab4169884f0ee20d2c1b184d510720bb4460809701c6069c07f81090cce09bc0a68536821303544f840ff93e22a7a07dc649052a12cc1ca828f0d0604bc10e82c5171e055a07ac25702120062074c8bf105e013c3cc801f0431013e027832d065e06a202fc0dd01f603fa027c8bf084a22fc0d5882f009e230400388150312064407488a101ea08d402f839f09660a8414780fb15ee2d9a02fc00700be205207ac1ab105e001c40a81890322008c3c6805f869603d402f84d48357031c0c4c1890ff106a641781a5818e1fe20c4c8bf0c4e061e47e889e82e716ec01141658446008a07ec0fd050d013e340804e825b0554096416384b2008a0acc0130ffd055e19e860b1955051e0a787ee82770ae443781bd068104964cb81650cf50476105878482031e6408087850d1615dc3be410184161e743cc867d0b0204043c541198a9e0e82088cadd131d0416212877c8207000c0e58345004d04060fc81110f36040c02381010f0a000c01185b50c8618d433985c913b60f843c881050b0504463cd8103008e04043c28003004616d41bd8105853e1df4278806b04c21e3c0e08bd0820718d402383730c9e19cc34385c90f220f844ed41018c6a0da40dc8101099a3232080c4f30ef90246048802280bb0c6c3c0831100ba1f82075c4d901d503ce00f879481d703ac222845281d72ba4212830281cb181430385ad0456166a070c55f004503161f08b050ad502fe14e80228153169c634408186ea0cea027c32f009e06241b583d680ff0c64186877d000e1e8a027c3a306da0ea201cc5af0f7d00b60ac868b0c9204443dd4021800614f41418021039a071412085530a7a00fc5d983e107560efc0408311005a0ff4314804f08aa05540a988df0e1d00b629e83ab1766020418883e10aca00e4016804f00fe055c092849680ff17fc23784910d360bbc1a78292809f0f843ab849908de1a6c0758292805b00e41df83ab07c214cc0168b0f0ead00b601c86ab0d36013c07084968043246401083c5077e0eac14183e10a7a00fc2b2899d040e0ff42cf802d009e02a452b81b5020a1ca4284807e81530f843ab849908da039427d402d8b3e0efc1d586a90d5601fc587846d0ead008600183bf08aa1c34384870f07560a0c1f0853d007e15944ce86290b3e01fc2e985090c7e0d543344009871a02a40108009013a00b45d981ed0a7a0f842b2800301e6031422082671186205c21f80be81e70024010809d005a000c18488be818b0d2c2e483e10612205c21f81a50cfe02fe3318cf881530084004809d005a14f434a8003061214f442987fb03962f7c18b82cf05620abc08e402d87c214f42b285c90d2a000c0548899018a154401687ef044e072c5ef880a815320ec5d980030aa203b444a88970d5e0c6c1338119005a1fba04ec53d007e11fc20e83f8801314f400483c1003e00fc34a8bd107d6270c0e289690b3e168404e81d68013000c29e83f1007e1a540048393071a0a1405480bf111a0c2445140bf8696000c1f8808b017e18cc24580f3112a02e422086430d0d03ce25688f4817f0d2c142828100060fc40b980f3017e2262079c34b0a7a1a54001855107e214c405f8895101620ec44b82670206051c3f740bf811602fc06388bf03a2205205fc4ad107a02fc13388170c7611e447a40bf895a08d418488170c760afc47a88ff09ce040422584b9087a2ba40b18b13068607842f940a9811602fc079834b015204ec446880d07a61b4419887f0827712d4319848b11ea128444a8617027502a60b9809d103214c40a380a882e71b441a8869c81e70d2c3c1878f0f2203cc3cc835108ea1e74319848b0882061a05fc2e3013a004c3c7879101e618ec23a88f5091602fc3ce87810a62051e0e587cc817f0c7c15b865e8013022c2a8830706220c5c18d8009017e004c079c78f095a1e42004c783101a202c3f08475096218b407983cf001102fe1838013017e07f2010c53d0506008205fc0130f1e1e443c086c708ea093a04ec80100261e1a03fc59f0b4213a2010c1b3071d000e0a383c10412000c141853d036600840bd807f078a0eac01f809d07160d140fd8013015207cc17982ed017e2c3450040a98f0607a419687e0804302741c84003828e14f401f80210aca0fcc00180c10a5902660608969164e0a1419a4003828e14f4010856507e600fc00186db0a5a05d40be8292800714f401f814707560f041df8209004215941f980990ace0f14054860102e613a435d859f0b22000c60f899d047608dc0fa81c1040605ec4b44099813213a431e852d0a4e05d429c8c1c82e7131429340a9835a2c340fa4099898e149a010c147077e08241e283c10a7a00fc010840f013a02640ba817d02f6030408285350dc213f431f866907060e1405481c10396080a054c221049206ac1738aa0813302641c88207071902761838311062e074a04ccbb5081e14f401f80990c8e041204cc4ff0a5100860a383ab077e08241e0853d007e00841a282070132027427487290182174c0b98390813b051c1e0820900420d1404c8207078a14f401f859f0b96) (q (ReplayFast.packedGroup 6 0x10a006c0bb01fa0ae430c86130216003421e811f0ff6020c076803681070ae408f8180806f00e40b8812b0ce9003608984f10226137c279800d06fe02ec15c82bf0c3e184c155810b02d600e407680830d6e145c3f0805d03ee0d443f88a1705de12dc06e8037011612aa0b5c2b901fa044c26f84f3001a05c40b9867d0349044e1bf80bb01fa1864309811302d600e40b886750cf617a428a416b883a225a089c2bf05720dfc3fd80bb01fa044c01c881701360c5c1a888a30962285a089c4dd0c32184c0b886750cf614542eb84ef001902ee15f82b901760dfc089816b0ff6084c40b81830a9622d20c1c16b057202ec0c0c1350ff505ae05d811f8c32182c08584df09e6003401485a709e2196433e8181007102ee07e82c7057e047c05d415182a2135208fc32f00b2047a05dc11305720afc3f180bb04261ffc2188a0e8177109407e84df09e6003415c87e30c32182c0c1851101761adc0b583390b2a19620c1c65b02e22b040b9c6190c16296c32c411f8252047c24e8b4e82e315240a8c333174d044e03880fd02860cdc547810f845203ec0b140fd8b4a044c07e819101a622d415f82b90ff6084c0e58817183620c207eccc3021e011c0b8810f0b4a08bc30c861d01fa166c2b9815082e3169411786190c3a03f42cd81538b4e00a209ec67d0051043e2d2822f031e043c01c8549027905462df811380e203ec112410f8b4a08bc30c861d01fa166c21181910216043c089815105fa03b44184151917e044e2d585a701da20ba087c4230306064c32d85110b4a08bc30c861d01fa166c15c82bf0c3e184c3058aef011630ec278859d0846043c08982fd02a21f8460f881082a3026c451410f902a026c45040fd8b4a17640144005868a001201cc03900510016002800e81bf011c01440d38afa00a2062c43d001d030e0b88172811b066400740338c4e08aa007c7bb00661ef4345800f0f62189404686590b4e318a046c7bd001e1ec43228c6280ff10440d0818c806700cc52c87b701861e9403f800312b901fe007851f0f7901be07186b08067003c3d88033009f18b404840338f42003c3d887bd0c4a013a016c6330c41003e061802d001e1e943de801f0efa2d443d081970066013e11987ba80671eec3de800f0f4a007c31187b70efa2d443d0802d0b021eac5e883c1059a1222016c04f001e1e9423f841d0f7e1ef43dd867d005a0c44019820d003e1df43d3873d06960d345a887a114fa306c16581c101fe03d4115816d02ae08643058a3f00de0c0a027c00f0f4a00b418887bd003e1df43d3873d0082133a019c7bb00661ef42d385b309ae0c0a019c7bd00661e84313800f0f4a11fc20e87bf159e32aa019c959006618243018a590f6e003c3d2847f083a1efc00f877d0e7a1eac04583f901a61eca019c00f0f4a00b418882ad14b21edc47587bd08fe10743df8acf1956337c3de402d8f46003c3d2801f0efa00b43d0832108fe10743df86350066075431c88208067003c3d2801f0efa1e8c01687a1056e11fc20e87bf0f7a054419086270c922e7c24380330f7500b64ac87bd005a1e8c00787a5003e1df400987ab009e003c3d2831708fe10743df87a30c6a1ef4324801f0f4e1cf42338cbd0eae031450a85030bfa150c4cc82d0809f003c3d2847f083a256400787a5003e1df43d1801308ce1ef43df8acf0c6a19243d3873d0f5632f43ab80c5142a054c2a189990909003e00787bc805b00043dd400f94b21e9c3db87bb0d1602343d080fd005a0a8c03f877d0f46091c4d981c1038e073c0e582190456003c102804f0c16092451f8302801f06cc01687a301fa1df4189837f0f4e1cf41b18a37001e05bc3d080d50616073c087834701be1bc201cc0391185092620c85e714c1091e1bf82ad1229068626a81a117f9091622c84f4817313b400a401781721e6a00ac0170029090628884aa846b1ffc405801f0f0503ce0798890802b005400684030ebd03ce079882a80471e3401140e581ca008a002c2350009045e08b8022847716f40114237889a008a119c6bd004508ae517802284530a5c011422794c6008a09cc139004501160228022840b0814011422598fa008a111c3fb004508866188022819b0334011406580ca008a10fc25f004508764a1802284372fec0114219925e008a0f5c1eb0045085e2f28022842708d45bd421184ae008a107cbe3004508266098022840729bc01142018452008a0fec56f004507ee590802283f3207401141f58516008a0f4ca8700450786470802283bf08d450541dd851a008a0e9ca6500450746479802280d701ac011406980d2008a0dec225004506e614f8022836b08ac011407180e2008a0d9c295004501ee11a807a835b08d411941ab846a130a0c4c25d004501de03b802280df01bc011418784b6008a0abc2610045044e2d4802281ff16d401140fb83be008a07ac2990045038e0ee8022813f192419d402980521eea027c34b02261352014c04f0f3200a441780c7003e038a014c09f0ff21b1401440e9986a008a04fc8bf009e1e6418c802d102a0ab4278889501aa0b4c0e088bf06fe03a40118005039622cc27984df0912027c51140e9838222fc14a89d7125e1292071c0e30ff100a6014818681c700a42218894805303a445f80e301f600a2071c64901d20ca43fc804f0f32) (ReplayFast.packedGroup 6 0xe4c1c5817d018209ac21640238022017400e800b001e007c3cd877510a6008c1a282dd083a29f401c800d005e00c440b402f868a083401740318c6a0dcc19381110025008e014801d003e1e6c018800e8023017400580110052007400f879b001e008c018c41d0422003401c8961046e019404b87888047214c3ba801d068a0b7420e8a7d0046205c096802f98360b2c02c82d88047258401c84f90c6a0dcc0304011801613e400e8649005a004431a8029000223a2008c00b00ba0044014401b801e08d4246800d046e1d4c03284df006208ec00d4011803a00b401184f9001e014c09682ad005e2bcc41a834d0021014e0008649001e137c37586030b4631ca01ac00f000207044ad8811039603fc2468233046e05b400d8752805f00f4324802d09f200041f6800f025a07cc008c02f00a600d41d88011068a29f4165401183820004324801080a700b432d83af08d2119c287814d0e3500d6156812d0c02131c24281c1000200b432d8649001e0b340678011059602642068640802303fc00880cc805f0ab4000864918360b4c1a280cd0c0619d44b3834b16460cd2016c5630071008e32484f9001e008c1a28029000203fc06683ed0ca6180c2eb867518e60d2c0f8883480470abc32484f9001e0b3c0e181c7034e008c176834b005200042a280cc8047204426f84f303d62e72005c00b001d006e042822900d203ec0ab400b803a1fec324801f0f020dfc005801b005e13cc01a84df152e008c0e8821703f9008e27985a509be2a5c2a38623155a196400680530a2e00b41dd855d00aa274c337802280ab027c64981aa80a7151c3118659001a15ec029809f163e06aa029c5a5001a274c2f48022806b1924279801f0f02003401a827704fa137c5718023152d00d604f8bf7045e2a5a017c00b003a007c3c0800d0ff603b401c802f06ea00d2017c01d003e00bc3fd8781001a006c2d284df001619240298a9713a6015400e801f01da00e401185d7005101560a987fa80a713cc3fd402f8ff6007400f8781001a03b401c800b013e324c0178734806302542a482b28037002c3fd8053003602140184053810e00c201ac09f192608b439a403189e601ec10884df042e1cd200dc01d003e1e0400687fb0c92025403580ab0036024c3fd801d003e1e042d2800b00621cd40d682630fe228cc1dd86ff0afe085425f812880631fec017c2310111006e04a806d0ff6006c26f8a968037007400f80ed0072025405880af0ff6006c01440238682166c098854d0771006e211867d0152300a005c01d003e1e0400687fb09be002c039802f00ce00c454b86ff01da00e42a48ad7013e04bc2e1400b8ff6007400f8781001a137c3248a8f001600e405e83e500522b8c2798659152e151c00d8023045e027a00dc5a5012a17bc2f889e88017007400f87810ff62a3c053800b001a1924661801b0c6a0dcc4288ad703be16641178ba9024a025432a803480371fec00e801f0f022a3c053800d09be002c324801b013e077c09e8054806b18cc33d805b0c4100b651984830fe21194016401b8fc2007400f8781003601741a5854900a6034c01a83bb091228cc24185ff08d6052417780d9015a03ba069c01d0382079c3fa8a551221029e00e801f0f0201c45478cc302fe03f204bc5a500e22a3c0a1809503ba04cc12289e880bb0c5c02e4059973614ea00ec0d30052011c014889100b2007401c875d0102225c33e8147062e040a040c037112d01960b2808080b32244032878f01be14f404b802901ea003c108873f00b203ec038821b14da00d204bc01d007208dc00740659122007401c875d0636225c3218029006e19f407f817b028e08ac301816d012e14a427c86530cea0fb42e4834b06e614f42b38391101607cc096855a803b225c01b812b112e192432d883b06fe003c05387ef0d6e03c4076801d00ca182c44b800f06fe196c05387ef0d6e20ec09580f101da0074279821102f605443ae80f90236052c1c88281042e078c21080fb0431052e00788970eba20ec324812b02a2029c3f7837f0cb61adc07880ed01f2046c00e834b067613cc0fc40f9803a05ec4e58393164a0d4c0a5401d868a0072053c1510256196c3ae837f029e242c0b5899b0a2e25e4105831f02f6202c0b8889101f20e4447380a7167e156c103804682e30dfc32d8689029d05ae44b8351185a202a0a8c0d301da225c01b817b0a5904ae44b831706361fbc10581e501d9047e22080388227122c01c40fd8452086a073c61913e502ee187865880ff0ca403f40838546104400c405f89be003a021c4dd001d00de212800e804717641254019833e2882008c16d03720782006c011001a0b1c16284250f11004615c82c7058a003439a82bf0ea60c3420a8421083e004400c803901361ccc01181e30f11008e15c82c7058a003439a83b5083e0afc3a9861f0c260644011832f00be0d84120401980220b1c162800d0c32182c3c480cd0031004615c82c7058a003439a82bf0ea6108420f86190c161e2400c81d900021cdc32c834508622a6a006c037001a00443458028802303f4200800d801a00dc26f86190c160044573865880230ae40084037801a03f401b8151106100de30c8613017600dc006883102ee22fa01bc0fd006e0034418832f00b2039c1f48128806f03f4006883102a2))) (q (q (ReplayFast.packedGroup 6 0x1e5460a88b300f6025c0e181c918122adc2448651077a218a04bc03115e21fd203dc8b311221e5401887f5063201a40318a5f00f302fc304860b0402061c0ab81bd015e02640358071012a0e94518842080d3018c322865880c7017c04f8c88806300c441588b500c60ca45f48925057a1c9a031c8b500622ee4415405592c201e403d80570375013e317809701290126070800f015a07d408c4039815a0252018c37f007203cc316803105be085401c837f01e618b401882da807300c419682c90a820b6a018c08f0f2a0cb415d82bd17aa1c9a008c96100da0042015c96100e6018a00bc0590065004604b833c8007000c008879b002e00ac02787fa802314f41f8808b00061544004834b10a61dd4085801107f22ecc1f081ed13b61724018881705d607c4063821d092e1fec2378bcb01b628d2018c055064e039c17d80490071004600488a300ae004c40b821d00461fec2588c3b006203dc03481c10452028c3c480710022318a063c00d043a1fea051c81706960d444b08202811f0ae404780a281830f8c4ed40a380561fea047c37f003e01f6053802c80c7059419d404d857e07fc03e8bbc804f02ac178804d10d2001c40b82ad065e0d2c17780dd0246009c52a809b112e12c4451404d800e205c19780630336026c45184b7015604a201ec06b00e213541018789058e024c317403b90d216040474027810622fa010c0210a5e03140bc84510a59008624782ad0a7a2f2c306804d018a21ec5d883bf08e5002600e800900ba00f43ba8853116a1fec006802b0f361afc40b8013064e123c01080c10a7a048428383270eea11fc43480270976018c0e081cb121a045c0f4878902b600ec04a40218ff600ac3cd800d0eea214c35f881700ba0c9c009838d071605bc05180c70a7a2dc401086a110d100860108cf90a16156a063c37f008e06a2060c34b06a2205c15f84328167000c02340918c4a196426d864509da078a004c009007b029c00e402f85760512004c01d0c5a0dfc00483070876030405980c70836004c1e98869118e33fc0b04009803a002408383510722110c196879b02f60312004c6a310d222d400e862d007a0e041a8802f070a00241108816807b0074316803d065a124a01ec01d116a1a8c01e83870f36239c062403d90d2214c316838d08860cb421f879b007a024411f8285048615642aa8a73078a14fc13282ee818f10ec25d80b2805f0d2c1a8802f102d02ce1bf80b30181030e1e08b00810f044c02b80868183062c41840bd802a2a5205cc62509da136c56f80a90cb102c601b88308113129c0b4808880cb019403d400f830a003a035c06b001d02be0a0800e80e301c400740ad832a003a055c191001d029e278800e80ef01dc00740a589de003a04fc4f3001d026609f800e812f04bc00740938262003a047c65b0a31022632d8510807319ec01c40878ce200e2042c675007101ee339803880f319dc01c407584aa00e2039c375007101b61bb803880d3147401c406786c600e2032c5dd007101862eb803880b71a1401c40598cfa00e202bc6330071015631a803880a72bd40eb404186220102028c649027500f61ab8b3e80430a14010403b80ae01d201ac319131900c60068c1a805f0adc08a401d817a0072016c01d104900ae09a802f018e003c00f801d005606dc429402b801a00ac18a802d11d60abc12680d102f62b5413c89cb07260a140e580310d2e04340aa86a700a214ac1fb84c8805b003c00f801d116606dc45a402b805a003c00f801d005e137418a817b001a0e4c4e5834b050200ac007864f006a07ec60d80710382055c10780c6805b003c00f801d087a00e4006817b13960d2c1a8802d006b007c40b81d310ed00be007801f087a0072015c01f003a042c321802a805b007c00e810b0c9200ae26d80b902fe189432c8001018d003601582c9001e0034278801d003e002c082400d8056003c1a2800d010a01ac01681b502fe08a40c4402d98c60b24007802b00161092006c10b0056003c1a2837f001a00b4113854909e200e406180ec805b003c006802b0c920d141bf802d026604bc04a8065007213cc0f1402d801e0034015834502160dfc56b85490072030c63180ec8057003c164802b18c6002c075402b801e00b400683450422106421181b5043e085c097802a805b003c1a2837f0422005c23f82230f1201c43268877036a00b40478085025e260c19c81430a920572016c345002e11fc43b81b5001e0844111802b8f1201c40874011836a058a005c01d00ba002c01180530056004457a801d00360d1453e82dd005a0dfc0178235006a00a200dc03b007a27e43a440118056014c00e800b004600b4324801100ba0dfc02a801b0a5205d454c8527014a007c1568af300b20edc02d8835069a030414986fb0d9601e41368bd31466109c1e6405b82ea01640d3814d01820d342b64059803e0b341c18485106a20e463381a7029a1b2202acaf5003900ae029801d0016008c0168649002201741bf805500360ab460d89ed15e62bd400e80cf01ae0ab400f8529014a149c0a48383106a20e4015814d0d92030407781f317a606fa015c1ef03e20a4c365802a80ab0d1416e8a7d183620043a48caf0061014e0118011003a007c0168101064e004c4c780dd0b1100c61a282cf055e215434c86b50a76) (ReplayFast.packedGroup 5 0x2e4c064805117ba059c611400b806e30f2002c005000600243f187f90ff61a2c018804701721fbc0068745001627fc0e681c50782270c2cf8052801b1684006400f816e1a6432886fd0b960302005c031008e2f444ff400581be00440148003001200c4002803700d220c418c800b0d262452005c03703960ab44d980c5112d001601880110052000c00481cb002a001448a832306ba01340078bfe800b000c018853d0012072c171830d055a026c4ce893f1232168401283ab003623ac11e8013000a1e6c45188970196002c1e586990d3e1a6c0104013855a0c3401881cb1366004a00ac00300620024418811d133a00042ce8af1012200b2008c0df0052000c0048011000e091c48a8083061a00c408580030012072c00988eb000a009a009c0310396000c48c83ab002a14f401f899d0b3e1684156893f0862033c11e812700161942008c003001220c403e803103962f4450f40038006007c0d9802900ce016c00980450c2602b4008402b83660a1a011c09f152d003e0078038803f000c01580290546016c033896100260e943098849015a0cec02a804f045a077a00bc65900be02a2009c05b12c2019c03183a5010a057c01c400b83e206c2001c0170016000c02b87e28007002c00b8003006220bc011807c8017004c00b800b0052189c4668059181a196402f85a70179004e00b801f0026005c053801f105e00b40188003003e1f8c011c1cb14aa287a00fc01716a2002e00b802b014e002a00bc003005600c401488310166076a001c02b0006007c0148059002e233403286250015007e00180291582233403288db00c2039200ac3c9039e2462009c627016900361e38b00800720c40018031003e00b4047810b005203d4008806b008e14f410481b5014a010c00a4003906200ac018879b004600a40208817002601bc3fd805d001a011c61e853d0eea000c597838d071609a40be81750ab50106014879b10a61dd410e87fb008e01040018c3c80471e6c418802b043a008a017c02f170e0b7a032c65900be04da02bc627119a20bc56082390cb100ae014806500560a8c03a805680cb019c0154057811a0e92015c0c5006e02c4016801f005601a2020c00d008100ae01880b1005601b408984b50052015c0ce80a0805700b445180290b0221a404e804680230044015809480af044c02b8961010e0194042406d823e00a2034c1050f35019613e806d0129018e4b0807300c900c645a80310fea01a4031882b006200dc0058009119a189426d80ba80d30004459406380c61a2c459406380c6017c187406380c618940344063916606bc448803100c616143fa88470ed2)) (q (ReplayFast.packedGroup 4 0x27c56f801700be01e4011401181d21fea007c029000e30f4002868b006627fa003c005124600a441887e301fe038c313815700e200ba000c029000600c400e8005001e004c1f883c115f22bfc00384c110da006c48a8323009200043ba879b002a035401a88371252011c4df884300221194451808b009618ec2e584a109f2199200dc00300620d7c08e400780620f0400d80071229006e51981588027003c0028003003a00a449c891506460124000803a80230014001863d07b1003e0028003003a248c014803105c60c34156801b080a003c1e08a5515fe07040e380150b3a0044009886d02ae1a6c376801f068e00d200fc00500d61e6c34580af0d7100560618030802700c452a81c1000a004419780ab073e055c03584d4802300c452a81c1000a20c40c381b511b5003e008886d008e0c34156803100061014171801b013614f422d80d5136a210c55b81c70212003a008c0110b02076443440118006007450f400d8d1600aa002c029001a000c00480b100fe0012006c029000a003400881a305921a2c05381468023011c002800d13fa00440188bd118790046002800d0c4e1a2c4fe80310bda2672006c005000600244188627001a25dc48a400d808e189c1f380310006026c41382e30c4e26742ce82b905be236c676847b0126) (ReplayFast.packedGroup 3 0x5215f40068001005a029c0008003001220c2000c0010062002c00281b3001e14f40038209036a318a007c00b000a221c631400b801a225a000c00b014e0002006c47f0002002e00580c50101001e03b80068017000c062801d0162001400780310052003405f8411003201a406a89bb0015003e001800f018a0074058400f80fe00a2006c0370ff5001e5c1803c800300a400180050002225c01680ff02721a2c023800d0b02022c260800f000e223404d88f7101605bc19180e0800f132c003400f8c122cb2003c08909410006001801d000200a4002800f000e0044018800501fe1a2c52a80330382))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  intro h14 h44 h56 h58 h59 h60 h62 h64 h74 h84 h93 h94 h110 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4036,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z952 84),Z1846,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4124 u56 56),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2126,Z3294⟩,⟨Z535,Z1391,Z2388,Z3647⟩,⟨(R Z780 u14 14),Z1608,(R u116 (R u84 Z2692 84) 116),Z3942⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1899 101),(R u121 Z2945 121)⟩,⟨⟨(R u7 Z341 7),(R Z4143 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1225 84),Z2217,Z3325⟩,⟨(R Z594 u74 74),Z1423,Z2432,Z3756⟩,⟨Z804,(R Z1654 u94 94),Z2772,(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1089,(R u37 (R u7 Z1974 7) 37),(R (R Z3129 u29 29) u62 62)⟩,⟨⟨(R u1 Z402 1),(R Z4164 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1276 121),(R Z2275 u124 124),Z3390⟩,⟨(R u110 Z693 110),(R (R u93 Z1498 93) u94 94),(R u57 Z2499 57),Z3901⟩,⟨Z864,Z1726,Z2801,Z3999⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,(R Z1128 u94 94),Z2059,Z3227⟩,⟨Z497,(R (R Z1340 u74 74) u94 94),(R u110 Z2366 110),Z3519⟩,⟨(R u71 Z742 71),(R u93 Z1582 93),Z2606,Z3923⟩,⟨(R u84 Z903 84),Z1773,Z2853,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 (R u84 Z1000 84) 116),Z1866,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z322 71),Z4130,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1209 84),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3304⟩,⟨Z545,Z1395,Z2395,Z3668⟩,⟨Z790,Z1623,(R u37 Z2710 37),Z3947⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1056,(R u37 Z1908 37),(R u121 Z2980 121)⟩,⟨⟨(R Z360 u136 136),Z4148,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1232,Z2221,Z3352⟩,⟨(R Z598 u74 74),(R u84 Z1431 84),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3820⟩,⟨(R u1 Z821 1),(R Z1658 u94 94),Z2783,(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R Z1097 u150 150),(R u101 (R u71 Z2000 71) 101),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R Z436 u74 74),Z1288,(R u110 (R u101 Z2304 101) 110),Z3424⟩,⟨(R u7 Z713 7),(R (R (R Z1525 u14 14) u29 29) u62 62),(R u121 Z2525 121),Z3905⟩,⟨Z881,Z1732,Z2806,Z4004⟩⟩,⟨⟨⟨Z285,(R Z4112 u62 62),Z285,Z285⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z509,Z1355,(R u110 Z2370 110),Z3598⟩,⟨(R u71 Z749 71),Z1586,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3927⟩,⟨Z907,Z1799,(R u116 Z2890 116),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z331 71),Z4134,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1215 84),Z2183,(R Z3311 u124 124)⟩,⟨(R (R Z570 u44 44) u140 140),(R u60 Z1401 60),Z2409,Z3691⟩,⟨Z796,(R (R Z1631 u64 64) u160 160),(R Z2722 u181 181),Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4077 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1067 93),(R u110 (R u101 Z1936 101) 110),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z364 71),Z4153,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1245 57),Z2253,Z3372⟩,⟨(R u93 Z631 93),(R Z1443 u124 124),(R u110 Z2464 110),Z3854⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1678 1) 37),Z2791,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4096 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1102 u150 150),Z2029,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z454,(R (R Z1311 u58 58) u154 154),(R u101 Z2313 101),Z3469⟩,⟨(R u7 Z722 7),Z1560,Z2541,Z3913⟩,⟨(R Z887 u20 20),Z1753,(R Z2829 u56 56),Z4008⟩⟩,⟨⟨⟨Z290,Z4116,Z290,Z290⟩,(R u7 Z1149 7),(R u57 Z2083 57),Z3258⟩,⟨Z519,(R (R Z1365 u59 59) u155 155),(R u110 Z2374 110),Z3603⟩,⟨Z764,(R u93 Z1591 93),(R u116 Z2674 116),(R Z3931 u56 56)⟩,⟨Z932,Z1818,(R u116 Z2903 116),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u116 (R u84 Z1014 84) 116),(R u101 Z1892 101),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z336 7),Z4139,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1221 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z579,(R u60 Z1410 60),Z2418,Z3750⟩,⟨Z800,Z1641,(R u101 Z2745 101),(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1078,Z1958,(R u121 Z3040 121)⟩,⟨⟨Z386,(R Z4158 u56 56),Z386,Z386⟩,(R u121 (R u93 Z1268 93) 121),Z2262,Z3384⟩,⟨(R u93 Z644 93),(R (R u93 Z1494 93) u94 94),Z2479,Z3895⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),Z2796,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4102,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1123 u94 94),Z2053,(R Z3206 u94 94)⟩,⟨(R Z461 u14 14),(R Z1336 u94 94),(R u110 Z2359 110),Z3500⟩,⟨(R u71 Z733 71),Z1572,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3919⟩,⟨Z895,Z1760,Z2836,Z4012⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4120,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R u121 Z2102 121),Z3262⟩,⟨Z525,Z1387,Z2382,Z3632⟩,⟨Z776,Z1597,(R u116 (R u84 Z2683 84) 116),Z3937⟩,⟨(R Z942 u20 20),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2925 57),(R Z4030 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4037,(R u1 Z15 1),(R u1 Z15 1)⟩,Z958,(R u116 Z1852 116),(R u121 Z2930 121)⟩,⟨⟨(R u71 Z319 71),(R Z4125 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3298⟩,⟨Z538,Z1392,Z2389,Z3651⟩,⟨Z785,Z1609,(R (R u116 Z2694 116) u124 124),Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1051 93),(R u101 Z1901 101),(R u121 Z2977 121)⟩,⟨⟨(R u7 Z342 7),(R Z4145 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1226 84),Z2218,Z3327⟩,⟨(R Z595 u74 74),(R u84 Z1425 84),Z2435,Z3757⟩,⟨Z808,(R Z1655 u94 94),(R Z2776 u56 56),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1091,(R u101 (R u71 Z1988 71) 101),(R u121 Z3132 121)⟩,⟨⟨(R Z410 u137 137),(R Z4167 u62 62),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u121 Z1277 121),Z2276,Z3412⟩,⟨(R (R Z699 u74 74) u94 94),(R u93 Z1499 93),(R u57 Z2503 57),Z3902⟩,⟨Z869,Z1727,Z2802,Z4000⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4108,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1129,Z2061,Z3231⟩,⟨Z499,Z1341,(R u110 Z2367 110),Z3545⟩,⟨(R u71 Z745 71),(R u93 Z1583 93),Z2613,Z3924⟩,⟨(R u84 Z904 84),Z1787,Z2855,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1001 84),(R u37 Z1876 37),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1210,(R u110 Z2155 110),Z3305⟩,⟨Z546,Z1397,Z2401,Z3670⟩,⟨Z791,(R (R Z1628 u64 64) u160 160),(R u37 Z2712 37),Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1058 93),(R u37 Z1911 37),(R u121 Z2981 121)⟩,⟨⟨(R u71 Z361 71),(R Z4149 u56 56),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1235,Z2222,Z3353⟩,⟨Z599,Z1432,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2784,(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z156,Z4093,Z156,Z156⟩,(R Z1098 u150 150),Z2011,(R u121 Z3142 121)⟩,⟨Z443,Z1302,(R u110 (R u101 Z2307 101) 110),Z3425⟩,⟨(R u7 Z714 7),Z1553,(R u121 Z2529 121),Z3906⟩,⟨Z882,Z1734,Z2817,Z4005⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,(R u7 Z1143 7),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1358,(R u110 Z2371 110),Z3599⟩,⟨(R u71 Z751 71),Z1588,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3928⟩,⟨Z909,Z1813,(R u116 Z2892 116),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1889 101),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z332 71),Z4135,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1217,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3315 u124 124)⟩,⟨(R (R Z571 u44 44) u140 140),(R u60 Z1404 60),Z2411,Z3696⟩,⟨Z797,(R (R Z1632 u64 64) u160 160),(R u101 Z2729 101),Z3953⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z365 71),(R Z4154 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1250 57),Z2254,Z3373⟩,⟨(R u93 Z635 93),(R u93 Z1485 93),(R u110 Z2465 110),Z3866⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2793,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z178,(R Z4099 u62 62),Z178,Z178⟩,Z1103,(R Z2034 u56 56),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z455,(R (R Z1312 u58 58) u154 154),(R u101 Z2317 101),Z3471⟩,⟨(R u7 Z723 7),Z1562,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3914⟩,⟨(R u84 Z891 84),Z1755,(R Z2830 u56 56),Z4009⟩⟩,⟨⟨⟨Z291,Z4117,Z291,Z291⟩,(R u71 Z1163 71),Z2086,Z3259⟩,⟨Z520,(R (R Z1366 u59 59) u155 155),(R u110 Z2375 110),Z3604⟩,⟨Z765,(R u93 Z1592 93),(R u116 (R u84 Z2677 84) 116),(R Z3932 u56 56)⟩,⟨Z935,Z1819,Z2909,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,(R u84 Z1017 84),(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z338 7),Z4140,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1222,Z2197,Z3321⟩,⟨Z581,(R u60 Z1413 60),Z2420,Z3752⟩,⟨Z801,Z1642,Z2748,(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1081,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121)⟩,⟨⟨Z387,(R Z4160 u62 62),Z387,Z387⟩,(R u121 Z1270 121),Z2264,Z3385⟩,⟨(R Z647 u69 69),(R (R u93 Z1495 93) u94 94),Z2486,Z3896⟩,⟨(R u65 Z849 65),Z1712,Z2797,(R (R Z3976 u14 14) u56 56)⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,(R Z1124 u94 94),Z2054,Z3211⟩,⟨(R Z462 u14 14),(R (R Z1337 u74 74) u94 94),(R u110 Z2361 110),Z3501⟩,⟨(R u71 Z736 71),(R Z1579 u29 29),(R u116 Z2579 116),Z3920⟩,⟨Z897,Z1761,Z2837,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4121,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),(R u121 Z2106 121),Z3263⟩,⟨Z526,Z1388,Z2383,Z3633⟩,⟨Z777,Z1598,(R u116 Z2685 116),Z3938⟩,⟨(R u84 Z945 84),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2926 57),(R Z4032 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4038,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u116 Z1858 116),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z320 71),(R Z4128 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3299⟩,⟨Z540,Z1393,Z2392,Z3663⟩,⟨Z787,Z1614,Z2700,Z3945⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1053,(R u101 (R Z1904 u69 69) 101),(R u121 Z2978 121)⟩,⟨⟨(R u7 Z343 7),Z4146,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1227 84),Z2219,Z3328⟩,⟨(R Z596 u74 74),Z1426,Z2444,Z3816⟩,⟨Z811,(R Z1656 u94 94),Z2780,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1093,(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),(R u37 Z2287 37),Z3413⟩,⟨Z705,Z1511,(R u57 Z2506 57),Z3903⟩,⟨Z871,Z1728,Z2804,Z4002⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4109,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1135 7),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z500,Z1347,(R u110 Z2368 110),Z3546⟩,⟨(R u71 Z746 71),Z1584,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3925⟩,⟨(R u84 Z905 84),Z1788,Z2856,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 (R u84 Z1003 84) 116),(R u37 Z1883 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1212,(R Z2167 u74 74),Z3306⟩,⟨Z547,(R u60 Z1398 60),Z2404,Z3689⟩,⟨Z794,(R (R Z1629 u64 64) u160 160),(R u37 Z2714 37),Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1060 93),(R u37 Z1915 37),(R u121 Z2982 121)⟩,⟨⟨(R u71 Z362 71),(R Z4151 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1239 57),Z2250,Z3357⟩,⟨Z626,(R u84 Z1434 84),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3824⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1672 1) 37),Z2788,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,(R Z1099 u150 150),Z2022,(R u121 Z3143 121)⟩,⟨Z444,Z1305,(R u110 (R u101 Z2310 101) 110),Z3427⟩,⟨(R u7 Z716 7),Z1558,(R u121 Z2532 121),Z3909⟩,⟨Z883,Z1735,Z2821,Z4006⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R u7 Z1146 7),(R u57 Z2076 57),Z3245⟩,⟨Z514,(R (R Z1363 u59 59) u155 155),(R u110 Z2372 110),Z3601⟩,⟨Z754,Z1589,(R u116 Z2626 116),Z3929⟩,⟨Z917,Z1814,(R u116 Z2896 116),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4046 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u116 (R u84 Z1011 84) 116),(R u101 Z1890 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4136 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3316 u124 124)⟩,⟨(R (R Z572 u44 44) u140 140),Z1406,Z2412,Z3699⟩,⟨Z798,Z1637,(R u101 Z2736 101),Z3954⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4080,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1076,(R u110 (R u101 Z1939 101) 110),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z368 71),(R Z4156 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),Z2256,Z3375⟩,⟨(R u93 Z637 93),(R u93 Z1487 93),(R u110 Z2473 110),Z3867⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z2794,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4100 u62 62),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1108,(R Z2035 u56 56),(R u110 Z3196 110)⟩,⟨Z456,(R (R Z1314 u58 58) u154 154),(R u101 Z2320 101),Z3472⟩,⟨(R u7 Z725 7),Z1563,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3916⟩,⟨(R u84 Z892 84),Z1758,Z2833,Z4010⟩⟩,⟨⟨⟨Z292,Z4118,Z292,Z292⟩,(R u71 Z1167 71),(R u121 Z2093 121),Z3260⟩,⟨Z522,Z1384,(R u110 Z2376 110),Z3610⟩,⟨Z768,(R u93 Z1594 93),(R u116 Z2679 116),(R Z3935 u62 62)⟩,⟨(R Z938 u20 20),Z1825,(R u57 Z2923 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u101 Z1896 101),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z339 7),Z4141,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,Z2203,Z3322⟩,⟨Z591,Z1421,Z2427,Z3753⟩,⟨Z802,Z1652,Z2753,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1085,(R u37 (R u7 Z1971 7) 37),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z389 1),Z4161,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1271 121),Z2267,Z3386⟩,⟨(R u110 Z682 110),(R (R u93 Z1496 93) u94 94),(R u57 Z2490 57),(R Z3897 u14 14)⟩,⟨(R u65 Z856 65),Z1723,Z2799,(R (R Z3978 u14 14) u62 62)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4105,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1126 u94 94),Z2055,Z3225⟩,⟨Z493,(R Z1338 u74 74),(R u110 Z2362 110),Z3503⟩,⟨(R u71 Z739 71),(R u93 Z1580 93),Z2592,Z3921⟩,⟨(R u84 Z901 84),Z1763,Z2841,(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4122,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),Z2112,Z3292⟩,⟨Z529,Z1389,Z2385,Z3644⟩,⟨Z778,Z1604,(R u116 (R u84 Z2686 84) 116),(R Z3939 u14 14)⟩,⟨(R u84 Z947 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2927 57),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z997 84),(R u116 Z1861 116),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z321 71),(R Z4129 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3300⟩,⟨Z541,Z1394,Z2394,Z3665⟩,⟨Z788,Z1620,(R u37 Z2703 37),Z3946⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1054 93),(R u37 Z1906 37),(R u121 Z2979 121)⟩,⟨⟨(R u7 Z344 7),Z4147,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1228,Z2220,Z3351⟩,⟨Z597,(R u84 Z1428 84),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3818⟩,⟨(R u1 Z814 1),Z1657,Z2781,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1094,(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121)⟩,⟨(R u65 Z431 65),(R u121 (R u93 Z1280 93) 121),(R u37 Z2290 37),Z3417⟩,⟨(R u7 Z710 7),(R (R (R Z1524 u14 14) u29 29) u62 62),(R u121 Z2519 121),Z3904⟩,⟨Z873,Z1729,Z2805,Z4003⟩⟩,⟨⟨⟨Z284,(R Z4110 u56 56),Z284,Z284⟩,(R u7 Z1137 7),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z503,Z1353,(R u110 Z2369 110),Z3548⟩,⟨(R u71 Z748 71),Z1585,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3926⟩,⟨(R u84 Z906 84),Z1791,Z2858,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u37 Z1885 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1213 84),Z2170,Z3310⟩,⟨(R (R Z569 u44 44) u140 140),Z1400,Z2408,Z3690⟩,⟨Z795,(R (R Z1630 u64 64) u160 160),(R u37 Z2716 37),Z3951⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4075 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1064 93),(R u110 (R u101 Z1933 101) 110),(R Z2998 u124 124)⟩,⟨⟨(R u71 Z363 71),Z4152,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1244 57),Z2251,Z3359⟩,⟨(R u93 Z628 93),(R u84 Z1437 84),(R u110 Z2463 110),Z3825⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1677 1) 37),Z2790,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4095 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1100 u150 150),Z2026,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z450,(R (R Z1310 u58 58) u154 154),(R u110 (R u101 Z2311 101) 110),Z3430⟩,⟨(R u7 Z720 7),Z1559,Z2537,Z3910⟩,⟨Z884,Z1751,Z2824,Z4007⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,(R u7 Z1148 7),(R u57 Z2080 57),Z3246⟩,⟨Z515,(R (R Z1364 u59 59) u155 155),(R u110 Z2373 110),Z3602⟩,⟨Z758,(R u93 Z1590 93),Z2646,Z3930⟩,⟨Z928,Z1817,(R u116 Z2902 116),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4048 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1891 101),(R u121 Z2940 121)⟩,⟨⟨Z334,(R Z4138 u62 62),Z334,Z334⟩,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨Z577,(R u60 Z1407 60),Z2414,Z3703⟩,⟨Z799,Z1639,(R u101 Z2742 101),Z3955⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,Z1077,(R u110 (R u101 Z1940 101) 110),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1265 121),Z2258,Z3382⟩,⟨(R u93 Z641 93),(R u93 Z1490 93),(R u110 Z2475 110),Z3868⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1703 65) 101),Z2795,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z180,Z4101,Z180,Z180⟩,Z1121,Z2052,(R u110 Z3198 110)⟩,⟨Z460,(R (R Z1335 u74 74) u94 94),(R u110 Z2358 110),Z3493⟩,⟨(R Z728 u143 143),Z1571,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3918⟩,⟨(R u84 Z894 84),Z1759,Z2834,Z4011⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,(R u71 Z1169 71),(R u121 Z2100 121),Z3261⟩,⟨Z523,Z1386,(R u110 Z2377 110),Z3613⟩,⟨Z775,(R u93 Z1595 93),(R u116 (R u84 Z2680 84) 116),(R Z3936 u62 62)⟩,⟨(R Z940 u20 20),Z1831,(R u57 Z2924 57),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1030,(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z340 7),Z4142,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2209,Z3323⟩,⟨(R Z593 u74 74),(R u84 Z1422 84),Z2430,Z3754⟩,⟨Z803,(R Z1653 u94 94),Z2760,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1087,(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z401 1),(R (R Z4163 u56 56) u62 62),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2270 u124 124),Z3388⟩,⟨(R u110 Z687 110),(R (R u93 Z1497 93) u94 94),(R u57 Z2497 57),(R Z3898 u14 14)⟩,⟨Z859,Z1724,Z2800,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4106,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1127 u94 94),Z2057,Z3226⟩,⟨Z496,(R (R Z1339 u74 74) u94 94),(R u110 Z2365 110),Z3505⟩,⟨(R u71 Z740 71),(R u93 Z1581 93),Z2594,Z3922⟩,⟨(R u84 Z902 84),Z1765,Z2843,Z4016⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1177,Z2117,Z3293⟩,⟨Z531,Z1390,Z2386,Z3645⟩,⟨(R Z779 u14 14),Z1606,(R u116 (R u84 Z2689 84) 116),Z3941⟩,⟨(R u84 Z948 84),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2928 57),Z4035⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
