import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 140202699612375)) (node (node (lf 24740957888517) (lf 3244363) (lf 24740957888517) (lf 24740957888517)) (lf 6715398561535624495238) (lf 630851) (lf 7181459499)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 1744981) (lf 1007667)) (node (node (lf 10404224882845128286226) (lf 10469629980) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530070) (lf 104576584825608357357961242) (lf 69826438225983))) (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454617) (lf 16913031292) (lf 123708011454617) (lf 123708011454617)) (lf 1441187619047604256) (lf 12986944728738332016672)) (node (node (lf 385041) (lf 3490135) (lf 385041) (lf 385041)) (lf 828759099802173604) (lf 6241787981) (lf 68726792233005)) (node (node (lf 117108525670547) (lf 11543830572) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 990910679573102740) (lf 17248755897)) (node (node (lf 10478164980977407000588) (lf 116559507521576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 34638576050203) (lf 51133398294557) (lf 141304359002337))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (lf 680003) (lf 1925347)) (node (node (lf 2214731789) (lf 3490145) (lf 2214731789) (lf 2214731789)) (lf 102815948431523) (lf 8707854109071898083468) (lf 8523735087)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 97318390276241) (lf 122609976533143) (lf 8255135803)) (node (node (lf 8117414157133615890572) (lf 126455380754476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227823600260169882) (lf 123709890977949) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 3408193) (lf 13745036271621) (lf 13745036271621)) (lf 11611218085) (lf 13758931077) (lf 108202919607636519910162470)) (node (node (lf 14027202705) (lf 3482023) (lf 14027202705) (lf 14027202705)) (lf 130304007577771) (lf 14027432081) (lf 7449944113)) (node (node (lf 48930482233353) (lf 13087473688) (lf 48930482233353) (lf 48930482233353)) (lf 12550824083) (lf 14564384921) (lf 208915598770268)) (node (node (lf 10671579287) (lf 12482797626) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 9298167940976811278492) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 1695811) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866527) (lf 9371954918371161129118)) (node (node (lf 9887797121271134789636) (lf 3211601) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8486322024707295297670) (lf 1695949) (lf 16040943843)) (node (node (lf 5704425491) (lf 3408255) (lf 5704425491) (lf 5704425491)) (lf 7449600047) (lf 12544182333624451366932) (lf 13651140118577370775602)) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 14832853147) (lf 14093884496544365527102))) (node (node (node (lf 2483101701) (lf 3375401) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 14228774996) (lf 1335331) (lf 1335331)) (lf 141300197744801) (lf 141302345490641)) (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (lf 828759099802157192) (lf 5167947789) (lf 139104127639725)) (node (node (lf 117108525670533) (lf 12483354682) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605737) (lf 103367511432038939215151174) (lf 1769656)) (node (node (lf 121506840682651) (lf 138549740404776) (lf 121506840682651) (lf 121506840682651)) (lf 11585104749883086422042) (lf 53332555767837) (lf 17249050849))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 15772442787)) (node (node (lf 5435957257) (lf 3408231) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 778319) (lf 140203773485287)) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (lf 797232803100295312) (lf 999917878962077846) (lf 16980598971)) (node (node (lf 4228128799) (lf 12886392896) (lf 4228128799) (lf 4228128799)) (lf 103916399599773) (lf 123709890928845) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1368103) (lf 12027736546106338197510) (lf 131407143526567)) (node (node (lf 3422724115) (lf 3424627) (lf 3422724115) (lf 3422724115)) (lf 97318390243469) (lf 5839167571) (lf 7047094321)) (node (node (lf 10330573015638421454856) (lf 117657945423896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 20669939748) (lf 14564368537) (lf 141304224653533)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 69823350956063) (lf 69825498701911) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 14228676692) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751483038) (lf 53332690051153)) (node (node (lf 112710479126669) (lf 3391829) (lf 112710479126669) (lf 112710479126669)) (lf 57727112224777) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 1677893637) (lf 3539327) (lf 1677893637) (lf 1677893637)) (lf 16040468655) (lf 121510330785989) (lf 1859795)) (node (node (lf 120409073868947) (lf 94569274638376) (lf 120409073868947) (lf 120409073868947)) (lf 12416639145) (lf 14698569883) (lf 141304358887615))) (node (node (node (lf 4630618117) (lf 3522857) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 15034081376) (lf 2886000675) (lf 2886000675)) (lf 7121298999747529801888) (lf 9445746397716005191840)) (node (node (lf 1302663) (lf 3211615) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 14832771277) (lf 139104127393965)) (node (node (lf 954848892909928580) (lf 1105987) (lf 954848892909928580) (lf 954848892909928580)) (lf 35737416572945) (lf 103367511432038939215052822) (lf 8523849851)) (node (node (lf 121506840682637) (lf 105564659515436) (lf 121506840682637) (lf 121506840682637)) (lf 105015911276699) (lf 68725718556749) (lf 3162371))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 24741763391493) (lf 126458870415456) (lf 24741763391493) (lf 24741763391493)) (lf 14295867589) (lf 15839543460)) (node (node (lf 82209907429036952849055752) (lf 3359083) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 1827023) (lf 1144045712696983758)) (node (node (lf 7896026202252887867526) (lf 17046757502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1466419) (lf 48934106603545) (lf 16846250171)) (node (node (lf 6375596059) (lf 1695926) (lf 6375596059) (lf 6375596059)) (lf 139101174472877) (lf 123709890863261) (lf 3178761))) (node (node (node (lf 92919001325701) (lf 3227973) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707747) (lf 14564253893) (lf 130857387475110)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 6936768500368374268044) (lf 102157552558725185994768402) (lf 1657385142991847472)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 20669825044) (lf 15101272217) (lf 1153060609606910172)) (node (node (lf 18144022470681) (lf 138550948364346) (lf 18144022470681) (lf 18144022470681)) (lf 11732696719070832476190) (lf 69825364418591) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 123705863938201) (lf 15033983072) (lf 123705863938201) (lf 123705863938201)) (lf 1441187619047604256) (lf 53332555735073)) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331913224) (lf 1925339) (lf 68726792478765)) (node (node (lf 5704425477) (lf 10470088732) (lf 5704425477) (lf 5704425477)) (lf 12819226791) (lf 990910679573217476) (lf 8523800679)) (node (node (lf 51129237069845) (lf 11274838056) (lf 51129237069845) (lf 51129237069845)) (lf 12953526425) (lf 53332555817045) (lf 1153061709118423230))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 16913129596) (lf 12013838499) (lf 12013838499)) (lf 9445602263833815416992) (lf 1859683)) (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 10994520702001000833058) (lf 13758931085) (lf 8523735147)) (node (node (lf 47830433718291) (lf 1695879) (lf 47830433718291) (lf 47830433718291)) (lf 97318524526761) (lf 119311441748119) (lf 8523833451)) (node (node (lf 8117288054694580748428) (lf 13892943916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029098) (lf 105180088500219139439820828) (lf 3252619))) (node (node (node (lf 1237127) (lf 3277119) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 14295801989) (lf 1892455)) (node (node (lf 11879456905) (lf 3375473) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786292748) (lf 5436448785) (lf 7449976937)) (node (node (lf 18143619768329) (lf 12215058456) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 14564384981) (lf 208915598884972)) (node (node (lf 10805829787) (lf 15436529766) (lf 10805829787) (lf 10805829787)) (lf 1135012671898730668) (lf 139103053717661) (lf 3195149))) (node (node (node (lf 11342585993) (lf 3227975) (lf 11342585993) (lf 11342585993)) (lf 127005875314855) (lf 114362498449544) (lf 7449976939)) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (lf 8707709974640019669132) (lf 14698602707) (lf 974931)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 6241869907) (lf 1153060608667254972)) (node (node (lf 53330676293663) (lf 12885549120) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 140202833862875) (lf 3277079))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (lf 105015911309471) (lf 140202699612319)) (node (node (lf 42334217805837) (lf 3260747) (lf 42334217805837) (lf 42334217805837)) (lf 8486285992611741450374) (lf 745549) (lf 109412288176133265261609002)) (node (node (lf 1677893651) (lf 3539325) (lf 1677893651) (lf 1677893651)) (lf 4228243499) (lf 51133264076821) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 13892812828) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828762948696850582) (lf 14967087323) (lf 14093884496544902529118))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 17046683715) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 175926222913568) (lf 12986944727638820388896)) (node (node (lf 647185) (lf 3539287) (lf 647185) (lf 647185)) (lf 792726454291169416) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 86321931657349) (lf 1490951) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622121) (lf 1761367) (lf 2097368)) (node (node (lf 10478164982626875768844) (lf 117659019165736) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 67624193450027) (lf 68725718605853) (lf 141304359002305))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (lf 811075) (lf 1859747)) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (lf 129205167038635) (lf 1695823) (lf 69826438324327)) (node (node (lf 100615985504407) (lf 15033171975) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 999917878962176198) (lf 17114833147)) (node (node (lf 1302559) (lf 138550008840236) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 139103053766869) (lf 3326211))) (node (node (node (lf 22541666164741) (lf 3440961) (lf 22541666164741) (lf 22541666164741)) (lf 11342749829) (lf 14295801989) (lf 108203214782563847118569510)) (node (node (lf 7674638256168252833928) (lf 3539313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915460059301) (lf 123709085556881) (lf 7449747505)) (node (node (lf 10330320810210796666888) (lf 10201194520) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 837769598262853778) (lf 15101272277) (lf 141304224768237)) (node (node (lf 12819095707) (lf 13087752250) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 1826911) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 1597519) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833775) (lf 9371954918370892693662)) (node (node (lf 86321394720901) (lf 3342673) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 1679555) (lf 16846282987)) (node (node (lf 15944596496389) (lf 3441023) (lf 15944596496389) (lf 15944596496389)) (lf 91277957943850287122169894) (lf 12544200348022960848916) (lf 2056419)) (node (node (lf 102814874558611) (lf 126454307012636) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 14967070931) (lf 14093884494345342271550))) (node (node (node (lf 4630585349) (lf 3408169) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 14362001487) (lf 2617548835) (lf 2617548835)) (lf 141300197728441) (lf 141302345474257)) (node (node (lf 1302673) (lf 3244381) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 7315628109) (lf 16980484301)) (node (node (lf 702645114753925252) (lf 12885426183) (lf 702645114753925252) (lf 702645114753925252)) (lf 26941055115281) (lf 103366625961301253300994070) (lf 17181638840)) (node (node (lf 103914386186389) (lf 139649252048936) (lf 103914386186389) (lf 103914386186389)) (lf 105016045559987) (lf 68725987057741) (lf 17249050817))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751766563) (lf 126458199326806) (lf 2751766563) (lf 2751766563)) (lf 1859779) (lf 15235326117)) (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (lf 837765199746654370) (lf 909391) (lf 131407411994799)) (node (node (lf 118209782210711) (lf 16912449543) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912544912) (lf 999917328870719638) (lf 17114816747)) (node (node (lf 6375612447) (lf 1491011) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 139103322218709) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 3547567) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613411) (lf 15503909063) (lf 130857387704518)) (node (node (lf 5570207763) (lf 3539315) (lf 5570207763) (lf 5570207763)) (lf 130304007577741) (lf 6107603027) (lf 1657385143260479568)) (node (node (lf 10330573015638421438472) (lf 123155503644696) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 20669939732) (lf 14564368537) (lf 141304224653501)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 53332690001951) (lf 3490065)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 14362001475) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588483047582) (lf 53332690051105)) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (lf 10920688686960707141640) (lf 1925327) (lf 1941613)) (node (node (lf 5704458261) (lf 10200743943) (lf 5704458261) (lf 5704458261)) (lf 11745452199) (lf 117112149942421) (lf 1859763)) (node (node (lf 981871590655615122) (lf 12215189544) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639129) (lf 16846119067) (lf 141304358756543))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 6644129827) (lf 15435874383) (lf 6644129827) (lf 6644129827)) (lf 9445602264933595545776) (lf 9445746397716005126304)) (node (node (lf 1433735) (lf 3277151) (lf 1433735) (lf 1433735)) (lf 58826892337187) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 954848893111279748) (lf 1597575) (lf 954848893111279748) (lf 954848893111279748)) (lf 4362477609) (lf 103367511432038389123694614) (lf 8389615723)) (node (node (lf 121508719763613) (lf 11543273516) (lf 121508719763613) (lf 121508719763613)) (lf 105015911211163) (lf 51132995575837) (lf 3187075))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 2751766533) (lf 138553498501216) (lf 2751766533) (lf 2751766533)) (lf 1679557) (lf 15168209060)) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (lf 26941055082509) (lf 1958095) (lf 1076488969238724782)) (node (node (lf 7896026205551422750854) (lf 85772107743256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 483379) (lf 53332287348761) (lf 16846119099)) (node (node (lf 4228112407) (lf 14228570196) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 10268778629) (lf 3342661) (lf 10268778629) (lf 10268778629)) (lf 127004935774371) (lf 14564253833) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 14430150867) (lf 1657384043480219696)) (node (node (lf 7969822186296669536392) (lf 92369446043676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957927) (lf 1777817) (lf 1153060609606910140)) (node (node (lf 35736342749213) (lf 139650460008506) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 105784551419033653416149022) (lf 3162391)))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 15435874371) (lf 106113677893777) (lf 106113677893777)) (lf 175926223028272) (lf 12986944728738600517712)) (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716168335525) (lf 1053962173398220994) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 11274616839) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 990910679573217428) (lf 8523800663)) (node (node (lf 10477894764999764770828) (lf 13087604776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12416524441) (lf 68725987057755) (lf 1153061708313116862))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 17046683727) (lf 15235063971) (lf 15235063971)) (lf 1597507) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 3408225) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736874783114616866) (lf 15906611405) (lf 7449960495)) (node (node (lf 47830836387863) (lf 14227767303) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 122610110881943) (lf 8523833435)) (node (node (lf 8117414157133615939732) (lf 116559775957036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3260675))) (node (node (node (lf 1368199) (lf 3309887) (lf 1368199) (lf 1368199)) (node (lf 11342749859) (lf 139654889193596) (lf 11342749859) (lf 11342749859)) (lf 1613957) (lf 61029808365639)) (node (node (lf 14026940553) (lf 3408241) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786243596) (lf 6510223377) (lf 7449976913)) (node (node (lf 48930482233367) (lf 102264782405656) (lf 48930482233367) (lf 48930482233367)) (lf 12282388643) (lf 14564384981) (lf 208915598884956)) (node (node (lf 10805829783) (lf 16912924796) (lf 10805829783) (lf 10805829783)) (lf 1135012671898730652) (lf 139103053652125) (lf 3244301))) (node (node (node (lf 11342651529) (lf 3342663) (lf 11342651529) (lf 11342651529)) (lf 100617059360931) (lf 118760544960648) (lf 7315742763)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488437388) (lf 14430134419) (lf 974899)) (node (node (lf 32437673631771) (lf 105563585773596) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 8255152219) (lf 2089087)) (node (node (lf 35736342732825) (lf 13893107776) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372719) (lf 140202833862871) (lf 3293463))))) (node (node (node (node (node (lf 548869) (lf 3473689) (lf 548869) (lf 548869)) (node (lf 53328528744465) (lf 138551351017536) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866551) (lf 140202699579551)) (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8486322021408760414342) (lf 876621) (lf 16040960235)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 12544200349672429731908) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 116558702215196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855785096552431766) (lf 14832853203) (lf 14093884496544902529086))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 17047249022) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744825) (lf 123710025212121)) (node (node (lf 385055) (lf 3227993) (lf 385055) (lf 385055)) (lf 828755251310133384) (lf 5436448781) (lf 16980484331)) (node (node (lf 117108525703317) (lf 1491079) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 52232775721031) (lf 2097336)) (node (node (lf 88521223397525) (lf 123156577386536) (lf 88521223397525) (lf 88521223397525)) (lf 11585104751532957909034) (lf 53332555767885) (lf 17249067233))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 1614019) (lf 15772475619)) (node (node (lf 2214731785) (lf 3539297) (lf 2214731785) (lf 2214731785)) (lf 102816082649251) (lf 663631) (lf 69826438324271)) (node (node (lf 118209782161559) (lf 15033491552) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 999917878962176150) (lf 16980599019)) (node (node (lf 2214846491) (lf 139649520484396) (lf 2214846491) (lf 2214846491)) (lf 106115557187741) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 22541666230281) (lf 22541666230281)) (lf 11611185285) (lf 1630279) (lf 108203214782563297027211302)) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 130303739125925) (lf 1008921229322190992) (lf 7315726417)) (node (node (lf 10330573015638421454868) (lf 13892780056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3422855189) (lf 15101272277) (lf 141304224768221)) (node (node (lf 14966579355) (lf 12482895930) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 53332690034775) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 1695939) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 9371950412022486253726)) (node (node (lf 95117487743109) (lf 3277139) (lf 95117487743109) (lf 95117487743109)) (lf 22542605918217) (lf 1794253) (lf 16040943787)) (node (node (lf 1946361877) (lf 3473791) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 12544200349672429617172) (lf 2056403)) (node (node (lf 120409073885339) (lf 138548935098396) (lf 120409073885339) (lf 120409073885339)) (lf 12953526455) (lf 16846151899) (lf 141304358985967))) (node (node (node (lf 1409392645) (lf 3424553) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 14362992726) (lf 2885984291) (lf 2885984291)) (lf 141300197695649) (lf 9445746397716005191888)) (node (node (lf 1433745) (lf 3277149) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 6241755149) (lf 16980484269)) (node (node (lf 954848893111279762) (lf 12886007872) (lf 954848893111279762) (lf 954848893111279762)) (lf 3288703017) (lf 103367511432038939215151126) (lf 17181638840)) (node (node (lf 121508719730843) (lf 12215222316) (lf 121508719730843) (lf 121508719730843)) (lf 105016045559979) (lf 53332555702301) (lf 17248821441))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 3020202019) (lf 138552827412566) (lf 3020202019) (lf 3020202019)) (lf 1613893) (lf 15906414757)) (node (node (lf 5436088337) (lf 3457383) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 1712335) (lf 140203773485231)) (node (node (lf 6715326495144419672198) (lf 16912539772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446912512144) (lf 1777753) (lf 17114816731)) (node (node (lf 2080595991) (lf 1597622) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 123709890928797) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 3178821) (lf 92918464454789) (lf 92918464454789)) (lf 56628003282983) (lf 8486466157489704943750) (lf 130857387704486)) (node (node (lf 82814444134824463330082835) (lf 3228023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304812884133) (lf 5704933395) (lf 1657385143260479536)) (node (node (lf 119309428007061) (lf 126454038577176) (lf 119309428007061) (lf 119309428007061)) (lf 169328146415636) (lf 1843417) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 69825498701855) (lf 3490067)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 14362894422) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 53332689952801)) (node (node (lf 95118293049477) (lf 3473749) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331929636) (lf 1794243) (lf 8389501035)) (node (node (lf 1946329093) (lf 10201653272) (lf 1946329093) (lf 1946329093)) (lf 12819226795) (lf 121510599237829) (lf 1728691)) (node (node (lf 981886983952621714) (lf 102265856147496) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288604825) (lf 9224371956933029675162) (lf 1153061709118554334))) (node (node (node (lf 4630814725) (lf 3244331) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 15436734566) (lf 11208532131) (lf 11208532131)) (lf 9445602264933595545760) (lf 9445746397715736690848)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 14832738501) (lf 1957999)) (node (node (lf 1237015) (lf 1695751) (lf 1237015) (lf 1237015)) (lf 3288670225) (lf 122610110882003) (lf 8389615707)) (node (node (lf 121508719730837) (lf 13087637548) (lf 121508719730837) (lf 121508719730837)) (lf 102816351084699) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 581639) (lf 3522875) (lf 581639) (lf 581639)) (node (lf 3020201989) (lf 139653010145376) (lf 3020201989) (lf 3020201989)) (lf 13758931077) (lf 129757540286628)) (node (node (lf 14026940557) (lf 3195245) (lf 14026940557) (lf 14026940557)) (lf 11068262641749675245580) (lf 1712209) (lf 1144045712696787118)) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (lf 417827) (lf 53332287332377) (lf 2072701)) (node (node (lf 6375596055) (lf 14362787926) (lf 6375596055) (lf 6375596055)) (lf 139100905906333) (lf 139103053717709) (lf 3227913))) (node (node (node (lf 11342520453) (lf 3162439) (lf 11342520453) (lf 11342520453)) (lf 100617059377319) (lf 14564237449) (lf 7047274537)) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (lf 8707655931444491223180) (lf 14698586323) (lf 1007735)) (node (node (lf 7969822190145161576584) (lf 94568469331996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 1794139) (lf 1153060609606779068)) (node (node (lf 35736342749209) (lf 12885450816) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 105785658223678075989245982) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 15436636262) (lf 123705863938193) (lf 123705863938193)) (lf 175926223028256) (lf 12986944728738600517664)) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335497) (lf 1679437) (lf 8389500973)) (node (node (lf 86321931657363) (lf 11275395112) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 972894631594852500) (lf 7986798679)) (node (node (lf 10478164982626875818004) (lf 11274936360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 864792845495894168) (lf 53332555816989) (lf 1148555359906676926))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 17047347326) (lf 11476983971) (lf 11476983971)) (lf 565315) (lf 6913024035)) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 14832738445) (lf 8523735143)) (node (node (lf 10256524826167014998022) (lf 14228185172) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751783081) (lf 119311441649815) (lf 8523833403)) (node (node (lf 8117414157133615939724) (lf 117659287601196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150619963546) (lf 123709890978005) (lf 3285391))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (lf 11611185315) (lf 14295867589) (lf 108203214782563847118798918)) (node (node (lf 11879587985) (lf 3441009) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 12396644407632502292496) (lf 7449976881)) (node (node (lf 18143619751945) (lf 105563317338136) (lf 18143619751945) (lf 18143619751945)) (lf 12282388627) (lf 15101272279) (lf 1711436586065690716)) (node (node (lf 12819112095) (lf 17047142526) (lf 12819112095) (lf 12819112095)) (lf 1135012671898615964) (lf 9298167940976811344076) (lf 3326221))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 118761216065672) (lf 7449960547)) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 14698569875) (lf 1007715)) (node (node (lf 32437539397651) (lf 10469531676) (lf 32437539397651) (lf 32437539397651)) (lf 7010591510958326464662) (lf 6241869851) (lf 69827243663423)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 123710025162911) (lf 3326231))))) (node (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 8265145767599913156766)) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707362447494) (lf 12175328519692063703106) (lf 15906726059)) (node (node (lf 1946329107) (lf 3383707) (lf 1946329107) (lf 1946329107)) (lf 4228243495) (lf 12544200349672429731860) (lf 679987)) (node (node (lf 102815008792731) (lf 117658213859356) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 16846135515) (lf 14093884496544902398014))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 14227767375) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197744817) (lf 141302345490653)) (node (node (lf 9961593105864873607174) (lf 3359067) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828759099802173576) (lf 6241755205) (lf 15906726061)) (node (node (lf 117108257235077) (lf 12482723847) (lf 117108257235077) (lf 117108257235077)) (lf 4362477615) (lf 52232641470487) (lf 17181638840)) (node (node (lf 88521223397517) (lf 126455112319016) (lf 88521223397517) (lf 88521223397517)) (lf 11585104751532957909018) (lf 68725987057749) (lf 17249067201))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1630403) (lf 15504007331)) (node (node (lf 3288473609) (lf 3359079) (lf 3288473609) (lf 3288473609)) (lf 129205167055019) (lf 647239) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 15435874311) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912544936) (lf 972895731106496662) (lf 16980599003)) (node (node (lf 2214846487) (lf 12483739706) (lf 2214846487) (lf 2214846487)) (lf 139101174472891) (lf 139103053766813) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 3506497) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 774711505958748292) (lf 12027664488512300269574) (lf 131407143526599)) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 130303739125901) (lf 1728595) (lf 7315529777)) (node (node (lf 10330573011789929414664) (lf 116558433779736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 169328146415636) (lf 1777877) (lf 139105067180253)) (node (node (lf 12819095703) (lf 13893058618) (lf 12819095703) (lf 12819095703)) (lf 69823350956079) (lf 69825498701915) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 14227767363) (lf 106113677910173) (lf 106113677910173)) (lf 7084410014100092207262) (lf 1843297)) (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 1925325) (lf 15772442795)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 119311307530389) (lf 2056371)) (node (node (lf 102815008776339) (lf 139648446742556) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 14967070875) (lf 141304358887647))) (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (node (lf 6644080675) (lf 15033172047) (lf 6644080675) (lf 6644080675)) (lf 141300197630113) (lf 8302034753247350751392)) (node (node (lf 1695889) (lf 3342685) (lf 1695889) (lf 1695889)) (lf 58827026571307) (lf 7315496973) (lf 15906480301)) (node (node (lf 954846693886673028) (lf 1597447) (lf 954846693886673028) (lf 954846693886673028)) (lf 4362477613) (lf 103367511405016791359471638) (lf 2056315)) (node (node (lf 88521223348365) (lf 102266124582956) (lf 88521223348365) (lf 88521223348365)) (lf 103916399648923) (lf 68725987057693) (lf 1157564759124213952))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 3020234789) (lf 139652339056726) (lf 3020234789) (lf 3020234789)) (lf 1459208065340948484) (lf 15839543492)) (node (node (lf 5436219409) (lf 3539303) (lf 5436219409) (lf 5436219409)) (lf 1053944579064422562) (lf 1695943) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 17046683655) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864788446778294416) (lf 53332287348821) (lf 17114816699)) (node (node (lf 4228112411) (lf 1491023) (lf 4228112411) (lf 4228112411)) (lf 106115557073053) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 9731907717) (lf 3195205) (lf 9731907717) (lf 9731907717)) (lf 10847144907794593103878) (lf 14027382981) (lf 127008761233574)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 6107619411) (lf 1657385143260282928)) (node (node (lf 6789122479188201341064) (lf 138548666662936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 169328146415636) (lf 15101272217) (lf 139104127525053)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 11732696719620923834398) (lf 69825364451415) (lf 3522835)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 15033172035) (lf 106113677893785) (lf 106113677893785)) (lf 35738356162593) (lf 53332555800609)) (node (node (lf 112710479093893) (lf 3490133) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331929608) (lf 1925315) (lf 7315742765)) (node (node (lf 5704491029) (lf 10469212167) (lf 5704491029) (lf 5704491029)) (lf 16040452267) (lf 121510599237781) (lf 137454121795762)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 12953526441) (lf 1810525) (lf 1153061709118554302))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 16912449615) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595480224) (lf 9445746396616225063072)) (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 58827831861283) (lf 15906480325) (lf 7449960551)) (node (node (lf 17044108140563) (lf 1105999) (lf 17044108140563) (lf 17044108140563)) (lf 4362477585) (lf 119311441748167) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 11543371820) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7010609527555859234970) (lf 68725718491165) (lf 3227907))) (node (node (node (lf 1122439) (lf 3244351) (lf 1122439) (lf 1122439)) (node (lf 10773096719422698307588) (lf 138553901154406) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1745093) (lf 15839297700)) (node (node (lf 10805715081) (lf 3285391) (lf 10805715081) (lf 10805715081)) (lf 11068532859376786292772) (lf 6510223437) (lf 1144045712428351662)) (node (node (lf 18143619768341) (lf 94568200896536) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 1549291054346977364) (lf 1711436586065690716)) (node (node (lf 6375858207) (lf 15033876576) (lf 6375858207) (lf 6375858207)) (lf 864795044787617948) (lf 121510330736797) (lf 3178765))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 118761216065732) (lf 1925227)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486540) (lf 14295916691) (lf 974947)) (node (node (lf 7969822190145161560200) (lf 12215091228) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 6376104027) (lf 1139548160517701820)) (node (node (lf 53328528793625) (lf 13087801408) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 123710025195735) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 16912449603) (lf 106113677861009) (lf 106113677861009)) (lf 1441187619047604256) (lf 12986944728738600452128)) (node (node (lf 253969) (lf 3424599) (lf 253969) (lf 253969)) (lf 101716168319113) (lf 5436448837) (lf 7315497005)) (node (node (lf 117108257235091) (lf 11543085063) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 990909030104334484) (lf 1684415537855905878)) (node (node (lf 10478164982626875817996) (lf 13892911144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1531963) (lf 68725718605909) (lf 17249067261))) (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 117661971955796) (lf 12013854883) (lf 12013854883)) (lf 581699) (lf 1892579)) (node (node (lf 1140957193) (lf 3473761) (lf 1140957193) (lf 1140957193)) (lf 102816082665643) (lf 15906480269) (lf 7449927727)) (node (node (lf 10256777031044682629126) (lf 14362001415) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751766697) (lf 122609976631495) (lf 8255266875)) (node (node (lf 8117414155484147122316) (lf 123156845821996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224218816401005428890) (lf 139103322218715) (lf 3293443))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 117111747289221) (lf 108203214782563847118798886)) (node (node (lf 14027071633) (lf 3457393) (lf 14027071633) (lf 14027071633)) (lf 97318390292621) (lf 15101206733) (lf 7449944145)) (node (node (lf 48930482233365) (lf 10201096216) (lf 48930482233365) (lf 48930482233365)) (lf 12550824099) (lf 1777879) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 8265136760400524181660) (lf 3162383))) (node (node (node (lf 24740957921293) (lf 3195211) (lf 24740957921293) (lf 24740957921293)) (lf 127005875364007) (lf 118761216049288) (lf 7449960491)) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719403) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 50031738724379) (lf 13087506460) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530086) (lf 6107586587) (lf 69826975096895)) (node (node (lf 35736342732817) (lf 117660629778496) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117047) (lf 140202833862815) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb62e68bac96270e0c1c083191625302e6028b590eb52ea63a88ba89813044c0b54c078c7618f45364c058b4e141a601c6ff0a0d3006134838297ff0db4588c7070a0d20be588882e97fb1d7c5fdcb590a0d2fe62ae872697ef1d6456486f297eb09c456f480986860cec05d480391e2200a3e7c7cf10111f863f080a697e72aa40b54bf18ace1c8a53fc39b14fd2fbe1038a5497db04942b5851a97d7026417c47cb8f9620ba5f4c27906fd29e653c8298905b23c44164be795aa188a553c7a914a929e653c882c910322042434891954e22425e6c1450a8d2d1e5e68b4697cb09a414a4be387220e025f0c11317bf1554103816497bb0cbc2114bdb87260dfa5ecc33308452d1e3a18a25147a2d1c5ebc70b178d2f563d48bce97a72f3c52a4bd1889a14325e7c56d0e452a6e3858a9a979b1d0c5128a3d0d562d1a5e5c24906d92f260898508978f114c3274bc584e20dfa128c2510531220e45687bd890e1ef44414bc381320bea167c313047a0b3a403c8c3100d2f0622d8652977f0e0c1bf813507be059420c8bbd94f2200a5ddc3cb05860be25dcc35315292ede0a28382976b18fc235866e97672a1420d4aed8e021bec5764bb187720edc3a981e103252ebe1038ad70eb121f626b84db090e021443e88f30fad2eb62b285209757044c1b8489b920e226a5d4c35907e60eea5d3c4bb0d0e126a3d9c0a70fbe1ecc44384dc90b3029c1f887e511ae21625d2c26305492e8e0ef8ba181ba02ea5cfc63f16312e761318b9b88c6194a5ccc5f709f2150a5cbc1ef08392e56124836897272a345c24905920a241c421468b8d161c5a5c8c6410c9d2e3e093851c971b1ecc43e848697171af42f4878897130d4c1b44b8791ea1ed25c2c7310eb12e0e1a9836f17032a343ac4b7f91e223f25bec6850daa0c7418b83b896f711ac58f87110cdd2de60f2858f0c111e2e274852c8f131e2c37a878896ef1bec380878696eb085c10c8a0086230c6c18882a696b323f4449c8f1112515be2b78b5896e7139c2a24b718e021d6a5b7c81501762db60c384030775205615f881496d7115c3274b6989d6167c2854b678d260b6a43fc87f090d205620083b88f9b1f3440a4b658f3e1dd244bc8970f9a212c1b84b63880e102405d4b61939210145034b5f8f4217ee2fd879896bb0b041df4b5b824a1764279851a96b308640b84b578e921d3c52d4b558df60db23fec35908060e023e2c7fd090e1f1444243f787ea0fda5a9c5e90f0d2d460ec8b3187760efc0ee8b30969f0f343ba4b4d880a0e025a5c39b16692d2616a82db0cf60af220fc3df083d18de26f8636968f1d143a3849a968b0f4c3ba4b43854e08d41544b418b4e188a573c7ab0e49231e57388c6967f0fcc1c04b3d84ea02ea0b9c56b02e52cee551850896731e7c3914173824a05ca59bc26105512cd62b9872a96672a8c1b74b31862a02ea597c63f0c9d2cb63568650902323ec4084acd8846211657c83708f8f21143e38acc965712dc25a877096531ea43914b278d5a255a592c7430ee12c8e587847b08fa114c2724b218e9e0f0258fc46b0a8d2c7639b875a9637159c3944b1988ae194a58bc39b16012c560108445088e11ea1fbc3f701750c3e1878b1383ba02ea588c7cb10912c3e26684cf08f92c362b9872c902f1f3c40b483d91c220f2585c2db1072236a584c33d01751fee1fc83ba8f831f043fd47c98f9222f2583c5af03452c161cc8b0095e31c443218af10a392c0e2748508960315cc3944aff8b6a1d7a405c8f5101520e647d8838907720ec4234afd8a9a1ca241dc8f110752b3e567889095f71ab43b94af994ca2182419c8f510652bde388865286cf10641b3886094232844010472d8f561cb257ac4570c9e1c4428c4af3927a28a405d4af1823e00824f1c9e3125200820bac56f044205d2577ca410f4a291a576cac508351fce43688f30fe52bae3c18ac311712ba60f2819295cf241c46c4ae58d7e1adc571c0a7090e1f8447a887e95c312642f04adf86fe0e0c0f3814e95bb21a42114adb8b9a146a56cc5d90ee92b5e542842295ab219c460c8c311812b4e2b5872895a3187447cc8f9159f23ec45d4acd90c2108a565c4f30a8d2b2654188da958f2b0c46c4ac58f0a2ab65568904919723c44654ac3920e2412560c7490e2d2afe31f866c957b078407b814c957717a430e4ab983f6108a1b3c7c7108a0d9a55bc5e30f052ad62ec87769567242c558c8f1113d2abe27a8716955b241c42f484d8f9e2132555c4f30a852aa64228aa791f62002552c6930eb12396384875b11ca241c47b4aa39516212a550c5b50eb52a7e1cc8724953b23943844a9b849219423e8c0a700d21f7c47987d09533023c17d4a9790f61fa605387c50fd12a561278368952708f41444a91889a1422547c20708392a3653588fc95171f3444b4a8986a60daa543c41d150b2184541c8fb11f12a061c98a7f8ad61c9a53ec4fd0e2d29ee48388c694f323c44314a77801a029c3da88f50fc129d6043817d0fb61ee600687b78f721eda434c7cf10d129ce1ff840507ad29c64308a6f91f62242536c00d090e1edc477888094d71f244234a698e6e1d62533c18d077d299647d884487670f241d982f68423087410880ba892f125c0104a6389ae16b43114a618b3a179430e4a5f88ae146252ec32f0835) (ReplayFast.packedGroup 6 0x250c53b4c73864e1a545714b8387922a625b7c7e9116d229e36486450d2110ee21d88a714ed2d461a0833906f90e5619f839508612c86160880d003d2a4e1b08c730039289627b851894431d4c2ca4a1d8c821c5a50cc359080a2c8250ac36106be1252508c2e705ca012a506c35506ae1ee2497c753125e0eea505c359080a1d3c1dc49f780da038a3fdc74f0ff527361e1833b068626d61fb80bb030e0eda4cdc7610eb2168c2db8733110124ce2c48753126625fe1af83be92c31c3428e493d8e2a147a499c753092a24bc1b083be925f064424a492194520b0416180151233007447649078e2a0d7c222851e91f70afc16088a90175026e021809a91eb007446b48f387922dba478c737170523be0588b508043251401048e7929a239a470c91511c1237e49288de91af24b446b48ed927a284246ac94111a9234e4a488d291a3246446848cd92a22332461c91d118522d649088b4893724e424d48a7926e229a42ec04d10b9111e02e8446887724c421d48eb863a327a474c05b152511b6267846c915324e44544469898e11a2233c4c708cd11a621f846888cf10fc233449b9266126a00fc01f0935005600a849a803b007424d402194320082473ca21004123864b0802091bf273401048d793ee008246aca150041234e50e802091a325fc01048cd944a0082461c99b004122d64da80209153283401048a79416008242ec92f0041125624a8020888f111c010443b88760082224c4490041122e2458020888b1114010444b889600823e1c85d0f851f7642e87dc814f22d4053400d916a00323ddc8d70f751c7e477871e914b23bc452482591de2092410c8ef10411fde47787f68fe323bc3f8487991de21e243fc8f510fd1ed647a87b490eb23d446a486f91ea21ba3ecc8f50fb11f7e47987de90d723cc43a40ed90d603b2418c86b106120fe435883e8fdf23c43f747ed91f61fb23f5c8fb0fd5214647d88508fc7230c3f140d191860342450c8c311410c2e470830a911b238446f484191c22332341c9070d05160648385808e3f23b438f470991d61c223f7c8e90e111fb647387088d07234434147eb91a61a0a2c0c8a70b011f9e454858089e32234278430b90820c2a076c7ef01d91f8e3f680ec81a31fac06840a78fce029a3efc7df014d1efe3f180a6801b1efc00647bb8f7600323e1c7c30019327e3c88c9d8d0a1b520a1c38f028521f6262887c96df0d645b74c078886301a5bec4d316f92d4605b8b5095e3112c57847d1809e1f4264dc35907012c361cc8b0c99330e5c5734b7b8abe2dea5ddc6a9177520561ac881482eb0e640ba426f80a609ba09ec051027913c622084f0889f10f422745f5899217d22f9c4c90be501a6027806880cf013c033446980aa11a2233c05508cd137626284dc827f014409f43bd899a0ef2649c40519252e8e2688ba280fb015c03e44e5899a13920a7c059029d054e02c8152829b01640a64a9386262a4a143c05b050d0a0e02d82828da7134c369428180b60a02144c05b05111826268860889ff112427f46d189a61b4236ac4d30da91b5e26986d68c1b1344306460789a2181a305c4d10c1511b6223846c850b016c142415180b2054261ac31718692de62688b78957b016455e485589a2133442a4c9798061d6a64ac46b0cd51f963f280a6970f00345c387f498c716d46314c938e9e1e72648c35706aa094c3dc4c8f81e2011409747b58f6a0032646c2ab0d260bca42ac62f1461213e48183a7103b21ac42a430f920e213a06ec0dd061d1ec600682570f6223cc40e4a9d920e2a72645c1830751322616083b8901b1d441dc47b7801a1edc4064c8782960e02098c013026132162c385830f312c46588836a990712ec25e82f699031d6c63fca8d06e131f602c805b070d2fee5fd875a98f705142a4437d96fe02ec1ac805900b60df25bfc9e716fd31e61ac8c77879231ca63ac35918e71d4416183b898e31d44342879698df098417d4c6d8be217bc5714c6b8f36316240cc0a70fbe23cc40c4c6984c2195a633c6bd13dd3196364879698c7045c61c4c618e621d6a40fc8f5103d317e23585488fcb235c3f243bd896213921dbc3bd0e1e0eda62ec44d09aa119423c4c5b8b0e16241dd4c5993da27cc2f489ea98af023c0db4c5587860fe421b456f80b2015c48c856f1229314e2358542905f0db4417829498a3113432b4c4f82821512626c4e90a0d2cf626984cf0ce1050e1c0837f02862cf2423c731108d312e25a84b108ed2ade35a8ab698930ff41fd80ba988f016c02e867096130d145844c458816103405d4c4389d227fa620c4e90a5d1b3e13b86cf0cd930fe31f866a987b01d45d24c3b8df61be46104c39908e0daa5bfc9290175211e4238b7f0eb530de09a85e30a8930d634682cc9867098c3284c318582091a617c079054d30b61a9836e985713bc2f2852898531cc43c34c2791e61ec4006487191de21c2612c2790cda1e441bf47d591de1f52611c57300f611fa44fc6470e2d1f263e4889e974f1c3422487750ee616145d3482994f620a2610c36b183f2a8c2834c1d90d2107260dc737110b16bc3ad4487910a121a60cc55502262aa260bc269070d30560b48bbd08452aa60b58aa906d5304e349877698230e74394472d872e1cb2607c5d90a350a761c0829d070d303627985590a35)) (q (ReplayFast.packedGroup 6 0xccc5b98207179e294a68bc35319811c264b78a45022627c43848a5b0f4e1e945028a5319b70ccc1038b728e1325bc522811313e21c24502833315120f9466d47098f5a294c522896f13b60e344f883530e12330266ec013025d1c262aa8353022628dc50f894b1086212c4268ac3100e2a2c65b870919c62932384c7e30e7a13a438d8cfb0bd2141c384878307da0fac2d2867d15c5336635e87190f0532b61038aa295371b8c3c447e389d6166428343a18e8a1a943bb432b874227a44b389d306561f8c3f389fc8fc727a43f1896692332be41b448f5802a24623f1c72306661f8c4dd856d1482081c2118cdd10c11f8e5148cad07aa261408681fb16e50cae3d587a90f3e27f45208a470666081c6778423148621845328b890492093c59689ba8103093c5d58849107a212c19582db05ae020c04087e287430e8454d88f49997294466c8a4a91eb23d46658d169a3709a468cc135070d345e68c87710e161d1432784531a2d346668c832d049e1a4c35586a51a2e1dd45d5884b109220f416d82d71a360f4c3f389cb1246273c4bb8d050656020c0408575138e1f8e089835305620ab415a8881090e1ee43f484ed02fa04dc3f14d1b9a32093c5d5884b1516201c08983d7032e1c8c65e854d0ada27fc50084e9196e2f245e880310952113c43887da9a3326c43f389ac9a2f1d1c3928d05071a33364fd8ccc999723d466583d507a2277c4bd83530e4633044258a8b0ada157c5008cd913fd332e3bc8ccb0eea1aa4358874715ce0e346824aa395120f945514cdb95f2106a66cc4e919fd32be00a8cae98bb212c5458bc897df0144027816695370ccc47a81131536081c0fa820303f6336419981131512212c4248a65151620f4430841b07ca0f845a387710d261ab465e8bef09d21c8c2b68943145e26fc3f0824f05b61f642a88bd097df2f3c5244bd1979200c4254808495372dcc68986ad0ee22a6c5664b738f8e2a22551caf9083923d63d58bd1139223d44ef414b8296151a47ac7ab17de0cb44d8835319561eac47a8aa312f613a40fe8b7313fd2fbe1a98cab0aaa333c3d58cdb13fe13a438d85e917de2a8c4d88bb91832210c425805f11362a2c4608529179231743104aa399561eac47a897b19822a8c67f4bef9956333c2f4871b09d20d4c39e85550f5607f44bd88f513622ee44218bef11362b0c54e8a030a521e0c31c8d1588ca1ad433548f587aa23d266dc353199e1cf465587ab13f227d4495879f022634545b989b117723064421884900ca2b0c4468ceb140619d435e871919c21bb43c183eb0d2e336a5b9ccab0aaa1eac08988f507aa33044bd884b0b52201c54588c10abe059467f8b730c3923d635687ab13f61ddc38587450e8e193c328804908a6097447a4d1586a6333c39e8cab0f3e1eac1b58bef19d6280a5f7c849111a210c56186750d7a1c6437886150f052f463cf87a902260ccc5f78bd113d9343642f8ac30f11340e10383d51a052f460898333040e344c2aa8d0d0d5a0f54566842312f2092443085a90cae29bc5e84d13935e34461278acc9a1f0f9c1f487be9a1b279c35687770e161d143a3864f08a632c25f7ca8914ca218420d842307ca2fba685c73d07ca2d4a684c0ef029d341e10381fb131134164e8801f002a007446f4d03884625e44308a6f19fd3406274855517be14b43ffc89b0ffd052e0a586090a8533fe2aa810f0b52141a67ec319050533ee39e8b5299f318fc3284cf78e7a3382678c70b0e1a19bc1bc854699d718fc671855f08d62ed4335805b06f209fc13e8b1f0daa13ec24b868508b6193a663c66b0cde0c6c36a4ab388d618fc5da866b06361b541408685046a19421d0c95b12b233ac67883a112ba1f9e1c6872487471e0c559852887430d4c1998cc7066625a427487230c7e0e8c1d0856d12d50e8e124824f164e19421d0c9631226257c5c4884914ca213441e888d10c2108c20d81c9040208241ef83e507c2254c3f48971168e1dd43b887970f320f5434986b50bc6255c16b82db0dde0e841d182b5094a18643f3848699eb157c3934cf38b3216942434cf199d632f2663c96d0cea33bc4b88b470ee21a4c3568957198e2ee41ef884d0f2e238c35a86ec99df1cf41f28ced88362ab46704ceb86a61eac3cf895d12e21cf41f283330836331c42f8861158629946708b8912da33a61248b2d8c7e2cb2673c6c10f7d339635c887e96a71c6c5a94ce38abe1ca2670c7190d7a1e1266fc7bf10f211a266eca651771336e34f8cd499b32f3c4f64cb1802a32c266bc54d0e4533562f385ed15c532de032820502d50cae195807f05b532b665b8cac916b005445a4cd38abe27fa668c4ed0a0d333e3d5879f140d333600f801d002a235a665c7750e8e1de435886a913f632dc00f88f4999316943114cb393ce32ca663c957198b32d4661c86114ca2a52660c11306d532fe199841a997715242a3878f197532f62af8722996732dc6594cbb8e2219aa65cc4d715c532de3ba87790e8a1d1c3588014916b007400f88b4996b0ca420d4cb38eea1de43a287470d6232c600f801d13c532be00f801d11a12dce09a85e316e532b63ba87790e8a1d1c3588919803e2462655c7ab0f522802654cbbd02d50d260558348994f1b243354ca58b5e08040ce4ca38792023c1784ca18e1a146a64fca17145e) (ReplayFast.packedGroup 6 0x2cde31088c5117e22343e786f106420ccc1978995135e2cdc02f85730ace256c60489e89ca704cc3948bd50f3e39462af8c589c9f098467c4e4d87ce0c9c2104e4b89e614626ebc73b15c5185619984db0c2a375c6e84e498b86146a723c73b0f05391622c8518971f11645c74cb989b632e2721c13b1c830c0c42c4e3f8bb225e2099c133132a1c9471ec391138d231e46386f09c77113c3e18872826704cc4e34e398402045c2118e3795f20daa70cc4f51bef159c52f4bed840e08044ad8bed12f1344e2b98722996732cc4d741339c5e277c1998bd513da04cc33a87230e4a27bc1c98e210ace256c4f4820702262b32681ca6f0a0d04ce0998e3698d7157c61b41339c5e277c5ea89ed040e0ccc099842310c2299439187250ace32f44f489eb1c3213a468189ae82672f5463586931bee1de43b981330e161d1c2ef84b50c9d31ae71789df06662f544f687230e4a15341c9895b040e32f42b389eb13d213a40898d131a0632cc2cb8507113222544498869111a22f470786ed0c3a0f7c35a85e318d538de4ad8b3587262cd2707c2070841231e463865c8267279c3bc87730b8e176c707412d825a00440994e3584360d1421c4e338abe27aa718c56713d138be3d587e7138d38b62ad87229c5727a4714c56b12b5389e27485071c4b14a4537889c9c470e5c3924e218492093c67c86ad135d387e2b287229c3b2be46604e1b94ca330270cc24f1756385e4ad8e158726271a448c1fb0a0e22440b24e13953a210a708c7a90e49383e3a28cb09c1b118c02286569bef1dcc3bc87451bed382e29687ff02c938263d48db49bef279c2e18df69c0f1d0c38b4e0583fa0592701c4b50cad38063cf87969bff218c20c4dfd8b961ea43ba4dfb84ba099424b4df98c7e19ba53cca79084537de2ea8cb09beb15a428e475d8eba2b2656486ee9be7271c39b89da9be31fbc47e4def83f210726f6c2070aaa044c20e8a71180930661038c189bd722344324de9950a1d626f3c41d15f2345a6f2c55b15550c6e18c831b0f2d378e3da887708cd32a60888acd084600a46544ddb8626376a6f0c1111baa05ac4008a6514de0db401a8bc89bab00a40158dd49bbf37744738c8986be32226eec36103160eea6edc23d059937661c687269baf10844208864967f0d6459f4d9784a6365a6eacb3b06d9374e0ce81a3039e021c3ec87e09ba3197c32e826d1ba130de40388c102ca30dc30e4dd1952e119a085c063021605aa6e7c2c9048d37361ad835d0889372e09d813914ed372622b86531b8f1c4428e4ad795ae1d826e2cb8515921bb26e1c3511981370647189110de21e0c26a8d989b7f1c6c2f487828dd71d6456486ea9b7b1d6454683689a2b1c6c44d8ac30a5234543c14dbb9a2e36e65468b1c9b6f19bc335828186360a026dac55d0e4536ce34e832d17ed36c63d68bce95d72bac30d4daf8226141a6d6c14909f62c7a581c551160536ae3d28bce95730ccc55c4b418aa231320f8c55509b608145a0417b82f607c40ce4ae58de61bb426d84d715c936a62d384e90e3617a4602852d02ae18726d3c7a70e4936961c683ff0f4e10d26d1c555180936465178d909b4311ac5244a9986862a626cecd8f1b3907562f18c28838f071c0ea861c838b0f8c20e81c5074d1aee19286ba9b3f245c4be8ae299171c1c2768c8a9b3b0c8c57181f507d21072191c32307ce106a6cdc64704fa19b26ccc5e30c5d365e3f08d9584961ed26c9c67915c536464a18a1715c5363e1988d8d8406108a441c431190e20222dcc8830b71362e2d8869b0ead362626284c90c35361e220843d0a09351e6a3844e9b0b2fbc6a08ae29b0726dc48f89b315c536061d087470d56347a6bfc4f90e2d35f635b865c84a3018c1284d7b84061efa6bcc643089535de37f873f0e82129c2434d75812a012a115c29904560a5a33fc67f0575357e6af866c8d771aec3764d1b9a360a5a6b9ca39003e005400e88e69ae30f9465f4d6f89aa18ba47aca2911e935b609a83809ad70cb419989b09ad328344404d6786aa0d5c6b2c2531ac5305e1ef8c169ac71ee46874d6180ca080c0b54d5f84d2092414a4ce58de6339426d87e09abb080420e4d5b9a6e141c6a1c4a71a85356614a8029052d355e3da87b90fc21aec4404d5587ca32d26a9c5990c393546028804f02d1353e26284cb0de1353646086209a97112422587169a93131426486209a8f018c01a82989a8b135c2d2861a894f141c25385089a871ef445685ba9a83110421e85089a7f07d41f1841c9a7b0c8c1f0841a9a77271469cc6ad0eed34de27585770a0d34d627585990bce1602699cb87027d34c63ef87e110da1ed427685070a12129c22741cb8392072c3c34d2f899613243c14d2d8882110c54e40d180ca0cd426d80d099cb1bcc37684d719c934ae39e83eb0d821e12656c32b195a26a268fc99f1a3d32b665689929a53157c4d14d27921a210432e4d2582262a8a656c995134232b44aa4d2387ca1e1a68fc015003e00744614cad82261c244cb8cad1a3e1c8a690c3e519ed347e0898cad1512212c54588431586157c2b689a3134a13a4685820719fe2d1c5b989730eea0cbc1ea8990995b1ea43cf89a5195a26aa384c7ab0fcd0cae195870894eb06745318a75034534762b687288e13276c4f8896f148a044c38487e7140a))) (q (q (ReplayFast.packedGroup 6 0x196449389e113ca14b42948d15026a074c23486390e260e0443d8a9d07220e341c987e906aa0d5c4ca89df12b60cc41028ca90f851286184813313e21cc449389e113ca1c1c27784e913d21ca41c8838d072626544ef895b07d2154c25083691b2709245cf44a1840e212c53588c110c623f430e86211b1e1d642508d928fdb27b409989f113e61cc4561889b0a9a157c2b3872113d631644f484e916a61c6c2968d1507be04d43f64c1d8bd217ac42c4bed8c861c4449485970b5e169c4bc89e90a363834090844a95bb219444688611506217c56189df066604cc4f8828b1252249c4f089e50ef61cc45c287af0eb61a4c25586950c1e33e44f786750e321af467086f10f060f9c1f484d50aee2b8c43f80bd116217cc2b685230cae1ca4236845b072601f423e4ad58d7a3712567c5a70ec12ac61ad827d070d2a6e1c68da507fe1e9c1078809086526be3bb88cb8e161942379c5470a8607a430ac0ef02990e8e71b8a8e82670e8c56a861502661e7c145867513de1bcc4658ceb1565232e71789df06660e8c5ea89ed1196244443489af040e385a465cbd502661e7c62c89f31c5e277c3c483e9119526be717842313bd232e5ea89ed1c5e277c099879f13e60e8c4f58c59124e27844f287891b7e0f9c39c873b138e32e454d48bf8c9e115c4f446f38266185433a89ef0c7e0e8c3cf89f31c5e277c5ea89ed124e27844f286b50d821b7c335846508d627ac62c871b135e1ab4327844d08ae27a42a784e90a52227444d8ab114de22e448585050c4235142cc81f9041222fa30ac3a31c5e277c5ea89ed159e0ccc4e3839312b6081c70a8e2f13be2f544f683a302661e7c4f98615138e0e4c4ad820707ce0fa43798acf0666148c49389e113ca232c56e89ef0d7a108c42f8865158622345f686f09813044c4f44bed8e321af426d84d71ba21bf431d8cd50f05185671789df02661bcc56783330a460e8c3cf89f317aa27b449389e5138e0e4c4ad8e0f10be2194561888d15ba27bc35e871919c21e2437886fd0bda185256ec1330f3e33aa567cad50745237660e89108de70e8c71789df181224a4567846d0cb21194099879f13e627ac38d8bd518b20e8c71789df13da249c4f089e51bae1bcc4f484e90a52228c44e889b156220c453788b9121623746a283e907ce271c1c8839315ba26544ad8299022601943f188be8de727ac5ea81330f3e31645678dd708ca27cc1d18e2f13be27b449389e113ca2fb41f483e7138e0e4c4ad82070de63856431842295bb0e8c1c88e2113291bce103871b156214a461586ff15ba1e0c35c8cb90de52b7656e891097db04cc3cf89f30e3638bc4ef8bd513da249c4f089e511ba2ac429484e70dfe1e1c48888690842080471f8bec9baf0e8c5ea89ed0aa6385a567c1330f3e27ac5ea8c5907461c8471789df0eaa385456748dd90c622f446e890b08421e245a981f904121b0435c873b15c6339465c84ab0c352b3e5678c0986662b5671e8994959f27b44ad82070846256c2a9886310ce200c41688c10c42187426a859708fa017c0b58101138e0e444ca82990492372465649af935e0cbc4e38a9b8726256c10385530de7108c56a86208dd32b3c30e46e18abe11b220fc7df0fae02121d1c1330f3e27cc71789df17aa27b457e87290de6107c54d83a307d217b40fc86e10c421ba4604885f08411b8645c88c5158621a43c486e108412a6e099872917aa1e7c7288bd513da135c3948afd1c5e277c54d8d450c4227a41038e2895371ca471888bb14de1ca457e855f13d613a425385730226256a20fc1330e522bf45ea8e2f13be1e7c4f989ed0bce107c6eb88b9153638ca715c44d0c9d375e310861b040e16647154a9b89de1c6c2f3873b11362b0c2968dbf16a604d435e83df13de271c68a87ed8e260e0220fc5e7181222e42b9856712b627a41038d5287471bcc3948afd17aa38bc4ef81330f3e27cc4f685730abe159c4ad89eb18b227a4103871b09d20e8c35e8a9b0e7218ec6df89111212243c43487ed114223041a8878b0c4204d44e386e9083e0e0254dc207124e27844f2887f1536188446288691c9a1f84600c33708452a6e49389e113ca302465c885f1c990e8e2b389e90abe27ac274857312b6081c49389e113ca0e8c440887908d2395c451889b10d222e47268cb90c410e8e38d87390d7236fc1d18911121e11a443488c110f2393431084db0f7d2a5e3568e4e908310846f586ee8de704cc3948afd17aa38bc4ef879f13e627b472986f3040e15cc4ad46f3924e27844f286f309b6135c2b9855f0ace256c4f589e909d2302442f88b91c9a18742cc8841152e2ac448588bf07d22a6c21048bf8e3622fc57184690e721ae41d14a978abe27ac38d856713d215cc4ad892713ca395c3c5846902762a5a420c4e90e36249c4f089e50d7a375c487890d12162284420878b138e04d409d8ae30e7218ec3f7865f06a230026ebc6bd171636fc1f4873915c530262af89eb0e36159c4f4857312b6135c26d892713c2279444d8ac31cae1e2c09d88bf08d21af45c58dbf07ce2cde39c8dd6917f21ec43c87e91a1e1b043c446f38c4222e446288bf113620c44468b370d6a1af44f78e5904d230244ca8333052a1bcc72dc2490d2633e272cc67108ca395e2af856713d627a438d8e5589d214a2604c279138d) (ReplayFast.packedGroup 6 0x20b4293813313e21b7c2cd81f10202169c4f485970396256c103892904d203b4603801b04e209f44ca89ef0ace19d4290851b1ab2040c27a8c6693d7228443388c110c22a0c09989f10dbe169c4f4859b0396256c103852712521f24076892713c227941998337132a364c13885eb180d228609989f10dbe169c4f481cb12b6081c21183330fdb2654372c39116351b7e0e5895b040e04cc4f885270f9203b449389e113ca1fb43ad87610dea1bfc39a86e51172231444d886908460cdc63986df027614b2372c13313e21fb43ad86fd0dea1d840e5895b040e24a413487c901da249c4f286230c3a136c37286db0dce1b7c42f886310ca29ec416888d0cbe27bc13c89eb13291fb60e5895b040e240c48088691182108c19b88a08a4f183c3e485230396256c076813313e216ac34d84d70fda2404460861b0c46316410385268fdb04cc3b089f08a4f1e9c4ef44a18f92072c4ad80ed026627c42cd87350bca12844ef820715a1128609989f10b361f2427785e50e6a183c29180ed0f4e0e344f9871b0942149c6df890914de3014717452793e604cc4f886bd0db627bc3ab88f70fda1ca2250c9f30c1e03b430d8aeb11721af44f787ed094107c64948527132a09e44f7839103e22c6c4f44d578d2a355a6c9c32718e62b8c6abc7330eb11b7e20e86df0845307619b832702762162603c13313e218744f1c56713c507c63e4871d0c1e148c0e5895b01da04cc4f884e90b4e3014447889911262b0c43488bd03e222844ef87a713e6316439886bd0f0522863e481cb12b603b449389e5040e1074211861d0dbf0c9c60e4527925209a43e481cb12b603b449389e5114227cc3d389df0666081c211885f10c6219453d8803105a22346b0816b02ca018c09d81390a4e1b7c4f789eb05222b324f5c6ed1cb60a5236fc71d0cea301c32f45278666108c43388c110ca2234431882d10c229bc09989f1124e27844f28d5704521b7c2938c0513d2159c4f18ad70db6188a4f1c5970b5e25e44f585210a36116427b89e28dbf249c4f089e50c42187436d86df0b4e2b9414a89e91b2627ba450c7c901da04cc4f889e113ca1c6c2f48dc313be228435e86b9110221e471889e90b4e11a47134e319b8636a671489de91431f242f4871b026627c439881cb12b603b43c18909121e29bc45088c11b5238be4f48e29871a2c6a710c6c10d722b8a70ac4e91817169c6054dc382661dec30784150f5d319e4f3892713c2279422c845113c632c4114867714d924a60e5895b18ce0e344ef8207026627c43908e15132a1f2429180ed12520ccc211886110c6299453788031b4a27a422b8dc3020214846e385970c9e1a4c56b4dc388ae0dc40b5824900be2e7c236847a9b4b13a40898c0498cf1f246e18c6713be1c6c3d389f295a32b443ad4c678f922c6c4f484e90396183c291895b01da04cc4f88dc313be1e9c4f98c590e62044c602888f1586369463387829c2b0e44394860f0f92148c0e5895b01da04cc4f88e2113be1e9c4f98c591c2a24244878a6f114223046d48e309c430e446e1c7290f92072c4ad80ed026627c46e18e309bdb1c4c1bf4dc389d2044c6f68c0507be22641bf884d1b85385638d813313e21cc46148dbf07be1ad435e837f13de1c4c3364dc184c20a82681c5670a3527ae090812913c510463c8831d08211f264f587c913be22fe1c68ce2914b340c45d47c98396256c09989f1124e27844f287c913da1e942ae89f30e520e444ca8333114a106c6c78d0f117e27a40898b95120621345f6c36b19220dc25cac73111f32e143ad8d8b0d2a167c6ce48bf924e27844f284f31c2922963e489ed0aba1ca41c88995026627c43d289f30e6210540e5895b10c22b745328a8304921d6c5d5859713d213cc52f47c9826627c40e5895b01da081c2af872907222654199842310c2219c5328a830f9227a42d38b7119811f26279845714be14742cb8101186d185e47c87608af321843808a6506d1072e2b98dd681cb039409e415f86662b5a0adc7c90a5103b657e854d026627c41c8838d072626544ef895b01da27cc3d289ed0666081c2a98555084627ac4f4886109e62994541815b175e2b5c380859706d6040428d415b8aaa27a4349845702be195c5b88b9481db04cc4f8838d13be0e4c4ad8391132a153449389e113ca1cc40e5875b0b2e03b4199815b0202044c4f4855788ae14820adc13313e21cc44f289e1124e072c3ad875906e229ac4318acd02b6106a0afc54d0aaa2fb445f415b94d6218c6c7892713ca343c45288490f96210c56184ab026627c439889e10c2e058420b82990d2a1b646ce85770b3e1e0c38d855681db04cc4f8838d13be1cc44f289e1124e0e444ca839312b6072c3ac875b0956165c349854d0492094c125865119f22fb44f789ed0e321af41998add0d2a19d420d84231b1e367468781ef02b6057c2bc857d141a1ee40768dc0839723dc4818ac310d221346c783231c52094c1258e2106d61bec50687bf1a1e072c20e4e218206057c3dc8e209c530dc41b4811102be2834710cd0f0839385e0808a6506e13856398845714be14742cb81010eb6240c434884d1b1e0dc46b3836a894327b409989f113e61cc456189eb18b22d4c6df84a11b4a154c4ad8dd787261ca26d2c13313e21cc45618b531b7e0c241ef871b1136)) (q (ReplayFast.packedGroup 6 0x3b6e22b8b909b031de46c087749db31d1476bc6a50ee52a4631c87031522194a1bdc71506f6152a56fceb515bd3b561ac827508020dfa769c5190a36011c077844a9da339d41c04ecf84f219c2766c6930d3a33e413089ac9d9710cc21a833d1ca52fd600d8bf49d932a0c3b04ec789f605242a5453d8a7a1ca2762c3c9031606fa0f3c38303ce0dfa761c74f080a1e5a760c3d513613a662478e989d7f016402d83849d7b0d740a74ebb811606da75cc6f50eb13ade3cb879503d6181a30bc5af0402185a756cb9d08c63ab432085d70b8a005275ac05900b60e0a30bc6170c453ace73a8a1886970a8406c834a881709d4205837e9d631d6437f852e97eb0d6c5fa4eaf868201b412f82a8978b0d6c5e24ead973a04a4388851e93c715b44f14eab8d1a0f02754c2b70d05299e1668a669d4f01d422d84789d1f3a3c5fd4e898aaa0d4c7444ea589661aca751c69d170939d607b8e749d13044c2d38e88882309e4336837f0706079c20841e186b20fcc1e2838106fe09d41388e91067e0d1405d89b503c22ea41664ab788d6325455b85428d8f1c641f386c70f093a8627e801c9d3f141408c844e9d3b1a4c37747f38a0e14140e381190212113c3f9813c9d3701d413182a8921712cc27248a5840216a445246db8a9e169c2f4873111fa22f448587570c361b6c6df4e998932177a74bc34b05513a564e1879f13893a4e4fe832f13753a461e28e5308613a3e3838e889d1b0d6c1ae88d69cdf1ca413c82a708e619c407c8e6e9d170d744734e89910a0dba743ccab14a53a1618a82cc9d071e7c39248a5914a1872740c7291d021c9273bc35d189239da740c56d0f5d39de73b80ba9cff134c26887949cfb077c3cc4e799cf239ec5208553147d39ee2aa8551149139e64b3896b0a9e25a273bc147070129de03c82a88dc732e4371868285ff082420b83a5045a0bfc53b4e7583c2053a64bc5f90e9a1e62442c84b14d62a2c47e8c96854b0d6c22340d985420364152442784f21ca46718885084e0dfc389835b0cde111c2398ba49ce7045c0868966884f1ca473a872504f20c74739866f00ba11cc2b982a5054e109c56f4e738e4a09e47394e7584f219b462387130ae62b7a442c279157e09e407c87248f231cc42d78ad08d171cc444240f986ba0dfc18e8791070603e4739868b0da9109e1ad8359084e111c208825f01560d2a739c7130c8a0dfc3c886d48a7b09e4338866d0a7a1c4c1c14e718c7e098c12d84470cdd39be02b8279167a19c4337870b0e26191c1c1837f1a96079c18e806d017532be5328a8306d21c043af4983930632ba5d0c3590c7e19bc663866b04fa1d44342868d0e2e33e432783c101fa012422441d983b22e82736c7490ea635ca735c3150632091a6bfc74d1afd399600f8e649cd3007400a812a9ccf26b412789929ccb007400a849b06c6352a278c88109e21ce454e4e638d7a197a730c881172b168c5ca4e5f8e021d6272ec3010c46187406781d70f7d39660d1857d0309395e083836a9ca7086c10780ba850318fc5da82811929394606480c50c4106260c485949c9f1ae43774e3f8ab61ca234cc7330d321d62717c5651c5d38f610384229c670e5c58d4e318b4e15540764e2f8f4a1c8a556caad151d31ce19b869b18e5389e2cd85ab10fd370e3d68e1e9b53115c28e4d598492194a69bc5cd14bd32ee2358cba98cf157c6084c59873a347260fc4f30ab6379456586f303d2146c2c186089813167c571402d805a271a5f9c1250a412e5639a875a967716ac57ac69b0ec12bae3ad87590956166c4404add86660a524f5c33113d3082421149e58ae2278e3d2872693c307bc0b7415b82b6186a4bccbf306e124a61b8836902222832493c7e10f7e1ed43f6ca0d02060daa016c0d113d200b45f847c98ace3762099c69d0ec10346068854d026627c42b9856d12b627b436fc5a701d917c61c8872481db044c076890311fa21344498b1081db044c5b8875b19821bfc60f40d18e4600b62f8802d13da15b43e480d113d213a43d289f30e3604cc4f887310f5a277c0e5895b01da249c4f089e50e520e444ca81130dbe1a4c34d86950c2227bc35e87ed172a218456e8a65114309245d547ed91ee240c47e8ac310d2224c3c18d371b391b7e1998731170a2ff46e289030b3e16c435c88691b3917c601689ed0ada1f2406889e909d204cc4f887a513e61cc43d689df0396256c076892713c227943948391132a044c33a89ef0c7e18443498b8511ee240c68a8869109a17c46c78323175633043f0825304960d5c3da46118c7e33e43278249089a2cec1b840d1805a27b42b28729005a27b42b2813313e21e944f987ad13be072c4ad8391132a03444818869109a2ae44bc85cd08ae297c29087110202194c12483708a4f115c5cf8521094309240f8c10106e10346398875b170a165c3498af4805b072c4ad802d13be034425081131c5d034629381cb12b607c4604802d1b5102261f383e915c500b609989f10dbe169c4f485270b3607c42d781cb12b6081c49482690f92249c4f089e511422184431886510ce2a0c416888d1aae2e343eb89eb15d617ac30887ed15c61b944ca806501a20a4c016824f01111fb609989f10b4e27a43f6813313e2169c4f48c0713de09f44f14c078cea1afc3784aeb93d6228443388c110c6) (ReplayFast.packedGroup 6 0x61c2094ea183a6059272fc56d08fd2b163988ac5197d36861c68edc96bb15c4317488f879200640098b5d0582223c4754bb787262eda6c3cd8702121ed25c3c11902122e1c0724b2191121372447c01900262d741e48099111e2c82618c27318612d562eb84c095631d2456c464d86be0b0400c801316ba0f242b3864d0e1a0ee444788eb84ba1e3417c48958666269221bc4370e4210c23c6c6a70f19223e160801900262d741e4835f0132023c00f83f716c619244bf875103c623cc2098e6b063a0bbc348478d8d5e007a326c01900262d741af864b003e19243a887168c9711442eb851882bb1164094851c82b31c841c8838d072605745008cbb02b229220aec96b1402269431f866f176a19b4232805d1b421ad40ae8cf91632194c34988eb148239e4226845b02262c0c6e68333111e226444a8387113621343e7888d026a1bb40b38c4105222d520aec63f0cda2ed4518815d11d61a1432587af0f1a397c32686b304ba00841ae8a7d0039193632686af0966099c23f801b156201f4055814e9cbf193401d82651d4a11fa325c6850c9a1e7c35586d5015a139423f803b00f9057631f866f1b422ed472f896a82b310541ce89a5066625ac518826900b609f41b9815914a6057412485230c7e25ac5188f251312192c72fcb6b148239e408984e90c21192e3b186ab0d5a1a943b587690e2e099c0228041002a16440df415d8c7e33e432987630d561a9422d87171d4211120acc63f02b233e458c86530d262904226811316062264449884d11fa397c1b541598e420ccc31f824902b2108c5668f2710c2044c3498a6514822b5c2cb852682b30924390833302b20404089815d14820a4c5b584570a4220ac3498597195d0566124872106660dc4421884b109229ac44d8a8b0f96218c47e82930836017c0ac81610c9611ec32784650d263ae47584cbb997a157c65d464b84921134325845714822c0c5248cbd0abe3c8c33a8a5119772ed4675837919753c8e10181f5066628bc4a1829505323c8c183806302c229441358d309e4f0ccc566811316d62902792c10d03f62b32791c3330a460a546d082690cdd3c863cf87431e3f1dcc25d87749e3b1e944e24f1b940e1e945004f1993ba1e944eb409d837606fc069809c9e2f29945418b7106d52b862478ae09e2b170c2ea8d049e2704545064f1187aa1ab43a3877696bb0f240c68753142a2d72668c10519a13c3e3a483a10eee1aac6824823904609ba786c273048e0a84336833d0d1a1b521fac3f5076d3c2e27385069b77169c6dd4f0984aa2832783c18d03792e4e5c983709e0b025417d4f038f0e0c243c14bff94de2ffa780c23b04cd25fe3a8897e9dff175c2e28d049dfb0d8446f4efb857e0bc277cc753101b06341dd46878d0e203277bc5c70ee9313e27d8c4e9deb1ebc65e4ef38fca1fe63fc813e9de329ac4318eec9ddf2184776c3331c793bae3d685651bb13ba6129824b0f71206640c820a9ab71ae46ad4c3186be191c12c8c308547035c1514ee787920eea772c18d037d3b8e1c889a89da716a408b84e90a9e3082764c7510d0e0f02510c18d14413a16388864e9cef371c3274e5d96d6115c2b48dc69afb2d1c2e187709ab735046ad430d821e0c32645c4eb1915064600b81908c3719246be434f8b4e1cc43ad88f7158636fc2a7889b09d21c6c2f48529120223045a983090f16074c26580510c3a186c06687bf10f21af42344347868e02b41a74d93866e364a698cd411a61035626280d495cb353c5724d5b8992356a710cd491cb9322e37f8c8a9bab132c7104cb9898a32e26e5c0511b9531b608c8dd490bb1324636443b90ba10ea66ac4c919a939b63888ed283c30e240f04e15802e39da6ffc54f1c292a6e1e78a9a9bbf0f246ef4d9f9302367a4dac3c513692c861af8b2096273ad4589453d872214f25fac01917e9301e1928c069b4b15546d2490786c2241a0c8c7530321373e1c88728884f0e442134d7d86be373a69ac73b1a6932c631f8bc695330f3c54c48ef815623ba453c74b114d329e3228ca6916b26e445a4c8f93ce32c25abc7511cd91b8602e86e0813712e404d446d80ba11b256ec3c9038206ec04a818b119924be20d842307c208243df40e1947a005407047fd89d613b43e187fc912308f414147fd90f6121c2338d7c8dc719d456e430d8b6a2242144c071174a0aa4186828888f30b0c1df42a7951a1d820a3c69d1d91038651e801f003a233206ac6e70dc503464ee855502260e4406a80d106a6038450382071a2e2aa4425880702ca04d468b8a6b10c628ec089828b1bce2dcc69f83df0602031c5e283810fa20d7401188cc81c30e442aa80e081ab0e442aa80d501c32b9c36f8a5a81ab0e4450380d519c6293a06ac20702260d641c882a704f225442aa852308da035444c88690f9e059409a838107be2a3a06ac3911daa05544a8852317ea28f430784e90aa2044c2808cff17923694283898f089a296c5ab8597079a1ddc06a807500f2233405d81470ff9035623c84b309ca035407080df037a0aa464781c0854f3b544a88a3d03ce0e0c76e837f017604d450383df00f2081c5ef82a710060c846ff419183220d8400d8011093224bc74283be8197033406586ee9dc311340898b0294ef0d1453b4edf8d5a0bea76ec3f306b20dfa609cc130dd9)))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c6498a3913f6279c1998e3d150a2c723eac4cf09a2158463d41078faa28e407b810713f61e9c51e84890922124c4c187ad146216bc6308903109a23dc5618a7b0e62133c268829d146a19d435e87191b7e28b46f28a29022e318c544870513a200b432f82691b41041e24484910926260c3ea8a3901ee282449a84c306662df45ae8a3d0f4a28c42d7820108462b5c43086950d362a0c78b8b95020e3ba44404b5d96ba29ac5be8253053a28d433a8333082a1224248849313061f5451c80f7141224d4261877b0d7a1ebc4e88dc50d2a1a6c5ed896515720434430836b150628347304bdb8ae2375a5aec3330912124424989830faa28e407b84cd09a2218c47e8ab908462d744b24b7d86661224248849313061f5451c80f7099a1344792896516fa218c47e842316bb07bc1008a310f4a2d7451e859718c12df624484910926260c3ea8a3906663c944b2829d146a1344269882d14d61b8c5c4836904d200b44e883510df6324c1c98a3d06fe1af41ef8ac48fab2e9c07b87ab13f61224248849313061ea451882010666108c432888d10be2b0c3cf8a3d141224d426784d10cea1af467786ed0de200b434987490faa26e41e587770bbe37945168b8b1b7e0f9c1f487390e7632e23eac0f70f5228c433a87ab13f60804199842310ca22343cf8a3d0d7a1bc426d89350986093c0d88acd1e4a29e468781150faa019a587c4f70891217642e854281ef274407b87e713f500f623b803d161d217626780b709a22df240dc5731bb1082e57581031dd103de50489350986134426989d101ee28f43cd8c931cfe0f7c4f3872f0e860d4c51c8cbf10be21841878a6515060e9c1d28b8906d61d643ad8d57045a094c073869b0afa29b207bcba701ee0ccc35e81b113721c645628a39091233bc0168b57041506c65768cc3083503de5d386bd0cea19644e883330516124405c849309120f7c1f2802d06b206c451c8b5701ee22441bf839312ca206c37686930ee60f2c1e689b91306093c792481b93a20f7c1f2802d06b202e41458ba70cb206c451c80f711220dfc1c98965055612245ab83e907ce19d419989350986238c41f883110362174031820b1372093c16a8b351e4a107a59ac69f04e521760328b3512c9206e1998299049e26e4105c3cb15f506c64e883e5005a0d641ef8ba70e321af433a8333141224d42618dc50d361a5461881b10de2238c46c88691062367414b896504d22f6a0d8c1b109b62f3c51841b186662e9c33a8c310d7a371434e89b90d2a1a6c349873107d20f9c38c89d1015e0a2c05c8415069a282449a84cf098602dc26684d115c6082c3c185e710ba28c45168bf90aba3b1c1c986350c5a22a411181b303620bea105c93509861f9440d8333141224444848869109a20c45418423053208ac3ad8b950c32094c493820a98631af46e286950d361cc41f483e70e32282449a84c3099a13446188ae30fd2222c46c86f1187e3364488890910d22a0c211875b03de18642cb8633146130fe2f384dc91b31cc446c88db15862a0c3c185770eb530c606280c90846308e6f586f0974f0a7451a4b43968628f25bec54909f605325a1c0b9016e1344269879b1cfe1d3c2074ab188ee00f601e807c936b32445d54933849e0dc2454c26504ba22a247dc2f305f6025447d4649865238f230dc2090fd114de12f8f048a6b3ba457540f786b21d2424880b9016e0ee41e083cd032603dc00d8283070d11ce26780af099a159c23b8b0f08b201f2151c4910926134424484d30e6e1cc46478c93147901ee03d8b0e853b133c2698c3e82d3017c394854d02d204d414e42738652093c16b42458bb6171c00f40dd8b2e17646d78a28813b09cc30d80dd013a32644fd409d80320a8c04e8535140d027600c82a30e920f341228311013909163bd83cd0e920d7c32482c90772091435286908623176c355877685470e5c3d5847281bb186c13980dd0c860c4206ec0dd0922124c24484151a0a02e435682a2897f2c6c51442a384e20e4429b4245863a1b5a06ec41501ba1a9404e423b8722338a06ec3cd0e920d7c2468f1f0bb61ea43bb84bf096e12cc4998717048208ec12283b9077e061c06e85190e422c6a06ec4150032004c00d8c23025e070411380dd054524ce00d89331636338c27f4933882a0e6c390893309e611b423b493386be004c00d812f038223bc11386cf81ae11fa04ec88f079a1d241af80130036007c0c685c7077e027411e82c5048a14dc557839b025d14d63a486cb079a0d7c00d879f1e422ac43b987750b8e007c32486850e2e1e5427f85350e451b2e26984d1147a1e7c3ca461b8c8628e4447825b0ca2194c25b86b30c3609c44ed453784b60d2a239c3c51c6a0fdc765431184b61942139c64704e62cf4336831108e60e444ed864706be00640098749079a1c5c29b879f1e421b243ba8ba71266007a29bc3cd0e920d7c36544738622191c139866f0cda2cf41af801b08e61d241e687290e2e1c942b985370f3e2b7c365cb7d0d9511ce68e831108e61b3c3d787248d9f09cc59e8c310c8e0d7c00c874f0d9e2d8c05d834b030e08dc1e0447384e6096c06c4311872e369c394864704e619bc3368b3d06be00642398f0d16860c4411b8345136925fe2d38ad68d97191c1af870d0eee16142ed801f059225fc34886cb0772) (ReplayFast.packedGroup 6 0x4de103871b0e321bd437d86cb0492152409b833309862ebc211869310c229941b5810119f20a32261c1370a921c6c38c84c31496290c30bc4f31bed130e09b86cb0e361c64185c24f04920a2c3bd863f19f2194c25b830b0d5a1a944dd8e67116a331c2318747155e01746e6430b8ef6130a146ca4b181a290a09bc333040e044c365824b04a61be42bf85a50b3238f4430886310ca219c5378803111a23046a08bc91aa205940b58cb71a92113c148828d10da21c45c68c271a1e04dc69886c5061619ec35d457f840e1be46d78899112621a445e857e8a931b2c10386f90b2e185c36d81131b5e226444988690f9e22f40b5861d051e152230bc6cb040e1bec08686168db7081c2cb86db0e361c643bd86a30986133c2ec898719d6262a36dc6f515a21d6c3bf8a868c2f2aa41b5828f0c2d1b2e103833309a51a8e4ed89d30bb225da31accbb1635133e52184cf147d185e4258a6b1182218c2bfc61d0a931dfc21044d38df6134648c8422899f33ac4e944cd8ace155a261ca4d14ae33ac4ed44bf9a7226ea249c46b1bc912463a48776891329144c685d70b8a35ca23aca4d181a29121cac6a30dd90a8e1f2841c84430d641c140b78c8e1c442358559163e2aac0a580590b0639b203dc44d1ab100f601e82210e322e9a01ec07b007a0e444e8407b80f628c405b8e11147101ee5d3803d00f628a42b38dcf13a101ee23a8221054627ec1ca807b12ca274401e83910a9e13a410385e907be0f944f38359070204d40898e0a88eb088415189fb072a01ec4b2820711ba2e2a03dc03d0ae601ea1cac03d145a0e541cd8ce2872b28b401e823b072911ce3d48bf8872b28b42af84cf09a22172154cc2308410a8e05b8a39193200f212bc7ab078e1dca110c0b7147228f43a186ca82770824600411b842e0e5205bcba7007a02dc4fd83971b4e28f4398811b170a23dc5618cd9027625941108a310bd228b42b08728844304ec4b280b713f61eb41108472827700f405b89fb072e369c51e873102362e1447b8ac319b2133c26887290e4a15343d68a310bd228b46f286df1451046e01e80b713f60e5c349869d1372098419f8657055211d4394403d807a267a05bcba7082a00f44cf84910ef602dc51887a50be22d0a05bc7550926122401e82a313ce0d4c05b8b1d120621341b48249097e194435982d1151200cc47b830f0e6e21a40e28491027624d426184cd0836108c71e892f07c2080410487f110421f8412b880b000e08bc116811b19162392266c7550926122401e899f0546279c1a980b7163a240c4268369049212fc32886b305a21a4c544803311ee0c3c39b8869038a124409d8a09126a130c19b83270fc2202c40f8257000e08bc11688e5075227442bf81830722035457e8616897f0a8c4f38353016e2c74481884d06d22a2401988f7061e1cdc43481c5092204ec50489350986134426986390e1623943ce8e7f01d60f7c3d2841d08360bfc51840b789220a8c20a80b7097d04ee01e899f099e134438e89d1145a17c46f287d5145204ec4b244bf8b2e124415189e70e6e1d644818869097e28c43d284cc897f0a8c4f383530e6e1d64481884d06d2092454481010b4e28a405cc5671b9102de01e899f017202dc26884d30d261a744dc82610ca21c2c3ce8e7f081e1e941c88a310b4e12fa266c4cd09a2134c3cd863307be2e5a248c2a313ce28f41f28d2109222372151c2a313a210543aa803d133e0e44740449193a228f4398803d133e15242488c6111ee2b0c6708a3504f22cf22a4c731007a267c26784d3170a23dc5618ce11d9e28d2248c59703de28f4504893509861a6c24881f90412184c2cd8c731baa343420d4491946215b442a4473899a134431a86330a9a15c42b2859713062592151c4d309a2324c4e8429d812a06fa083c69b0b6e1d8207bc69d0eb103767898370815f3ba4506810906d500f64e8810701ee0a2c49c84cf017202dc05784d1007a379476387d51452259409d8a3d01ba28c43d487ad147227ec1a68333053a28d433a86bd19de371401686930d3a26e445483c911f5037606e89fb117e00f206ec03d0faa259426784d11bca28a42aa860f01ee04ec51e8113020e124426984150666081c3d78d25005a157c1e687490a92052c09a871109ce2f7c64a8801100a28d4537888d0cea1af406e8c1282771e7c3d28a391c6228c201ec0f7141224d426184d109a628b40e58965007a1b6c09d8a3d0f3e1e9c6498a3913f6279c151859b0b560ccc1038baf1c7a2dcc34a8861020622045328ee9125104ee51681cb0db60a2c09d847295631bfc66c44738c1e133c05784cd15622c8a09dc1cb01ee0a2c39084730db617a438d81cb12ca154c01e859701ee0a2c50489351452044c2d385990b4a28e43d589fb06663404656813502760d641c083df1c1e217c4318ac310061e246b08dd48db700f40e5896501ee28c43d48a39054615b407b8a310f5228e43d689fb06661e9451e8597020e065c50484cf09861334268862f03de108c42f8861158629bc5418d57170a12ac14e8a3519b217bc2dc8ee108ed00f60e5828b099e02bc266803d0396259407b854d0db628c43d485651472260e0768a288db715340e5896501ee260c51e85e90ace28a42748daf112622f436d861d1472081c3d589fa930703dc26884d30f3e)) (q (ReplayFast.packedGroup 6 0x293c12288eb148e080c0898b7291e702dc4a88611017a23ae05b83330c1e1c745278a3b1446253c37a86fb048a291c660884914d6223443188fd197e108c3ad8d571b1607242cf8ae310fe2c8460342458b9a185a01ec03d0489237601e8b088f1b00f43c648bf807a23aa447c03d111d193601e864c915300f474841d9807a0762441c03d1d95217601e8e6890ab00f473241e1807a0782423c03d1c29208601e8eac903f00f454d4809807a394a402c03d1105005601e8014803b00f400e47f1807a2a4a3eac03d10111f1e01e8b508f3700f44e6401f807a007a3bfc03d18911d5e01e8c448e5b00f45b14143807a050a1bec03d06f91b6e01e8b128dab00f45984611807a23ca1fbc03d07ed02ee01e80ba842300f4108430b8e4202dc3658a5b02aa0e743d7863f016e1be437a86fb0616293c30885cd16d6297c35786a709ea0382308ca47022633042a88a6b0c2223f455246cb816e281c4d586bb15f60f544c780b7091226aa35dc2d1016e1bec3d48a55040e0ccc2448423131e21841ea8d3b14ca17646608a4689c32de42a244558d5e0de2037c06f08aa138423f467b8252117c290437984ca118432b4373807a316c00e80150936352a0f3c03d18ea2a4c00a8d4a838f00e429041378226169c2aa8bfa816f04dc05b871b0abe275209bc719026e02dc38d855f149504de05b856d026e071c05b855f022602dc2a6871b0df21bd45248c0b149904de09b80b707221c6c58d8372826f071c05b854d026e1c6c37c86f5134626944d4855b1342044c60541c7816e157c01e871b016e071c1c88ae704f21c9458d83730df629244ff8e6f040e3494314802d137a0d6476a83411d6a079c05d43738abe28fa0e3c137016e1c6c69440b7826e1c6c38c86fb016e0dcc4ec89d51326274c0e38e0913b6330453588fd1d9a2e120e3c0b706e6274c089813713261c644ec86f90dea275c0e389db0b4e368c44988fd1d9a1d5a0e3c0b706e6274c4eb871913b204dc4c9871b13aa273c3bd872d1392081c0e38d250b2e16a4016837912ed18a6197857f8f8e33021bcc3cd08d60de2239c047008606fa1bcc63f0742331a1b9c71906e604dc4d383910e361aea1b9c71b026e19ec2398372838f155437c8daf112622f444c87cf10d2044c09b86fb040e39345ef857f1bc205ac0e38375866e1f421b9c1371b9e269405b89a102261c6c33d877b0e461ca41c689970f5e081c55189950e920d6423583730e22191458f854306f20ddc5bc867107820c5c36a437388d60d6464a8cc70cde1a341bc837507822de462f40b78dea1bec1b98597016e18a42e585cd13b61b2c4bb4629816e04dc38c871b0cf627643bd81550c5102de38c871b026e19ec3bd80b68d97043461c43738e321c6c09b867b0ef605541b98c0c8d8b03cc1af88de86e713cc05b89d908d61bca05bc6c5016e38fc1b987228d8b1b944d340b7816e38fa33dc9a31b9e275231ac84706d102de05b86c488eb10b42148380826f11d409b871b0e3219ec50189c90c6a27fa362c46b15960de4337467b88ea38a433d46bb99c6292a33dc7190e3611d43bd815513b227546e1862988d6307a23ac71b0e3218a423a8647949622fc4ec44758c5211d44e9838d0e36338c51f44758c521dec37c86fb022618fc323855508ea331c335868519f2193c124844d18ba0db223ac71b08ea18fc08986f90df611ac4ea8a4d071a368c394889908e221345e586528c8f18a438d8db102b118a609b871b0e321dec50189c919d627fa2fec4f9144111f61248cf888eb1eac65e87e713a90a3e2268bc8826f04dc38d8719051e28cc50d89471496294423e8475148511f62ae84f3091234dc4c5428f851e04dc38d815908fa284c49f8a2b0ada18fc2448475130e28fc2e6852716d6133e535869311fa2e1223ec71b026e056420a828b02aa15742398c1088eb0a3c37a86fb198229ac43188fd11f111ce6da855d0e520dce2ae8dad06e600f42ae846b173219c45bd866f0d120164323844b002a115426f847686e700f42358cf11b5a016c13e837304fe0de46a58c5f0bfa18a405d806f08f90c2e6d6846b0c7e2ed42678cc700b609f4314849708b611da0acca4913ae157c39481590e450a3e09b871b0e321dec37d830b051e25345268a5713b619ec239847506da29ac4318d71005a15962358729176a0dd45d044758202044c23a44738ef6092412789c30c7e33e4353846b198d0a3e09b8719051e2f54528428f826e0a3c2af871b0ada2922147c1370e360a3c5948a48851f04dc20a828b02aa0a3c4eb839d08e50c2e18581370e3615942af8a488acb15342cb86f90df615942ae8a3f0226308233dca530aba2932185c71b0e320c2c5948a4d14ae276c39487230c4e133e5da837918bd122637d810d1c6e2ae2185c13713ae1c6c524871914a20a3e3bd8cea826f1c6c38c877b026e1554267867b026e15542a6860f0e361c643bd830b0b2e0a3c24486bb09e629342ec8986891312642e184888d771a8c36285d9149a1aec52b428f840e1bec08683a30efe1b2c1b583e7049e094c4258a6b100e1f3446088630346187c2118d8f094a13141478dd300a2058a362c6a31316261c35dc46b02950c2e6fb87190e3604dc2aa867b040e13cc52583330616134a33dc755026e15343078549882a1dec261c7af0e45) (ReplayFast.packedGroup 6 0xd6438b49198d26092432a43678a3a165c0808c38851f1bd437d863f173e2dac12486931b79082e02c805d0a8d03de5a38ad8816f171c47a4031806202dc39240d192323c6a05bc0d1016e03dc78c40d181a203dc718820b13a503de4c187a501ee00c406880b70df21bd437d820b06ce2bbc660884b14d62a2c47e87590d261a744df82610e52195c2a6828e86cf03dc4c1803101a2082c71889b919c60d9a4dcc2790c7e309461e835b06ba23b21bcc37914b1260e06880f7006202dc37c86f50df6082c5238e31198229544258a6b151623f43ac86930d3a1ca478e854d04c231445e4493587be1072068c0b70416020407b80d10f4e1e7c5028137146e0a2c4f340d1816e034409b420b80622c6a07bc0b7041603dc78c49198f5a23ee3d38a548d77118c6e643798e3a293a105c031016e03dc1058501026e1d5435d87a70f4a0de478d46bb826e1d5452a87ad1d0104de09b8aa714b5082e05b8b1b15dd04de3cf87a514a503de37c86f501ee044c2aa8c0b01ee140409b879f0f4e082c50244899cea0eea09bc0b70df626ac52d8ccf168e081c31486bb138903de01880f70eaa00c405b8b1b148e369c10589fc81ef02dc58d8081948e1e7c52240318df21bec09b8031072202040898cc110962a2c07b8da3091103de0188391026e03dc244c9190e4503de37d8081198229ac431884b1516044c0188397072204dc07b86f90aaa33fc610859713b625dc3a1877507aa26b40ac89c8810300c41c88080806324d42a686f90df612240898cc110962a2c0188c0511f500c60188919126923ee2448113126a153437d8cc110962a2c37c8c210b2e0554018839d026e03dc67f89db11f625da48cc56d13ad23ee3a18b44891300c4040c9b913a500c61c689350a9a26e409b86f90df600c40408997134224640898cc1184236d44258a6b0b2e269454588631c6233fc4d489731b020f544c88159865e38f2040c031071a24d42a689b9026e1be437d808102b227f44c18113184236d42d38a0082b324d401880810eaa26e4105815886cf290c38e8a3e810304dc0408cbd130502064dc813701ee1bec1998081198229ac4318e3d02b3157c2b688fa8103290c244871d1482157451f4031926a15344dc86f90df618fc01889a11982212c5358a8b10c623f45e4844d0c9e1a4c0408eb9135102061c689970d5a26441978e3d0ada2692018c63f126a153437c86fb13f633044258a8b1792113432780310df6330453588fd0d263ae2018c63f0df2153437d8cc110962a2c5e4844d0c9e1a4c32982490226129c424883d100e0e340408a050d5a35ac4d882db006215b42278a0110e633fc65b87dd0109020631f86f90a9a1bec660884b15162f24226864f0ca609242a6856d0d261bec6608a6b10c60ccc71e8a2f02b2020452986ad137d020608986fb1982212c4038d610df22a2c2538bc91a822fbc424883d184202dc16b82db0062113c43987dd17a207ec2d0836702ca020472149fb937224d41c689fd13f61d541c689fd0ada082c52049fb937204dc07b856d1482122610383330912134c12789d093cf1bec6608a6b10c6212c40381130df2081c2aa8c1917be378420e813b0846074c18087d08ba302642e884c093a329144dd89850e8627361ea8afa9373159c49a499f955e1aac66649958baa33324c1c983071a1b8e37189d8930727fc38e8a0292cb280449cc38d13ad24d609b87229233269c38e89a291f7294438e8a488dc71c744ea45118e22144432a413781ee1e9409b839113ae1b8c07b879f026e0e444ed88f99c62274a38fc36100411b8e47d8137072203dc3cf89da826f03dc3d287a70f3e05541ce86e306f204da105c20b0e3d04de05b86f90dea3c6c502813713f90de61bc89a50e3f26a42bfce3113410de637a86fb0416250c50b8a2f1482294c44a8cc118c629ac4c4886311fa363c65f84230eb21d6c6ab8d8b07be0724349869d0b3e2b8c4df8d3d005a0d643a7888f18f20f2463e8ddd0776352c0c683790029082e37a86fb040e15fc7188333144e24ec5078baf1c7a134c34a886114ca2a0c105836a8aff2914199857e8dc71c8437d871f0dc603dc3d3879f11f2281238fc0f70e3e1e7c4d488fb8e421bec47d471f81ee1e94390879f0df61c7c52988fb8dc623e637a8a6b11fa23ce3ac875b11d71a4c2cb830a8e3f1c8437d8ef10dc70dac1b4810104923722185c4571d0a37da07bc0f7016e2f4c05b871f016e0c2c4e280b70dc61b2c50346e3816e26ac1278329040e134a07bc0b70e3e02dc18589c50dea1bec4d586e3049e2a545038a6b065223f4269820714aa1ea407b8a5a861702dc185871f87222772185c30b0dc702dc365c38d13b90c2e18586cb179e02dc5a388eb14b51b2e185870b016e281c4d58a3b1446253c37a86fb0e422d1c52d86cb11f20ccc4c788f3148e044c660884b109229ac54587cb10c623f46c78423197e1d643ad8d571b1607d4349859f15c619443278881060e092422686e316061c7a479c70d0e161bd437d85cd15b63914080812106d62334535825d11fa2a9432846cb816e2d1c3d7430b816e1b2c52d830b11e523e605b8489140d23ce5e780b711d729547188bf1148d0c2e05b8a0713560c2c244898e861702dc3658155073a26ac18580b714b2296c50387af11e600b405b83330e3a))) (q (q (ReplayFast.packedGroup 6 0x2c7e27d8b1e99bf389c3f04b0f88c62c3a448c2bf1121335654489f3111e24cc4e24ab19a7a365a338c45b04ca19c232fca7b1586197c37e8cd88a5b2ac42964c0f88ae11ea414c125181d198e41486629977107442f8861158629945bb836898af049462b490f9516243a628c3e518a233ea098c01b0261329e5be802c932b170c4ca4c9383a614b2648c59109fd31f64818c7b90d221340f94c65906a299441c8329049e2dec54a83e71a1e0d5403f8b48984b093c4228cb485ff0f9417f4c0b830e30920f9c1f303ff302c1ab8e5683e70c8c0f9841d03fe108a62fc5af1e2d29865308ae298bb2a244ef4c578bb20f54650877698a324145c44c1f86b2307a626c7310b4e1d6c4818869049e305c1048b4285ff0d4c434884d103a0bfc20e4c498bce354a622c5a9131d30fe091811d004101de03b821502dd11ae106846a93c304044f04aab9d7e2aac1c246c38f0a1b1c3618cd4969b16d45a64c3d822e3b4c3808dfe84430d641108cfd07010a3e3a4828e962329945378b1093d30ca44888ac313d12dee1948b7a96fb2df46904c3b86b20ee41bf8c3986262242612c20d036d307e6128c1e880310041c28313077130c600b818b18ae02ea612c387047a0ee2611c5c70375307e1c383b906260a0a60bc3290845304e2d4811718990cc61ea80f683ff0cc468741f383e607fc3df4c0b9dd20372603c3cb1a7130162f48e5497f3131c66f493f80a20154620893e81bb03741b44b79824a2de217fcb891512106c12982fe97e7176c04b81c09797268c1a789a0974f35c45cccaf917112e5e35c8cf296fb24444348d7096f7106c42f8861158629945bb8a9496f3047409188ec96c70da453588fd1d452d7627488a493d321a44f4824f0652210c42f8a9506e2106c074c0e906aa04646b14b51865234425a6c1170e62318c3838bfa964f093c593446188c2012a5a1c7310b4e1d6c481884d11ee2b0c1b4837101d20d5408c87b50f721f8468785ed18510bfe08482fe964f2e2457c8d5489c309fc200838681ff0d7427d814909c203fa13ec01b04f92c7e0c580fe95b309e461e8ad8914b045c45249e587a22bea048c091038108fe00a801f047d079e24d81e68df71d2c63240838d3e020c16d46e38e9a18043ce46bf8e9e3772109c2650ca900ce10f8213017500c601986e300620e646d386be806300c43f389588d7f1bec2af80310d7e1c9a37dc031163e15cc6ec8b3c8dc71b8c01946f7828a2cfa37aca5b0e362932371c0310f4e1afc67187290ae62c7a35fc399071a2562338c1231ae9198630085fc847f00744704033806608fc0188b1712b111ae10a80ba86f3171451c43678d522152147c3cb0ee509b64df86a9153508fe1bc803313ca0a3c2b0823f1392264c29186f70dea1bec65e8dab0f3e275c4ed833306ce274c2d3875b11ee240c53d8869109a04ec211836b06d207e408481190496248c4e58de31246272c4e789d91dd219d43df86bf04da198211fc37900662794147823f08d61584337867105021c443c7854285031584391423f88d6329c31f8281047e08d46bf865308a6007a147c9e50ae60a3c3bd8f190e450a3e37186f90dea1bec59c89db051e274c2d3875b120623f4426889306d2092431f8653089a14142a789d4851f0a3c37149e5806225623f9c7431c011c762ec8bf281f3031414b4033806608ec07c430781761d5c64340f981f200c4598871c81f32cc41c88bf504f20e442f88df9157e30f407c844680670de46d5803280f70e4c4f2403386f200c403d87f300660c1c4ae40338fe600cc183c39319c500ce59387f3006225544b5896f0abe00c44b68675066600c4489895f12c6148c37b86f506ce259c2d3875b11ee240c53d8869109a32fc211813b0066072443b87e108ce0c1c35f866086cf1bd437d84f314be115c1b34b278fe621ae3cf8cbc8fe700c438e839300622c0438ec9690e3a25b203dc07b0a5732ec67140338df60dac1b480330212365203dc07b0062072c4ae44d3824601ac0bb42ff83f20bfa03dc37909a6072c31f80310df21bd437d896b12de0a3c4b38e790b4e1d6c48188fd109a224c1b4807b0a09134e018879f0e4a0e4c4b4896b0e4600c44aa854d0ace259c3cf86590062134c124824f164e33e2269c3330e8600c437c86fb06d2134c421884b109229ac44d8a8b118222344318cbf07be1e5c3cc86b50bc635145a18c3b0a0a1fcc08c852b089e11a4435886c9687165c30c8e9d16490de61bc8b3d006225642b08b43168b0e6c3944b439686277438c89d896872acc59ec9dd0e362752598c5731b9d2c8e20d8c1705252c861008aa2963f25c438d896886f32c7c1bc87290ae600c44b8871b19d625a21bccce306f21c6438d8a4a963f00c41c989710e3625a438c8ceb12d9191636486450ce52c4e2e385db1a0907861c481e100b63b72584c6f30a392b7e2028359070d2b6613c82a51bf12aae13a80ba954f1d3451c86528c970f341dd455989e615643254aa58baa170c07042a586ba0a92504c5cf1411235600a801d003e235254dc01d002a007c0104a93888a194a51ec01504cd14d66ab85349473118c22e849b146b007400f84449463007400f8a2d802a234a514c5d514131aac59249fb8c861c5a4f3c45d0d5e195a33dc5d70cf526e61ac8b4c84fb09f456f49838e9e) (ReplayFast.packedGroup 6 0x127c4a98c579ce61b1c612896912b2186e11d8954893f0e7c4ab849f0a9a186c1278b9792aa20a66e789588c3729744308a6510be2b0c489895f12c60da45bb89590bce186c6e78954893f255c52e886114ca0cbc489895f12c6127c588836b06e20d541ab8aed04aa1f0c5cb449f92ae1d54080849f0492093c4aa809d18ae176c2e38829047d3196320865098af1d243bb83a10d5608fc0c681910e3a06fc47080430116003c32987130da9127e08c891312be258c24f81f90412313e1978a5d10c229941b48a0d19ce2bb224fc749073e244c4af841d1976217c43088670bce2b0c41c8a6514de23041b487010e0e0d545068785106a127c3bb8693065e1ae436082bd05ad127e4af89630b2e176c2e386230a0a08fc24f8677110130ce2ed86b10eed308e3a4888f1a7203a42ed85c705fe23825ffca6517fd2f66014811300ca2d761258d3096b71ed43e9806895cb04fc305c3570c152b0677489e9941a0da2437c70706aa0d5c5e4802b1c751106437844e887b110421e8a0f1792257a3efc05112762f8448946c58cae194422d8d7885a71b14144c1cb13b9067e009839b0511061632086a51865045627a8e48819f188c71080cf01ba1f943ef880f0fae06140ce819f022a129416980868ccb1e0433248298c821a94328460b8212182a38ec3cd184519fe131867e8d8f17a42a78b5c8d8b15cc5a280e48d470ce477d467f84b6237a072c0e50c9b072c4eb40e581ca1b0a2cec7110e46115c5b587690a41124e2798da881cb03944f444138c9a0f2438a870d09ea13dc22483b90cf60b0c00a40e5839603944c941e38772078c1df4367874222d2072c49301ca15cc0e589d50bd20d9c678841312ee08045ec886110ca219c44688c10b3916b62908101159916761998a65040233c43a483e5139e272c49181ff1a1e319426d89ad0c3e0f2c2cb859d0b5a1ddc44086931c9d104e41485d9079a13d4787436793aa17a449287550a022dec4d6867f13b21b144bb86a3024a20a462b8413194213d435883668d8b27542f482010d8d19fe65385e9124a31341008977082720a438e864d082611642244493839615cc072849319e21d242798b8f0cfe3c54606811f0d8a27ec46f467f8e92190450e8ac11df9124e5ad8977040219fc4ec86c70bc6124a363cb7b197633a44d6467f93962d6c4bb8923083a218453281ff106a217c18789cf18f624442798c4d0bc6313c5c788df0452190c560802d0e7a0d4c59383a50f0a1b1c33f4ac186be2b02551c45b0cad197e35e865e81cb0394361c1cb139103960e5899301ca072c4e98ae50bce17b455141e383c6064a154c6bd066617a42f684210552217c26d84d714f62b0c6e886fd0d852a8e2d489cb1246080408b8aa3066638e4566842306aa0d5c12988610f762044407818503392b960e58ae4989b0ccc35e8d0d08412b962d489cf1396248c100811718f62314488861f0666136c71c8acd06aa0d5c6b28b7694fb0d8453e49e98ae6130a209c749079a04741b0818b1bba0efc16182bf082606dc0dd80990b8e007217fc361031611e400e40e98e920f3469c85c70bb602541328bbb002903960e589d312ee15cc07285e3039617a44ea8c4f0bda03a44ed85a70e62273c4e589230eb6240c43482ff064600b462689ad111e237c01189eb015f1cc42d3875b120621a4191884d0f7e02bc5a140e98bd227542f685e713d21e041998cf107ce273c4e589231a6e26b473380e911c62acc4ec867515ca1bc434b8cb893d3273c4e5892313d200b439e8b2705fe26b448886ad1a422e9c23e89d893d327544e789cb12460e7c30d8d371359186e1998cb5184a33140d8886102320d5450686c10d7220e40a0c83511020af459a40e5839603942a789d50c36276c2d38731139e272c491875b11ee240c56182ff1e0600b46268141135a223c33888de8c37153c4ea861b066633c41f383e9139e272c4918d37156626b473389d913d203a435e867519b2238c39c873b19721bc230dc54f13aa273c4e5892316f634ec4d68d37005903960e58d5301ca276c2d3873107ce0fa44e789cb12461d6c56888fd0412224c68787e11686092c1298ee9141a361c305c4ed1841039667883df02aa0f343a48ce513aa03942cb8f0f1a720e840c6864b076e1c541af8a21059a02d430540e589d233c41ef83cd0e9237741f489cf1396248c30d88b9118a22ec44d8a6f0f16141c084811901ca1fd43da82290496237c07489ad1a5234e230dc4e907ce0fa46a2861d0412186c59b887b10e6355444e8909180a33642344d5594de3a7c5884ce599e20f343a483e707d20f7c4e789cb124634dc4d68e67065227a407488c511c635146aa85970b323c3c1d08777031a1a4c32583b719ca1c4c1af8ddb0cea30d433689d89aab273c4e589230c3a082459b8cd9156627626a9cd5313b6169c6148909150631826a9c9cf1396248c5bd89ad07aa1ab469d802d0e9234dc3bb89d50b2e2c4c274864105861a4435a8789121229bc71585049a771cf43c382ff122134de35683d50e92223c0a0877711be34a65898265012a2eea14ec123053919c60398670828304740a04b1f889a18e4327461b83f2186a074c869109a305c1b48371041203a20a0c36102822c7a209c1dd0825308e0c68c229a23033440c4cfd8d5a0a3a678c3e5138d)) (q (ReplayFast.packedGroup 6 0x244b58945007a0f7c1f289d7005a0d643a483bb077205e4155807f03ce04b44c48d070146153473c80ff1b9e225479282490d5a1b12051c1131286285c51780a310c220042118165112a094609a8be28147044c4088a651622066c6608bab0b2e16842d9802f0e021c141aa83570eee1ee434980a280ff0f7c4eb83e5005a1d241ac83bb02f20f9c1f48113137e0cbc12889891a0e3c943148423049a09541ab8861193e204403f819a84a326fc19783df13ae0f94016874906b20ee415583e70226250c50b8a2f032e1a3c2a68dcf134a093c5a88371040605844248d0f09521f2c412800304a20a4c33a826e8d1f0f94016874907be275c1ac83bb031a26fc1dc82ab0226250c50b8a2f0d2e218421182031a1e1b1c4258849151620f43478ddb15360dfc2ed83910eee269434982728d1f1d241dc86870d1e124438b85971e151b1e6608f0917551a5e0898b110b2e1ddc35286ab153500f6169800912d614e401e89ed1a2e210c5358ac310c633dc20d8a5d14a2225454b89be8a73341c20e89d710be21845618a6519822eac380824919c2294421389a5049e2cb44df403d822600f42a68697137e1b1c53588630a72275a363c74918662eac12486c70b8e3c4234bcc25134a373c4eb403d832e1d243aa8697137e30cc3ef886100791f7e0cb81131286285c3aa8a6514de2c446608bab0e0e0d541ab82491792129c36380350aea1ee445585ba8d2f044c1978a5d10be21845618a6514de33043838b771ab62bb229cc54d0e9230cc44789450c22373c0478696807b275c4c487491866223c4a28611011e14e401e46c78e92223c4a28a9b05fe2eec04a84968d2f2254210853983de14e454d82ff0c3703a424b45398b8e3c1a01ec421064222541308ede80130b4c01e82071a4a00b429c800907960f341f383e907be081c2aa81130c36218440088bb027605643ef8bdf1a92343c4ba87f70d8d186e2aa811314ca29bc5888cc1175610f42d4835106aa245c4c0897712ea056412a8863124e200c30d40098a720fa41ef803d040e3494016855502260b4c004869710c2200445d8e3d02761f7c5ef8d490666343c09a87f70d8e25dc4b9835917c51b1e36385a915c91a5e3a48555022629945378b1119822eac21e87e30b2e16a42d283510e021c143838777122e26041dc8bc90d260aac01a8a0d01471fac44040098a720f9c1f483df007a081c692802d0e92155408982d31bba028c430889d100222ec71e813b02b21f7c5ef816b189235241998d0f026a1fdc0048697111e079c46f80230fa1028e01e82070aaa044c1698a6514de2c440518cc1087a16940ac886310061f7c437816a9027316c2ef4009887e0024602813e8d2f15544d6835907020e1c1dc83911bb6264433b80651b0632e4664461b8aaa2f7c65b813517c625ca0efc3910702338c73a40a38a720f7c01e82071a4a00b4051892303ce247a051c03d040e3494016853907be1d246ee82d30aaa29bc21e81130c36028c05e84db0d2e223c61981e711be008c04a881304922eec5898d05031a192c0de8715044e077c510481394de1f8c532874917fe0db42cb85a506a21c043828a0d0eee0ee4440869305561fae35c87ea8d2f29bc3a48113135a0d6432583b9031a1a5c2cb87770d0e1aac45a4697840e1554283862309ce231438b87cf0d1e2f7c6ed8d188c37081c692802d07be1d246ee83e707d2186c44781e701d2237a0f3c7491866223c1ac8c790c9606340f3461b840e349401687491bba29bc2aa8113136e26b43f4835907722db4155861b0d2e26441c8838119c6053a34bc5550226094c5ae461b94de1f8c5328bff06da165c2d28cf30e021c143bb8dd50d261faa29cc03d05a6127e1038555022610741d1885f10c2218c380870706aa0d5c5618a6514de200c5a9878717922eac21e87df17be17b401a8d328697169426b862283e70e4413c834a812317b46ea403d85a6127c4ac83e5005a00f41e583cd12ae254c73982010d8e2d4430d8968807b25641f2802d06b21d241ef891312be258c1dd8179007a31d404889531ce6080436385a9033a25a4409881114d621840f9861a81231d24619818d047d00f61f2802d0e9225641ac83df077605e44ab803d12a639cc10085a9033a20444308bdc807b255c1ef895907ca00b41ac874907721d545b68ddd007a25541c88ed5013a0e04166814f0d1e1c5c29c8728807b1d244ac835907be0eec0c68ddd16da065c0bc83b90556244c4af89630d2e008c08c812f11c22d4400c82c9058a07bc01e823f012202ea34bc24f065e12a409d885f10c234d441c8a6505ae2cd41b486971ad112a6127832f07ce0fa46878a0d152a212441e82d5166a107a24fc49f05a612a41ea83cb12a62c844ad44a9893e0b4c254895b164226bc4a94b219ce62c824d7cc2304921ab432889af0c8231462ed85c7047d308e39e8c5117122e9c4b4884312aa2b0c672895889530b4c489895f12c6308c4a98e73040216a46ae885f10c22b0c4088a6514de068c1b8836b005e1c04383835506ae2ddc3c2850b0f86179c35c84a9090d308e1698c23093f0b4c4ab8c5712a6127c1e68cb4893f0b4c4ab849f196b32d44ad4ce599c21e144b686b50a7932d659389550e7a0cbc52e8cef10be25b45618cfb0f0a25a435a8ca78a7a256224fc2d312ae) (q (ReplayFast.packedGroup 6 0x272031c2d312ba044c5008bab10962a2c5a089ff0aaa141c38184e719a21434421830f17fe242445d880111920f7c49589f9196e12fc4bd80b713be34ac1f689c90fd21f843df887b10e6202c3fb8c8b027e059c031844f1a62119c6758d450462199450140b7879a02da04ec7550e92377404e88d7030a098c29e8472816f1d24145895d0a1a2d0422689ff016e14f43bb86ab199a06341dd8ce306b20e7205bc6a5172102461698009140202444ae89fd016e165c2d4897b06ca265c24f89df1a2e210c56184f0893f265c05b85a912f6165c12487550e920f3404e847388e61dda1b2c24f1d8212aa05bc555022624ac4fa89f916222004484836511322134660870106aa2ddc4e487850bda127c360899704a602da2d0c391139112ae3aa824f136234e43a4832a88e71d243528d390d5633340c6819111ae12ac38984730ca512ae35286ab199a06343a48d39077e12ac18a864a8a7b176c2e38ccc8123002404889fc8a731d245a744bf83fa31aa048c091132e2804169895d02262eac425884315862a2c1b285a912f6165c27889df079a124425f89c90eaa02741e6839106b23b5425544f18e7a127c4e444bf94020b4c4ae81131756212c4218ac315160d942d4897b07aa165c3a48d3881232804169895d02262eac425884315862a2c1b285a912f616942cb85550fc6212441e8807125627d44fc8cb701221bfc39e873913be33cc1e684910fba1a4c5e886ad136235ac16d43658aaa0d92255c74907421aac5338ccc893f2d4c3c28ce113fe1ad429e8a0281231e14048878686cb141c5a084e70dfe27fc3c38ce10abe178c6298a02807b03bc0974009807a00241698967148229144e98731144e283c49d87af06ca0e8c213c33304a638f45d788610d2a29945418aeb0fda3ba21b2c9d30e62289c507893b06ca0ccc1d1c5f113410d9671e8baf10c21a545328a8312522baa154cf17100103a677c8a9a815f1cc44218a6b1586218c47e8785083a0c8c6c78b8518c207d43f084ab0cf2167c43f403d801200f41f483e701d202bc3d78a5313ae17c44a18a17145e269444a82a381fe092c12981f3170a240c434884d1b1e249a0f9c1130d361a540ef88611b1e249c5718a6b0b3e23f463041df94ca3c5c1b581418b3e35a207fc73102262eac5668a6b040623f46308d8b1aae3022074c009007a0fa41f380af02261ebc7188555143e252c51b89db01d217c44d440e9840e0ccc71e8acd19522184431824b14ca200c05bccb7124d02be3d782d312c6257c489896b12de25642d38c61120621a42f8895502762d0c12980ae807b0024169803d093e0b4c01e87af14a602dc4d285f113ad02de65f8ac510c21af45328a8314a2028e5d58e5b170900f64b5896f0e620d3c2d3896918c223dc4818ac310d21e146708cbf0d6a25b465389548013002452082d312ce081c01e80b7005a1cf41f282a310be2b0c3c286b501462c844c240a394820f944b382070546217c5618d2107aa028c4dd40b7840e0f2c1e680b713763a4c4c283df02b23c9408689d310c6093c1ac880313420e441c08729026a15340b2403d80122904169803d130a03a4590802c81d326145208967040e1d2405b83df13a60d641dd817901d20b440ef810d15722184408819d0b2e12fa074c74906b20eec0bc83b9021a081c4dd815916a221844d088110722067476a8bc50b2e0e8416640b7930a04341038d5d10c229941b880b701d226844e989851aba2184532885f1586109c0a0836a81d3289c507893b19d2290c07f8c4c816f2614086820713763a4c5a889a113a626146ae886114ca109c1b58a430d7a2bb201ec009007a02dc1ef83e513a6079c01640b7807a002452082d312ce081c05b802d0e7a0a8c42f8ac319f634843c28a3f14861ad407489a10a7a274a074ca41040e0a8c42f8ac31a42290c6748ba6816f0b4c004896714822a3c4308a65007a1d24619820713a60d6440a8b6d15e6023c05b8371020232ec07485e9147d02de3a482d104922eec05b84be81ff19d415440e9911e157c07f80e911d900f600482d312ce26ec749803d07be0f941f483e713a600b41ac874916da0eec1dc818d03e6077e0ef89a083e70aac520815910c220e40cb8207144e24ec1278b5104e62cd416a81110d26107c24880bd0bb62bcc16388f4807b0b4c0048967137629040ac885f15863a4c01e802d0e7a33bc3c286b50147274c520815910be2b0c67d8a3f148614f459389a0807b00244e98749073e0b4c004896714820d645b6803d13420e4476a8af3017a028c0d8c54d1b9d028e1c889bb02b2217c5618e93040e32a40518bbf074609e40a0c70119c2290a051c9bb02b22184532885f1586081c5138a0f1276040c051836516ee17b462740a3958626ec7498a27141e24ec1b48249049a07cc3dc87bb14861af46708b8b0dfa1cec278869f09ae210201ec9bb148205644308a6510723a4c5138a0f1276093c0d886b90d8233145bd892906aa179c0a0400985a600244b580a3007912a6194824f108a10620b4c4eb09da060a051c0a307960f544f683e50a71028e08989bf065e028c01683cd1312341c29c8f250c522d4421183df07d20f9c124824d04aa0d441ab89a510c6275c64f8391100602f476a81691d2d028e68b83e514d6218c52e407f894e15f42dd403d85a6) (ReplayFast.packedGroup 6 0x108c41380c504de0a4a115c63f0e6211cc0c08597045511be1248e6719f2223c1e486a70ce21abc68284a311bd08ae31f83330e620dc45668843109229ac0628ac30f9623f41498b8504d21a4c36c866f165e1e0c2378d9881f317f41f483e706661cc4239860f01f216c434d8ad71a222fda07cc0f90e62127c0c0414187ca00b41f483e707be0ccc39880af08e6183c68e839312be17f44a981410b621a6c6c58ad7120623fc40c80c51062223406586b50c7e13643368269052505062398d1d0726257c2fe895307ca00b41ac83df0e62183c3bd81f30ada13641158101023215bc5d0856508ca25a42788a6515060da43ad8d57028113c627481190666218444e882b11b6108c0628b23026a14cc62087810bde140c06586350d2a35a2115c0bd06662b341b880c5109229ac3e588630455136631f8249049e33e432989570d5e1a9c22d888f079208fc47084a38ea63772115c35906660dc45918a6b00b223f47518b8512ae1a4c63c861119621d4c11f41818eb6240c47e884d11260dc41b582490e0e194c226850a81f3046408481810b3e03e45328a831aae2b04440418188e6183c0f985fd07d20f9419987310eb623dc4818a8310d220c407c868f084613ac3c080c50b0208ac3db8180893f167c07c8a650cca094c1b840f988e6183c0f983e70666218441580f90d1e108c35c80c510fe08ac41143238d362b5a07cc861105603e421141f38bfa1cc4191886115061d6c6ab859f011102be32580af1352252c50f8a3714ae0ccc4ed839319de25bc016835903e5120e5ab880d1ae50d362dd8b410be507ce35e833303e6106c5768e1c83e7044c35e867506660f7c1f383e9069a343c1ca8849111a1bb437884a3166e07ca1cac9b519810d361018d8f00ca218c401882d1a36058a0f9c4730c1e0ccc33a86bd02260f9c1f481f30496094c1278d0f0fc221d47748a0d124e13b44218849153a223431d839483e70dc453281f2815f192c239860f0e6202bc48d8999133a269c35e834d022610446708911121221a44268a831e2e106c20e8d170573362c2cf832703ea0ae2208c6bd0e620f941f383e908220cdc68787e9116e120c63982b9170a16c447b80ed158615442f98cd8857331cc19b87e110660cbc6c9887f11ee240c31d8683109a0ae41aa8cc08907044c2cf849f190110461f483e702261af439884f1090616c434d80ed1e2e1d742a8890909b2104466c44f187d20f9c07f811309e2080c211886110c62a0c3328f171006355c0008ca90052167c3de85510ff2058a278c3e907ce03fc35e87311a1e1fa4445849f01121a546ab88ff111a137626e86ee893f044c2cf875b120623f4426889319822da4221c03514190d364aa81df8726264a064c84d1b1e33046b38baa815f1cc4325849f072603244a38a33143625b408982a3015e2b1465f8bab0d7221841298a831b16077a151c33307ce0fa415140c98c96127c1c980c8852f0afc1a641f39056236c14c86f100ca1eca064c731066619d414b81f301910a5e6978ac71a9d07ce19986750d7a371434d87310bda0fa41f3829708e6183c0f9843f088613c446388cf10d2363c3d9429780aa013c0298663052d07ce39885ed07d20f9c19986750d7a07cc6e240cd866626cc48f89b703e5032619986750d7a371434d86950e6217b4489895f12c61a3c4308865150622343ad86f10b3e022444080cd019219e453c42ff85fe1d4400e449f93b20ccc33a86bd1246273c4e58ac51b8a0f9c1f481f3139e248c4e585fd12ee1af433a83330e6211cc4ac857104321a3c42f886110ca2b0c541888d19b2127c3ad468f8666371434d86950bfa11cc30784230646033406286f111c6236c46c883111020a6433cc2531dd20424332ca831aae077a325cd1d08e507ce07f8253049607ca30dcab90c272a14550432386660c8c65f842307d220622fec73118f6240c55045ed866633b22d9c5710e5113c621f84430cb912fe2b68dce8957167c3ad449f8de2178c2cb8d6e89231a7456a44738ef6140420a800888cf080c3f0405180a23bca210c4fb02921512208cb6f0be50dee6a18c0286cb0cdc26d8be7084106165378c02816f009420f409d8eea1d2465940918b8e17f2031c8930a0d002600482d312ba28044fe80630aaa1b7c502406380c602441698009140202744ef83eb07da02dc4cb895d13fa277c4e483df0aaa044c68b884310962b0c4038a8b06f6061205bc9df06a627f44ae8555022624ac4fc80b712f631740fe8aa910962a2c5ec40b78492093c4d886ad06ca319429e409d94020f7c4ae89fd013a25ec20885a903fa15540898b11132e22ec30e85e9016d10463a48249125a093c4d886ad079634e4362865706c2114c409409d8e920f7c1e68ddd082202744cb4411925a093c1b289b10a7a223c30d423195162d02031c09107be0b4c0048a0113fa25742aa811300c616a44bd8bab1086212c56188070462265c04e89c906f70e445e289df06a61cf42f887290822280c37086bd19b236fc2f1861313fe2aa40b28ec700be04d446b8ba506f60e02208c63f15b21042118c2d3001227f450080630b5225ec2cb80910eaa0cac1e683a107be1d2424886ab199a06341dd83591391018e004809105a627f44ae81131756212c5458063132e06165a080b793fe08ec4e4409d879a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4450e44eb8b3e13ac5fd469f94ca19e2057c359015e0e020a5c4f304162b2c6f2814b0292160c2c68e4b1c8a11146e689fa8b5b0f9465f8ba710c2092454185ad19f11a5e01880088d1f21a44268d8f1a1e19e64948ee902062fb2057ce75015d16ee2dd851a8ce304a40e0466f9a5a210a331c9a514a20e445f445ed882617b232fc121025200822f6c88f0b9a2b6c2ddc5191c8a048422245498e92301a13dc27b07090126024844487431dec20a83a1099e2d142dd83a10cbe15244c9841500621dec1698bd5082a00c43bd82d3099e276c2f6830b0d2627645c28a8d0a4d197e1d080310ef610541698bd50cbd07c642681f08cbf0e8432f854913b5197e1d0865f0a92264a32fc3a10b761524018877b082a0b4c35e83330cea37142f685fc8c971c343a887530c6b28e428c45ef95863c0a2f6c9231396273c39885970b9a1d6c63e89768b770e84018800d0a92274a2d6c69317091526018877b082a2f6c16944cf8ae2128601882d2874317b45cb8415051617b4267896f182200c40068967074217542e1823f08e71a9476d43a1806200344b38b2912d615244b685ad0402254c1d0886114ca2e7c6fb84a108e50e866b88cbf12b60f7c1ac8749074116b61998b9f08ae09242d64549806200344b383330cea1af45be895b06b21d242a488e310d232fc21183df0402254c1d0c3cd07420c442dd45498bfa1bb2267c5ed099e1d542a444cf806200344b385ef0c6a0c2c26785268c6b00c40068967066617bc4b686750d7a37142fec693061517be398896312be244c2cb85cd0eb631f44a945ed806200342b389668b773be411f45b3824204a4470459d8bae16062e282fe8adf00c400645658b2e2d02299c0fd192114be00a801f1a95140e1e683cb12e9138627484e086cb08241b240b7809e02da0cfc263033d13c62a78c12819f0c0406744e18df21ff2051c55f0145136675f880489471c6432f40b7817e02da24fc3c9186111f64478adc83cf0f340f344738ace1672200c359080109f61ad827c88df0f54619405580aa2fe2233c35916d910ee2b48b8e85ff0f2417f438b87161bda208c35909c10e563d08a0884af1d2412b437b8e020daa1a6c10906730d5c1b5419383263aaa15cc17907750376426881701ba0dac0cd802f14190a8e34986ec84ef07ec087816484df0ce405d413d86aa04f2115c32f17663a8a0b0c6ff06f50036115816108e600340efc4bf13b505861378161001a077c3bd89d90c7e3b345c28903109a33045d58707049233e4151855113aa2ed464a827719390a8e32886530d2611345c28b59179105862398bd504de0034239860f0ada373c0b0426f801a192c1cd839112b105864ed89cf1246272c0b0422b97aa11ca0f9c7a916950326064898683bf11cc25f800c82c31044398816119c206064828d1682c3044c39886bd19c22444484886915063c5c20d82b9083905060fa8466827b283449380f9180100362398bd5001903fe3528d1e8193174c29c40af86b20dfc61d83b70ea222446ed408987261c9a006c0af001a26a406480890c7e044c1998cbf019a21841248a6514de194c660844d15da2c0c35a8c95149903e60fa8d7a819b32fc57c8baa8113032400689a9015e0fa40898a37143e252c044886110c629944018cc117560e541aa835704a6343c3da820300ca35843fa81630aa204fa044c94b146e287c044847307be1dec1f2802d13b625345d0856d08ca0fa41f381130c1e363c55c87e9116e22bc06680a314990336451889909d2154429484a70bde0d32064c00d12de11cc5ed89da811321a4064400d8e6202bc239877b082a00340aa8089123626644ce811301f218fc68e8181073a16c42cf80cd1aae2e14440869319f20924494884314d62b0c43187850dba106a066c903019a213468b802c81f3044c4ce899912361cc43bd83e507ce0fa401689930c7e06042d8859f019a2e146c9869308fa03fa066c63f0226240c47e884d112633045d587070492194c2268b031792268c2a680a38aca016c5da4089801a1cc40578333011213142658d2f12222434426888d0dde18fc34988a10ca1022600680af08e6022465f886114ca2a0c051408982aa105468e839d0e62044c31f81810b3e16c41f2802d07d20f9c1ef861b06661dec1ac80f91132240c7518d57170a0334349864f19f21134124826504ba2c0c5d58acd109621245358203100e1f2c4318d851b3e058463c82931646331c02984470112052450940f98c7e0f9401683e907ce0f7c398861b10d221346c78cc117560d541ab8249049e094c67c8653096e03e4353813d111e0f2477c87f1002a10ea09ec91712fa249a07cc9b3123e0a8a006c473001a258c2d980c58726273a006c473001a25540ef85b2801b02bc00683330e62106c42f886110c62b0c541882d0f0a2e1435a86930db218fc6af8cf8801b11cc006891317b6248a006c3e5005a0fa41f383df06661cc4057865908e6183c3bd814112b2272c2b885fd12ee086431f8ab313aa11bc06285b10d36060456b81190212003440c40c589d2196431f80f907d20ccc239860f03e608ac08c8109001a167c281826f10c2227441588db0846031414982690cda19bc35a8465019614bc34a87c5027909be5328a8306d2355c6b4400d87ce1cc43ad863512060d544348831001a) (ReplayFast.packedGroup 6 0x44c48188fd109a224c66083e51605137607685b1022613720e9c1c903a6382a275c0ed0b62044c101833709bb32a4211866510c112966ab811301da13ac2d884a48987131c72a8a2a8957355c1f484a595c6364c6c644118b1e2ba204fc5b1013d02861818487171a1f7444381051072236c050413f86060c2434e890311fe20fc44682d905ae1bbc01784a5010a1f6444480a0820b0b6416b802f01090286050830909b9027e350876080cb002404f841100ca0fc4082813f182911e64df89bd1e3a17ea221c7a50bf510466b08bbd1b1d0fa62d88af4827f04fc3e0885a87cf1cd425543e588862eaa1decd2f0e6228da1b3c75108f10bfe762809905fd0b961a98e1315110a9644788d2853f052c115c11904aa0dc20a5c7b9141a09341b440ff822e0dc206ec017001e2382051c553157500261d0815501ba157c07f84f3197a002430b8da90baa170c2ec87691db62172004c0dd01fe13cc2af84570a3a040430b85970146373c1d0800913b61ecc78b890310c221341b58a8906e20d4401682490d822c6432b8eff0e16190c25d897706e607ec49a40ff814608ac018800d0f410376051814b01fe2fc458d80dd08ae2e7c597829b0ed239c427b8df681bb052c07f80a30ace03741d089db13aa1cc414f89d7040e154c2f48457173e2b4433f859714490a7e051814b01fe159c06e8b1b17e23b345c28903109a115c5cf8527053e18ac72f414b8146002423680ff0ace052c1228457181e11dc03c83bd12160c2a0a5c0ff0ace11b406e83a10296275c10389db13aa154c2f484570f6611dc48084d51a99052e07f856708da028c22b8c0f08ee115c2b387230e5218ac14f8af71bed03fe3bd80dd167a00344e940dd81460e4458d84bf0455028e07f83a102aa028c20a8c6681470f9c07f84f30ace037405183a102aa1dec65e8617029636a42ea85c30bb21da43b28e0d10ba0a9450e40ff87ce159c1d08155082a30441f380dd01460fa417289a513460d9c3a4835908ae18fc5978aaf0d5603fa1b3c3a10dee00b2172c3e707d22fc4051856700120b9422b8b2f0ed21aac3568df70a4213d40808c2506cd0b961f483e7014600241d0815507be0f94016874908ae2e7c1728b2e87d30f9c1d0815508da071e2b381c687cf037411542458ada172c38c8dfc81bb2f54051c77b01ba028c20a8ef48147028c018800d148a0e8406e8155082a04f2051c0a3082a03743bd8ef4814703741d08155082a028c09ec4f30abe338c65e84570c2e09141ce851d0c4e18ac210847f007204aa051c0dd0ef600c400689a1027a290c2d6802d01462aca09ec031001a283c49d8a270c1e1cc41d0875d066619d435e8903122237146308d5719b21a6c2bb813c81bb10543bd80dd0456159c26141c788ae11ec23b80db00fa00ec01c8dc881bb0e840aa841518b20f9c4d483a102aa0374199856d0012115c5e781c708da2e7c597824907d23c9420d898d10c2385c5d643e7874203742b6803100120f9c22b8b2f07d2104420d841d03f61ecc481833312e621342e685268823115c59786930c7e2e7c398885f10c22b0c54187850ec21ad42cb8d9b0cd637dc29084f7008a111a1f4cb9f08ae0e840aa83df07ca00b41ac868705ca192c4b087530b92173442e42e586b21a1c1dd83b91cea08dc172841105990f9e06e856d074205542368457179e071e23d847701b601f431581c6827b1a7c2dc40dd806204f400683a1144e283c30789d30e6224ec4d0875d120624445c28d5718c23a8c349869b13761a7c4c285b90aea15dc6148cd90f060f9452186b5005a33e45978cb1188e366c13282ff0889002600480dd0ace1c8c151c76b0eda0c2a06ec0dd04571dec20a869683e31a2c0868c7e83bf2be460b413d8ef6291437a800c80131dec06e84150f5e00c45f8800881bb2f5409e81df01b904f639887810f6623dc56180dd097e04f41158ce1135a1cec4ec413d80621cc43c087b311ee2b0c6978903109a21a406e84bf07420f9c49189cb0bda26b413089e716321c443208df70b7a341206ec781082a03744d481f10b9a37dc1858711163204f417683d8827b17346fb871508ae2eb4080894d0792270c61283df027907c61998457074210541ee898d0e762ae47928a5710ca092435e8675111a0a8c32b413d88ae15b42e68bad1bee192c09481ab02421c441e08d4b046e2c6206ec78108ae00c42b687310f6623dc4818ac31a5e07c409e83e501ba00b209ec731045633844c8873b134d03761cf856d0f020e8422b87b3120600c439888f7158634bc0f889991236205c426886907d20f9c2f68991079225cc0fd810d08460dc41b5833706ae04f468787e1005e03744058e588bdb1054168832f07ba108c2e680f91bee24a43888249163107c643483a103e232fc6b88ab907be00b43db868f009a247c2f689168f6f24c44be85ed13651ece5c288eb18c107c620a82d11d46093c1ee890303e22eb23c0c031001a2914018800d0c1e1e044d087a1897e274a3c0c731141e289c49d803107421d744818911170a3a8c6308d570d3626ec34f89850b720f242bb8d2300591a7e6ab8ab9172a218434f88808ebb21a43478cbe8e77115c5cf82ed165d1bde1f286f68a2b14545c847198e1a1d143a386348df31a9447a46f7955a342a36fc10d16a11b7655e85948d83)) (q (ReplayFast.packedGroup 6 0x325c2ff84790c4e084405085cf16561534592863709661b3c11140a196be1e7c64b840b0422268c2e78b2b049e2c944bc84b30ada017c23f409380ca018400483df168e024c01683e11a2e27544e789cb1246212c5af880713ae081c003409380ca018400483df168e1e7c3cc87f3022627545af860113ae04fc1e683cb12ee26b42d48b1110c20562048c79f03f6081c0498d07149202441e68f210ee631c454d409396be0322030c54d1671001e089816b02ca15dc01880611a2e0d4c5b98843109618a40638a8b0fc21fa402880d51aee20cc00384ed05761a0454e4061801221641f8813b00c2215c0e1886080cb044c037850102aa0194387874f0e9a1d2c0508d7307c20f8c68b8353093a276c42588071516024c5268b411606165c0768207014a294a076c55109d201bc51b894b02260f7c6f08165026a0e041c889a91ac211043f0409380de002407682070aaa024a076ca53026e36d2049c06f00ca02844ed870f034901960328351022601bc1ef850102aa33044ed884b06b22a2c049820701da294c5a08597014b102c656409380ca01bc4ed835b06ba239c1ac89f102260f7c25283511982212c403857714d6218c55480a5066638f404940a587c201bc0118a3702260dd45b9406580de0194103809280cb044c03283df00de129401884e90cfe276c50f894b034a029412883011952108c4308a6514de0d346608b03094e0d5471d425180de287c51b894b001221641f8813b066e215c4308ca90387283470d40a580de024e6d58a5280cb0f7c03780ed040e276c2528113034a27c4052809300ca263440085a9162102960378a1f1296044c05283011952108c430886314ca200c1a68cc102ca0d5469941a5822601bc1ef8d1716e6212c1998807135209440b24093840e01bc4ed8a37129a252c1ef8009073e0194400880314ca29bc4318cc10846056409d870706420ccc4e18859179226a41e48ddf18ea18440e1844d00da14dc1dc83bb090628440d2809280cb01bc4ed8009146e252c08983df0aee059442c8135066e01947718380894b15542a880ec81ab081c42588c11516201c421811300120ccc06a448789b6188a166c2cd0ee911f61c88e8285fb1e6417e838686371e5c3ba8c851e3e1dcc3428210861b1a3418b86d28423126c108413f9e3e04fa17ec31b0506090600d82410e2e162c27f42cd96be3c7c64285de84230074297413f8ee61a1468240ed949a110c52940918c02024206ac7e511661f8c0b58d410bea18843e8802b0a121bfc38180d481d316a40ce40a18e861d3c4f8406f801203a44a78a3b14461374166800901d227cc03787510ea603843978e3114aa28ec4a784bf09be26ac29d861b138a263c35784530ba101be00480e907be27cc7188a55022600c451189511476253c0aa806f0a4613a42a8867f13ba0d6427580ed027e165c2cf85b10b6a0bf44c782110142271463c8611079211f40558ef91a121834070838109c618cc390862e81430c04050406f81d200241ef89f31c6229540898a2312a228ec4a78a4f0aba0b341ac84bf135614ec34489c503f6263c44783c918f2184477c8ddd01c201bc46642cd80122774074cdab01d21d3c7188113145e285c4a189ed15120f841f1848681d336ac07484e90aa200c47188113145e285c4a1867f059a1cdc1f08d1714d6218c47e84a4859b36ac2ba803101d213a42a881130cfe38c44a18a17128a28bc29183df13da0d6409f80ed05fa16d44c482cd134a14ec4df8c790c220f240558ef91536181c331879c859b0d640aa8391061a2f144dc879d1cea07a450c83bb0c0e0f2424c82cc8a5707942c78606861b0d640aa8391178a26e409a8e75061a28641dd8989079230d2074cdab1c6228bc50b894301d213761f083e31a2e121e53588fd0bd903a66d585751c62250c50b8a2f02260f7c0168359090e153426e852b0a7626fc3448d07079231e407446898666108c566866190c2094c54183e90cc914ae6e789a489bb36ac71884870a9a15d40168a49128628bc1ef84dd134a225429584530a7626fc35784550c9e195c321824900423c940a489890792307a29dc69d0a7513761ac8391190e137229dc11300122d4434481f50406390226ec35907223b545e2838106fa01bc0a48020890f36ac0168e31149203b42cb85b51312121c26e8661153513766d58e3101da16d44c48575005a0d6452483df0cc61e7426e868e8127024c1c887c70a6e12cc4fb44dd9b5638c44a18a17145e13ac2ba83df00120cbc34e84dd03ea21641818689134a0e441c0853b0e51121e6d58e3101da16d44c485b10b3e250c50b8a2f09d615d401683df001219dc63c8881090e21fc23c86c70fba0cbc34e884909ba20f40a083030209198e6d58e3101da16d44c48575005a0d641ef848f0cc61a3e4df888f0792377422a80208cc736ac7188943142e28bc275857507be0024197869d09ba07d442c82fd06061b4c34486590cc51a26127827310762eaa21fc031087e389421e44ab8aa2148c49f87ff17dd04fe076859f09d612aa050c69d027e355c050467f83ae074a255c00910b212ac5358d168c4f1a343448533943214cc4c1440b8722278a056c0ad0722102c75e8aaa8bf73c5c43045ed87ce12ae43188fd095516b647e8d928aef072475045759b56149e71889d687cb) (ReplayFast.packedGroup 6 0x9b203fc0011a2e29ac4318a8f128628bc50b884b1516210c1878113065e10640fa820319ae01fa05bc3cd080a0d6418d4051880a014203fc353016e0e941d382ad0fca203c456816900fe308205bc73f0e820582052c00712ee044c0008dab016e165c65e8e7b1622218405240b79b56000429c80a1198229ac43180a5951e275a050c353138d024e0008de7005900d60ee840e800f0004003894b143e044c6d58a53040e15544ed841d1bce2184431802d14ca29bc5888803105a0d345d58cc10b4a2f840b580290e0e0d5409a85090f8626e4439839113520ccc1488d46800f15d46d58e310226285c5178943000e21845328a6f15062eac66083e90e0e19941298035134a06c45e440079c62250c5178a17000232fc20e841b134a07d41938391000e03e41f28ce31491024639b82e480df10141bf4065950e1d62003c3e907ce364a000c091032e0024037800114b610540508093000e01941cf86ad07ad01960038009000202444ee810f014201bc52d89f3079627140fd8b510be226aa003c00100120284048810f000e1544274806f14b62d1c1ef87750b2e36bc610889906a20d4c40b89f305720192050c091001201bc09b85a9021e07ec003855109d200240008a231476253c0188daf0c162c4461088a50cfe226443088bb06a617944268817019e108a049c091021e0024003855109d201bc0008a5b168e0f7c3b885971b5e2c4461089dd113220041a88353109a09dc4f98bab026a0a3c1c089c50722093c4d54091800200244c780070aa213a4291806f14b62d1c51d83df02aa0244049876b026e081c01881130cfe277405089f307c20d4c5b98c191bc2031c19987d081433774233835903ce053c1c383b90d0e376a049c0010012263c04880070aa213a40378a5b07be044c04983cd07aa1dbc4e28009000227cc4ee835300de14040aa8629040e32b425f8a5481272d1c3ba8f1f0b2e171c61080e106a20d4c34389f28123001c2a884e9001201bc0008a5b168e28ec4a78091026e081c01881130cfe01843bb8597162230844308353027638f4180885881232d1c3b98771079a165c4f9811300570d4c6104007801201bc01581370aaa000452d811301221dac5a383df000e29945888d17198227cc1a88687188a3be418880e0812300040048113005601bc52d8b47026e155404987770b2e0242049c00900de00ac09b8555040e000452d811300c2263c2d480919622001a032c1fb021e0672015c001001201bc52d8b47022600ac2aa800714ca2c4468b85970b5227cc3ba83cd131d001e2aa8207001200045118a3b129e21844008e3d0602001a030c3cd07aa27cc4e2832f16e500ae000800917a500061ef80090a020554018811300ca2d1c3cf87f30f321ad42f180010a4613a42a884ab03a610fc01582071a020184028802d07c2345c1a98843109629ac6108de111362a2c43185970b4a166429484c3164a1a4c09d85510fd2372c57180551aee18f47544061800200241ef8065168e1e7c3cc85e30062044c0158d010272081c0aa85010aa213a421f81d309561fcc4e78093012200b41f08d1706a6212c4248c211bc22aa47698a8b107a165c2d2897716062c941ea869300c226b2049c775190a04fa048c00100120f7c0328b470f3e1e642f1802b0aa213a43f980a10d0a024404940a180122d1c3cc85e30aa213a43b983cd012722944bb4091962614e2015c0010aa213a4291800907be01945a3811300de14040aa802b00a200b41a98c210b2e11f465640518f3e1e643f9835900a20c6c73a81e9079628640a7801b1869018620a82d107ae065c05b806105b20ac471d4061818e0ca43e840518f3e1e643f9835913722b7c18d839104820f2c17e8c350cd214ca015c00907be01945a3879f0f32275c64b802b072a3412015c7f30f3e1a143b88625167100061ef806500de14040aa8093012200b41f083e3017e07ec1038417000229244c385d301490006103820303f6345c424883d10962a2c4038843061e1fcc0048b470f3e1e645af86010c0a250c5178d07014205041ea880b08f203240308945145e250c1a9811300022a6c34280ed0ee2059c2cb860b18421434645802b0562327a000c49d01aa176c0b38b2500a21a4c000841f05b502fe048802d1a2e212c4608a8b100e0f8c1f0809307be01942808155017e155421e81130aaa2fbc6a48006817f00b468b884b100e1fcc0048b470f3e1e6420a80bf1492325c2ff8061128228ac3cf811302ca03b446a81a5137a173c3588b24834b1e7c168839511aa1a143b987710ba60f5a05fc06100122d1c3f98b5f0f3e1e6430080a1128a28bc302802d1a2e212441e884b0f9a201c089816502d603b454d81a508f20f5435889890ee2165c30581a3017e01420d2ca2f0f3e105416880c9065e03541eb40ed8d0a1b343b880bb0b2e02f4305805081ab065c24e85db016e2d9c59240a18f3e3c843b986851535024600483df022601945a3809301221e7c1ac831b0f32178c050855501aa140c2d48b111176187206ac0a10aaa01941ef8009168e1e7c049835906360f3404887990bc6044c5a886290e0e22942f88972814300241ef8065168e1e7c20a85010226024c04880a106b20c6c1e58479065e2b34064c24f0be22692050c79f06b20c6c1e583cd0f321fcc0aa860f16be))) (q (q (ReplayFast.packedGroup 6 0x44408183e107c6059c0cdcb1d11d61d6209fc0070ace001c049813f04c2372209fc007027e1d3c03f809302aa36ac13089e70336030c42e8b9d155e0d84095419b84c218fc2368457181e195c23b8079121504fe0038567027d06262e28ee4827f001c049888f0e9e09844f38821018604fc0ae871509ea08420aec51d06f2146a09fc12111bd01fe003809305a2055465e87a500fe00b44eb8207027e272c49189cf12ee276c043c0c7021a021a0a6c20706d629ac43189231a7e272c4e780d913b504fe279855b04c2279c061813f10aa171430086dd00c1030e3538c6480ff05540038093018632f43d2855b09e609844f38df7163237242f08ae10e261bcc030858901de01fc204814c80ff1d3c03f86e2818713cc2ad820b111e16ec2eb858102ba11142238b08815b0984410844b152501fe38b83c10cce0afc3694007800229140618161000204040aa8093134239cc088810300fe0f7c1c88985000e00b4507893b05a202b203fc155000226841c88093130a001c0168a0f12760b4403f80ad818e081c0c4407f8ef600044d0807f040e2bbc2f8407f800200b40cd8a3f0e6e26144d08a0f1276289c3bd809302aa0f841f181a315de059c6ab8b1d0eb2165c2d5859b0d262b8c13086510cae02f438587110e261904056807f08a608420d1c001074502b60568af28337000411d89a0800f1d3c1ac84051daa060c44783c91d6a3be41838ddd11da025412f83411706001c65184b71241030e0008a451342283c49d8a2701260b440aa81610722030c51f819b040e154c0a3802d1372060c09a898502ca16bc154419b800226841c8818993c629020c1c74f06b210144dc83c90911051e0a380c68187024c00089a1141e24ec51382d10816290410380c3072200b41ac84051daa26e46438bc506fa052475788ec8187031c1f180d8805f0c04086884d102e0dc41b58b07194a0d5401780c3039e249a014c10d010e21a40148c1d0845058e193833710b1021e54483e301da2dcc53585b70b4616b2014c10d10d221343e7881708460dc41b58163064e0cdc1aa83570052216461381cf0fae06740cd85b7010d059e1a9803111ee240c1878869109a108c1b483370fc2249c405822f045a2a741d484ef030505662a98164828f0f841f183530e6e00c454480ed16e6210c5358337061e23f40538d570eb220dc63984ef0afa02441d482330575036654480ed16e629ac2d5859b0b59031e1a98737083a217c430830f14ca0e941d38a89171208b407381110f6102fe06c826f0541024e06380930f3e1e940d18973132226a405f89a48127059c04980c70312068c0a389a90e8610540ac8a290b96170c68f86a50ee629cc1eb87f30f321a3430381e51431051e0d181471321068e0b386e50125062671681678002024c4d0847d018e00044c289bb0ef629140b38aef017f16bc05f416780020e8c04940ed963a2a34544409381da024a0b0c00113a5024e063809302c2059c4ed418589761aca0b3c5af017e26b20b0c98d12fa245c4c080cd12e904fe3858aa6818f0004063813f08fa26842ec81598e861e7c3b88001134228a43528e191a3d04fe09f8001018e264437289ba827f04fc4d48147923626644ce8dab019a269209fc0c70dca04fa0a0c5d70b8a2a6a09fc001148a031c0008a0f1276289c3bd85f1019a2bba07cc2d7060603e209cc8810e6a2baa064ca0d0191033634e832f02b22ebc43087010e6a2994541836b02220332063c0c701db00044e980d58ace2ce2063c0c70125033634c87590ec21c042d580cc818f276c4d689cf1246272c10380c713aa154c0ac869d065e218456b8baf195229942d5859b0e021ccc066c88101930dac081814a818f276c00089d30c2e165c05fc159028e2182049c77b0002274c78c8e1f13ad01fe301818880db1e3432a4069837e034c0dd406189f218042a2400780da097c0254001800e0024000807f14aa081c2aa841d10c201844d581131c6212a40498b1114b627143a483cb0b2e34e2030c009000e01fc52a8555040e000420e8863100621845328a2312a2253c14580bf14b62d1c063898f0226024c6608bab069a2f840b5806106aa00a44ee81350f6a0e4423384010fa602ec05e8068818f15541038001083a219c460834b10c6200c4308a6f1022043c2d481a302d60d94286802500d211043e940bf8012001c7188a5480ff001c004860f00fe002400384bf13b901fe4d5807f026e2f3a03fc113000e00245118a3b129e000465f86610199001e0048007021e07ec000850102aa36ac06380c91cf601fc05f8b4700a207ec04940bf8002293405f8a52819f165c01540c9800e03242af85a90aaa043c0fd80cf10c2219c5378cff09ce30da067c1fb00021072064cdab000e043c0fd8009142e28bc4a180c9134a1a2409b8cbc819308ec063cdab000e043c0fd8001018e39ec4eb85a9083a2c4443040c79b56149c43589da817f13c45388a8e814b17ec20e407f8b6a107403f818510c101fe309841c800f001c3cf81130012001c5a380010a0205540528bcf00fe25f448b89891a0e1554547809310c2218c433840500a2299440188c10f320b341a68bab02d6178c2818255049a39442548b5a80ff2f3c0528009000e2d1c3aa8001016e00b468b8a6b10c62a3c03f89bf07aa11bc3b987750b8e) (ReplayFast.packedGroup 6 0x262a138c101048204944c585af01d909064b68cdb04ed056600989ef0202056452b8737151229ac47e85fd0eb105662b381278f5637644ec411f909a2a22037ceed051d01b61e987ab05721dd2009c9d900da270408f8a5700de25b40808a331436251c0668a03071a2cfc09a80ef00260f144c5812b03fa16bc0238f17022220040ac8a4a80270e3459f80ef1b420fcc1ac801311a604a40238bb10222376c73a8ba880270e3459f80ef07e6004c5e2812b187602bc2ac8294823f01bc4b6806d1382040404e8a03040e2d44147406f80da270403789d8813b1d241e387ab0ee901be093811f11a604944c581010c1e02744d3838f00dd0276196824f06e229ac43188fd0482295c54087ab027a280a037c35f006209c40378da105a501b6180809d060e04ac2b588d306be252412e806d0c86192c38b409d8602262c168839f0202049c023896d062a295c1e5809d064b1eac50180090f3e296218ac1fd0b5e04445258553062a0c6e78b880113b205941f98359071a35b218ac31514050c1e180898b0202047c4b683071406152452b85af062b0a3c78b886115710c1e07789d907e60e3464d43018252048415242fd91a60a546ee42e5901204fc15f81a705ed0b661a983a8859b27ac55842cb851629fc13b42c98076038a15cc7790d560ac63a3874514610ab65258a51199607f42d481c39126070a036c4f50a2601b2154c0950ce10a9e3d38798852b1d4c3a88a3085231eac3d4823b05a50a3e004802914b109de014896c84df1cc463085ef11ed01b638884f700da1122136c88f079210141ac8c790d7e3be4516410382060ce204fc699013e0f9c440425180620d4c39e8a9c848b093c196836f10760b6a120c5af026508ee3a18b6482a303bc0a8423988b2114451a42338936007c00a801d088a112428c4229822a0842111c71b11362b0c296420b8c1e1dec2b381b4840715845db8715179907ee0fd87110c8226546fb41fb88ae2dac58c86a5008a265429041e78d5e1a9c66641dd849e0a520ebc7a90f3e06d20e9c60f0f5e2fc40da41d199fa26c20e7c5670ada3a620e1c8bd014505b61698e8302da2ce20dac697140d06c607883ba835707f43c841a5866a0c9457141a3911e255a0bdc5e90a61059e77c87f082c30fb41d381d10f0d04fe1e48809057e0fd209ec201084503d616483b881cb0024523800112e103661d68315059501165f8813d01b200c402280f5023e049446b825d07ba1ea43cf80e5199d03d608080d9049204f41b88a6b11fa0114496856705461ca4502839d0f66281c07a81b502560f741ed80f105c6286207ac0451bee0c2c07a844905da04ac11b83d90356286209ec25b008a235c09080d9027a09841ee413d81b2011446b80f51bee145c3b6872281b3036412d8239046e190c00d8b1b16d61a4c09e8161027e1a944cf416182020924502837114d623f46fb870d09ea2e144788a0713be282c0f18125073904f606c864316d61a4c08082490b2e04f4502814d854e0dc209ec13f0ed2053206cc13d008a0404124826711ae03d41b8884d0ace37dc0b08a05048a036209ec45716360114080826104ba235c07780f5023e03cc1ce8567038e37dc391859702ce11b409e84210b0605ec5b5870b0c8233342ea8a050f5e03b43c98c1f13bd05ee35786a70039059e31f8b2f0e2e1abc35385870039036606c8b39140d0586080824906e229ac47e804504c2096c4d888d70d3a04845c2876112f6281c2d78e2f140105363ba87731e3e170c3528ccc828f03c4079836681b3176406c897a827f1c2c3a2874714723334355864e8223156c72540d994021dec250895d03fa23142cb80a313fe32f43bd87af0ed217542e18edb199903262b38520818f00243d589b0812710141f98a5b00122812043c79d0f4a181a017c0c904aa24a2014c0290126001c00089a10ef61e7c3568a291afa3b6c68f4029800e00a43728093000e00a43bd879f06621d0c435802f005a02846d58d0713ae021c5928d7d0b2e175442a867713aa25dc2a9810d1396248c4e7836b16e6212c19383370f9a23040bd8a6314c1021e00386ad012500be3cf874307960a3c3ba86a91e2900a623e8160800f024c168813f133a266448d89a9005200b4003897303f6021a003c13f135200bc4d18029005a246c4cc899d000e024c1688dab134a081c0a380c70202044408183e107c6159c10381970e6e246c4cc899d123a059c3ad8d570b2e166c2d58a6d0a3614841148b0e805f00a4016813f135236ac4d2802f12e616bc08680ec805f04fc0038dab134a081c4d4855b029a13cc014802d123626644ce891d01260b4406383e301b204040ae851d0e961aec50e4029827e00bc4d1814d1352246c4cc899d0ef6024c16881a312e607ec0868029118a240c6d589a50aa616bc78b87610c4621843738e3c805307ec43480290839068e2028359111e0f2463c86bf1df2230c22a8d1e82c70d6444783c918f216ec2eb8372805f04fc4d4874f029a101422189a5040e001c27989830ab60d641cf891b133226743bd80930d82190c0d18973021a16bc0528f1710c222ec71e802f02c6240c0eb87610dce187a0d1c3c90d7e057409488c2829b264c09fc0070dca01fe003809305a201fc09f802d014236ac4e58923139e276c4eb8df313aa081c0a680c7021a)) (q (ReplayFast.packedGroup 6 0x345400941739b6e004a0accdad0025055e6588012823f33e400940dd914e004a066c89f002503265cf8012816709fc00940b18d92004a054c2790025028e32c88e880f71964143406f8cb20a0a02ec66d0025016e335801280b3196436840578cb21b5a026c63f0025006632c846c802f1964142400f83520eda003c9250032003c00b8057009a001c02c8057124a1eac3e44059924a015c0038059122a1eac40d4059924a016402d805700de006400b800f11da0e341c283df07061c4c39e803100ba047a02bc019001e005c46b8009000e00640078017119a235c4928057072602a405980b10032037400080d515e5015e7418006809b23341ff838d1d7d001e037894d000e24b401880a312821cdc492805d00b6015c00c800f00b2005c02687130e2a01ec1c283df07fe254406480cd11da0d3c4a2817501ba047e0c087850d6a19cc67b8012819b24b4492805900b60e141ff895107be01bc39b8019001e005c775802116a62424541875b0b2e340a064c92d124a016402d838507fe25441ef806f0e6e02cc05880a90032003c00b810101922bcc775802116a6047c48840c98202015c0078059002e14046ff812f02ea251203dc38d12490136003892d124a0e3475a40078032003c00b8009119a01ec06e894d000e006406e804d128a02a405980b100022bcc004800f002e38bc466404d80de3bbc4988937009a056203dc94d00de249402d8019001e016400b8009119a0e4c1c283df00f6008406680c91205033605980b10152015c00c800f00b2005c60d822111a205cc57940c980ae0164434884d083a278454440a3929a249402e805b0032003c00b80a311da032446b800101990326492805d00b60324066c2031229032600c8017001e028c476806f0062249402e805b00b2345c4218ac3071a0e0c1c2871507be0ffc2a581d512a1028e02e80590ab62b2a037c925016602c4054805b0032003c02c801716fe0d6456f8951070e0fcc00488d680ab2e546ab810714ca07fc440401380aa280c0048a59002636ac5284055802636c45284013802625b44ec83930e52004c2b9896c8027004c02a85530c8d004e50180c90026165c5198a1b128e0024147806f14b221843cf8a651506295c3b086790d361a543ad8735110101561148a430192004c2cb803103c204040668a570f4e296463088f71202226c46080a3040a07dc0ab8239149617a40bd826f00a9028e52c8a430026165c0518a4b0473157c24941e18452290c06480130b2e1eac52b8f1701da20044f789d9071a0fcc59f813502ca07f44c585d7078a078414a8c3a8453090406441278e263be208ac713142a011c10940cd821a044c06640c9822a03241c689d8822b280c0008bf11485032600980c914ae04540938a430baa170c51881cf0e4d049e08a898b03fa04340648a570026165c307855500022c4450188bb0c3a178c67a82ad14b22d1c15383ff13b104560648a57002617642e385db14860ac4518800114060f4c76b40cd948617644c540c99c62049c5214013847625b408a8a57019a38c452180c91406004c4d38397024f159c3954013822a295c009823b12da38c45218c0d08da049a0acc73714ca2a0c08185351711032608a8a57019227bc39b823b12da28cc50d8947051e01bc2138b988193004c11d896d022a295c7188a43181a11b40648a03024e0a3a064c23b12da045452b81590192262c2d7810d03fa0c6a064c26d047625b408a8a571c62290c1e28229019208e422c84b905f909b61f989d884730d7c0648ef909720a5407a8a308453045452b8013047625b47188a43078a25240df81c10312062c10d880907ee032422c890711a60b141dc87510471032611d896d022a295c7188a4300260322066c11514ae08ec4b680131c62290c606846d038e045452b823b12da03347188e331485049e14581c6819b045452b823b12da183c5198a1b128e280c3d7828f019a01bc4e0886114ca2a0c33c8d5715d61c0439b873506d627bc440810d13b21274136898a822b0c940938a430ace0452093c23b12da000450187e713b1045611d896d022a290c0008126822b004c3078c0d022a1484650851b0e2a09dc52c879f045109de0048127824e280a114cb2b0ee23adc342822884e30d4c769423b83962762110c5a7163905b61a98869109a32fc1a6836907c60b320acc16d02b225b20b6c0130aaa154c14641598a9a004c2ab8a430a9e292c671839313b105360188b39161a0b4a0a2c25f0d4502761f183e119be2c72036c3330279004e0098a43013a25b40968001140605140368a56828b004c521809d1c6225b2098c439086a0d0c1fb409d8262004c5218101013a295c2d381450a9e37fc442837a828b32f4525409d826202741408a4a813b04c43078031013a2a7c169409d828a269c3078031047605b40098a43020202741e983d113de262c4e0835309e2093c5994145969604c600982710ae62d1452180310c1e056452b85a7020204c407689ee8263269c018860f02b2295c52185a7020204c413b89c10d3a093c0a64131948600c4307815914ae262c61e8131149627641c98145044109de08e8123054909c60098a4312da09060008a030f5638c452b41598f561e7c1694013802627bc08081591406002452c827114ae1e7c16589a7066609045b981250402) (ReplayFast.packedGroup 6 0x25409f814302820b843d38c5482870f0c15882f082830f0c1078331061a3bea09fc11b13da02f452a874f01f20f0c1fc8c890d7e099401040bd823627b452080f90ade28041e18141027e050c4c4837d017a05141728430828b0b7415840bd823627b4520856f1402050c4c4813f017a047c0a1898901f2046c4f68a410ade2804158809b040636844eb4143806229042b78a01001a1cc408d89ed013626942da8c63022e1c14383814318c104fe0188a410ade28040068731023627b404d89a50d2604fc4c485b518c6045c57f87050e0e050e78b89d7120623f44648da1109a224c13483710a16092422682810cea398a09fca410ade280408d89ed01f204fc17082b0827f046c4f6814301f20dd404a8a410ade28040a0837d07860ce415f813e8287046c4f68a410ade280407c837d078631dc77c86af15350506520856f12c902f607c83c305f62f0c04a8375017904fe13282f0823704fc4b58a41023629542b78b05140104fe520811b14aa15bc0068d171086212c5358a8b11fa29a4349813f14922594671413f822613a45818b1f04a1046e08d864d12d5046e0068a4106a61cdc631898901f20004500833513ad02f607c888f012a023c010828502cd026e09f89ed06a6026c17a877b01a228041cb811b1312003458d872b148215342af82548137295408d8989001a04fc4f6873706a6318c520809b1206213454489d7021a25ac17a8a0107122b4a04dc00d0236262409f89ed01f20bd4500833f163a29a45ca81071aae1a4c130811f02820fb41f589d71b220e2405e8c691b82026c06182ce82830d4c39b8cf71222213440e8a8903320e9a09fc2f51402046c09f89d707e60d641c48141028a050c112414583b6326a0a0c2f51402046c4c4821f01a625ac08682f5140203e41e18389067e0fcc219835903de034423a81350282240c3e78afd02c9050607c800d170a1a4c637413f85ea280407c83c3067e050208dc0f905ea280419f83cf023627b409f8141872e0df4218413f81f2223c1e78331027e062c0d381450041046e07c82f514020f3c08d8141072e0cda0a0c0f904c20bd450080f9079e046c19f839708720cc418c82a08237046c4b58353035e214c5358140835f0bd450081af04b210a4143425986a6003408d896b04b229a4481884d028333040a08a4084b303e417a8a01079e0cfc15580f905ea28041e7833f0d260cc4216826105e60c4c15041af801a03e417a8a01079e0cfc0808a8914d623f4534869304b20d8c0d78c6e86c703e417a8a01079e0cfc155c397086109663498353001a1cdc07c83cf07be0e94155836305ed046e07c82f514020f3c19f800d16ea046c1ef837d13da1cdc1a98287020230fc5448259108629ac18788fd074a32345344287801a0f7c07c83cf050e0d8e04782a513ad0a1e1a98737038206dc2cb8179109e2c72034c069050e06ea17ac37912d60e6c580896a859f0b3c17a4255949213a41c7414181f2098422b865301861c4432181410cbe147a126c2c30d4e0be20f1c06f06fd03e632689bf03c6003434e89d712d61d545178a1712861c8c3948dcf12ca0e344d2832f00021ebc1278363120621a4426883f14ba305c01780f883c7153400689bf0d3a25ac4eb8031142e250c2b3855f14822924089800109d228043f380d10e622e145fe890311fa16c4426889303c62c0c1248255049a113c548886d0fde0d5c61343a38cae38347804395896a12c423f438f822e16d461043878c860c021bec3f313ad05be0bb816f03d20dee2b0815286f3002452a8085851600a2033c067010a1f643e941dd865a07721bac35f0e3d00360188a5306ea29041bc8cab001a04da1bcc37506f229040008d1312d50de650087e713ad0dd61ba80091d0e2fc21bac13717e10d8e3ac8737005a1d842bd872f0e02355c5208943142e28bc4b5802905160ccc1ce840506ea26fc0b1898913362ae457c867882c70d8c0b14375942e28bc1278a951e4a21242dc883d095a0b6a0f1cbab12d506ae00d82c1111e078a08ac5e90355001e00381148263001c09842e5800e0b9209fc007027d0dce003846a8093001c02440ad800e02b205fc007017d058e003816286df001c2974365800e16ea1b1c00708250d2e00386c48067001c0194341800e237219cc0071151076600381d8866f001c4414335800e207a198c00710110c960038dfa8637001c6a54315800e2852186c0070fa90c1e00384448603001c22542fd800e1252165c00716290b1600384968573001c22442b1800e1e6a156c00709150a96003877e852b001c3ab428f800e1cb20a1c00702850a360038ba2850f001c36a4285800e0fda141c00715e102ee00380ba85030134329427988be2d5213bc10d1c0904ae003800111da09e447381550892112c2228009119a237c4c182770bb204ac13fc5670a3909e600088ed0ace09e213ec91906d109e60038009119a000447684490896122c2228495092e147411981010b2e03b4647898311bd09de00384490896122c24a84971c0e0d8c13b88d7000223b42b3823284ef1e7c3f3426f8cb20c32057c659015d004e5f48012833f19640cf426d84fa004a120cabf002508ee56c801284531bec00942058c8a004a101c659187107de55b801283c3196437041d5992a004a0d4ccc7002505ee597801282eb)))) (q (q (q (ReplayFast.packedGroup 6 0x80c2ca41158aa6045215cc38907fa0a941a08c2e853f1aac352801c811305140988088852f261c4c7834f13190a563988e8e84f317a4251424d8b0608620c4c4f70571027e541829f013d00d63ca8799052a0a3c18e803481b70f2423180950096062412680150d5e09e45f58bc301b60a5a08ec74f079204746ee828f080e102410a849e871f2b0c1c784691b7e21dc39c82e4871f1df454e838f0759068e4ad8953034616ca1d6c67d08d221e417041b181e606c21c7cac3113617a438185290dfa196c6df42f3867e0e5c13082f30542028c08f437d827e0de60a1872286eb175c2e280e086b7296c19ac6cb15cd0a7e1a6829e82ff04fc395417d82fa05fc1b142b587c637ba0c7c40d031e1e62155c38506b601ba034c753031a01a2151c7510ea623d2146c4f5036a297a122c87105c100ae01589fd0ace07ea0e8c7b905a500ae122828d13fe00ac35689b103a214040eb85a1132e24cc4258723151613c409f428d8a02075c65e424583a214040eb802b0d4a1ab4349897b0a7a14e401682450b42265a122c35306d6212441e884b1516201c4d889f51ad6093c12282d7056a27241c9895d197a1c8c09f89ff0a9a32dc2748b4117a21f7419a41d18a02075c0898d1312b900ae14681d70e4604e414681d70ee2165c4fe85a1132e1534015853d12f6045c0e8884b1516141c2748cd283a324cc0e88c5c839f193c328844d0492225c286402b8a9a04e40eb87730ee2165c4fe8cbd0ae6073c4ff895d079a13a4089802b00590a3609c81fb0e421dc428a899482732d1c004813919321684069413985560a3412e82a305561d1c3a2870b0272193c00e8048851b0aac3a38745051a04e61518bd680ff01fc09c416d80fe05b204ec07f01390b3603f82cc813f01fc04f41a580fe06921b1c07f14d90d2603f8818867301fc270433780fe24ba19ac07f19e50cc603f8aea863301fc20f431380fe34c217ac07f0b710b9603f887e85c701fc3f040a780fe029a170c07f11010b4e03f87be859f01fc42c42b1846a01ba008c0110036099a151c2ab0e8e1d14355801d002a007c5a382a311ea15bc46b86ad0ec6388c13342ab8e8e1d1438588cb0d56007400f8015054f0c1c32941d78f56075a05ac0b506910a8e3a2874714722d1c386870b0c9e194c3b3851f001201143a2874714720a8c3a2874714721c2c32787631c450a8e3a387450e16193c32986ab0d5a0a3600f8a3c850f16442c987168507255c00089b084b3160c2c5851884ab01345b5420b801a037c10541a98f4e06a20b0c73d02c10246018809084a3183c3d742278c1e089a119c60f0bc1089630785dc843f183c272421d8c1e182210cc60f0c0d0036318800c841718b400642038bee00320f9c5c10019074e2df800c836b16f400641af8c5600320c7c5ff0019060e2fc800c82ef1724006416789be00320b2c5cd0019056e10c800c829b087400641478b9600320a2c5710019050e3d6800c82831ea400641318f4a0032096c563001903c625d8e02818b1aac0ab407f818a258c03f80f113f200045f88a2681e304c40a140a5979e003203fc143026204b401880c512c603c451b8141144e003403f899d099613144fc83331dda081c432888d1d3a02920a1c031018a258c392812d01e2050c51b4141825a0504006413f8ada003203fc07f146e034c1cd813f12c5034e7418ae70e4a1ea4069413f85160e5c4fc8009005228ea03fc28b0eaa04fc1cd83970722258c4fc800900fe28ea09fc031027e258c3928143825a003458d8a2702831554096800d0eaa00042d389f91b121e9c45c8a3b15860ef209fc0310e52132426384c50a9a15ac2b08571144e28ac00685a709d2056a062c0c5160104c61c689ce825b1e943d68a3b001227e208dc57303e6053207cc79f1a2503c63d5879f01a5029622b856706162dac73b86570b2e1c2c389864302023834052812b01da0f7c09080f1005a0eec1e082e307b9034e069800900620b4c07280f90f5e2d1c2b382a308e6046c3b486ab1bee13d4119411b88e6115c2b3830b1cee2ad42ea85c310b903e6069803105a62fc407240d3801a074c0da800d140e082c0fd402188ae15a4141400d801a008202ac14700a9008601089651635015619280c280670e64569400d804200cc4f6800d1206213402a400d801a00cc4f6873711e6008204dc56b072605da02aca8901a62e22019c9d7013626940068a2f142e250c0048a5501f2262402a8861157200ca07cc4050e9e00841ac80f902c63b9c2b5855b030614ac390879880ab2a0c02a40d3820202f612480b8804300844eb404797da3ba408c89e8804329040108a01000200ce0e5896a804303e408d89ed017a29543a783c307f23224019802106ea1fec0c7830d082a011c4b28432808f02f447d4033808e046c4f680bd14aa0fe407c83c30e9e004401983b708220a9a019c0bd14aa1e9c0238131023627b407c82bf017a29541fc8c55006604b409f822501ae034c132845b009504fe3a78e7c8263046c4f680f9057e02f452a83f90e9e04c4217828d0f3104c605e8a550f4e046c4f680f9078624e40984047823627b405e8a550e9e03e41e183f919121afc0108095027e05040a182bf028a2a6405d81870ff606dc38980470ca9051608d89ed01f202f452a874f07860fe464486bf0042) (ReplayFast.packedGroup 6 0x338c14b425792f600244c78085162e254a0c8c257078e064414f441f820204a40908cd5119910761038b508833202c1714417860609ca209c393099e1caa17ec35300621cdc2d388e4853b063408e82bf07e20a7417e40038652093c14c8b71120621a441880028533093c1948369109229ac3e588630007000c14c44119396248c4c982cd8b4e08840768903021221a442682cd1711103e0868c5e83c7006c1ae81e2881b0d4c018830f153a1a0416c401d803e00720e1c1c31681102e4e489d300022562204c96f0136254a00ec01d002a0bfa1f1c74d155d0bfe09588e085a30e8c393814501c901a603482fe84bb0f8c32840c784ba031a156c2ad018d021e1688086875b0eb4063411d823a031a17fc2ff018d036e06d80c6816b0b4405a405580aa031a0d5c1ab018d058e0b180c6880f0b44749401185a20042200cc77018d001e00380c685530aa4063418585a206120f3c1e7018d0ffe35180c687f3167406340ad815a031a05fc0bf018d030e06180c686cf0d9c06343f799fa031a14ec29d018d0fd64f380c687e3223c06343eb88aa031a1f1c78d018d0f5645f80c6868f0b441a3419185a20642192c325018d0f3e26c80c687930b446b543b39422031a1c7c7f1018d0c3618680c686e3320c063436f85a230d21b1cc75018d0d5e40a80c6811f023c063408d811a031a173c2e7018d0bae17580c685d30ba406342dd85ba031a16fc2df018d0cee19d80c685870b0c063434385a21aca177c2ef018d0cfe35380c6812b025406342c18582031a19bc3d5018d0c9e19f80c684cf0b4413342f985f2031a17bc2f7018d026604c80c686331abc06342fb85f6031a189c3b3018d0bc635680c685db0bb4063425f84be031a132c265018d0b561a180c6859f0f3c06342bf8792031a149c7471ded09c62d380ec84d70f8c063425d827227920eec2bf018d05b62d485e907d5041e17880c680431c4421d8020816f1a4c35680b70dd903365418106816f0cb4063405182da1f9c4ae825d02da0144149895503ba259c05b806d1ce616a44308cd7162102de0b68009168e25c44a980b7019a09ac3528c5084d71d5465640cd968e25c43b9877107aa033462841dd97e205b63cf87ab12e200244ae40518e4a0e344ae8009168e25c4018829312aa0ccc12e86751226257c5f88cbd0e46259c02889690a9a256c274827102da0d4c4a9889911462734063824f198a2ee41ef838f07c2212453587990f96218c2f181dd053204ec3c5826b18da2e1c189429387220a4c741897085270024384895c815304ec15a8337064e0b4a009c0a9002509760a080a483f304b452f413d9a72031a04dc13d03f2026c4aa41f992ce20a42af8c3d12d104f604d809d92aa159c414409b92ba0ccc04e89670ace026a04ec2010846218454185af16e238e204dc95d04020ccc2118861150616bc3b0869308ae39dc0808f1680cf1a746de405389ea297a027c25d018d009e6d485570e2a13dc27a84bb06dd009600f8015003a111a005cdb9171100161948869084607e44f5841b106221345dc824f00060a4c02982ce800727ac12783290016000c5c48b27151a0012005c05f009e0ca421181ef1c7a27ac20d813d049e0c0c00588ff10921a6449983690202009c1ab835516e2166c2d585a706c6283c4e5809b12bd002e127883d00cd000e0278329084607e44f5841b027a093c01282e305a620f44198003001628341b48a6b11fa0024002402593d60ca421181f9009e093c20d88491712002416740058836108c0fc804f0d320014167400b85c620cc005848106322d22002c03117121cdc1a9866f0139000e02780050006009c0128371109229ac41e88fd16921a6404e406785aa0b5c01284af00cd0fb62b389db071a1ca21f5c6e909e10f96196849087c704e457d426184c2031a1eec34f12d10f6e0148954855b13d40f3851084770ab417e8224802708ec009438f8bd6324a1bcc5e91586226c6df83790f121c0437f838f0a510f663a7828f0f39084e10980c687af050c71143d18d0a016a179c2f3018d0f0e1e180c6877b16bc1de426f84de0f021e5c40707710ef61008ad6875b1c5438684f909f60ee4644831b0586115400a43a3825a1c9a1bcc5e71c8d0d062b3863486471eac5f8403f807e04ba0ffc13903fe0c443b985c70df10ae6096852081eb1d441af80f483cb163c0f28218851b04b414642098412121a141c71d02460c52058c0b10f39090e321835f0e2d07fe09c877483b7076c05d40a981520ae2083c107172a07fc6ab82e0847b190c12d8b188453115c27986170a3a165c08080ec810f1d3c1dd83b9030e08dc61a8086818f031c4d641eb8cf2355c03f85ab0645036600c81c6818f031c4e1822903d626cc48f823d136203644c88eed10c2299454182430b5619e46ab807e848708f44d8822903d603644c88eed10c22a0c0aa82831376031c4e187610d26159c5b58457074639da11ec38d047a2c6c4dd423d818e270c1148e3103d5031e0f581550eaa031c11e828317e226ea11ec9ad0eaa031c3f34229827e0de44d8800903d6055414189bb138a08160988bf083d726b40e58956818f270c0638e94828f13a42a785e902e903660048085138903363b78745093208a405880dd0f2a07ac06c82430036033411e82050a7e09340a384fe8407)) (q (ReplayFast.packedGroup 6 0x10c02d807702c600b4098886112061d3c20d884d107e0f7c07f82730f2e0c0c35a8040811725544b7869d065e257c489805b10c2236c20d8423039201dc481884d107e08ac1a6814b0fb6022c1de813b05a60c0c184810509ae1bba045c009005e256409885f080ef1a74004802f0ec2169c038c1310149016e532809e8087056c21187011bd101060e48349019603045854005849e1a7419785a70ec232bc4818861107e001420b841a801f0d7c1b0800f06b2237a01bc30711da2de46fa400f82fa003c091836106b205140d08d130f4e00dc4e4804106a21c4c4c98073028a1e3c098816f0e4205c40f481530a82016c33a829913b50106038839b02dd00de0d0819d02fa051468987a70262048c007819f06c20d7c1ac870f0f3a1ad41b7803700d6022c021834701c613544e4832f008226a44d0869d0b4e2b243b0404186a22a54424888d0de21bbc33a869301ba0102021c0ab02460e6c03b837b09a500de01b8123001e06840be804188b61c4c329864f008206140e083af037100de091800f028a06840ce8d130262123c24c817f043e089405d8187037200dc021857308fd067e14783ab033d06860a2800f02461c3c1e6828317e61e7c00a877318e20a3c0cfc3b11d75067638a843a82fb099404a82bf001e048c0db83b505f207042c484bb067e0052007c373001e06841ac817d001e01c40ce812304c6025c1a1819f023d025e04b8460801f003c0bec3cd033a1c3c18880150b8e0a4c0188290801f085c1ac800f1391056e0ef8a94801f0514106815b042a06741b981ef06a20a3c0eb81b3001e077418b832f07b2108c126858310c2158400a8a650cf6074c54a817c83af056c0ce837303de048c1a881d7065e108c4308a6503ea118c0e98a950d3a26a20fac32f0846218453283510e2624f413e81d283af0afc04a81dd04ca0a7417c83190029068615f809503ad06760d08713033a126410a815b041a05141ec81d50431074e197842310c2299454a89a912fe26820d0c373058e08540d0802f051e067438787130d22085c1af835903a5075e12f83fe83a7067c19f8017068e0c7a0d0c77b028906761b986cd0289003e0d9800e82ff1b341ec406987f201a20bec6930d3a26a409c87730f3e1eac0178009132d05165828b01005e002409e4047908623dc023413d8726272208dc18906c9039616781ea81c303440524063812a012a017c9dd01ca281c0178a47000225c4070806304a2104a017c02f13561b944ee40e581c2296c031802f13ba26ac5988971071205f2070c335005e03844b889ab13ba281c00086e5148d0386017811b1355018e031897113ba00bc4d58391028a1ca2031c02f135627741c8815500c6281c58d80e4814f1c1c37f8b8106d5018e01789ab13ba0e440bf402f93ba288c4a7806303d6029c144897100020ccc09e824f01c2296c34e807f033a1c043ac890310d2213441f8a5d182e363c13981f5060600ba0cec69d06d2019c4248a6b0e6a1ccc41e88fd05b61d8425682f482c70d4c39b806681c325c40008a470bb2058c08080e116a1058e00084cd148d0386103812d01c104f60008a4703d6067409e841f099904f60f5894f14460004523813d14b601fc0ce81630e1a07e20b1c94f14460004523813d14b601fc0ce8a6b10c623f465f83df025a058c4f985fd14d101fe1998e3d10c2299454186791aae2cec03f419d8002291c1ba8641067e2daa09ec3370272176409e41419506011a07bc3cf1da1029e503806303d6277407b8a5b0282067409f80a6833b25c44ee838d02fb38c458d8a468283281c1c68b0081ef281c1e98ccf01ee0812031c9dd00c605041ad8a06828310540a084cf0ace03920a0ca5b039625c4072810d01c20a5c0eb82f1061503860a0872280c72774511894f00c616bc2da8a47025a0384053ca0701a23762031c9dd02fa281c053838d16361d843948ce3148e23f4100854d149e13a4031417d9446253c070c0cd10c22ae40e940a78d2a1a6c34e89dd01c2288c4a78a07078600b41a98737163a23dc4818201061e213440b8c2d04a6092c0be82d9074e06740d08303039203041f780a710b508064ee810d03a7072c4b840e181c2296c511894f03a61f9c50380cd10c201b455c82d1072625c20e9c0e103a6038452d8257148e045c2da8a0701a203b47188c3d005a25c41c58a4e83a7074c7148a0683a7296c511894f082a094409680cd10c22ae46eb8970819b299406640e180621d5409c80e103a6333c09b820103ae0a4409e86df12e1075e2398aa483a704e43ba8ed91549038609c8a47022e075c78f877504d63b6407081d3052e1c24503429784022d420ebc1d704af072c0724205866a281c20980e481070cb41278082805f0d2401782d2808f0d341f383e91aae011c17041eb83d6081439241eb83d626343d5879f131e00244bd41e183c21ca20f5c20516020814392895304ae25ec004898f03d604c212bc20504ae2c6c4c24257840a1c947188142840b08141c98976840b254c4bb838d12f600044c28297040a07ae4a9897b0002261412b8973066625f448b82071dda21845328a8317e21e7c0f5898c852f263c004897b071a25da0bfc14302fd095e12b83d7052e32644c64297878e0a5c4c243c79c66095a14fc04d0e4a06a41e8811e852f095c1cb8da70eaa) (ReplayFast.packedGroup 6 0x1b41de88610d263c5c08081171cba0202002c0410019000600181cb0052000c00083a1005e105400285010ad604945a2800f023a0fc406d8189006d003e00083a1005e000c014800f000a04942b5874f003a218452e83df1a2600845b58dc90472155c1f18027010e06b4764401d800600140928a83003a003600689da803b1a7400e8760800b00a40068009000600041d0802f008601444c9808100020e8400289da80a3003c3a782bf023a0fc4082831b06e6099404a8123181606dc0e080bb031a01ac04b822480872c5c00140418396000a014c003001a00a40e589da805300b4004800300520204110890310d22c041c9839b056a1042014c02d06a6000c09280291206213405e8368805304940168b1d003b165c266400980020e84038802e800700041d0802f00e20004006896f003a02040148003005a0d4c39b80670139000e00e8081000210541d0802f001a10243a780030b66190c12184f30a1e144c394865304b608d411b80090739000e00083a1005e1d3c014801d010200344b7841500820f6c0018675163609542b3839d004e1014342804d03aa0d640584003865e1a740218003053218643808db280830004006801d010210542048821047a0004006801d0102105420482ff03120d84360856702b900a600e8081000200344b7841501361024014839f057e0fc40d1806905fe02b406d4029800200344b7895f122600b41a987370052010447b8903061e21a442681c5027602a469e836b06d20b8c774824b1066039c07583a9081a0aea020c001001a25bc0168737003a066c04040298002003400e8081082a10244aa826101860fd411f84f50b8a37da00ec001001a25bc20a809b12be244c02085a7003a00a4016822106a61cdc00580ed11ee240c08c8109061e21a43d881c5027608b411783a507520bf41f0841902d100a600084150a020e840178029080a102a014c001082a0e84017800d081201041f882bf003a255413080c30d7e23841f5823f1df21c4c5e0401d800200344b7841500820e84017840912be244c199801d10c232fc21183df03920b344ad82bf07e21afc470845b04ca0fac0618653024e08fa00eca6502810036000800d00a22562006c001074203e401740099d662b7a000c0d500c2002400084570101002600e8009001a046c0008081021a03b42cb82b8803b002408d8001010207ac0b282b88013003408d80010102007458e85970a42153402f8207001200bc014885f10c603fc4018d5100fd017e004802f1dda00a200ec009005e00a448188691dd90036004802f005200b402f810d03d6003410380630b2e007432480d702b5007600080810b8a05542eb801d0b2e081c15f83f107f20b0c095809500ca0bdc17c8321049238f426880d790c22a0c5b84065801200bc014869302bd018e08d80010102147c02f800d0002020408d8063001200bc016893d0e9e04340f582bf020a0fc41038155082a13d40c48095055206fc0ec88ef044e035c06f804b049204b434983b307720f7c547857900c904b618984c108020072031c207001200bc01483290d3a010a006c02d0236002401780290516000404081550019017e016811b001200bc014828b000202040aa805f001b00bc3a78415025a04c41d185210a3a00341ce816502ee1c5427b8405031e3b0c0c9801c80bf00b41038009005e00a45a8811b000202041998eed159a218443182491e2e103c401859703d6148415f83f10a9a01a40b5812b00be018a08dc0010102159c0008081001200bc014833302021c8c09882071c7a2d445b98861005a3c5c207859703d604a41f8811a80c30004040845700c2054c2cb8009005e00a41998a1f0516000404081550062071c5f880b9047209fc23281370492293400c8e85040e3bb4792855301661a4c0c2885f10c2219c6548677113620e44608c2b05b621f4311406182a60024017802906660a2c000808102aa10540808517038e2fc409b8729040e3bb41ce8b51159a21940598249111a19d400c86570d26052c37680610d6a0ddc3714153800202046fb8009005e00a40a98101000202040aa84f506162fc40a5841d026d054e00084cd0101035600080d50101052e18c833f0039035600480d5005d036e13280da80d30d8403440b1816207947644085857e07aa040c00901022bbc052408182c6052c4d08333010a00240178a0f1276081c03f8eed148a02040a9886110ce1d0c17883f71e4a043440888c10ee200b4129824b0e46165c2a6820914e9054e017808113a10216004802f02a602040b789a1010a2d2c4b3416f8012054c0408415080e093c0b88f2502dd05c60048153010229140f581ff079a00b41a98cc30012054c0408eed02df344c4b3415382962684507893b02a601fc4b3416392ce054e580839313a5052e004802f010a2c5c4b3410583ba0f2a07fc0310e6e0d4c69640f39be21d62071c10d1265037677c81ea81a707040f540cb8d3a2e4a064c1eb059e06ea015c02b01a5030638388f70bd2154c0ba40b388ae071c02680c904aa013c1328319067e062422380251bee09fc0798587155d019e1278066813f171c0f5408b8b8a07aa03bc3270861016e22d8212801b06d40c1874d001900d61bf83810166076a006c00d041600d2020c96f12be244c004802f065e1a74045824f000a))) (q (q (ReplayFast.packedGroup 6 0xd0203cc1dd063d01ce05d81dd076d018e6df89d480bf0abc15981d080bb070c5264057871a015a02dc9a90e12264a02bc3971325014e03383b680570264015401b80363372027c37f1d7a0e12025cf1f10a9011639b8a6510a22a0c54483a70ebe04040bc81990b2e0322020c071016100ee04280bd077612f404a83150449009e04780d3017a01ac032822506e2009c160823a805f0c9c1c48430801301a4004400f86be003a011c06b004602c414282e7076d00ae04480ba804f023425d84b105920bea011c08f0161002605882df076d000e02585970012000c0178b1b00a600ac502804113ea24ac02289610a3a371c27b84f504aa0a0402d8693004e1a1412487610cee01740058caf12060a6c11a88db109a20fc4cb8267152a0f24011803b06aa283416b847f106a135415e83050ddd01160048003005e014c022404b8012000c017805300821484022c045050100be02080090006013c017804b0e1a36a2017c04f0082002400180530a42147427a8ccd005e01b2029c00908ae000a025c0090006014c22b804f008200ac50280090006148428e85970266012a029c04f0012000c05c8903109a1b0c0298009000609241b48351143a13cc06c40538082036a027c04f00820024001802f0116014a027c0090006011402786411631013e0048003147200bc0048003008a01fc04b88d70c86194a025c4f7064a0ab2023c47b08ee01e410f400f810a0b04007806b077d01060048567000500be00480030ace07ec22b8041005e2dac58c80450a4214742c284bb018500be00480030ace07ec50280410b5e115c38587110e2619046e387230a320404022806301e203b466689df04b216244e4805f04de00ba020c0090006115c2b3828d008211dc00c8617047205dc0228ccd0c82194a020c00900060a3422b856702ce33343208b19008a14840d78722801327d4495803101ae265c0238675001218e4388802b140a010409f80a501a21af4398804b169a033446489090cba336423285e30a4a150c4ff404b81ae265c023802b140a010400480a501a200dc39886bd027e190c33a804b0032013c180845b04ca11dc1a584d50d261baa027c04b13fe035c4cb8047005628140208009014a034401b86bd027e1ca4389870b0c721b0c2748731006225741ce81130122277c042806506ae0eec1ef84030f0a02ec484809d011e29bc2b280b0809700ac5028041001202940688731008e1af409f87290e2218e406b89970cea00c402586c3073a052421085470bc6119469387828097035c4cb8047005628140208009014a034401b86430602013c22d8265012a0404089804b00e62572027c0090c860c0422d80410056281432087110c720fac1328ccd0696026c349806b014e277a020c02b140a1b0c06a400981ae265c02380090056281401b89c90396257471880e0801300ac07380091d1a2722004c9c900ae277c502873706a6002412486510d261d64481884d039633044ae4009940a01ec143805713be039c06b8997008e19d44fa892b0082002422686530c9e013c176869305de235c47884fd0202045c38b85870159010639b83530062121434a863b1aae1adc47880f311ee046453d8683056e010203dc057140a277c0f380eb0c9e194433b844d04922724004cb890e6e0d4c023803113ea210c4258a6b061e2b0c54588fd07d20f9c11082e5014a002445880d112ba1af40b0878302262c0c2f94057808e01ec1b0801d03ce03ac3a882c30e2e1a4407e83c1063a015c5b0407b81f2045c073804701ae016c46b8753062a0b0402782470ca61944226869305e228142da8717050e139c1e0850b1cd6224c03d88fd170a017a07cc0e7010a03e402d875300d60c541df82c111ad03e6042836100ca0d9c00e80eb83ce2f1c66640e784ca2f0202dc1e70042016c46b40df80ca0d9a023c0eb014a03ac07380df04920a04226811f0d2600ac50280d1170a23f4449804713fe13a409e895d0aa22f22023c02b140a037c124811f01d6034439880e70e42035c4cb892b13ea011c561824f03ce013401884f903ed03ae073802b140a38c407540e781be0924140844d023e1a4c0158a050e52153409f85a7159e38c447e895d11261584621850481bf00ac50280e70e5204fc71880de81cf04f44ae802b140a38c4052802b140a039c53588fd027a2574718811301ae0e744258a8b0e4203445c280cb0d2605ec08f844d009e0124581815913fd039e0738bab01d704f44ae40e79756037e580895c814f029c048409b8ca6195c38581e70136080a06dcdcf1391035e06b89c9027e373a06bc02b140a2c5c06ace3112b9030e0cb8232817b06dc0f540b1837a07aa056c1bf03d502a60dd81ea813b05340f5409b83e607aa04cc20f03d5023e04781ea812b02540f54097825207aa044c21b03d5021e1e281ea81030f4c0f5407f824207aa038c09903d501b62eb81ea80d706340f54069830e07aa033c1a703d501960c581ea80c71dec12840618ef6087202bc77b00ad01663bd8058805f1e74017405f880a00ba028c7a3005d010e3d3802e80831c0c19c40378cea0f92014c54f02d90086027825c803b1d4c53e40138712004a007c35f0355003607c8144801302240a2400584c62a8a001c08113f900060018b170082264c004800103d600142d780030666) (ReplayFast.packedGroup 6 0xc4003800912de003c67181e1149a002c2a985e9148a044c27489db002e00140f78089013200ac705804f026a09a413a86db13520d44127832d0cea20ba002c003001225bc0078ce3149a07840058a4513b6005c27481130aa600144d48013010e02ba009c02d019e0caa002c00319c629344b781e1001629144ed85e90aa62fd40028e9b1d16004a00bc00307be0fcc5c581810059004e0018431010e00b41c08d17026a088c4214005867a0d1442388e7000a3a9c259821e801f0e344ed40098006001c00480190016000c39886bd0d3a1d6447b8ac31b7e00364b48e31147d002e22b8567038e303c023823d00ea1234247806d00f500260018cbd19c610ac1cb8425001200dc2bf89548013157c22b8111047208a40e3806d0116025c03f802d004a03d422340078062002c003896f148a1554089800903de0224015800d149a17a427489db1c160e3415281350db609ec389835d01ce239a004c0030016001c522896f0aaa003c1c6802900b6338c0048a4d07be02142748b8b0b2e243c6d7400f93b6001e00580e5000e022404c800d001e0e3401482a50006013c0578269005a0d4c5e58675002e259c51f801304f2210c08140179b760f72009c0030cea1cc449d8a0f147e09e442188f706d2355c7748330801f000c015800b01ca007401c802d00a6004c0ee833f00d6019c1ea8059002e003a00ec003001a1af404c830d0e6203941cb826105e602fc34980a3020e019c009802d14d2006e47b8ac300c5003665e842d19c5001e001800b01ca00341458007071a338c00483f3054a0fec1fe808f003a006c684806f07061c4c1ae80e7025d007600180bd01a6162473a819501f6029c15883828013000c1c68ce301ca10c419d81e30012007405e801b025e01bc6f680e6803b000c218833b01ee39d4155400985d20bac1a540078016001c1ef8009197a1094671400980061cc4670895913a627544848a6f1b49001e005800d007200b4145803b0006002c07280070032002400e8c4b044a316c38980e70629007600580e50042015400e8091025e0e3c0328040803b00743a981b08043009c05480d300ca01ac04a8387004201f41654007801603941d68023000e00cc01a85450b060894030839507d602ac03e400781ca0edc16083ad005e1514003854680472af4034806b00c21512003c0e5007a0154003802500c201c4046400781ca008c2c7858d000e0eea01ec0a901a6019404a84468077002c072855f086e0024016803992b236ec4e9400981ca0c34004806900660edc0a882dd03da160c053400d8006002c072800d12aa26840898271005a00e41c683f319c602ba01cc00d132500d60778615025e02ac22d803907d6087c23f403381ca02f401d8071044900be05880a9012a00f2006c0030e6203941cb802904c20bcc0178a770d260f7c1428ce1005a028402289088017115c2b3800b038e0034023400b8006115c00c8111047201b4045809700fe002c0108446805f0e5c03b402981ca0c9c1308389054229dc13a82a5005600ba00ec06b010e024c01f80a88027021c019400f811202640158285061a01e2006c261063201ca005c70b0e26190410840038002002c3d587230a9a2b9c063800319320e34052800d009a026c73980130b52073c588860b0d262004491895903fa09dc02b824f065a24cc65b810b109621243e68a8b107a03a421e850d0fc6020c16b81cd001d004e0058ae7071a0072005c00b0001003e227805f0489002e05c838d0e5215343f38043027e002c0018b0519c602cc7398249001e16a414a896f149a00460fe8028801f002c0018a4503e2259a005c00101761f9c0a1804300260e340268b0519c609b4059824900160044024817b0d26003c028805b149a00d4016873d1772051c42140358176004c1c68087167e00d405a814e80a30d3c7188968801f000c0268a4512ce28fc3988b6301821d62005c00101760e34059824919c62c143f381430086013404e800b001e00b41a980510e7a25bc5268113028e210c1b640519d120f72007c0e50fce01341f9805106c600940d4400b8002039402680e7013a02ec1c680b30492338c394854d0fce050c0218013000600c4507893b148a28fc4d0800f005a0d4c0058b890b3616ac421884914d60de41878ac30f9623f435a86b902c22e1412081a50db22f9205dc00101732c141be801d12b238c44ed40b385020a7c2388728803b000c4e9400f80060134151800f11da0d8406f801d042102b613382a681230fac00a405186b20fcc04380dc80130b541428008809704e402880811db2012a01dc0e50ea601ac01d80910179029e07882248137031409c80811db21dd404f8025003e026a04ec31902ad01ce22986568067022404c828500e5000e00180330001026e02681728007000419180011c520004001804317e1000e000800304aa1a4c719809d0e621d64481884d014e2fc404d802c814f2ee44c9409d87da000204dc001009a026c58d842b084a03d4343835106c22d8c16282491735026e1a1818508ba0a0412480cb02021332001c0011c6602ca000c0010005024e043806b016100d61c6809306b210c4044803480a7039404c8089061a0a1405d81dd00a60bda048c08f0509012e3ba809f0095002607280090619023603480b0810b0fcc195407b8312)) (q (ReplayFast.packedGroup 3 0x1c09c80810ee61dd476c8f1f016e165c04f823f11b615540898bfe801732640024007800600143d58cbd00322c3400987e713a500161be8005000e072c4ed80030732002435e8ce303961cc400d868a800f001c0078005000e25bc0058a45021e16a40fe8ce300ba0022005c3ed000f00140058007001a005c02187e7187a274a003c00b19c60e340034017987a04544b3400b800600c42d7801308ca006465e82390016010c0808c611e2e240c464884d06d61c1433a86bd0cb9004e71981c68017015c6714005960a00141be400980861c92002c00500861f9c4ed800500861c8c2b387e7000f23e44ac40058006) (q (ReplayFast.packedGroup 2 0x1eac0528003000a1eac65e8019018e1f9c5868013000e002c0048057001a39cc2d4895901c6212c11889d4801b001464c87ab018e1f9c09c808100961dd476c8f1f0322027c00a8387003e02b2005c003000e00143d58cbd161a1f9c35e800b132600344ac801113a9003600180050f562c3433a80c7049e) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u114 (R u100 Z2687 100) 114) 124)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z4072,Z774,Z774⟩,Z1590,Z2420⟩,⟨⟨Z264,Z3665,Z264,Z264⟩,Z964,(R u37 Z1874 37),(R u37 Z2719 37)⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,(R u7 Z1137 7),Z2117,(R u57 Z2925 57)⟩,⟨⟨(R Z620 u5 5),Z3969,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1390 u123 123),Z2299,Z3231⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z803,Z4100,Z803,Z803⟩,(R (R Z1631 u28 28) u64 64),(R Z2460 u64 64)⟩,⟨⟨(R u7 Z305 7),Z3722,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1018 u116 116),(R u37 Z1907 37),Z2773⟩,⟨⟨Z473,Z3902,Z473,Z473⟩,Z1182,(R Z2169 u122 122),(R u124 Z3097 124)⟩,⟨⟨(R Z677 u30 30),Z3990,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1461,Z2336,Z3293⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z4133,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u7 Z336 7),Z3762,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1054,Z1957,(R u56 Z2815 56)⟩,⟨⟨Z523,Z3924,Z523,Z523⟩,Z1220,Z2214,(R u57 Z3124 57)⟩,⟨⟨Z704,Z4012,Z704,Z704⟩,Z1499,Z2359,Z3326⟩⟩,⟨⟨⟨Z152,Z3615,Z152,Z152⟩,(R u114 Z903 114),(R u114 Z1757 114),Z2617⟩,⟨⟨(R u71 Z370 71),Z3830,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1106,(R u100 Z2050 100),(R u56 Z2866 56)⟩,⟨⟨Z564,Z3947,Z564,Z564⟩,(R u121 Z1280 121),(R u124 Z2259 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4051,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1555,Z2379,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z4082,Z778,Z778⟩,Z1595,Z2432⟩,⟨⟨(R Z272 u5 5),Z3690,(R Z272 u5 5),(R Z272 u5 5)⟩,Z969,(R u101 Z1889 101),(R u101 Z2738 101)⟩,⟨⟨(R u26 Z450 26),Z3882,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1149 7),(R Z2141 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z629,Z3973,Z629,Z629⟩,Z1425,(R u101 Z2311 101),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4115,Z811,Z811⟩,Z1642,Z2469⟩,⟨⟨(R u71 Z319 71),Z3741,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1022 u116 116),(R u37 Z1912 37),Z2788⟩,⟨⟨Z484,Z3908,Z484,Z484⟩,Z1193,Z2191,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,(R Z1472 u30 30),Z2342,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z4140,Z864,Z864⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z341 7),Z3786,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z2843⟩,⟨⟨Z535,Z3930,Z535,Z535⟩,(R Z1231 u120 120),(R Z2221 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z713 7),(R Z4035 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1534,Z2366,Z3333⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3619,(R Z164 u36 36),(R Z164 u36 36)⟩,Z917,(R Z1788 u36 36),Z2633⟩,⟨⟨(R u1 Z395 1),Z3837,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1114,(R u57 Z2067 57),(R u56 Z2878 56)⟩,⟨⟨(R Z571 u28 28),Z3952,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u100 Z2264 100),Z3198⟩,⟨⟨(R u71 Z749 71),Z4056,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1563,Z2388,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,Z4086,Z788,Z788⟩,Z1603,Z2437⟩,⟨⟨Z288,Z3708,Z288,Z288⟩,Z986,(R u101 Z1895 101),Z2748⟩,⟨⟨(R u26 Z454 26),Z3886,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1165 71),Z2148,(R u121 Z2942 121)⟩,⟨⟨Z644,Z3980,Z644,Z644⟩,(R u124 Z1429 124),(R u101 Z2320 101),Z3246⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z4119,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1653,Z2484⟩,⟨⟨(R u71 Z327 71),Z3752,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R u101 Z1933 101),Z2799⟩,⟨⟨(R Z491 u90 90),Z3913,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1199,Z2195,(R u57 Z3106 57)⟩,⟨⟨Z693,Z4002,Z693,Z693⟩,Z1485,Z2346,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z4148,Z876,Z876⟩,(R u100 Z1749 100),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z360,Z3801,Z360,Z360⟩,Z1076,(R u101 (R u71 Z1999 71) 101),(R Z2853 u120 120)⟩,⟨⟨Z543,Z3938,Z543,Z543⟩,Z1235,Z2227,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z720 7),(R Z4040 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1541,Z2370,Z3351⟩⟩,⟨⟨⟨Z181,Z3635,Z181,Z181⟩,Z945,(R u100 Z1846 100),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1123,Z2086,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z594,Z3959,Z594,Z594⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u124 Z2268 124),(R Z3205 u122 122)⟩,⟨⟨Z759,Z4063,Z759,Z759⟩,(R Z1579 u27 27),Z2401,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z797,Z4090,Z797,Z797⟩,(R (R Z1627 u28 28) u30 30),Z2450⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,(R Z996 u28 28),(R u101 Z1901 101),Z2762⟩,⟨⟨(R u26 Z460 26),Z3898,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1172 71),(R Z2164 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z659,Z3985,Z659,Z659⟩,(R u124 Z1439 124),Z2330,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),Z4129,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1658,Z2488⟩,⟨⟨(R u71 Z332 71),Z3758,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1044 u5 5),(R u101 Z1938 101),(R u56 Z2808 56)⟩,⟨⟨Z497,Z3920,Z497,Z497⟩,Z1209,Z2200,(R u57 Z3116 57)⟩,⟨⟨Z700,Z4007,Z700,Z700⟩,Z1495,Z2351,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z891,Z4161,Z891,Z891⟩,(R u100 Z1753 100),Z2594⟩,⟨⟨(R u71 Z366 71),Z3826,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1100 u30 30),(R u56 Z2027 56),(R u56 Z2860 56)⟩,⟨⟨Z551,(R Z3943 u27 27),Z551,Z551⟩,(R u121 Z1274 121),(R u100 Z2251 100),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z733 71),(R Z4045 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1548 u90 90),Z2374,Z3373⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3645,(R u100 Z186 100),(R u100 Z186 100)⟩,Z952,(R (R u100 Z1867 100) u116 116),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1127,(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,Z1375,(R u37 Z2281 37),(R Z3210 u122 122)⟩,⟨⟨Z768,Z4068,Z768,Z768⟩,Z1583,Z2411,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,Z4074,Z775,Z775⟩,Z1591,Z2424⟩,⟨⟨Z267,Z3666,Z267,Z267⟩,Z966,(R u37 Z1875 37),Z2722⟩,⟨⟨(R u26 Z443 26),Z3879,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1143 7),Z2130,(R u57 Z2926 57)⟩,⟨⟨(R Z621 u5 5),Z3970,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1391 u123 123),(R u101 Z2304 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z805,Z4101,Z805,Z805⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2461 u64 64)⟩,⟨⟨(R u7 Z306 7),Z3724,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1019 u116 116),(R u37 Z1908 37),(R Z2778 u50 50)⟩,⟨⟨Z477,(R Z3905 u27 27),Z477,Z477⟩,Z1187,Z2170,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z678 u30 30),Z3991,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1462,Z2339,Z3294⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z4135,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u7 Z337 7),Z3763,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1058,Z1958,Z2817⟩,⟨⟨Z525,Z3925,Z525,Z525⟩,Z1222,(R Z2217 u123 123),(R u121 Z3132 121)⟩,⟨⟨Z705,Z4015,Z705,Z705⟩,Z1528,Z2361,Z3327⟩⟩,⟨⟨⟨Z155,Z3616,Z155,Z155⟩,(R u114 Z906 114),(R u114 Z1758 114),Z2619⟩,⟨⟨Z386,Z3832,Z386,Z386⟩,Z1107,Z2052,(R u56 Z2869 56)⟩,⟨⟨(R Z567 u28 28),Z3949,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1282 u90 90),(R u100 Z2260 100),Z3186⟩,⟨⟨(R u71 Z745 71),Z4052,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1556,Z2382,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,Z4083,Z780,Z780⟩,Z1597,Z2433⟩,⟨⟨Z284,Z3696,Z284,Z284⟩,Z970,(R u101 Z1890 101),(R u101 Z2740 101)⟩,⟨⟨Z451,Z3883,Z451,Z451⟩,Z1151,(R Z2142 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z631,Z3975,Z631,Z631⟩,Z1426,(R u101 Z2313 101),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3509,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4116,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1645,Z2475⟩,⟨⟨(R u71 Z320 71),Z3745,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u37 Z1913 37),(R u114 Z2796 114)⟩,⟨⟨(R Z487 u90 90),Z3909,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1194,Z2192,(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨Z684,Z3998,Z684,Z684⟩,Z1474,Z2343,(R u124 Z3303 124)⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨(R u26 Z866 26),Z4142,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u101 (R u65 Z1704 65) 101),(R u114 Z2577 114)⟩,⟨⟨(R u7 Z342 7),Z3787,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),Z2845⟩,⟨⟨Z538,Z3935,Z538,Z538⟩,(R Z1232 u120 120),(R Z2222 u123 123),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z714 7),(R Z4036 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1535,Z2367,Z3335⟩⟩,⟨⟨⟨Z178,Z3620,Z178,Z178⟩,Z921,(R u100 Z1799 100),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z396 1),Z3841,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1118,(R u57 Z2070 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z572 u28 28),Z3953,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u124 Z2265 124),Z3199⟩,⟨⟨(R u71 Z751 71),Z4057,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,Z2389,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,Z4087,Z790,Z790⟩,Z1604,Z2439⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,(R Z991 u28 28),(R u101 Z1896 101),Z2753⟩,⟨⟨(R u26 Z456 26),Z3895,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1167 71),Z2152,(R u121 Z2943 121)⟩,⟨⟨(R Z647 u69 69),(R Z3982 u27 27),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 Z1430 124),(R u101 Z2322 101),Z3247⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z830 1),Z4122,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1654,Z2485⟩,⟨⟨(R u71 Z328 71),Z3754,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1030,(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨(R Z492 u90 90),Z3914,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u56 Z1200 56),Z2196,(R u57 Z3110 57)⟩,⟨⟨Z694,Z4003,Z694,Z694⟩,Z1487,Z2347,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 Z878 26),Z4151,(R u26 Z878 26),(R u26 Z878 26)⟩,(R u114 (R u100 Z1750 100) 114),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z362 71),Z3803,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1088,(R u101 (R u71 Z2000 71) 101),(R Z2855 u120 120)⟩,⟨⟨Z545,Z3939,Z545,Z545⟩,(R u57 (R u26 Z1242 26) 57),Z2230,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z722 7),(R Z4041 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1542,Z2371,Z3352⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3641,(R u100 Z182 100),(R u100 Z182 100)⟩,Z947,(R u100 Z1853 100),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1124,(R u121 Z2093 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z596,Z3960,Z596,Z596⟩,Z1369,(R u124 (R u100 Z2269 100) 124),(R Z3206 u122 122)⟩,⟨⟨Z761,Z4064,Z761,Z761⟩,Z1580,Z2404,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z4093,Z798,Z798⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2456 u64 64)⟩,⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,Z998,(R u101 (R Z1904 u69 69) 101),(R u56 Z2767 56)⟩,⟨⟨Z462,Z3899,Z462,Z462⟩,(R u71 Z1174 71),(R Z2166 u122 122),(R u57 Z3011 57)⟩,⟨⟨(R Z673 u30 30),Z3986,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u124 Z1440 124),Z2332,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),Z4130,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1659,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3759,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1046 u5 5),(R u101 Z1939 101),(R u56 Z2810 56)⟩,⟨⟨Z500,Z3921,Z500,Z500⟩,Z1210,Z2203,(R u57 Z3117 57)⟩,⟨⟨Z701,Z4008,Z701,Z701⟩,Z1496,Z2353,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z894 114),Z4167,(R u114 Z894 114),(R u114 Z894 114)⟩,(R u114 (R u100 Z1754 100) 114),Z2606⟩,⟨⟨(R u71 Z367 71),Z3827,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1102 u30 30),(R u56 Z2031 56),(R u56 Z2862 56)⟩,⟨⟨Z553,Z3944,Z553,Z553⟩,(R u121 Z1276 121),(R u124 Z2252 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z736 71),(R Z4048 u27 27),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1549 u90 90),Z2375,Z3375⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3651,(R u100 Z187 100),(R u100 Z187 100)⟩,Z954,(R (R u100 Z1868 100) u116 116),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1128,(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨Z602,Z3965,Z602,Z602⟩,Z1381,(R u37 Z2284 37),Z3211⟩,⟨⟨Z770,Z4069,Z770,Z770⟩,Z1584,Z2414,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3436,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z776,Z4077,Z776,Z776⟩,Z1592,Z2427⟩,⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,Z967,(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨Z444,Z3880,Z444,Z444⟩,(R u7 Z1145 7),(R Z2138 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R Z625 u5 5),Z3971,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1392 u123 123),(R u101 Z2307 101),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,Z4102,Z806,Z806⟩,Z1639,Z2462⟩,⟨⟨(R u7 Z314 7),Z3727,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1020 u116 116),(R u37 Z1909 37),(R u114 Z2784 114)⟩,⟨⟨Z479,(R Z3906 u27 27),Z479,Z479⟩,(R u56 Z1189 56),Z2175,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z679,Z3992,Z679,Z679⟩,(R Z1469 u30 30),Z2340,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z4138,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z339 7),Z3764,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),Z2821⟩,⟨⟨Z529,Z3926,Z529,Z529⟩,Z1225,(R Z2219 u123 123),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z707 7),Z4016,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1529,Z2362,Z3328⟩⟩,⟨⟨⟨Z158,Z3617,Z158,Z158⟩,(R u114 Z909 114),Z1765,Z2620⟩,⟨⟨(R u1 Z389 1),Z3833,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1109,(R Z2061 u120 120),(R u56 Z2871 56)⟩,⟨⟨(R Z569 u28 28),Z3950,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u26 Z1296 26),(R u124 Z2261 124),Z3187⟩,⟨⟨(R u71 Z746 71),Z4054,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1557,Z2383,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,Z4084,Z785,Z785⟩,Z1598,Z2434⟩,⟨⟨Z285,Z3703,Z285,Z285⟩,Z973,(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨(R u26 Z452 26),Z3884,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1161 71),(R Z2143 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z635,Z3978,Z635,Z635⟩,(R u124 Z1427 124),(R u101 Z2316 101),Z3239⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4117,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1651,Z2482⟩,⟨⟨(R u71 Z321 71),Z3746,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u37 Z1914 37),(R u114 Z2797 114)⟩,⟨⟨(R Z489 u90 90),Z3910,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u56 Z1195 56),Z2193,(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨Z688,(R Z4000 u27 27),Z688,Z688⟩,Z1475,Z2344,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R u26 Z869 26),Z4145,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1712,(R u114 Z2586 114)⟩,⟨⟨(R u7 Z343 7),Z3789,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2847⟩,⟨⟨Z540,Z3936,Z540,Z540⟩,(R Z1233 u120 120),Z2223,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z716 7),(R Z4037 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1536,Z2368,Z3337⟩⟩,⟨⟨⟨Z179,Z3632,Z179,Z179⟩,Z924,Z1817,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z410,Z3853,Z410,Z410⟩,Z1120,(R u57 Z2074 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z588,Z3955,Z588,Z588⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u124 (R u100 Z2266 100) 124),Z3200⟩,⟨⟨Z754,Z4058,Z754,Z754⟩,Z1569,Z2392,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z4088,Z795,Z795⟩,Z1606,Z2444⟩,⟨⟨Z290,Z3712,Z290,Z290⟩,(R Z992 u28 28),(R u101 Z1898 101),(R u56 Z2755 56)⟩,⟨⟨(R u26 Z457 26),Z3896,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1169 71),Z2154,(R u121 Z2944 121)⟩,⟨⟨(R Z651 u69 69),Z3983,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1437,Z2325,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z4123,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1655,Z2486⟩,⟨⟨(R u71 Z330 71),Z3756,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u101 Z1936 101),Z2806⟩,⟨⟨Z493,Z3918,Z493,Z493⟩,(R u56 Z1201 56),Z2197,(R u57 Z3111 57)⟩,⟨⟨Z697,Z4004,Z697,Z697⟩,Z1490,Z2348,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 Z881 26),Z4152,(R u26 Z881 26),(R u26 Z881 26)⟩,(R u100 Z1751 100),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z364 71),Z3811,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1097 u30 30),Z2011,(R Z2856 u120 120)⟩,⟨⟨Z546,Z3940,Z546,Z546⟩,(R u57 (R u26 Z1244 26) 57),Z2236,Z3158⟩,⟨⟨(R u7 Z723 7),(R Z4042 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1546,Z2372,Z3353⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3642,(R u100 Z183 100),(R u100 Z183 100)⟩,Z948,(R u100 Z1859 100),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1125,(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨Z597,Z3961,Z597,Z597⟩,Z1372,Z2276,(R Z3207 u122 122)⟩,⟨⟨Z764,Z4065,Z764,Z764⟩,Z1581,Z2408,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,Z4094,Z799,Z799⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2458 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1004,Z1905,(R u56 Z2768 56)⟩,⟨⟨Z467,Z3900,Z467,Z467⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R u57 Z3013 57)⟩,⟨⟨(R Z675 u30 30),Z3988,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1441 u90 90),Z2333,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z4131,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57)⟩,⟨⟨Z334,Z3760,Z334,Z334⟩,(R Z1049 u5 5),(R u101 Z1940 101),(R u56 Z2811 56)⟩,⟨⟨(R Z514 u27 27),Z3922,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1213,Z2205,(R u57 Z3118 57)⟩,⟨⟨Z702,Z4009,Z702,Z702⟩,Z1497,Z2356,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u114 Z897 114),(R u114 Z1755 114),Z2615⟩,⟨⟨(R u71 Z368 71),Z3828,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R Z2033 u36 36),(R u56 Z2863 56)⟩,⟨⟨Z557,Z3945,Z557,Z557⟩,(R u121 Z1277 121),(R u124 Z2255 124),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z739 71),(R Z4049 u27 27),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1552 u90 90),Z2376,Z3380⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,Z958,(R (R u100 Z1869 100) u116 116),(R u37 Z2712 37)⟩,⟨⟨(R u65 Z431 65),Z3876,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1129,(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨Z605,Z3966,Z605,Z605⟩,Z1388,(R u37 Z2285 37),Z3226⟩,⟨⟨Z771,Z4070,Z771,Z771⟩,Z1585,Z2415,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z4078,Z777,Z777⟩,Z1594,Z2430⟩,⟨⟨(R Z270 u5 5),Z3689,(R Z270 u5 5),(R Z270 u5 5)⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101)⟩,⟨⟨(R u26 Z446 26),Z3881,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1146 7),(R Z2140 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z628,Z3972,Z628,Z628⟩,(R Z1393 u123 123),(R u101 Z2310 101),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z4114,Z809,Z809⟩,Z1641,Z2464⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3733,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1021 u116 116),(R u37 Z1910 37),(R u114 Z2786 114)⟩,⟨⟨Z481,Z3907,Z481,Z481⟩,(R u56 Z1191 56),Z2183,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z680,Z3994,Z680,Z680⟩,(R Z1470 u30 30),Z2341,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z4139,Z859,Z859⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z340 7),Z3784,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1064,(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨⟨Z531,Z3929,Z531,Z531⟩,(R Z1230 u120 120),(R Z2220 u123 123),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z710 7),(R Z4034 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1530,Z2365,Z3331⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3618,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z911 u90 90),(R Z1787 u36 36),Z2632⟩,⟨⟨(R u1 Z392 1),Z3835,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1112,Z2064,(R u56 Z2875 56)⟩,⟨⟨(R Z570 u28 28),Z3951,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u124 (R u100 Z2263 100) 124),Z3192⟩,⟨⟨(R u71 Z748 71),Z4055,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1562,Z2385,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z4085,Z787,Z787⟩,Z1600,Z2435⟩,⟨⟨Z287,Z3707,Z287,Z287⟩,Z982,(R u101 Z1892 101),(R u101 Z2745 101)⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,(R u71 Z1163 71),Z2147,(R u121 Z2941 121)⟩,⟨⟨Z637,Z3979,Z637,Z637⟩,Z1428,(R u101 Z2317 101),Z3245⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z821 1),Z4118,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1652,Z2483⟩,⟨⟨(R u71 Z322 71),Z3749,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1027,(R u37 Z1915 37),(R u114 Z2798 114)⟩,⟨⟨(R Z490 u90 90),Z3912,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u56 Z1197 56),Z2194,Z3105⟩,⟨⟨Z689,Z4001,Z689,Z689⟩,Z1479,Z2345,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z875 26),Z4146,(R u26 Z875 26),(R u26 Z875 26)⟩,(R (R Z1735 u36 36) u50 50),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R u7 Z344 7),Z3792,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z541,Z3937,Z541,Z541⟩,(R Z1234 u120 120),Z2224,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z719 7),(R Z4039 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1540,Z2369,Z3339⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3633,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z943 u27 27),(R u100 Z1845 100),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,(R u57 Z2076 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z593,Z3958,Z593,Z593⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u100 Z2267 100),Z3204⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,(R Z1578 u27 27),Z2394,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z4089,Z796,Z796⟩,Z1614,Z2448⟩,⟨⟨Z291,Z3713,Z291,Z291⟩,(R Z995 u28 28),(R u101 Z1899 101),(R u56 Z2757 56)⟩,⟨⟨(R u26 Z459 26),Z3897,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1171 71),Z2156,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z652,Z3984,Z652,Z652⟩,(R u124 Z1438 124),Z2329,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z4128,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1656,Z2487⟩,⟨⟨(R u71 Z331 71),Z3757,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1041,(R u101 Z1937 101),(R u56 Z2807 56)⟩,⟨⟨Z494,Z3919,Z494,Z494⟩,(R u56 Z1202 56),Z2198,(R u57 Z3112 57)⟩,⟨⟨Z699,Z4006,Z699,Z699⟩,Z1494,Z2349,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u50 50),Z4160,(R Z887 u50 50),(R Z887 u50 50)⟩,(R u114 (R u100 Z1752 100) 114),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z365 71),Z3823,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1098 u30 30),(R u56 Z2025 56),(R Z2857 u120 120)⟩,⟨⟨Z547,Z3941,Z547,Z547⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2244 u36 36) u60 60),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),(R Z4043 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1547 u90 90),Z2373,Z3372⟩⟩,⟨⟨⟨Z184,Z3644,Z184,Z184⟩,Z950,(R (R u100 Z1865 100) u116 116),Z2700⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1126,(R u121 Z2100 121),(R u57 Z2920 57)⟩,⟨⟨Z598,(R Z3963 u27 27),Z598,Z598⟩,Z1373,(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨⟨Z765,Z4066,Z765,Z765⟩,Z1582,Z2409,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z801,Z4099,Z801,Z801⟩,(R (R Z1630 u30 30) u64 64),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z304 7),Z3719,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1010,(R u37 Z1906 37),(R u56 Z2769 56)⟩,⟨⟨Z470,Z3901,Z470,Z470⟩,Z1177,(R Z2168 u122 122),(R (R Z3024 u27 27) u60 60)⟩,⟨⟨(R Z676 u30 30),Z3989,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1447,Z2335,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z4132,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u7 Z335 7),Z3761,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1051,(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨⟨(R Z519 u27 27),Z3923,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1219,Z2207,(R u57 Z3123 57)⟩,⟨⟨Z703,Z4010,Z703,Z703⟩,Z1498,Z2358,Z3325⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,Z902,Z1756,Z2616⟩,⟨⟨(R u71 Z369 71),Z3829,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1105,(R u100 Z2048 100),(R u56 Z2865 56)⟩,⟨⟨Z559,Z3946,Z559,Z559⟩,(R u121 Z1279 121),(R u124 (R u100 Z2257 100) 124),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z740 71),Z4050,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2377,Z3382⟩⟩,⟨⟨⟨Z261,Z3663,Z261,Z261⟩,Z961,(R (R u100 Z1870 100) u116 116),(R u37 Z2716 37)⟩,⟨⟨Z436,Z3877,Z436,Z436⟩,(R u7 Z1132 7),Z2112,(R u57 Z2924 57)⟩,⟨⟨Z609,Z3967,Z609,Z609⟩,(R Z1389 u123 123),(R u37 Z2294 37),Z3230⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,Z1586,Z2418,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
