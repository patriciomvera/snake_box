import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1186035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 15436791910) (lf 22542605918217) (lf 22542605918217)) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 35737416572945) (lf 121510599237781) (lf 8389615707)) (node (node (lf 1261021641035644936) (lf 105564659515436) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288703129) (lf 68725987057741) (lf 3211535)) (node (node (lf 35736342749209) (lf 109964048269376) (lf 35736342749209) (lf 35736342749209)) (lf 9371806279240076607646) (lf 61029808365607) (lf 3440955))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 131956831289446) (lf 32438747504683) (lf 32438747504683)) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (lf 3691421747) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 102266661453876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414197357163462698) (lf 123709890863261) (lf 3424537)) (node (node (lf 123705863954589) (lf 14227767363) (lf 123705863954589) (lf 123705863954589)) (lf 811075) (lf 66527500754985) (lf 3424585))) (node (node (node (lf 22541666230281) (lf 11543085063) (lf 22541666230281) (lf 22541666230281)) (lf 11068262641749675245580) (lf 62128917192721) (lf 1666398938913718322)) (node (node (lf 46730922074117) (lf 10469629980) (lf 46730922074117) (lf 46730922074117)) (lf 169328347856916) (lf 136903762026649) (lf 210015244632158)) (node (node (lf 51129505521691) (lf 102266795671606) (lf 51129505521691) (lf 51129505521691)) (lf 103916399599773) (lf 140202699612375) (lf 3178789)) (node (node (lf 2617548835) (lf 17046683715) (lf 2617548835) (lf 2617548835)) (lf 127008023060679) (lf 15906726059) (lf 3359067))) (node (node (node (lf 9887797121270329483268) (lf 1695879) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 14698586323) (lf 16577781943)) (node (node (lf 30238247673875) (lf 13087604776) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925158) (lf 104576584825608357357961242) (lf 3260675)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 1013431976714698912) (lf 3522861)) (node (node (lf 30239724216359) (lf 1867855) (lf 30239724216359) (lf 30239724216359)) (lf 936859236700815496) (lf 139104396091621) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 10920688686960707141640) (lf 17047404670) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5167947789) (lf 140203907735727)) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 990910679573217428) (lf 8523833403)) (node (node (lf 119307280507029) (lf 11543371820) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280857) (lf 68725718556701) (lf 3326223)) (node (node (lf 35736342732825) (lf 123158187999296) (lf 35736342732825) (lf 35736342732825)) (lf 21475368992) (lf 13208337187768711561254) (lf 3408193))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 138554572243056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 909391) (lf 132507192107217)) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 119311441764505) (lf 208915598884956)) (node (node (lf 50031738724379) (lf 109963242962996) (lf 50031738724379) (lf 50031738724379)) (lf 11585104749883086422042) (lf 139103053717661) (lf 3195163)) (node (node (lf 106113677893785) (lf 15033172035) (lf 106113677893785) (lf 106113677893785)) (lf 1613893) (lf 62129453998121) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 12214255623) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062952877763674252) (lf 132506252353741) (lf 2056403)) (node (node (lf 46732801122309) (lf 15302098972) (lf 46732801122309) (lf 46732801122309)) (lf 846777897163571348) (lf 136903761928345) (lf 140203773386943)) (node (node (lf 10478164982626875818004) (lf 109963377180726) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557138589) (lf 1843297) (lf 3260711)) (node (node (lf 6644129827) (lf 14362935368) (lf 6644129827) (lf 6644129827)) (lf 1646665) (lf 68726792478765) (lf 3244383))) (node (node (node (lf 112160656195725) (lf 1753223) (lf 112160656195725) (lf 112160656195725)) (lf 16040452263) (lf 51132995625029) (lf 25233924200)) (node (node (lf 10256632915856606773254) (lf 116559507521576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 9076653868811560468630) (lf 14832853147) (lf 3350935)) (node (node (lf 12819112095) (lf 12482895930) (lf 12819112095) (lf 12819112095)) (lf 140200686117039) (lf 6913024035) (lf 3424565)) (node (node (lf 56628540137507) (lf 16643981391) (lf 56628540137507) (lf 56628540137507)) (lf 630851) (lf 139104127590605) (lf 3359083)))) (node (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 136354475212896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 122610110882003) (lf 16980599019)) (node (node (lf 119309428007061) (lf 123156845821996) (lf 119309428007061) (lf 119309428007061)) (lf 7084382990303170461848) (lf 123709890977949) (lf 3195157)) (node (node (lf 53330676293661) (lf 136352327729216) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421881) (lf 130857387475110) (lf 3522881))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 128655344124075) (lf 1958095) (lf 1085498367919390896)) (node (node (lf 29138736029715) (lf 94568469331996) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 136903762043081) (lf 139104999932092)) (node (node (lf 102815008792731) (lf 14362771508) (lf 102815008792731) (lf 102815008792731)) (lf 9224218816401005428890) (lf 1826911) (lf 3391773)) (node (node (lf 123705863905425) (lf 15435874371) (lf 123705863905425) (lf 123705863905425)) (lf 125908377215173) (lf 7449976939) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 12885426183) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719399) (lf 132506252353681) (lf 17114800375)) (node (node (lf 99516339658901) (lf 138548935098396) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 9150593986187843141784) (lf 1148555359906676926)) (node (node (lf 121508719763613) (lf 14362787894) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472861) (lf 53332555735073) (lf 3457321)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 12101424440460528091144) (lf 68726792233005) (lf 3375457))) (node (node (node (lf 385041) (lf 1867911) (lf 385041) (lf 385041)) (lf 35737416622125) (lf 1531274456545771540) (lf 16712122584)) (node (node (lf 819742003801809030) (lf 126455112319016) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297269) (lf 1810525) (lf 3482023)) (node (node (lf 14966579355) (lf 15302344762) (lf 14966579355) (lf 14966579355)) (lf 140200551866551) (lf 1933541) (lf 3359031)) (node (node (lf 88859811120685952352403462) (lf 123159530176596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 876635) (lf 1957999) (lf 3244399)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 101166412513416) (lf 16107995248) (lf 101166412513416) (lf 101166412513416)) (lf 15906480325) (lf 62129856946225)) (node (node (lf 82209907429036952849055752) (lf 109961363914776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030800529) (lf 8191327264458147414166) (lf 17114816731)) (node (node (lf 7969714099905612644488) (lf 136350985551916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405299277976) (lf 123709890928845) (lf 3277079)) (node (node (lf 53330676293649) (lf 13423370312) (lf 53330676293649) (lf 53330676293649)) (lf 1597507) (lf 66528037642343) (lf 3227975))) (node (node (node (lf 40133315338245) (lf 10469212167) (lf 40133315338245) (lf 40133315338245)) (lf 59926672416811) (lf 53331750395921) (lf 1007699)) (node (node (lf 15944596496389) (lf 105563585773596) (lf 15944596496389) (lf 15944596496389)) (lf 102266796671155) (lf 136904298930389) (lf 69827243663455)) (node (node (lf 119857371906203) (lf 131953475846196) (lf 119857371906203) (lf 119857371906203)) (lf 139101174472891) (lf 12913288357382577569822) (lf 3522845)) (node (node (lf 8265006124671624773784) (lf 16643981379) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1026937276964839618) (lf 7449960491) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 1597575) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 6107603027) (lf 17114783975)) (node (node (lf 98966516727957) (lf 100066832859176) (lf 98966516727957) (lf 98966516727957)) (lf 1396146124410372118) (lf 6376087635) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 131953610063926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 1585320401457250336) (lf 3309867)) (node (node (lf 10773096719422698307588) (lf 14227767375) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 110514274869385) (lf 139104396091627) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 121510599237843) (lf 16711876792)) (node (node (lf 13745439023113) (lf 139649252048936) (lf 13745439023113) (lf 13745439023113)) (lf 101717107875993) (lf 51133398294557) (lf 3227913)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 15839568068) (lf 3506487)) (node (node (lf 819750800968704134) (lf 136353669906516) (lf 819750800968704134) (lf 819750800968704134)) (lf 1794243) (lf 69826438324327) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 16107880560) (lf 57727112241189) (lf 57727112241189)) (lf 6241787981) (lf 132507192090855)) (node (node (lf 1433735) (lf 17046683655) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 119311307415701) (lf 8389615675)) (node (node (lf 1261025489527685128) (lf 11543273516) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136902151184565) (lf 68725987057693) (lf 3244303)) (node (node (lf 53328528793625) (lf 12885549120) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 61029808136231) (lf 3522875))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 136354877866086) (lf 32438613270563) (lf 32438613270563)) (lf 663631) (lf 13577312605488510992432)) (node (node (lf 14027071633) (lf 15302066200) (lf 14027071633) (lf 14027071633)) (lf 3959857203) (lf 123709622509781) (lf 68727732019293)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 1414197357163462682) (lf 139103322218653) (lf 3473689)) (node (node (lf 106113677910169) (lf 14228676692) (lf 106113677910169) (lf 106113677910169)) (lf 1614019) (lf 57731273269289) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 11543830572) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786292772) (lf 101553901283135817486237712) (lf 2056439)) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 136904298930377) (lf 1720444884832075870)) (node (node (lf 51129237069845) (lf 105565330604086) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021037) (lf 140202699579551) (lf 3309861)) (node (node (lf 2885984291) (lf 17047249022) (lf 2885984291) (lf 2885984291)) (lf 7896134315035445444742) (lf 16040943787) (lf 3195229))) (node (node (node (lf 95118293082253) (lf 14227767303) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 14698602707) (lf 16577650871)) (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651925142) (lf 14967087323) (lf 3285391)) (node (node (lf 6375596059) (lf 12482797626) (lf 6375596059) (lf 6375596059)) (lf 140200686117051) (lf 1013431976446263456) (lf 3178801)) (node (node (lf 56628003282983) (lf 1867983) (lf 56628003282983) (lf 56628003282983)) (lf 972888033719779464) (lf 132507057823917) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920940892388331929636) (lf 15302656096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7315628109) (lf 140203773485287)) (node (node (lf 3288473613) (lf 94568200896536) (lf 3288473613) (lf 3288473613)) (lf 132503030849705) (lf 972894631594852500) (lf 8255266875)) (node (node (lf 119307817394327) (lf 13892943916) (lf 119307817394327) (lf 119307817394327)) (lf 106115288604825) (lf 105181121531399715726917660) (lf 3457297)) (node (node (lf 53328528777241) (lf 15302393920) (lf 53328528777241) (lf 53328528777241)) (lf 175926222913568) (lf 13208364209366475784230) (lf 3440961))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 10994736881380318601250) (lf 139654083887216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1712335) (lf 132507191877809)) (node (node (lf 3422724115) (lf 138548666662936) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 123709622509769) (lf 208915598770268)) (node (node (lf 10404224882845128286226) (lf 12080242740) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 139103053652125) (lf 3244315)) (node (node (lf 123705863938201) (lf 15033983072) (lf 123705863938201) (lf 123705863938201)) (lf 46734412161093) (lf 66527500509225) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 12214919222) (lf 92919001391241) (lf 92919001391241)) (lf 1062952877965025420) (lf 123709085556881) (lf 2056371)) (node (node (lf 83417800140907063963435012) (lf 126454307012636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101167217918100) (lf 9150593986187843240136) (lf 1148555360443678942)) (node (node (lf 10478164982626875768844) (lf 12214460470) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139101174472885) (lf 53332690051153) (lf 3375401)) (node (node (lf 24741763391523) (lf 123158724870216) (lf 24741763391523) (lf 24741763391523)) (lf 57729796874309) (lf 68727060930637) (lf 3277151))) (node (node (node (lf 112161729937549) (lf 15033171975) (lf 112161729937549) (lf 112161729937549)) (lf 16040583343) (lf 51132995624981) (lf 3080313)) (node (node (lf 118208171548823) (lf 14362673192) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719541) (lf 14967070875) (lf 3416479)) (node (node (lf 14966595743) (lf 13893058618) (lf 14966595743) (lf 14966595743)) (lf 140200686117023) (lf 7181459491) (lf 3473717)) (node (node (lf 56628540203047) (lf 16912449615) (lf 56628540203047) (lf 56628540203047)) (lf 876623) (lf 139104127590573) (lf 3195245)))) (node (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173576) (lf 138553498501216) (lf 828759099802173576) (lf 828759099802173576)) (lf 15906513101) (lf 1974385)) (node (node (lf 3288604689) (lf 105563317338136) (lf 3288604689) (lf 3288604689)) (lf 132504104607917) (lf 122610110881991) (lf 16980599003)) (node (node (lf 101715631349897) (lf 15302230060) (lf 101715631349897) (lf 101715631349897)) (lf 9150449853405433594024) (lf 139103053766869) (lf 3277077)) (node (node (lf 35736342700049) (lf 138551351017536) (lf 35736342700049) (lf 35736342700049)) (lf 869299194305118368) (lf 135255433986214) (lf 3547567))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1712209) (lf 132507124760752)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 119311441666201) (lf 1139548160517701820)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 9224227823600260169882) (lf 69825498701915) (lf 3440925)) (node (node (lf 123708011454617) (lf 15436636262) (lf 123708011454617) (lf 123708011454617)) (lf 125908377247941) (lf 7315742819) (lf 3178833))) (node (node (node (lf 900803498022609030) (lf 12886007872) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449485359) (lf 8265082710607389065360) (lf 16712130791)) (node (node (lf 117108525703317) (lf 139648446742556) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 9150593986187708924056) (lf 1148553160883421374)) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103915996946589) (lf 1585320401457348688) (lf 3522857)) (node (node (lf 24741763391493) (lf 136352864600136) (lf 24741763391493) (lf 24741763391493)) (lf 12101532526851584983048) (lf 13429734148749316948012) (lf 3408225))) (node (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 1531270608053633044) (lf 16712122552)) (node (node (lf 963857191877664902) (lf 131952670539816) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288719529) (lf 53332555817045) (lf 3514795)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 15839568068) (lf 3408183)) (node (node (lf 100617059377319) (lf 15302557780) (lf 100617059377319) (lf 100617059377319)) (lf 12175328519692063703106) (lf 69826572574827) (lf 3260783)))) (node (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802173576) (lf 16644866168) (lf 828759099802173576) (lf 828759099802173576)) (lf 13758931085) (lf 62129856913457)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 9076798002144061571222) (lf 17114816699)) (node (node (lf 7969822190145161576596) (lf 138550008840236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 139103322218709) (lf 3326231)) (node (node (lf 87046200935750735069642768) (lf 1695811) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 565315) (lf 62129454243913) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 10470088732) (lf 22541666164741) (lf 22541666164741)) (lf 59926403964965) (lf 62128917192777) (lf 1007667)) (node (node (lf 29139004497941) (lf 10469531676) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 123709622493337) (lf 1720444884832075870)) (node (node (lf 119859250970779) (lf 136351522422836) (lf 119859250970779) (lf 119859250970779)) (lf 103916399665325) (lf 140202833862875) (lf 3178785)) (node (node (lf 8265006124671624773776) (lf 16644595832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1630279) (lf 7181459499) (lf 3424597))) (node (node (node (lf 24740957888517) (lf 13422362631) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 5704933395) (lf 17114783959)) (node (node (lf 116558702772373) (lf 102265856147496) (lf 116558702772373) (lf 116558702772373)) (lf 170427993604118) (lf 6376087579) (lf 3219847)) (node (node (lf 2214846491) (lf 136351656640566) (lf 2214846491) (lf 2214846491)) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3391789)) (node (node (lf 10773132750418740527108) (lf 14228774996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 119311039013063) (lf 139104127639781) (lf 3539297))) (node (node (node (lf 1187975) (lf 16643981319) (lf 1187975) (lf 1187975)) (lf 62125695672361) (lf 121510330785989) (lf 2056315)) (node (node (lf 18143619768329) (lf 98967589650476) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297257) (lf 53332555767885) (lf 3178765)) (node (node (lf 18144022470681) (lf 139650460008506) (lf 18144022470681) (lf 18144022470681)) (lf 7084410014100092207262) (lf 1892455) (lf 3522871)) (node (node (lf 1035923583082487942) (lf 138552693194836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1925315) (lf 61030076833839) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 16644751480) (lf 26940786663433) (lf 26940786663433)) (lf 6241755205) (lf 140203907735787)) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 62125695639569) (lf 121510330671253) (lf 8523833451)) (node (node (lf 1261025489527668744) (lf 13087637548) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716973658265) (lf 68725718556749) (lf 3260687)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 175926222913568) (lf 13208364209916567371846) (lf 3350935))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 138553901154406) (lf 58827831877675) (lf 58827831877675)) (lf 647239) (lf 13577312605488242360368)) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (lf 3557187619) (lf 119311441764553) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 12080144436) (lf 32437673631771) (lf 32437673631771)) (lf 1414197357163397146) (lf 139103053717709) (lf 3490073)) (node (node (lf 123705863954585) (lf 1753155) (lf 123705863954585) (lf 123705863954585)) (lf 1630403) (lf 66528037642313) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 12080021511) (lf 40134926016521) (lf 40134926016521)) (lf 11068532859376786243596) (lf 101553901350691461298487312) (lf 2023635)) (node (node (lf 29139004465157) (lf 14362574876) (lf 29139004465157) (lf 29139004465157)) (lf 169328347742228) (lf 123709622395033) (lf 140204578824415)) (node (node (lf 51129237020685) (lf 12214362166) (lf 51129237020685) (lf 51129237020685)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3211559)) (node (node (lf 6644080675) (lf 13422420040) (lf 6644080675) (lf 6644080675)) (lf 8486430125394151096454) (lf 1941613) (lf 3277149))) (node (node (node (lf 112710479126669) (lf 14228185172) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 981902380739748034) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 11274936360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9076626847213796245654) (lf 14832853203) (lf 3293443)) (node (node (lf 6375596055) (lf 13087752250) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 1013430876934635680) (lf 3375413)) (node (node (lf 56628540153895) (lf 15435874383) (lf 56628540153895) (lf 56628540153895)) (lf 972891882211819656) (lf 139104396091597) (lf 3457383)))) (node (node (node (node (lf 1589382) (lf 3424633) (lf 1589382) (lf 1589382)) (node (lf 10920940888539839889416) (lf 126458870415456) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315496973) (lf 140203773452463)) (node (node (lf 2214731785) (lf 98966247473176) (lf 2214731785) (lf 2214731785)) (lf 132504104607919) (lf 990909030104334484) (lf 8255135803)) (node (node (lf 119309428007063) (lf 116559775957036) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184553) (lf 123709890978005) (lf 3490065)) (node (node (lf 35736342732817) (lf 126456722931776) (lf 35736342732817) (lf 35736342732817)) (lf 175926222913568) (lf 135255904018630) (lf 3473729))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 138555109113976) (lf 102816082665643) (lf 102816082665643)) (lf 1695943) (lf 132507124990160)) (node (node (lf 1812127763) (lf 139648178307096) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 136904298930391) (lf 139105000063196)) (node (node (lf 10404368998033204142098) (lf 13893009460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 3277083)) (node (node (lf 123705863938193) (lf 1867843) (lf 123705863938193) (lf 123705863938193)) (lf 46734143692805) (lf 13282196226605860044872) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 12482723847) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 132506252353737) (lf 1728691)) (node (node (lf 83418980732527781374738436) (lf 131951865233436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241173652) (lf 8265118743802991411352) (lf 1148555360443678910)) (node (node (lf 121506840682651) (lf 13893025846) (lf 121506840682651) (lf 121506840682651)) (lf 106115557073053) (lf 53332690051105) (lf 3408169)) (node (node (lf 29139809902627) (lf 15302459464) (lf 29139809902627) (lf 29139809902627)) (lf 44535120437257) (lf 68727060930605) (lf 3318163))) (node (node (node (lf 139271) (lf 15033491552) (lf 139271) (lf 139271)) (lf 1450033) (lf 51132995510293) (lf 25233924200)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 14698569883) (lf 3449251)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 13060772241828601151522) (lf 3506485)) (node (node (lf 88858040197222780681601030) (lf 17046683727) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 745539) (lf 139104127393965) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 101166882300070) (lf 139653010145376) (lf 101166882300070) (lf 101166882300070)) (lf 14027432077) (lf 62129856946281)) (node (node (lf 5436088337) (lf 10201096216) (lf 5436088337) (lf 5436088337)) (lf 132503030833297) (lf 119311441649815) (lf 16980598971)) (node (node (lf 119309428072601) (lf 126455380754476) (lf 119309428072601) (lf 119309428072601)) (lf 9150449853405433594008) (lf 121510733455517) (lf 3211543)) (node (node (lf 53328528744465) (lf 139650862661696) (lf 53328528744465) (lf 53328528744465)) (lf 869299194305052832) (lf 1108016365720617126) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 10200743943) (lf 13745036271621) (lf 13745036271621)) (lf 26941055131685) (lf 53331750395977) (lf 132506990543024)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 136903762043033) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 15302295604) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 69825498701855) (lf 3473693)) (node (node (lf 7084274890716363292816) (lf 16107044931) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 954875284611965122) (lf 7315742763) (lf 3211601))) (node (node (node (lf 900812294115631238) (lf 1597447) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468903) (lf 8855378520966094717072) (lf 16712130775)) (node (node (lf 117110136316053) (lf 94569274638376) (lf 117110136316053) (lf 117110136316053)) (lf 170427993702438) (lf 6376104027) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 15302311990) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 12986944728738600452128) (lf 3195179)) (node (node (lf 29139809902597) (lf 138551887888456) (lf 29139809902597) (lf 29139809902597)) (lf 12101532530700077023240) (lf 13429788191944845393964) (lf 3440993))) (node (node (node (lf 253959) (lf 15436144742) (lf 253959) (lf 253959)) (lf 62126769446959) (lf 12544200348022960848916) (lf 136905708208312)) (node (node (lf 1253401) (lf 136350717116456) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 68725987057755) (lf 3547567)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 1876164) (lf 3424567)) (node (node (lf 127005875314855) (lf 126458065109076) (lf 127005875314855) (lf 127005875314855)) (lf 1794253) (lf 69826572574823) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 101166882300040) (lf 16913301628) (lf 101166882300040) (lf 101166882300040)) (lf 15906611405) (lf 62129856716849)) (node (node (lf 11879456905) (lf 116558433779736) (lf 11879456905) (lf 11879456905)) (lf 8855301943827497320592) (lf 9076770979996205891734) (lf 16846250171)) (node (node (lf 7969822186296669536392) (lf 139649520484396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 67623924883483) (lf 123709890928797) (lf 3375385)) (node (node (lf 87046201075363972919820304) (lf 1597519) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 581699) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 11274616839) (lf 40133852209157) (lf 40133852209157)) (lf 26941055082509) (lf 53331750363153) (lf 811059)) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 136903762026697) (lf 210015244730478)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 140202833862871) (lf 3211553)) (node (node (lf 8265006124671624741008) (lf 16912449603) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12027628456416746422278) (lf 109412288176133265261609002) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 13422878792) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 12470404363979179180050) (lf 17114783927)) (node (node (lf 116560313417877) (lf 105564391079976) (lf 116560313417877) (lf 116560313417877)) (lf 105015777091735) (lf 6107586587) (lf 3227907)) (node (node (lf 2214846487) (lf 138550679928886) (lf 2214846487) (lf 2214846487)) (lf 106115691405495) (lf 1013431976714764496) (lf 3440941)) (node (node (lf 1368103) (lf 1753167) (lf 1368103) (lf 1368103)) (lf 119311039013061) (lf 130307900350637) (lf 3195235))) (node (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 117112149942421) (lf 8523849851)) (node (node (lf 18143619751945) (lf 100067101294636) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297241) (lf 68725987057749) (lf 3326221)) (node (node (lf 35736342749213) (lf 12885450816) (lf 35736342749213) (lf 35736342749213)) (lf 9371810785588751483038) (lf 61029942616103) (lf 3359035)) (node (node (lf 1384489) (lf 15034138720) (lf 1384489) (lf 1384489)) (lf 1925339) (lf 69826438324271) (lf 3457393))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 16913186940) (lf 26940786647049) (lf 26940786647049)) (lf 7315497029) (lf 140203907735783)) (node (node (lf 927837191354318982) (lf 85772107743256) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446929) (lf 990910679573217476) (lf 8523833435)) (node (node (lf 101715094462613) (lf 109962706092076) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280873) (lf 51132995575837) (lf 3293455)) (node (node (lf 18143888220177) (lf 14362869824) (lf 18143888220177) (lf 18143888220177)) (lf 21475369008) (lf 13208364209916567371814) (lf 3375425))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 136355548954736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 778319) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 136903762043093) (lf 208915598884972)) (node (node (lf 32437539397651) (lf 13087703092) (lf 32437539397651) (lf 32437539397651)) (lf 11585104749883086422042) (lf 121510330736797) (lf 3522841)) (node (node (lf 88521223381137) (lf 1753283) (lf 88521223381137) (lf 88521223381137)) (lf 1728707) (lf 66528037642281) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 12080701492) (lf 40134926082057) (lf 40134926082057)) (lf 1062952877965025450) (lf 123709085556937) (lf 2023603)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524850) (lf 136904298930329) (lf 140204578824383)) (node (node (lf 10477894764999764770828) (lf 13087719478) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115557138605) (lf 9371954918371161129118) (lf 3227943)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (lf 8486466157489704943750) (lf 68727060930667) (lf 3211615))) (node (node (node (lf 112711552966797) (lf 1753095) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 1744981) (lf 25233924200)) (node (node (lf 10256524826167014998022) (lf 13892911144) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 9076653869361651826838) (lf 16846135515) (lf 3326211)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 140200686117047) (lf 7181492323) (lf 3391797)) (node (node (lf 30239724199971) (lf 16107044943) (lf 30239724199971) (lf 30239724199971)) (lf 972891882211803272) (lf 139104396091565) (lf 3211625)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 131956428636256) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 990910679573102740) (lf 17114833147)) (node (node (lf 88520954912905) (lf 14362705964) (lf 88520954912905) (lf 88520954912905)) (lf 136901614182553) (lf 139103322218715) (lf 3178773)) (node (node (lf 53328528777233) (lf 131954281152576) (lf 53328528777233) (lf 53328528777233)) (lf 175926222913568) (lf 135255904018598) (lf 3506497))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 128654538801323) (lf 139654889193596) (lf 128654538801323) (lf 128654538801323)) (lf 1827023) (lf 132507124990128)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 123709622509721) (lf 139105000063164)) (node (node (lf 10404369013426501148690) (lf 116560312827956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3326235)) (node (node (lf 123708011454621) (lf 1867971) (lf 123708011454621) (lf 123708011454621)) (lf 11953832472922519257092) (lf 1925227) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 12483354682) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 123709085524113) (lf 137455463973042)) (node (node (lf 83418980840616371454885892) (lf 136349911810076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366442524820) (lf 9150562459341049888920) (lf 1148555360443547838)) (node (node (lf 103914654638229) (lf 116560447045686) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472877) (lf 53332689952801) (lf 3424553)) (node (node (lf 29140078338083) (lf 126457259802696) (lf 29140078338083) (lf 29140078338083)) (lf 12101532530700077023300) (lf 62129722466349) (lf 3342687))) (node (node (node (lf 253969) (lf 1867783) (lf 253969) (lf 253969)) (lf 26941189365801) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 118209782210711) (lf 15302197288) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 9224371956933029675162) (lf 3457285)) (node (node (lf 12819095707) (lf 14362820666) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 15839568068) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 14363033684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 876611) (lf 8855504637150434525356) (lf 3211631)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 96768366002312) (lf 15436906598) (lf 96768366002312) (lf 96768366002312)) (lf 14832738501) (lf 62129856946257)) (node (node (lf 5436219409) (lf 13087473688) (lf 5436219409) (lf 5436219409)) (lf 132504104607913) (lf 9076798002144061571270) (lf 17114816747)) (node (node (lf 6789122479188201341064) (lf 131952938975276) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433495704) (lf 139103053766813) (lf 3227927)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 869298094524989600) (lf 1108016365720617126) (lf 3195205))) (node (node (node (lf 22541129293829) (lf 10201653272) (lf 22541129293829) (lf 22541129293829)) (lf 26941055131661) (lf 62128917192781) (lf 1007715)) (node (node (lf 46732801122323) (lf 102265050841116) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 123709622493385) (lf 2089087)) (node (node (lf 102265185861787) (lf 126455917625396) (lf 102265185861787) (lf 102265185861787)) (lf 106115557187741) (lf 12913153249393756454942) (lf 3490077)) (node (node (lf 8264866511433774596240) (lf 16107724912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1026932878649893058) (lf 7449960547) (lf 3195219))) (node (node (node (lf 1155085) (lf 1105987) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 1728595) (lf 16712130743)) (node (node (lf 117110136348821) (lf 98967321215016) (lf 117110136348821) (lf 117110136348821)) (lf 170427993702422) (lf 6241869851) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 1585320401457348640) (lf 3260715)) (node (node (lf 29140078338053) (lf 139651399532616) (lf 29140078338053) (lf 29140078338053)) (lf 12101532530700077006856) (lf 132507057873125) (lf 3490145))) (node (node (node (lf 385055) (lf 16107044871) (lf 385055) (lf 385055)) (lf 35737416605737) (lf 1531274456545656852) (lf 136905708208312)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184567) (lf 68725718605909) (lf 3383707)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (lf 140200551833775) (lf 15839568068) (lf 3473719)) (node (node (lf 127005875364007) (lf 131955623329876) (lf 127005875364007) (lf 127005875364007)) (lf 1925325) (lf 69826572574767) (lf 3309935)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3416479) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1400875) (lf 17047519358) (lf 1400875) (lf 1400875)) (lf 8707854109071898083468) (lf 62129722695729)) (node (node (lf 14026940553) (lf 14362542104) (lf 14026940553) (lf 14026940553)) (lf 1466419) (lf 9076798002144061472918) (lf 16846119099)) (node (node (lf 7969822190145161576584) (lf 100067638165556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414162721943142426) (lf 139103322218701) (lf 3408153)) (node (node (lf 88521357631641) (lf 1695939) (lf 88521357631641) (lf 88521357631641)) (lf 680003) (lf 66527500755017) (lf 3408201))) (node (node (node (lf 40134925950981) (lf 11275395112) (lf 40134925950981) (lf 40134925950981)) (lf 59926672416805) (lf 62127843385361) (lf 679987)) (node (node (lf 29138736029701) (lf 109961632350236) (lf 29138736029701) (lf 29138736029701)) (lf 169328347856932) (lf 119311307448473) (lf 210015244730462)) (node (node (lf 18143888236557) (lf 139650057355316) (lf 18143888236557) (lf 18143888236557)) (lf 139100906021045) (lf 140202833862815) (lf 3326241)) (node (node (lf 8265006124671490523280) (lf 16913031292) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12027736546106338197510) (lf 16040960235) (lf 3539285))) (node (node (node (lf 9887797112474236461060) (lf 1105999) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 14430150867) (lf 16577781975)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 8255135771) (lf 3252619)) (node (node (lf 6375612447) (lf 139650191573046) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 1013431976714764448) (lf 3457325)) (node (node (lf 30239321546787) (lf 15033172047) (lf 30239321546787) (lf 30239321546787)) (lf 972891882211819716) (lf 139104127639725) (lf 3228003))) (node (node (node (lf 1433745) (lf 16912449543) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 121510599237829) (lf 8389615723)) (node (node (lf 1261025489527685140) (lf 102266124582956) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288703145) (lf 53332555767837) (lf 3162383)) (node (node (lf 53328528793629) (lf 13087801408) (lf 53328528793629) (lf 53328528793629)) (lf 9371810785588483047582) (lf 57731273252903) (lf 3391803)) (node (node (lf 26940786663461) (lf 1867990) (lf 26940786663461) (lf 26940786663461)) (lf 1053962173398220994) (lf 69826438291503) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2862518c27f070d 0x121a519ca170b32 0x18f416a4a358762 0x28de0f285870c7b) (w 0x28e60d681a1010d 0x28ee34b869907fd 0xa2437f88170ec5 0x207c3b3428980f2)) (q (w 0xb5a51ec80b0ec7 0x207c4054a3f8ee2 0x290e3348a41903a 0x1ba43734a458d4e) (w 0xa6431946e78016 0x1a0c3534a4788a2 0x292e37687689493 0x1ab2526c5c50ae1))) (q (q (w 0x201c3d54a4f8a36 0x294600583f30dba 0xdea529c0af0599 0x15c252ac07d00fe) (w 0x207c3dc4a578bc2 0xd9c1b8835a94b3 0x1e4637a879094b7 0x128252ec2a10581)) (q (w 0x1b7c36e4a5f88c6 0x1c02530c00b0dbb 0x2c03c86d91032 0x16c093812514c7) (w 0x19ca532c14b0292 0x203c3c54a6785e2 0xe24535c80d14d3 0xb2a537c66d14db)))) (q (q (q (w 0x26640064a7185de 0x1dc2539c85d1333 0x29de3c38a759052 0x9dc0f2838505aa) (w 0x29ee41487e094f3 0xb2a53ec3070ce5 0x11442b04a7f81aa 0x2a0e06882ca9503)) (q (w 0xbf4542c4c10ce9 0x2a2640f881c950f 0x2a363548a8b8f12 0x2a2c1c44a8f8712) (w 0x2a3e0cb8a8e9523 0x2a4e1c2826d0c69 0xb0254ac4ad1391 0x1bcc3de4a978546))) (q (q (w 0x2a6e025821a9533 0x15c254ec6510ce5 0x2a864838a9f8bc6 0xafa551c3030ce5) (w 0x140c2ab4aa583a2 0x1e43748708954f 0xb3a384c79d0dd3 0x18c1254aa9860a)) (q (w 0x2ab606b82cc9557 0x21a557c8010c81 0x14243544ab18362 0x2ad654c876c9567) (w 0x1d9c55bc81f0e3d 0x2aee31485609573 0x1dba55ec45f092d 0x14441ff4abf8dea))))) (q (q (q (q (w 0x20a43c34ac18a42 0x2b160fa85929587 0x20b43bac80f0ee9 0x2b260c4838e958f) (w 0x193a565c80f1019 0xacc1714acd8d2a 0x2b4615982c6959f 0x1f8e3f1880f1059)) (q (w 0x155a569c829104d 0x22fc56ac4ff0322 0x1dee37a877a95af 0x19da56cc6550ced) (w 0x2b0c4134adb8cae 0x2b7619f82c69587 0x2b0c35e4adf8566 0x2b8e2df858c95c3))) (q (q (w 0xe3a572c45f0939 0x207c3e94ae78f12 0x2a161848a8495d3 0x1e3c3ebc7d90fad) (w 0xe3a576c55715d7 0x194c3394aef9516 0x2bce28d848895e3 0x1ac257ac68f0d5d)) (q (w 0x14742444af78a52 0x2bee329867095f3 0xb2a57ec6470595 0x19ca57fc2b305e2) (w 0x1ea2580c2cb0c8e 0xfcc3808b039032 0x20a438e4b0580f2 0x129c33a4b078ee2)))) (q (q (q (w 0x5c409c4b098caa 0x2c3653a874a9617 0x19e2587cad30fa1 0xc2433c4b11860e) (w 0x2c561788ada9627 0x1d2258bcae1070d 0x7b438c8b198fea 0x14001800101ca)) (q (w 0x135c2da83f283db 0x1d740a582450816 0xaf43b486ed0e66 0x4bc11283f29637) (w 0x1cc03780070006 0x8aa58ec7a90e52 0x1af2115c3f10252 0xec449a43f18b02))) (q (q (w 0x12fc244848701aa 0x261c1a58930963f 0xa5c3194b218d62 0x2c9632d86ca9647) (w 0x24c458fc45f163d 0xc1410c4b27925e 0x23a458f88ea9653 0x24a258fcb271652)) (q (w 0x2c7c4718b279652 0x2cae17f8218963f 0x2cb64498889111a 0x12cc5024b1f963e) (w 0x194453e4b2f8992 0xe140ee8b1e9663 0x9143ad86eb0f12 0xcc278840b0a0e)))))) (q (q (q (q (q (w 0x23401c8013001e 0x2c7e01a8037011e 0x2cce180830511b9 0x2cd606a84bf0239) (w 0x2cde59a8b2911d1 0x2ccc59b821911c5 0xc2c14b821a9667 0x2ce649188d71272)) (q (w 0x2cb459c84771665 0x9142e781dd01be 0x1e243dd875f070a 0x1cd437586ed0de2) (w 0x2c7c0a587310e66 0x4400a800f0066 0x23c04680390026 0x8ac58e8035006e))) (q (q (w 0x1b6c3aa87a91636 0x3c00380050e2a 0x23403980130022 0xdc0f682d3011e) (w 0x1cd60378071006a 0x1d5e39687f50ead 0x2c6e4c581b31415 0x282c58d84c5023d)) (q (w 0x2594427800c9637 0x21944ed808692cb 0x2c7e2cc866893b7 0x2cce187830b1321) (w 0x2ce618783051275 0x4001873501cd 0x19e239ac06f006a 0x8ac58e4b3b8992)))) (q (q (q (w 0x2c7603880050eaa 0x2cf6182830b1245 0x32596cb2d0432 0x2cb459fc8e1107e) (w 0x166414889389683 0x85c1828b3911f6 0x1a3c3594b438432 0x22b45a2c3550bd6)) (q (w 0x222c451888d1156 0x23dc5a288f8968f 0x2d0c46a88ef11ae 0x13fc29b86c3168e) (w 0x16140a584f10a12 0x1bac3f088270e62 0xe143c387890dee 0xc742b385b91682))) (q (q (w 0x8a411581ef077a 0x1f243a4879b044e 0x1b6c36f86e30eaa 0x39c38a87170e32) (w 0x1c00280030002 0x1cc008800f0066 0x774047808d0072 0x1bc0388035006e)) (q (w 0x17ac2b840058e6a 0x2ce218ec8fb0457 0x1bb440682190cd6 0x202a361c3850f16) (w 0xa3c109474994b2 0x1f861828b368f37 0x24bc59bc3b10ae9 0x1f8659387e1126a))))) (q (q (q (q (w 0x226444e8b371145 0x143f0cb3f0fc2 0x77406f80390066 0x1e6a002c035006e) (w 0x262c489879b8616 0x14241158992964f 0x1d5640c87549683 0xc2c4808b4108ed)) (q (w 0x540198b270432 0x1e6c4834b418022 0xe145a04b439302 0x1bac37987890f7a) (w 0x4416187670eda 0x774047808d0026 0xd401b81ed05a6 0x1439a806f00e2))) (q (q (w 0xc2c59b89848f7b 0x2c9e5a18b270432 0xaf45a0c7630f11 0x1ef45934b43870a) (w 0x1cd40ee80390066 0x7b416980051686 0x1bc0388035006e 0x44009808d011e)) (q (w 0x224c14782168f7b 0xcc3de8b279116 0x145a1873503ba 0xd401b81ed05a6) (w 0x234047806f00e2 0x1aba002c0110026 0x1459f47358bd6 0x1bac5734005806e)))) (q (q (q (w 0x85e14882168f7b 0xa4614782ff0425 0x1ee2573c037167d 0x1d72574c55b15d2) (w 0x26ec0064b45901e 0x26dc00649bb90fa 0x2d143b449b790f2 0x1d6a15ec2bd0482)) (q (w 0x9043c4875b903e 0xaf615e8b2d070a 0x1c54596c8190e51 0x2d1e27f8476968b) (w 0x325a4c3c10b25 0xc2c4bfc85312fe 0x2c9c01981dd0432 0x7b41698005057a))) (q (q (w 0x23c0ee806f00e2 0x4c01a8037011a 0x2c9e019800f0022 0x7b41698b430d85) (w 0x1bc0388035006e 0x44009808d011e 0xe32361c03303ba 0x2d363348b4b94d6)) (q (w 0x1aaa5a7c65b0935 0x17ac45587e10a12 0x1bac40e85710b8a 0x222c451838d0f12) (w 0xaf45938b430d86 0x4c008800f0066 0x37c047808d0072 0xdc0f682d303ba))))))) (q (q (q (q (q (q (w 0x140378071006a 0xa4c2268634800b 0x6cc08c41ed8bc6 0xb4e23380dc857b) (w 0x1b0e2ad86ed0fa9 0x1f865a384ff15d1 0x2b9a574c5e70d5d 0x1f844f94005800a)) (q (w 0x27ce1828b351636 0x2c6e594802f0019 0x2c6e58d83a30ae9 0x27ca593c2a905a9) (w 0x2cec49d49f39636 0x394593812e9637 0x1b6c37187150e5a 0x16d41f98b1d0f5a))) (q (q (w 0x91412084d70816 0x1dc4399875d0296 0x1d943b486f70dda 0x1c0018001058a) (w 0x1bc0098011001e 0x23c046803500e6 0x1d243354005800a 0x24cc4978b47000f)) (q (w 0x68c08f84c5097e 0x86410e825b010e 0x248c58d8847125a 0xcc4f98005167a) (w 0x2340448011002a 0x32002c0df0122 0x140d1c843120a 0x1d7a002c03914e6)))) (q (q (q (w 0x1bd439c425b8ffe 0x1ce6378876a8ddb 0x21a06ec0dd022d 0x1f64411474982d2) (w 0x1d7e01c8a728ebb 0x872173c64705cd 0xcc1858005051e 0xa3e1b08086800b)) (q (w 0xf8a1b0c6f31025 0x343b8c3a3074a 0x24b615082c2920b 0x32002c00512fd) (w 0x1444bc837112e 0x190c1974005806a 0xbc594884693e7 0x194c32a83c69637))) (q (q (w 0x2c7631c86a8878f 0x26aa5a1c6830d51 0x131400689a30fc2 0xc1459a8905168f) (w 0x249e493800c96a3 0x2d4e1e0865f0939 0x249a5aac69b0665 0x4400a803316a2)) (q (w 0x2d4606f8091011a 0x26625abc30514fd 0xcc58d803916a2 0x2c6e37888109333) (w 0x1b325a8c68f0d59 0x1ef43b34b598c0e 0x4400987bd858a 0x23c4cc8b5b811a))))) (q (q (q (q (w 0x131c33c4005800a 0xd400288969333 0x2d761aa82c6800b 0x8625afc035112d) (w 0x105c3564b6183ea 0x17842bc4b638832 0x2d9e328867096cb 0x1cc25b4cb410589)) (q (w 0x145734731903e 0x2b9e2f5856e800b 0x24ea131c263010d 0x211c0064b6b8f7a) (w 0x13243b887bd16db 0x21940064b6b96d6 0x440198b6a96df 0x2dae047808d0026))) (q (q (w 0x2d7a5b8c4b1113d 0x2cea3afc75f16d6 0x2cce4dd8a731666 0x22a41868b710cf1) (w 0xc3659988991126 0x2cce1b4836b010d 0xc3259dcad31035 0xc3601c80350ebe)) (q (w 0x323afc08f16b5 0x1d7c5b64b5b9076 0x24c23b8c0330ee2 0x1dc63b884b30ebe) (w 0xe43b8875f1251 0x137426b84748ebf 0x1c5436d8729025a 0x54001800101ce)))) (q (q (q (w 0x1401a806f0022 0x1b6e29186b089bb 0x1caa394c847124d 0xa8c38b812b0dbe) (w 0x449682c301ca 0x1bc00980110006 0x2d6a000c005006a 0x202c33540e5917a)) (q (w 0xb0e3b3812b8dd6 0x268c5b740018002 0x47c25989308dbf 0x24a44598b3d0352) (w 0xcc3af80011246 0xc3400280df0072 0xd44358400196be 0x1a4c1ff430d8a52))) (q (q (w 0x15923afc6910dd7 0x2cbc5394767888e 0xc1407280d1023a 0x22f645e800c8ee3) (w 0x1dc436f800709b9 0xc1459a8039000a 0x606f80330002 0x1643689ab0019)) (q (w 0x601c800114e5 0x225a003c307058d 0xdc59f80350002 0x137606981188003) (w 0x292c3994771897e 0x1bdc41386be8e67 0x249e1b882e28def 0x19e24d1c3450d61)))))) (q (q (q (q (q (w 0x1ccc16249ab861e 0x98a0a3c729028e 0x98e197833102d2 0xa3a0a3c14701c9) (w 0x40a3428f86be 0x3c0088013011a 0x51e0d581188003 0x14a41afc45f0911)) (q (w 0x251c006473381a6 0x23c3de8728928f 0x2cf60088013011a 0x24d25adc6490935) (w 0x2d2c3354b5f8456 0x14f432d86ce9697 0x2db6019890496d7 0x12cc4d3c9a70019))) (q (q (w 0x267e4cf800c96df 0x2dce1b98375010d 0x2db22ddc5bb0651 0x12cc4344b7596de) (w 0x214c18581a9023e 0x2cf406f803316ea 0x601c8a730002 0x45b6802f1651)) (q (w 0x2d1c45e4b298066 0x2440468011002a 0x37c0008305166a 0x21b245ecb290066) (w 0x22f441d88650fc2 0x4400a8b29098a 0xc1459a8091011a 0x1f8601980df0002)))) (q (q (q (w 0xc140688b6f0239 0x34408e84b310d2 0xc1406f80330fc2 0x601c8a730002) (w 0xcb201cc6f30e6d 0x444b46f386da 0x1ea41f94001806a 0x1cde06d82cc806b)) (q (w 0x18823f0c3c10941 0x459f48658bea 0x8b43794001806e 0x4c41b7832e806f) (w 0x8b601b80870263 0xb32379c63b0d51 0x13140a348bd86ae 0x131640787ba828f))) (q (q (w 0x2bbc35447bb9042 0x2ca62d5866e95df 0xc8259ac63b0d7d 0x18fc2394b3d8d12) (w 0x151a5a3c0c30582 0xe325b6c17109d6 0x6fa046c08f011a 0x1baa0dcc1b900fa)) (q (w 0x1ad435885d90bca 0x1bae4078820837f 0x1b625b7c67d0d4d 0xa8c15f4b759032) (w 0x1b5c3d383f296ef 0x28412f80868daf 0xa6c14680868143 0xa6e3478b58851b))))) (q (q (q (q (w 0x163210ec04f0439 0x7d42c747a78782 0x15f62be86bc96b3 0x206a145c28b010d) (w 0x20a43b24b7994ea 0x5e41c44827904e 0x2df62ed857096f7 0xa341b5853f0da5)) (q (w 0xdae30386590c66 0x1634365853d0785 0x28ee30386591476 0x1c3a5bfc34b0d61) (w 0x2c06686d5102e 0x1c3e52086a6819b 0x2e0620e85c107fd 0x123a5c1c0c30589))) (q (q (w 0xafa5c2c51b0972 0x105c3af4b87947a 0x8320dfc1bf0d5e 0x232a3afc1e50b46) (w 0x2e262f885f50b1e 0xb6258bc63b162d 0xe1a16cc025004e 0x28f41604b8b9516)) (q (w 0x2e360f282d4947b 0x2d225c7c6531691 0x3b41724b498cbe 0x16a421d83d49723) (w 0x2ac60d28ab09727 0x1c825cac2a31549 0x178c2b94b9794d2 0x2e663ec87248ae7)))) (q (q (q (w 0x11c33781011026 0x270c442800c9737 0x2e760f082d49387 0x1eb25cfc0670495) (w 0x842371c3f30dc6 0x1a3c4e147ad83a6 0x28f651e866a9743 0x11ca5d1c59f0cd9)) (q (w 0xbe41714ba58186 0xd3c35a4ba781da 0x2eae26386749753 0x11c0824bad85fa) (w 0x2ec62618670975f 0x62c5d74bb38c86 0x2ede2588670976b 0x12725dcc19701fd))) (q (q (w 0x2adc3dc4bbb81da 0x2ef60c48388956f 0x156a3d5c7ab07e5 0x29a43d04bbf8876) (w 0x29a6534874e9783 0x156a5e1c211071a 0x2f45da4bc595d6 0x2f2606882cc978f)) (q (w 0x19ca3a7c80f0e9d 0x6445a64bcb8c86 0x2f3e0fa82e0979b 0x1d4253cc2a914f1) (w 0x2c6c3a846f18de2 0x92603382489637 0x2f463c587751719 0x12320b8c1710275)))))))) (q (q (q (q (q (q (q (w 0x2f4e32484870222 0x19b25eac0d70591 0x2ae40824b87970e 0x1c06380807897af) (w 0x36237ac6f50e4d 0x203c3904727829e 0x1d763ae87248e43 0x11c25ecc4ad0ce9)) (q (w 0x1ce43a847bb8f76 0x18fc23847399706 0xf4c40f879e8ea3 0x384531479f8f72) (w 0xa8415f4bdb81c6 0x2f7e31c847097bb 0x11c25f0c4c30cf1 0x15a45284be389fa))) (q (q (w 0xd2416745698ace 0x2f9e3ea855a97cb 0x10ec33786c31019 0xb2c326848a8d87) (w 0x2fae32682cc97d3 0x20725f6ca6d0cd5 0x99c3a4412b8256 0xf523a4c2e505c6)) (q (w 0x144c277481d887a 0x2fc6294848897df 0xb025f9c6550ce1 0xe3a55cc1051572) (w 0x2fde0818bf5972e 0xb32567c2f1159d 0x2ae25fcc2b50676 0x29dc1c44bfb8186)))) (q (q (q (w 0x1c941b0866a94ef 0x1c963d883f286c3 0x1aa23d8c2ff059d 0x2ffe3418bfd8a06) (w 0x1234247845f09a1 0x31c3a88a3c89a3 0x19ac405881f0f72 0x300e32986769803)) (q (w 0xb0455acab508e1 0x301e256849a980b 0xb3a604c6570ce5 0x118c2a34c0b860e) (w 0x2e02606c49d093e 0xe9c35886af09ca 0x181c2c644e58c92 0x201c37c4b818cb2))) (q (q (w 0x203440787fa8df3 0x7d4027821a981f 0x304e12882d49823 0x1b5640b86d50015) (w 0x305603181a702b1 0x8ba60bc67d0d7d 0x14c424d422f8b86 0x1bca60dc0df1833)) (q (w 0x1bac3544c1d8256 0x307451e46eb8ed2 0x307e42780868ed3 0x15ba610c6070d95) (w 0x37c24d4c238752 0x309e31f8a3c984b 0x19f4614c12b0d51 0x1bae37582c09857))))) (q (q (q (q (w 0x1964616c6070b1d 0xb545c681dd141a 0x30741618aa4985f 0x307631c846e8587) (w 0x20843dc8c318d52 0x2034405880f103e 0x4ae0958b429867 0x30d6218842b0c65)) (q (w 0x1b4636986430da1 0x1b4e1bb8379010d 0x30de41f85ab10b9 0x30e647185a1139d) (w 0x30ee1d183a507bd 0x30e42d5859f11e1 0x238456088ae9873 0xdac2248a3a91c3))) (q (q (w 0x2e0401783a5085a 0xdae30386590b1e 0x19b251dc1d111dd 0x197c3d34ac18b42) (w 0x30f6326849a8f4f 0x104620b841107bd 0x18d420e85bf07fd 0x3b408d4c3f8c66)) (q (w 0x26ce4d9800c9883 0x30aa4a3c84b128d 0x2d6c3674c4389e2 0x2d6e32d853d0956) (w 0x20da622c6070c65 0xb4015883b028e 0xfe61fc800c828f 0x30fa1dcc3a30771)))) (q (q (q (w 0xa3c4bd4c3b9876 0x2e32147cc17110a 0x178c4384c3f8542 0x31266118476988f) (w 0x308a625c5f10b29 0x2d0a611c4770bc6 0x1fd43824a439486 0x31361d483e08e0b)) (q (w 0x127a627c0330231 0x1aa2628c65f0782 0x191424f4c538cfa 0x290435444998932) (w 0x29060638a96893f 0x1baa62ac5f10c49 0x20a451f46eb818e 0x315e30586cc947f))) (q (q (w 0x1cea62cc5f10c5d 0x128239dc6ff102e 0x197c2cb4c5b8c8e 0x21a4298849898bb) (w 0x1cee39d807898bf 0x2862630c1dd0b1d 0x181c2ca4c638aee 0x2d663308b588b2b)) (q (w 0x12624b5c96b183d 0x127c3344c1f81da 0x1eee3dd86a8893f 0x376016802b01b9) (w 0xbc442865d05d1 0x1d441604c65805a 0x207c3b787b918cf 0x1ee640a880b0f26)))))) (q (q (q (q (q (w 0x139e27384e30d9d 0xb8a634c64b0d9d 0x2022635c66301de 0x20643f74c6d95a6) (w 0x1ea61f986010f52 0x4b400586dd0e55 0x4ae27e812a8dbb 0xc9a637c0b714c5)) (q (w 0x20a45574c71825a 0x158431586d0955f 0x14c437b462b8a7e 0x7142d98a508def) (w 0x1dbc32086a7057e 0x203c3c988011042 0x202440688151052 0x11ac34182a30cd6))) (q (q (w 0xa8c51e80c9016e 0x18d20e2c50509ee 0x20a43be476f8892 0x1e0e3c987828efb) (w 0x2c12400c2a31479 0x188431385f3050a 0x20362d38a188c43 0x20aa639c0af02a9)) (q (w 0x2a63ac77f103e 0x2c0c3e346d98db2 0x2a5a581c53707e6 0x7545304c778186) (w 0x1baa63cc2a7054a 0x2dd438a46eb8a12 0x1c1403c4b758016 0x1aea63dc7190e0b)))) (q (q (q (w 0x14f42af4c7d8b62 0x26be4d7800c98ff 0x8ba5b6c42f16d9 0xe941e2422f84ca) (w 0xf0e1d283c2878b 0x18422a2c42f0a89 0xe8c1db46118862 0x11961d38464876f)) (q (w 0x7e2217c42f0a8d 0x10c430741f9805e 0x7ee01781fa8a8f 0x3ca078c02d01e1) (w 0x10ac22940f3805a 0x10ae215845488a7 0x142029c02b00a5 0xac02a40518056))) (q (q (w 0xed61d183b480ab 0x2821e3c3a5078d 0x195c56740a18862 0x39e01280e68863) (w 0x1112074c02501d1 0xa41de44458846 0xefe01483be877b 0x14da024c0230091)) (q (w 0x109c29c4455884e 0x14e621486008a6f 0x110a1d7c39b075d 0xe842b644438846) (w 0x11761cf845c8adb 0x7c20f7c02703dd 0xaa416b41f1804e 0xde15b80368c03))))) (q (q (q (q (w 0x301a307c46117dd 0x239c4704acf8caa 0x239e17d8c0891c3 0x1b0a0dfc3a3037d) (w 0xe842b446c38b4a 0x1ea621487a88ad3 0x8b254ac4c31529 0x945ed422d856e)) (q (w 0x2fbe61a8c3a97b7 0x2a370c6e10015 0x1bbc00f400b8dca 0x1b963818078803f) (w 0x1e2377c6ff00f1 0x1c3404c40798e0e 0x26638580988dff 0x11721f9c7af07e5))) (q (q (w 0x1f04270445d8f6e 0x1c0e3ee856c89c3 0x16f22b6c7df0ad9 0x200c32045bd8fd2) (w 0x190640286408e0f 0x16f2270c82909c1 0x1ffc3f245bd9052 0x1c363ff87fc8e17)) (q (w 0x26200fc7ff003d 0x1f643d140998ffe 0x1bfe3ec86fe8f47 0x1c1a3bfc81f0efd) (w 0x203c3d04707903e 0x1d863c987608f43 0x1bba3a9c7930ea5 0x206438846ef902e)))) (q (q (q (w 0x1e4e40c87968e23 0x1faa3cbc8190f85 0x206436c47af9032 0xd640c80348db3) (w 0x1c0a22ec81908b9 0x201c3cc47039032 0x1c5e40387168f33 0x15b23a3c8070e8d)) (q (w 0x1fd43f9456d900e 0x1b863fa86e08f6f 0x1e2005c7cd0015 0x1f341f940798f9a) (w 0x1bf63c286fc87e7 0x1cba38dc7850e35 0x1e1439f472f8f0a 0xe8e1d1800c8e7f))) (q (q (w 0x321d3c3a70019 0xe6400643fb87f6 0xe961d2800c8733 0x323c2c8550019) (w 0x26fc00647c1933a 0xffe42c83fe801b 0xefa1dec39d0779 0x10941de43bf873a)) (q (w 0xefe21283be877b 0xf123e1c861133d 0x10b41e143c5885a 0xf1e21683c68787) (w 0xe921ccc8570731 0x843c243a58062 0x1e1642f87c0885b 0x183a1ffc86107fd))))))) (q (q (q (q (q (q (w 0x21c44d7460f8d26 0x1f3643a89b28f83 0x323ecc869134d 0x16ac5cd400d9102) (w 0x8b61a0822c8fbb 0x7623efc6611589 0x21a3f2c6d50e82 0xe8c24647e98f86)) (q (w 0x1fce15082d48fd7 0x27ca3fac2a105ad 0xa9c53047fd8c8e 0xdc45aa47ff854a) (w 0x197c1e24803856e 0x13ba402c4990936 0x1d8c3b948078d3e 0x203e15087f50582))) (q (q (w 0x298a40bc2930729 0x1f3a40cc3990f0a 0x135422a80930dd2 0xe241c386a902be) (w 0x2b4c3c88a89182e 0x19f440488151016 0x20a61a08aaa903f 0x2c1242ac4510c69)) (q (w 0x298a42cc2750b8e 0x21864d489df10d6 0x16324cec6490911 0x2e72305c6590c16) (w 0x72c104499f8552 0x7745c749a783be 0x190c33a49af85aa 0x26ce1a583030d62)))) (q (q (q (w 0xd2c1818bcb0d61 0x2e3457d88a4937f 0xaa41c3878714ea 0x27ce445889104ee) (w 0x2f6c555c1df05a9 0x27144b3899f0552 0xec0238041132e 0x29d439080ff020a)) (q (w 0x2d561c487870f16 0x22a25cdc0bd0312 0x301e5cd89f393e6 0x1a2c23885070e49) (w 0xc7c19084df0c72 0xaa43738bdb0442 0x2cfa18fc0e1017a 0x10641da44df980e))) (q (q (w 0x30d62ba8571180f 0x29d45c68afb1195 0x9dc15483870f0e 0x22c445b88cf115e) (w 0x195450044df89be 0x32063388c3b8ca6 0xeba53cc18914f2 0x18fc23884730a0e)) (q (w 0x1b540f0879505aa 0x38405e83c917b6 0x2aaa4b4c96912c6 0x29d453c89690556) (w 0x8c3c48a590f0e 0x3fc08280410076 0x9dc1c7878b0e42 0x25a64dd80bd0312))))) (q (q (q (q (w 0x245406f83a716a5 0x1c845c680ff121e 0x2ef43c3878b14ea 0x6244b488ff0552) (w 0x23aa4b4c9f3017a 0x25a64b488f517e6 0x2e3446289af1195 0xaa41c3878714ea)) (q (w 0x22dc46788af04ee 0x137e26f89691162 0x25424b4c3a70935 0x1b7c26f895b17e6) (w 0x109438483be89bf 0x190c32a8b208e13 0x26041818928935f 0x24cc181898893e7))) (q (q (w 0x77c0e5820c9557 0x108c012831e9643 0x13fc23b839b0ab6 0x9bc1074c83817a) (w 0x19c2642cbdb03c2 0x1c845f34c87935e 0x322632186b097cf 0x19d4645c655140d)) (q (w 0x321c4c9893d0606 0x321e1d684768607 0x77c0a0818717b6 0xb544cf8323020a) (w 0x1dec3c186f514b2 0x14c435f88331056 0xaa402380df100a 0x2c1c3004141817a)))) (q (q (q (w 0x5045024c8d8202 0x192433d8ba1191a 0x11c4f489b90d62 0x24ec1a580bd13a6) (w 0x26445168977119e 0x77c5ed41418606 0x29d416a899f191f 0x3246020803b0552)) (q (w 0x288c35f8ac71719 0x281424d8b530a62 0x8845314c9381be 0x3fc0ad81270446) (w 0x1dfc5cc8323167a 0xec02087730ef2 0x2e846498c8d0c02 0x1ac432486430cf6))) (q (q (w 0xaa44f4887b1372 0x233c49d834b017a 0xc0c4c88a2d12ee 0x26cc45441418282) (w 0xc0e455888d1126 0x246c47d89b31201 0x26cc47a4c8d9232 0x324e46b88dd11ee)) (q (w 0x256c4ae89b31285 0x32346498141123e 0x50636f84df0606 0x1b72181c72b0259) (w 0x1afc11184df89b6 0xaa43448b3d0646 0x156427985369367 0x298421e87c90ab6)))))) (q (q (q (q (q (w 0x26cc4d380e317b6 0x40c05980c101c6 0x12b4463819716aa 0x1d3c3eb899f118a) (w 0x29d43be8ad30e42 0xe1c3c3878b0f1e 0x230445d88bf008e 0x9dc5cd88b71072)) (q (w 0x26944ee8c90934f 0x1c8408280ff12de 0x6241c787870f16 0x12c44628277017a) (w 0x324407f49a7934e 0x1e1c3c58721020a 0x233c05e8189070e 0x269c4dc89e912ee))) (q (q (w 0x2a8c498497784ee 0x19ca4d3c9af130e 0x267c5324aab9556 0x1641e5c3cb1642) (w 0x1f540a584770ab6 0x29d43988a590de2 0x1c7438f87230e42 0x260c4c08047176a)) (q (w 0x13fc05e885112fa 0x21141e54b558316 0xe6c2138aa31252 0x11dc2ab855b00b2) (w 0x296437887d50296 0x1c8c3908a750e62 0x2f4082871d0e3e 0x19ca1e5c18b09fe)))) (q (q (q (w 0x2d541e5804713e6 0x26bc4d384ad1556 0x24f46458aa28797 0x24821e5c3cb1326) (w 0x1c8e4b08979137e 0x26be45989bf1171 0x26bc1e584b1134d 0x12c450349a78e46)) (q (w 0x269c39188d10796 0x1c8e3e584548797 0xc8c35f87050252 0x29d43be8ad3133e) (w 0x78464749a78552 0x25dc1e589ba935f 0x8943d443cb8dbe 0x1a2459e86bd0a66))) (q (q (w 0x2e8461049f38552 0x14c445389f3115a 0x156c2ab84350876 0x229444a84ff0322) (w 0x27ce62586bc915b 0x22b445084ad113d 0x1e3c3eb8ad31132 0x2294329877d133e)) (q (w 0xe1c3c38a75171a 0x22865b882a904ee 0x22a445089bf1125 0x22ac448888d110e) (w 0xf2e0a086df0796 0x11c4a484b112a1 0xe3c3c58721020a 0x224605e82770312))))) (q (q (q (q (w 0x22d444889bf1285 0x247c4ad895d111e 0xf2e0a086df0796 0x22c45cd84b1121d) (w 0x22444df89009123 0x246c47d888b11fa 0x50436f83cb1232 0x156c1e684768797)) (q (w 0x12b447188ed09fe 0x1f5c08288eb0962 0x1e2c3c78a590e42 0x2f40c48bbd0f12) (w 0x26fc46e48919112 0x22bc47b88f51122 0x1b7c0a083cb11ae 0xf2e0238b928283))) (q (q (w 0x277c448c9af05a9 0xe6c44848939352 0x13fc2ad84770846 0x3fc01d80411126) (w 0x11ca449c0bd020a 0xf8c5a983a908ae 0x41407f803301be 0x2e3464048a18782)) (q (w 0xaa45de878714ea 0x26ec44b896501ca 0x2ebc54a8892915b 0x296439087d7017a) (w 0x1e243c5878f14ea 0xaa40c48bbd0f0e 0x12c445f4aa381ca 0x1b7c55189649557)))) (q (q (q (w 0x22b645689bb112e 0x224615488910c01 0x20ec41b897714f1 0x1b7c0a08843109e) (w 0x9dc1c3414185a2 0xc8c3bf87889077 0x912427c277070e 0x1e240ab875b00ae)) (q (w 0x9dc42783870246 0x264220845492ef 0x1f1c29c80410326 0x1cb459687b70e0a) (w 0x8940ab812d00ae 0x213c59e812309b6 0x10a4344813d04ee 0xf5c236855a94f3))) (q (q (w 0x11c2d4843b175e 0x4b45a280e69547 0x2dc62c9887496ab 0x2b4c35e8a790d7d) (w 0x20ec3c3878d0efa 0x1af42f8858e94f3 0x164a5cdcad31727 0x78453c8915074a)) (q (w 0xb5407080e303ba 0xaa45c6860105b2 0x308641d81a294f3 0x2e8453c8a750f0e) (w 0x29e635886430cf6 0x19ca551c1971545 0x1e1c53a8b8d1876 0xd5c47d83111076))))))))) (q (q (q (q (q (q (q (q (w 0xaa41c182d114f2 0x5840e989b294f3 0x213c3008977015a 0x1ad433d8ba10b8a) (w 0x29d4154813d0d62 0x20ec3c38ad30efa 0x223444a883506ae 0x213e4b28a791116)) (q (w 0x5024bbc13b02ad 0x22ec4d94141909e 0x2c3ac8228909f 0x1f024d9c5b90017) (w 0x312e35a8a798bd6 0x126424d8031074d 0x323621b8b049917 0x22b4625c3591895))) (q (q (w 0x1fdc29c41418282 0xca412b85b900f2 0x323fbc6890d7a 0x48c63941418282) (w 0x4b43ab8228915b 0x31ce2568afa8eaf 0x23144658197118e 0x1e245c68bbd0712)) (q (w 0x323e3b2876314ea 0x27d2649c0c30581 0x1e1c53a8b8d15e2 0x324c4618bbd192b) (w 0xa8444b8c4b191e 0xb441c182bb0622 0x1e243b18aa49897 0x325e4458c8f9076)))) (q (q (q (w 0x24540cb8c731221 0x2e3441d8389121e 0x1d943b18a750f12 0x243464a883a9933) (w 0x312c64b8c991926 0xe0c15d83110542 0x12b43384c4b85a2 0x30ec0cb8a13192b)) (q (w 0x1e245c68389140e 0x2a5c3b2876314ea 0x27ec45589790186 0x26ec0a082a11896) (w 0x1fcc2f88c608283 0xe443664c4b8d7a 0xc821c8c6070ce6 0x299439282230d16))) (q (q (w 0x4a402c805d0dd2 0x1df40a4814b024a 0x29963b680390eca 0x17dc16a8ac70d79) (w 0x192c1664c6183c2 0x1ca264cc6b1192f 0x11c24dfc97f137e 0x29e45d44c9b88b6)) (q (w 0x32765ca81a294f3 0xeec48383cb1221 0x24542508b8f159e 0x224a567cc3b121e) (w 0x269c449c5490316 0x15c0ab8b8900b2 0x9ec19182450246 0x17143248acf03a2))))) (q (q (q (q (w 0x2e643be86b50d62 0x1db43eb8a990f46 0x1af416c876b04b6 0x38c06f8b8d1876) (w 0x29d43f981dd0c02 0x2b4c35f84270a62 0x1a241548c9d0eca 0x1c140ca8bfa80af)) (q (w 0x4b4427872d0076 0x38416c88931162 0x136c213860101c6 0x1a2435f82a90646) (w 0x84430a82448247 0x9e4020805903a2 0x1d54382812d0452 0x11543e387cb165a))) (q (q (w 0x2cf419184db0246 0x31842f9805706a2 0x1f5c54c8b990efa 0x1dac12d86f10eda) (w 0x38c07086bd05b2 0x29d43f981df0c02 0x1d9456986bf084e 0x1a241548a79193a)) (q (w 0x1154449812c80af 0x1edc26d87cb0e5a 0x2cf419182250a72 0x3841548b8d0d12) (w 0x1fcc0f0860101c6 0x48c2c789148247 0x30ec0ee85f100ae 0x2e343f986bf0d7a)))) (q (q (q (w 0x2b4c5cc8a990fae 0x1d943b68a750efa 0x1a241548a79193a 0x12c445040578dbe) (w 0x243c5e3818b120e 0x31fa091cb8d122a 0x48c48887b7895a 0x48e48e890f1162)) (q (w 0x8445c785a9117d 0x203c3f98c9103ba 0x232c460827b03a2 0x29d446288bb171a) (w 0x1d9437880c30552 0x213e1548c930ed6 0x16c0c58c8301fd 0x1df4061884f00b2))) (q (q (w 0x1f5c54c8b990eca 0x90c11182450eda 0x1dac12d81d104f6 0x2312427c2a91926) (w 0x224e46388d30f6e 0x2ebc4308a950ce1 0x4fe09f8125024e 0x12b44d289dd063d)) (q (w 0x38407188610ce2 0x16402d880f05b2 0x90c111884f1126 0x30c2e2827b048a) (w 0x1dac12d876d1532 0x267c0e88b8d1876 0x324c3b28a750efa 0xe44465431f8552)))))) (q (q (q (q (q (w 0x29921c8c8cd11a6 0x11c40118427073e 0x62c27f8bfb0aae 0x1db43eb8a990186) (w 0x16c09f484f9926 0x4fe2e2824500b2 0x7c1d684b11395 0x224e43089fd0076)) (q (w 0x11c53083ad003d 0x277443389c90dca 0x224c25684c3134a 0x4fc13c8237003f) (w 0xc8409281270446 0x277209fc25b0646 0x16c4308bdb095a 0x7e07180e1003e))) (q (q (w 0x7c13c80590489 0x1fcc23981df0736 0x320409f8639101e 0x267c18f8391109e) (w 0x2e3461d812303a2 0x1df45cc8a9904b6 0x1d943b6876b14ea 0xd3c15480c31926)) (q (w 0x1ab42e286b106a2 0x25fc02b86df1742 0x7e0a08897137e 0x15e32f83c10b2d) (w 0x16602385a90421 0x16e02081950209 0x48e29985351609 0x1d64396822918e1)))) (q (q (q (w 0x26ea09fc0790e0a 0x195464a401f803e 0x3400f89648283 0x6562fa86bc803f) (w 0x193a11bc4b10ced 0x10d4091425b874e 0x754637431f887a 0x6521c8c199039a)) (q (w 0x12c634483871586 0x213e2e285f10c45 0x224e27984fb0e49 0x7e2450c2f70ce5) (w 0x2d240fcc58d04d2 0x7742c949a78782 0x164c1348610937f 0xbc456846118b1a))) (q (q (w 0x1e843908aa294cb 0x29e63c787d70f16 0x7ea54ac6890329 0x13fc2384aa384ce) (w 0x10bc24b4ac3817a 0x2a8c1724acf81de 0xe3a5e3c2e31713 0x296423b4a7994f2)) (q (w 0x320e32a8bb698df 0x29e6141819714f1 0x32460cb8189118d 0x402533c65714cd) (w 0xb2c17280af01be 0x3256159820f03ba 0x251c64eca670e51 0x1e241c34c9f803e))))) (q (q (q (q (w 0x1ef2650ca970ec6 0x2b3c24e4ca383a2 0x32965a08388959f 0xa0c650c0c31941) (w 0x8c0804ca792ca 0x32844b24ca9804a 0x9dc11581a29943 0x7444894cab9942)) (q (w 0x32be2f389b6995b 0x32bc35a835901c9 0x1e241c44cb18312 0x32d66528a969967) (w 0x32c44b28cb78186 0x32ac65082771226 0x12b44c34ca1994e 0x2a6423b84ff1312))) (q (q (w 0xa8c1d48c930eda 0x258445c856f0ce2 0x1ab45d483590c86 0x2ea606185eb0d6a) (w 0x1ac45e582f7128d 0xd3c4c54bcb92fe 0x22825d4cba91796 0x26044a48bcb8cae)) (q (w 0x24045e588fc994f 0x195c5db89869957 0x251a5dbcca71286 0x1645db8ca79796) (w 0x7445c1876b0de2 0x2552378ccab04f6 0x1bc23b5c98b1796 0x1bc644b8ca11752)))) (q (q (q (w 0x1dac6538a57131d 0x225c64f8ca10de2 0x1aca00fc6df003e 0x193a378c6910bb6) (w 0xbac163476b88c6 0x107e1d4841e9753 0x2ede312854f0d81 0x2f2e22c84f308e1)) (q (w 0x26ea64fc5f50d75 0x5d4079401f803e 0x329e05782ca9943 0x321b2c3650519) (w 0x2c64396401f803e 0x71c26d812d03de 0x1af407080e304b2 0x2cf41918a950d7e))) (q (q (w 0x1df4569860105aa 0xaa41c4878714ea 0x27c0284b198d12 0x2ee204fc3e307be) (w 0x2f621f1c601160e 0x7c59f4bd98caa 0x11cc27d83ae803f 0x1af2655c45b08e2)) (q (w 0x1afa658c6890bee 0x32ee3448cb98a6a 0x1e4c38c8cab01d1 0x16c01d87010e0a) (w 0x2aba3c9c0ff020a 0x1aea655c39f0742 0x67265ec429084e 0x57c35f4cbf8e76))))))) (q (q (q (q (q (q (w 0x11cc20283ae9983 0x1e5436c845b08e2 0x1afa661c6ef0e02 0x3a2662c68902ca) (w 0x14cc2704b7596ea 0x11c2663c45909e6 0x3fa664c45909aa 0xe32665c18102ca)) (q (w 0x333e1408ccd8326 0x3fa668cc770e51 0x33163448cc1198a 0xe1a669c5eb0d65) (w 0x6041c44cd584e6 0x3366096832299af 0xe6c3108c7d0069 0x11cc27d85510a9a))) (q (q (w 0x18865e58cbd08e2 0x33624d3c65f134d 0x62c310863f08b6 0x169c408870d0efa) (w 0x32f46588701165a 0x20245698cc50d12 0x2f2c40a86f51952 0x1886335880b14b2)) (q (w 0x32a453a88910f25 0x1e4e082803b175e 0x31f61cf839b08e5 0x2ea2310c6210f25) (w 0x332422a47938566 0x1a2466cc6bf1753 0x13e466484e099b7 0x1d12270c4590252)))) (q (q (q (w 0x38455781f10e06 0x336a27cc1c108b6 0x102c2ea47038f8e 0x1b6400e81d308ee) (w 0x1a2427c87030f5e 0x13e60e08c7d15a6 0x7c400e86d90e89 0x18fc15482b108e6)) (q (w 0x16c42fa81c109f2 0x189c10786250422 0x204438687530b4e 0x20245698cc51952) (w 0x1c44058a5918fa 0x254049810100b6 0x205437a8041020a 0x1c1439141f18cd6))) (q (q (w 0x1f1428544f99992 0x101423945d58dc6 0x74108440588e2 0xa0c5a547038076) (w 0x108c21385588e47 0x1df42dd8aae8e8b 0xd541ab88b08b77 0x336e14183868f5f)) (q (w 0x19bc40a8cdd8f22 0x11da670c5a719bf 0x1c8a201c4030802 0x10a43124ce38302) (w 0xacc18b4ce58846 0x22e218bc2cd059e 0x40a673c34b06ae 0xe22674c0250046))))) (q (q (q (q (w 0x20543c88ceb832e 0x13cc2ab4ced8cd6 0x32ac154894499df 0x33ce12986bc99e3) (w 0x33d63d7883b19cd 0x33de1058013041d 0xe222eac4050ba9 0x2bc18b4cf98322)) (q (w 0x33ee3ff87aa862f 0x240267ecc911699 0x2c9267fc27b0506 0x13fc2ab89870a62) (w 0x33f44ca8ce70316 0x19bc40987d70a92 0x2c961ab834b1742 0x26242b0853d130d))) (q (q (w 0x17c45928ce1132a 0x33fc31386230866 0x1ab41a583550b8a 0x2e84408870d0d62) (w 0x1ac24cac5a70cde 0x26546684b259742 0x169c3378815157e 0x8440e586d8932b)) (q (w 0x2d340c980fd0e02 0x22ec4608ce319aa 0x339c3d78cff1072 0x1ac41a5835506ae) (w 0x19bc40a87530f22 0x31f431040fd8b4e 0x32f40f8880b14b2 0x205437a8cc50d12)))) (q (q (q (w 0x19bc4048ad31962 0x202c52c8cd90b4e 0x32c40f886e90f9e 0x205437a8cc51952) (w 0x20245698689197a 0x3f20f8c5a70cde 0x20543c88cf5192e 0x3f605785a70cde)) (q (w 0x1ca2310c83b11f5 0x2f405980c101fa 0x3f64ca81f10186 0x7c646685e11191) (w 0x265648b85e11225 0x33425a6c44d0ac1 0x325e3378815157e 0x336649c85e11269))) (q (q (w 0x1f04671c5e1136d 0x41267ec6b519cf 0x15820c3c041030e 0x2ef44bf44498892) (w 0x1e4467e834b19ea 0x2afc668866b102a 0x3f607e866b102a 0x2592668c5e10d59)) (q (w 0x7e44b801f01fa 0x1b7a07ec5310d7d 0xc9a00fc00d003e 0x9dc48d4cf5815a) (w 0x20245698cc499fb 0x83a662c8150dea 0x2984680c2110382 0x3416535866a9a07)))))) (q (q (q (q (q (w 0x2a7c48d4d079076 0x1a3420287249a13 0x25da685c6390d16 0x14fc29d808700c6) (w 0x904206805e9a1b 0x9060e582230486 0x1b92121c53d0ac1 0xbac1c9440d8326)) (q (w 0x1d040ed4d0f86ce 0xb544d782d69a23 0x72c0ef820a9a27 0xe54315828c8397) (w 0x298401d87ac851b 0xd941c941cb8396 0x1f821b2c2eb072e 0x8ac46a43938cbe))) (q (q (w 0x1eb6255855e8c57 0x2c123f0c01f167d 0x34564f089ad10de 0x242442089031609) (w 0x32a463e8b049a2f 0xb6616c88489a33 0x11ba68dc29f0599 0x154a68ec39f0736)) (q (w 0x1a9268fc423084e 0xca2690c5050b96 0x344a0e4caaf0392 0xc8a691c0410076) (w 0x116c69180e902c2 0x1e541d784730c7e 0x31f439286d70e36 0xd1c458471b8076)))) (q (q (q (w 0x38c08143478692 0xbac5f241838306 0x231c1a9891097cb 0x23341a989169a47) (w 0x21dc4da8b049a4b 0x17f62fe86bc9a4f 0x292267ac2b119e9 0x34a6337880b1512)) (q (w 0x174e2e983f30fd9 0x1b623f6c2a91719 0x135c1914d2b839a 0x7342058a610f56) (w 0x2d0c35380b1017e 0x2afc5448a97057e 0x202440a880b0efa 0xca2696c2a30d06))) (q (q (w 0x38c07f4d2f8552 0x14f43d64d319982 0x2a2452487e08f5b 0x31c2524c66f1016) (w 0xc92699c63f08b6 0x34cc55782b1025a 0x1df465487050e5a 0x34de15783269a6b)) (q (w 0x16cc2da83171a69 0x1424341866507d6 0x1e1468c4d3989ee 0x202c52c88150dea) (w 0x22ec5824d3b8cde 0xc5c69d4d3d9072 0x13dc37a86651a72 0x333c66a8cd70a0a))))) (q (q (q (q (w 0x19bc40488150f22 0x29840968d36862f 0x1cb469a80b30182 0x1b9438285b30b6a) (w 0x21044818d171a6b 0x14243be86831212 0x34f269bc50509ee 0x230441c88bb1a6a)) (q (w 0x335c69b831706a6 0x1df43418ccf19aa 0x205437a87911012 0x141427b85090cde) (w 0xc5e3f08a4912fe 0x335c69ac5711a29 0x20543c88ccf19aa 0x2ebc38d4d378cde))) (q (q (w 0x298238dc10501fe 0x1c6c05980c10482 0x1eac374819d04de 0x906392873f0dfa) (w 0xec11182b10dcd 0x56c08083250646 0x9be392871b02ba 0x298415782230641)) (q (w 0x1eac13780b30182 0xc9c056810084df 0x74c37382b10166 0x9e468082110476) (w 0x1c9413782410082 0x34dc4c1897d10a2 0x13dc28283170b92 0x29d4341850909fa)))) (q (q (q (w 0x1d4c3b088090efa 0x202c52c88150dea 0x1f8452485c50cde 0x181434b86ca862f) (w 0x1a0c18b86a8864b 0x19bc4058a890fc2 0xabc2b58aae862f 0xc9e1f787010db2)) (q (w 0x1e4c68d8d13128d 0x84436a8d108ad7 0x1bf602082851a02 0x1e4e45d8be519e1) (w 0xe5c48e82931455 0x2d321cbc2eb1a1e 0x252440b83691a1a 0x257c4a9884b129a))) (q (q (w 0xe5c4ac88b511fa 0x1f740ae8bae86d3 0xaa407182d68fbb 0x29263ee83691307) (w 0x2d361f783eb1121 0x343440b8a811665 0x23f44a9884b129a 0xe5c4af8959116a)) (q (w 0x116c05685ba902f 0x76c3a086d50562 0x2ccc5ad45bb87de 0x278c43889cd13fe) (w 0x30bc507494d9416 0x280c5a48a2092bf 0xdac4e749e393a2 0x25344af89e303da)))))))) (q (q (q (q (q (q (q (w 0x28540f689d686d7 0xdae1b58a1f1456 0x244448e8b330519 0xdac48b88431216) (w 0xf5c31f836903ca 0xaec2dd870308e6 0x84468080df14ea 0x31c2146c20f03ba)) (q (w 0x2d3440b43698b72 0x2c121b5c24d0bfa 0xe5c4a58817049a 0x345c54f89e6872f) (w 0xaa45ce8d191a2a 0x202453a8a49072e 0x31f440a86f51952 0xe5e337880b14b2))) (q (q (w 0x27841e781ed1389 0x7b621184251212 0x1e540ce87dd075d 0xd436b871b0e7a) (w 0x57408043af98fa 0x1c6c1d7803b033a 0xebe63e80350e7a 0x18fc0adc15b0645)) (q (w 0xebc39e8473033a 0xebe63e80350e36 0x11ca212c57113c1 0x8a40ed8d330e06) (w 0x1041428d010422 0x1d0c396807100de 0xfcc37183af0eb2 0x142427e84f7084a)))) (q (q (q (w 0x1df453a82bb0d06 0x205437a87531012 0x17342e385c50706 0x202c52c8c7d0b96) (w 0x2a2434186a90cde 0x15aa038c66f1016 0x1e4c0608a75068e 0x19bc40480af017a)) (q (w 0x8a603686fc83b7 0xe5465e8b331385 0x24240ac826d00c6 0x108442f88c119ca) (w 0xd1c3c9822903b6 0x2bc05e80b30182 0xaec34185cd00e2 0x20543a9880915a6))) (q (q (w 0x18e33788110e1a 0x33a2038c6831565 0x1c1a03ac075033a 0x29220edc2b108b6) (w 0x1bd44048a75198a 0x34ca114c347102a 0xdac1938701165a 0xd1c569877d14ea)) (q (w 0x205c0968d2e850b 0x1cf412685fd165a 0xec082819d197e 0xe0c569877d050a) (w 0xa32126c3471952 0x41404a80930d7a 0x93404480410202 0x16c42d985b503b6))))) (q (q (q (q (w 0x1d4c4048ad30ba6 0x1bd465488130f46 0x202c52c8c7d102a 0x76e33783470452) (w 0x1cc1f58cbd072d 0x2024569834703b6 0x33d453040738cde 0x844080823b03a6)) (q (w 0xebc04980411a02 0x1df453a87ab0e36 0x1bd465487531012 0x202c52c8c7d102a) (w 0x1cc2e487850cde 0x1a0c27e84f70a0a 0x2a240388d290706 0x1a0c354866f1016))) (q (q (w 0x1ce337880b1512 0x4062d98d1b155d 0x4042e981ed13bd 0x4061a389b70f26) (w 0x1cf403a826f0481 0x9e46814075806a 0x1eac03a806d0082 0x266c1b28cf080eb)) (q (w 0x22ec1a489b510ae 0x74c212807483a7 0x11b423581010b92 0x1a0c27e84f70a0a) (w 0x1d84404877d14ea 0x296440a86f50ea6 0x17141c188130f46 0x19bc4058a8900e2)))) (q (q (q (w 0x1aa406080b3015e 0xc5c694806300e6 0x1a0c337880b1512 0x16d419040638fc2) (w 0x18c36f40738d06 0x1d60ad838880c7 0x4060ae81650aad 0x225a0adcc6d0d7d)) (q (w 0x2054337406380c6 0x76e0318c9683a7 0x1df454480730d4d 0x19bc404880b1a5a) (w 0x26844ec892f0546 0x1f8434181db10c6 0x7145a1407380c6 0x2234337880b1512))) (q (q (w 0x227444a88351136 0x25943f0806300e6 0x1134303862c80c7 0x71627e8c2880e7) (w 0x1a9a0edc7911075 0x19ac4058a89149a 0x159425589fe83db 0x7b44e68a0b089a)) (q (w 0x169c2d589b70256 0x13f461541ed8d06 0x8ee636866a8453 0x1b7c3f081ed00c5) (w 0x7b62848c2a80c7 0x2592094c129198d 0xa0c577406380c6 0x2a3a120c683032e)))))) (q (q (q (q (q (w 0x13f4120424d89fa 0x4940bd81488483 0x5ee2db8aae824b 0x2e92137c2831591) (w 0xe7c1cd89250f3e 0xacc1654279873a 0xa363288bb0850b 0x2eba11bc655046d)) (q (w 0x1592158c0bd0312 0x164a18bc44d0986 0x2c120fcc65303f2 0xc9e23b8bcb0756) (w 0x4141a3c0af15fd 0xdae39087d486cb 0x1b621cbc53d1579 0xb921d7c2ab055a))) (q (q (w 0xb021f9c2b305de 0x2e408244218176 0x14ec2af44258076 0xedc243446d8a1a) (w 0x1d8c52c8b468a1b 0xad419d82c68ad7 0x1b5e34489788b77 0x1b32145c2990515)) (q (w 0x16ea14cc26704d2 0x129c55e46fd860e 0x1c343c647038caa 0x1cf60cb8bfa8e37) (w 0x15da3acc1850711 0x2e8466847618746 0x37c29888048f27 0x1e7e1d18be88f2b)))) (q (q (q (w 0x15c23eaca69041d 0xa0c02c47dd95c6 0x205e323867480b3 0x2c02485c3091755) (w 0x6fc2b7494d860e 0x117c32741bf8bc2 0x266e25c867492bf 0xe1a4f1ca5712e1)) (q (w 0x3fa50ac28317a2 0x29260c48471156e 0x151a407c0c3101d 0x2d046494a6984d6) (w 0x2b262538670951f 0xe32571c6910d5d 0x2d041604aef832e 0x644063838f1603))) (q (q (w 0x10ec2d486249667 0x1564575838c968f 0x344a5a6c6cb0a62 0x11046464b9d8c7e) (w 0x2fa606882c897a3 0x2fee34286871609 0x17a617c3570591 0x184202fc6ef0df6)) (q (w 0x5dc6354b7d96fa 0x126424e8c0d0c9a 0x31b6575855898d7 0x1c0c0bac17501e1) (w 0x33aa638c45f093a 0x5d424b4b019602 0x10ec2ac4175893a 0x31a663482e28ab3))))) (q (q (q (q (w 0x1e7a646ca9116dd 0x5dc1be479f81aa 0x325e24d82e504ce 0x2f8a39cc73900b1) (w 0x62c5534cbf88ae 0x10ec2cd8864998b 0xe245cb810290cb 0x33965698c16998f)) (q (w 0x33d61628c790581 0x340e2fb85f31609 0x2c14686c67f0d4d 0x3432687c27510b2) (w 0xa9c36c45c78b8e 0x343638081d5039a 0x1aa464986391569 0x319a55ac0c30de6))) (q (q (w 0x20944108abf098a 0x2bc255ac0c3156a 0x2f9c0824d1185f6 0x59c0b58c6897cf) (w 0x1ffc05882c098d3 0x345638086e50db2 0xb1415f80bf0ffd 0x34b627884889a53)) (q (w 0x195c5434d2f815e 0x6245eb82c4950f 0x5e408b4bd78176 0x34e632886749a6f) (w 0x28542fa8283162d 0x34fe0cc8b049a77 0x1aa46a0c54d182d 0x1dd4544882d1a87)))) (q (q (q (w 0x350a6a2c67d0ee6 0x1d945258ad31042 0x351416a81ff057e 0xafa6a1c67d0542) (w 0x1eaa6a2c2d503fe 0x1aa4353840b09ea 0x3526069848e9a8f 0x2afc3bd8d45070d)) (q (w 0x174a6a2c2a10f22 0x2a9420585f909aa 0x1a9c35486bd182e 0x1dcc41288330ec6) (w 0xa843f98a151a8a 0x1aa250ac1e50cfa 0x1b626a5cd45104a 0xb6a6a6c0b30182))) (q (q (w 0x2be2586c20f161a 0x37c4024af981ae 0x129c32a8174900b 0x2c3c2ab4d4f88be) (w 0x138c5f74b0f8d7e 0x26c04e83170ac6 0x130c22683e500a2 0x354627e855680a3)) (q (w 0x5cc3674d53832e 0x125c24c864901e2 0x34bc3544d558a7a 0x172c42c4d2f8582) (w 0x2c745f14859850e 0x2c765448a5909fa 0x172633f85c90d4d 0x355e22f84a70911))))))) (q (q (q (q (q (q (w 0xb026acc7870711 0x329607c80fb194a 0x1b44228853f010d 0x5dc36640878c62) (w 0x356e30386590d96 0x1aca6aec53d0d95 0xb026afc52b0bca 0x196414d40b5816a)) (q (w 0x2d8617c8b608537 0x19b2600c4ff1801 0x1da2105c20b1636 0x2b92336c5030176) (w 0x1da607686630952 0x154a58dc6490919 0xd4c5564d618876 0xffc15c825a9ac7))) (q (q (w 0x125c25780f08573 0x1f6429e865b0942 0x3c61ff83a7074a 0xe94016865b14bd) (w 0x1daa52fc3f90fb2 0x2bd23b5c6990cb6 0x3f42774d658bd6 0x19aa6b3c4570c72)) (q (w 0xb9c16f415b82b6 0x194c3ee861085bf 0x18461d28ac485cf 0x22723eec67d17f9) (w 0x86244ec0c70176 0x1aa204ec215013a 0x2de43544ac589fa 0x1b3a5bcc2a9171a)))) (q (q (q (w 0x2bca5fec53b0d32 0xf40824af38946 0x5b407940bf817e 0x35a60cb8bae82db) (w 0x2c14096868b0645 0x298a6b5c7050e5a 0x66419081c3049e 0xe7c1cd8474849f)) (q (w 0x35be13f888a9adb 0x1c026b8c353059d 0xbc10d4cb99972 0xe8c243421b8056) (w 0x263413f89149ae7 0x261c13f890e9aeb 0x35e627886b09aef 0x1a5415a833f065d))) (q (q (w 0x35ee19e82c8865f 0x2dba6bec5ff0d79 0xddc1704d7f8b9a 0x27414e4d8183e6) (w 0x5b44014215842a 0xb401782e482db 0x29645448c30853b 0x1abc1ab852c9863)) (q (w 0xfdc1fe85bf0d5a 0x1b3c365826b0a8e 0x28c22943f78d1e 0x18ce31786330826) (w 0x128235dc67d0d75 0x5cc1704d8382ee 0x14c10c4d8585ca 0x361e5268b6e80a7))))) (q (q (q (q (w 0x362621e81990ab5 0x362e0fa86570b1d 0x1f02029c09d00a5 0xad44b24d8d8aea) (w 0x36462338c349b1f 0x15d42b88483180d 0x125a241cb11129a 0x1a244b2494d8c9a)) (q (w 0xf0e01883c2980f 0x270a6c9c4fd1569 0xec402a4d958ca2 0x46c245811d0136) (w 0x366619f86b09b2f 0x1fca5bcc68316f1 0x3146954a7794ee 0xb2a695c2c1057e))) (q (q (w 0x3326cdc647060e 0x142452440118022 0x17842788c489493 0x36760cc86e49893) (w 0xf1a1e2c0310789 0x32bc4ca43c78062 0x367e0688896932b 0x1c226d0c0d70dbd)) (q (w 0x198c5dd40298052 0x2eee32d8d5c8e13 0x360210ec30f0439 0x1a340944d5d8cba) (w 0x108615184208253 0x1d22634c37918d1 0x198c5674749853a 0x7e0fe801e959f)))) (q (q (q (w 0x349a69ec8c11a79 0x109c0914d2793ce 0x206621688188247 0x2e72270c68d09c1) (w 0x108c5e84b9d873e 0x340e2148d0297a3 0x34ca18fc427063d 0x19546384d338c72)) (q (w 0x13e621384f898e3 0x330a193cd6d064d 0xa1c6874cc398fa 0xbc01885909a1f) (w 0x35b634d89648b23 0x2bca308c6610c21 0xf1c3384af388be 0x31a632e8c68878f))) (q (q (w 0x2922699c4591a65 0xacc4a34a49817a 0x368e6ca86709b03 0xcca403c135100d) (w 0x26aa199c69d0b82 0x2c1c16d45c1898e 0x2cd45c64da58206 0x36a658382d69b4f)) (q (w 0x29820cdc73b0335 0x35ea39dc1d5039a 0x195c5d54d7b81a2 0x36ae57083889757) (w 0x33966758ce50f0d 0x36b6382871901d1 0x36be19e82b51559 0xb326d8c5170d61)))))) (q (q (q (q (q (w 0x4d40ab4db3856a 0x143622f850c826b 0x11c26dac3c50941 0x148c5924db788ae) (w 0x36e60598c9a964b 0x1aca6ddc0c308e1 0x36f61ac85eb0d26 0x1ffa6dfc0550231)) (q (w 0x1bcc16040c5818a 0x20726e0c7631512 0x10743584045808a 0xc1c578481d8d5e) (w 0x12d426483c29b87 0x24e40ca89369b8b 0x23b41418a0e9b8f 0x24e414188d69b93))) (q (q (w 0x373634a8af69b97 0x1e2c3fd8bb70719 0x347405b86d8976f 0x195c17e8b909b9f) (w 0x1fd460d86be9723 0xb3a6e8ca7515a6 0x2d0452e4dd381a2 0x229c6c98a0e9bab)) (q (w 0xf0a6ebc9f71272 0x368a6ecc4c3095a 0x1c3c5604ddb8972 0xe1c5458b6e8e1f) (w 0x377e17682c69bbb 0x37726f0c27d1609 0x196c6aa4de384ee 0x2f9606b8be49aab)))) (q (q (q (w 0xb6a6f2c5031855 0x9dc5774de783ca 0xfe01f82109bd3 0x2f226f5c33f0591) (w 0xbbc1644bc9856a 0xbbc1634ded8566 0x34c0724def8566 0x29c61598a709be3)) (q (w 0x1c026f9c3b50af1 0x31e45c14df59a9a 0x189638d862498f3 0x2eda6fbc0b10e75) (w 0x4441634bb7905a 0x3446f64df98c96 0x31606282c49bf7 0x1aaa6fec301058d))) (q (q (w 0x70453145cb8b96 0x380630f83869bff 0xe3a701c231048d 0xadc5d34e05850e) (w 0xd5c6fd4ba78cc6 0x1896312838c9bf7 0xb9256dc2fb15b5 0x17ac4874e07856e)) (q (w 0x2d244e94e0993fe 0x2412705ca23140a 0x14a445a4e0d8062 0x4b2707c95d129e) (w 0x178c5144e118e5a 0x68a709c9951236 0x138c6b94e158bd6 0x12b45034e17959e))))) (q (q (q (q (w 0x244270cca2d1426 0x2d140744e1b953e 0x201a5a2c0ad025a 0x361a403c51108c6) (w 0x74448a4e1d9512 0x37361a28dcc9c3f 0x96a710c0c31771 0xe940fc4e2387fe)) (q (w 0x13a409d4e258f9a 0x28e20a9c15302b2 0x1f0c11644e98f86 0x98e3e18262845b) (w 0x139251cc7c31561 0x1f0c60644e58f86 0x1d263e187489563 0x2dca147c7c3051d))) (q (q (w 0x1f0c3694b738f86 0xa2e3e1828a8da7 0x21a0dfc7c3037d 0x1f0c63540878f86) (w 0x30363e785368f87 0x15e2305c3c10c15 0x32b446a4c6b88fe 0xd6457b4cad9476)) (q (w 0xe22714c68f1c4f 0x125a636c19718da 0xd6439a44978a7a 0x38b60e887389c57) (w 0x30d2717c5731221 0x2c243ec4e319906 0x2bde5d08af69c67 0x7ea71ac02f05bd)))) (q (q (q (w 0xb471a42998532 0x38de274855e9c6b 0x38e601680310939 0x274224bc4ad092d) (w 0x193a71dc5ab0b4e 0x157a71ec69b056e 0x146c57986b10e4e 0x1c9e347853d0946)) (q (w 0x1ce50080731405 0x2eea493c2b7124d 0xe8c2474af38c0e 0x17742bb4e3f89e2) (w 0x17a62f48b508bbb 0xece1d983ff0745 0x390e34c8e418aea 0x17a2722c5ab1399))) (q (q (w 0x12ac2b145e98a3e 0x146425b87669c8f 0x7ce0f987e88a33 0xba2724c5a51399) (w 0x2862725c371056e 0x1a5c3274e499c92 0x2d160b08b449c9b 0x1b2a727c1811a29)) (q (w 0x14fc0794e518d1e 0x8b414a88289ca7 0xa562638ada845b 0x1fa272ac30f0ced) (w 0x614127404d809a 0x38e41d1848a849f 0x14a46a44e5788be 0x396634786cc9a93)))))))))) (q (q (q (q (q (w 0xe8a72dc3430d5d 0x9d41c34e5d9c72 0x29605284529cbf 0x1a6634c85410d95) (w 0x398636584930b19 0x398e2508693085d 0xed4033841702b1 0x1cec1d587aa9ccb)) (q (w 0x315e34b8c569ccf 0x1f0a734c02907a9 0xe945724e6b874a 0x39be0d381189cdb) (w 0x17142f58cff0c4d 0x171403989c89ce3 0x337e2d58cde80e7 0x181c36584931701))) (q (q (w 0x39ce054824e8927 0x45a5b0c04f16c1 0xeec24a83d50066 0xf560d387488067) (w 0x1cec6ce4495822a 0x33541c48cbb1b3b 0x292c3c3882b057e 0xc8c3c0877d0efe)) (q (w 0x20ea3c0c6890546 0x93a73acb771682 0x14d460b4e77816e 0xa9406486d90e02) (w 0x2b4c15f82c50156 0x1aa44128abf1036 0x39d2055c67d09fa 0x9dc6514e7583a2)))) (q (q (q (w 0x39e634a825a9947 0xf5273dc2b70cc2 0x324127410b8216 0xf5654b8b77016e) (w 0x198415b829d1cf5 0x336c5a08b769cf7 0x26ec17e86729cfb 0x34457f4e7f8cc2)) (q (w 0xbbc1598a829d03 0xdf403e80549507 0xb8c08b81f71cf2 0x198414e810b05ca) (w 0x39e666d8ce283ef 0x1abc73c8cdb1431 0x2d961da8b649d07 0x153c0bc80330941))) (q (q (w 0x1a2435f8a6f0a62 0x3a0c6af8b6512e2 0x199423384cb0b56 0x20543c8880915a6) (w 0xce33588130f46 0xafc1c48cbb0721 0x265c4e28967147a 0x3354019892910b6)) (q (w 0x20545698791157e 0xadc59f866b1012 0x7dc14f864b0c9a 0x119c26580ed0cc2) (w 0x32019ce7f0cca 0xcc73f81f78452 0x216e7328ae68067 0x119c55281a30f82))))) (q (q (w 0x2b9e0c2855694df 0x20645b2c3ad08dd 0x2cd404981850a9a 0x18fc53983870712) (w 0x1ca453782a5054e 0x20245698b3f19aa 0x296440a8abf0f22 0x45473f866b1016)) (w 0x338066 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,1835104),(3,1121499673456427177),(5,2150098839976533167854894152990724),(6,2064508),(8,1703885825068828578298268649332742),(15,66498742336049359281422377),(20,459406197741830160),(25,856082396446740665158994744406033878517280037834190813286927222612033),(26,14499618272979467206722),(27,9224218816401341014189),(28,3514653),(31,89464347903039054343864325),(34,99135754568056224639950865),(36,9740205152083120300036),(38,7416374830838089588870),(40,75264524615074624495222936),(41,900821091886612632),(42,109962438246537),(43,1071983719337238694),(44,89464679944441726964629529),(45,10330613552982870097937),(47,1582216129874555527191914881269764),(49,544757697216952384430357291049),(56,1711436583582261277),(57,77077322999097679409889352),(58,96725650673923516201844767),(60,14942214005766452543494),(67,5172611207969905655086658834776198),(70,175926222659593),(76,128451320029296518781566984),(78,101166412513425),(79,7969898772232433631384),(80,1076457628526428294),(82,1008921229187940529),(85,172884213550875083687287659749341359374342),(90,1387137825643929619),(95,10330505473189352775685),(98,983017480915911201266231123974),(102,1703885825068828578298268649308164),(110,64079857652130375701569671),(114,1277980),(115,1252017190694215698),(116,1252030385236402194),(120,77077655090088882575163550),(121,117658348617879),(126,210021687222394),(128,1585320401322631191),(133,609132090343347264607361409177),(145,2576128492272046993798200480104454),(146,85837127659277656353087508),(148,124826276785104381853261853),(149,563016480385048635),(152,75564800543959785789448349),(154,66499000599488434414002316),(159,1924905700249282630647034802247058569367169066872187518982),(160,16711950551),(163,8301940138067320078360),(169,56826376431345803499569292),(173,69827176636510),(182,77076917049169904617586839),(184,122610177753243),(186,74356907868128918665347224),(189,15237560105068705497138),(193,10330613560679854186504),(195,10330361344806667583505),(202,1720444884832100455),(205,1947304454500553425822304321011718),(209,1409068),(220,1008911880453062808),(223,139104396026044),(226,563017031751573589),(228,1022633377627938737050414768154),(229,540417582215828345356596821566431277760518),(233,28992020584),(237,238048629858345),(246,572025880273657885),(247,10847144907794660253730),(248,1139541008322527260),(249,6752269531134546804870),(251,1134976933206696021),(252,1121523314097307816),(253,126455515512999),(261,4464580466589988864036),(266,72542633555360055442088102),(267,1085462629294850184),(269,101166882300039),(270,1121506819946389657),(276,572025880273756245),(277,16980418733),(278,619042866131027395395489865862),(279,16040427691),(283,136903627710648),(285,3137657),(288,309519165554800374005033672729),(289,9408852908468738850976),(292,8707786544080223551645),(294,4612235510913945837593),(295,234973840262091569683185329389895085664624758602383364),(301,137455463710854),(305,619026846056096037842839535750),(311,11806425149668885504025),(316,54405499188271749445918728),(322,101167352160404),(324,2271823009066154195719340926566406),(325,1085464828318040198),(326,140204444491977),(327,945862963924879538129466015802),(328,7121258459103539544200),(330,1121520014555685017),(332,9408965512754080579751),(333,1148557009375518910),(334,1107986675685277831),(344,84627943648315082530856985),(348,619044377214654560521313239220),(350,68010047216041584393093256),(353,4612231004563391750185),(361,98966516703317),(364,170436516528135),(367,855785096552431766),(371,9372067517708566831302),(385,14610226646838981910546),(390,1139548158973976733),(395,9187564039927376715936),(398,1139536611886137388),(399,2576128492272047016320048250077190),(402,1148553161084854494),(403,3791270979592536053018604915250385118984011782),(407,1139515171880214682),(409,8744815141316914987162),(419,136901480062997),(431,990910679707459732),(432,2302073),(434,84633994675830989344940040),(436,427441510614278955070829866640233979936786),(437,2892057),(456,8861301564168602421879240508575940388307591143430),(457,8523395679382683590806),(459,77078097811945552831226054),(460,67),(465,1613958),(466,199),(467,1728646),(471,14499438109751106387972),(473,1053968221517553861),(474,116561924391109),(475,125358017413317),(476,125358554316997),(478,21878079559),(479,21878325319),(481,14362935495),(482,15436677319),(483,16711876807),(485,99136086609449551411879961),(490,234990830497410721028308406468212168020877798610837510),(497,29318849468126955990859796),(504,14093884496543895805991),(505,9076622342513851834518),(507,5172640920948847739931797361426613),(508,1794182),(509,1925254),(511,128657491853447),(513,1531270607986597908),(514,1531270608053706772),(518,980472087565787576298069237766),(520,995414278663643334),(527,8707854109071897624645),(528,1387141124380139545),(530,10330361346456203501573),(533,1080978823225868432),(534,7),(535,1144037465621479582),(536,1121500773102297238),(545,12396716465226405969936),(546,12396716473473078755344),(548,8892344075504718553248),(553,1008921229187940496),(554,1576312652513886238),(558,1769964137217679378),(562,119861130461395),(566,9408852907919050186912),(577,1121522214719889577),(585,77078245480487479651541207),(586,609132090306431249115688149142),(587,77078208586990535065616582),(588,999917878962077846),(591,563017031751630940),(600,4685981958109330366512),(610,3449173),(616,614085967448973804700899147924),(622,65289853292827638014066824),(623,1926992330709070757955680296026116),(624,124834135071054884078067732),(626,139102382424235),(627,1148553159742546110),(628,1013405584475791494),(636,6896256978444235106676896467910662),(646,68916889258322026468835528),(652,1013427027905683616),(667,1576329145188302878),(668,13503521126143666995246),(674,1008928926708973726),(675,1080995317913796782),(684,12987016787982039982112),(692,255045572327589054522597621764),(693,1878047778421514265),(694,1787987333028274210),(697,132506520682669),(702,14093884496544030056487),(712,15973802119),(714,9408947495606859382950),(733,102816686710957),(734,124826092376219787239112746),(736,136904298537113),(739,208915598811243),(740,208915598762029),(741,1711436585461579853),(745,277331515939624790701357154348),(746,3791295481418417005295087090829540971006623764),(750,129207985799341),(756,1148557008570163405),(766,1720444884832051247),(768,170428262178838),(773,1148547113099649225),(775,1139532766214004890),(776,15503646889),(784,11806726949669402214441),(786,34156213156227836360917024),(789,1139536611080765480),(793,8892402623398043582625),(798,170430946533414),(800,1945622115810689074),(822,4612231007312170688537),(844,1148553160883396823),(861,1720444885033402462),(865,4464621025928092917792),(872,140203706269886),(873,1148522920622030982),(874,14351864145614343290884),(875,1135009369202589819),(876,14499438098204019703812),(877,1139548159779242141),(878,1825580282690812405835944039596036),(879,1736788),(880,14794586003383372529668),(881,14794766178158820032578),(882,14610172612439680614406),(883,15089733908562725355524),(884,15089787958356128956422),(885,4612235504314728464413),(886,3547421),(887,14351918195407746891782),(888,1139539913710731452),(889,208915598639155),(890,3547417),(891,227064117452922),(892,3252489),(894,1121499123700572329),(895,129660245848911147956273160),(896,14462598659850004201478),(897,1121518367436087494),(898,14794640053176776130566),(899,1878068121400131634),(900,7969961829224420925593),(901,3481959),(902,3481969),(903,4612235524109629186089),(904,3219733),(907,3252503),(909,3023169),(912,3449113),(913,544997681681211424),(914,15053020595190753755202),(915,77078356066362034874646680),(916,1474612),(919,3350811),(920,3416349),(921,9335025397028340605081),(922,1139548160047677613),(923,7822266263500544508056),(924,279800141245680150874348093465),(925,119988322805682997972582406),(926,29319587364910404303265800),(927,3350817),(930,193520556695584),(931,3252519),(932,74355727132375418508853392),(935,3449129),(936,1531274456545517588),(937,3547433),(938,3219755),(939,17614096474918247351157474233877225490),(940,175928370536479),(941,3416365),(942,3121433),(943,89464311009554755215458312),(944,15839568006),(945,3416373),(947,8302025743848334500000),(948,968391031162069145),(949,140202431144114),(951,1085497267669541040),(952,64382716206258897103798408),(954,3449143),(957,3547447),(958,3383611),(959,3416379),(960,172879560867477008361590745751860235354118),(961,3547451),(962,79),(968,3547457),(969,1139543212245614718),(970,65289927305007552445276183),(971,3219805),(972,3252551),(973,7121222428107295891592),(975,7969952807730373927046),(976,3449161),(977,3514697),(979,130857387614409),(980,277332120402588647808542720046),(981,14610298737421724516418),(982,9408852908468738793632),(983,1139514621720625180),(984,869298094323605652),(987,9408960997608910413984),(988,1697907642758242324),(989,4612235508165166907412),(990,2398315446753187594260),(992,228),(993,5152341173534668555019712390946966),(998,1884262),(1002,11843278096073809510408),(1003,3514721),(1004,214),(1006,1711437685778554909),(1007,127006882062505),(1008,66498742336053757865033852),(1009,3137895),(1010,163421384845592134983488684036),(1012,95668115996806),(1013,990909030103941254),(1014,1396172513293557801),(1017,170427993727014),(1018,170427993726998),(1019,4259869748675968034267924902659249044453457926),(1022,1112493574183149722),(1023,14647012061241271173124),(1024,66524413337620),(1025,1148520721598988442),(1026,67103352950441143750934551),(1027,8302034752697527656605),(1030,1080989263015518249),(1031,382836208453230614),(1035,136903694680243),(1036,1697253593662491852804),(1038,139104999809212),(1039,933445177628067898627167993862),(1043,3137845),(1044,8707705472689861009553),(1053,175926222889001),(1063,13577880128860883583024),(1066,1085497267669303441),(1068,20771479616322655426023469252228661254),(1069,5132016670342313305401236894490772),(1072,554626153516774707917492453380),(1074,111225861386506744732852297),(1096,6287740115727599337909132443385860),(1097,123314344747336099095494722),(1099,1245208),(1102,954846687443263509),(1104,136905708019895),(1110,8117414157133614899221),(1118,1139510223473713300),(1136,8634089657919538003996),(1139,16711606441),(1154,118760745795718),(1157,1121531562246447257),(1171,9408947465916891193494),(1174,1387138925356941332),(1187,1490998),(1190,9076798002144061472947),(1199,1126035161202991282),(1202,1523770),(1204,9076798002144061079686),(1205,837765198806908986),(1211,544759510679549847462653173900),(1215,1572928),(1217,1396148323769114649),(1226,139104126631980),(1228,136904298659993),(1229,1121531562246709432),(1230,1130524467246309524),(1231,1396148323769245737),(1233,1139548159443689629),(1235,1040449724912943272),(1237,136903694557337),(1239,1582191373794258791633498526580740),(1241,2251510887994791519974630409420804),(1243,1966192),(1245,2031736),(1247,135255433986087),(1249,2080894),(1261,954858789118541908),(1265,139104395673658),(1273,115461492611721727998681210),(1290,2576175535806301333335538858893353),(1304,175929444278317),(1305,1080990369707925609),(1306,8449599696438547857609),(1307,108210298332288151586267177),(1308,1013405584475758726),(1309,1026913077574344741),(1310,66524010659860),(1311,227052842532886),(1312,1387155418434150429),(1313,563016480854868027),(1314,563017031751663720),(1315,1085498367180873873),(1316,37782068178780597851987990),(1317,3449141),(1318,1876077),(1319,1139548160517742805),(1320,2150158270771006118228631549427716),(1321,103366241173525),(1322,864796144299327633),(1323,16980517093),(1324,3416405),(1325,77076068507949713904205980),(1326,169328482099220),(1327,17114579163),(1328,14647012050793696116740),(1329,1582191371073917402547305542893572),(1330,136901815623861),(1331,16711606453),(1332,1080995317913796799),(1333,3088705),(1334,25300574240),(1336,100617461899412),(1337,1638472),(1338,3383607),(1339,292764215905927200),(1340,34155733455309678701781017),(1341,3383655),(1342,136905707921577),(1343,959367887847833753),(1344,8892344075504718184593),(1345,100617461932185),(1346,1121531561441140889),(1347,136903493345433),(1348,3416445),(1349,3121473),(1350,176480005865564),(1351,1445702213187289113),(1352,25569009696),(1353,11807001704440640577568),(1354,1720444884228038715),(1355,169328750534676),(1356,3514709),(1357,6789194545579406074001),(1358,17114800312),(1359,16175112365),(1360,1085493417700032556),(1361,126456656363687),(1362,1387137825644060713),(1363,12987070831177568092189),(1364,846776247090618516),(1365,9187455948034465660956),(1366,959370086871089309),(1367,1860053722890649650),(1368,628947897159993720095179522198),(1369,1711436586065502237),(1370,563000536660877337),(1371,2793753),(1372,1955580069388444925960),(1373,72846599242925462586622112),(1374,9076798002144061595846),(1375,3547445),(1376,206716307038249),(1377,12544222866021097381913),(1378,1711436586065600597),(1379,3137847),(1380,136905708200149),(1381,3449209),(1382,1139545959749345458),(1383,628941247846624910751009652919),(1384,103366442541237),(1385,3383679),(1386,12986944728738130567197),(1387,871570239703709496831705153601),(1388,136903694934200),(1389,136903694672041),(1390,1139513522411446450),(1391,1139513522411462837),(1392,176480140083310),(1393,139104060530876),(1394,9076770979996407218326),(1395,12986944728738600329247),(1396,1139548160852983981),(1397,2892097),(1398,1445708813008863264),(1399,1441205211434975257),(1400,16711999672),(1401,9408965510005369086167),(1402,140204713017532),(1403,1139527816330846334),(1404,8302007727800892956829),(1405,16711999704),(1406,135802035544212),(1407,136901480063124),(1408,3578961113415845879828),(1409,262472306053458110236139733022),(1410,2150158270771006118235229424582662),(1411,2547993),(1412,136903627808952),(1413,122610177507483),(1414,31434100668023791245508616),(1415,4686022487209388245024),(1416,136903694655657),(1417,136903694655641),(1418,136903694672053),(1419,572017630178074672),(1420,2576145813759862172041821817110553),(1421,1130524467044843668),(1422,1878069770600488980),(1423,206716307120231),(1424,89464347821972611783745544),(1425,1085498366040219817),(1426,1139534413400612990),(1427,170428262178854),(1428,206716306792489),(1429,869294245227577480),(1430,3219739),(1431,119310501748856),(1432,140204444131497),(1433,29319587364910404303454237),(1434,210015244501043),(1435,15369674953),(1436,833258850064728116),(1437,3137917),(1438,1414200105942532138),(1439,1376296),(1440,2629941),(1441,208915598639163),(1442,405353655156563991),(1443,111225344864155832655675433),(1444,127008023060646),(1445,66524815949856),(1446,5172633493308537641615927313563680),(1447,9408839395470833500310),(1448,140204713017564),(1449,8523368657784919367830),(1450,27201937872089213588135954),(1451,959366238378991769),(1452,130857387352233),(1453,9408852905719020109974),(1454,1139511872942653613),(1455,139100301926452),(1456,1040442027123482777),(1457,139104999809221),(1458,12544200348022960889861),(1459,17114800344),(1460,176475173322772),(1461,1148555359034204350),(1462,139653010940059),(1463,208915733127276),(1464,1107994371125469286),(1465,1148522920890466438),(1466,163424406938748711427205283844),(1467,169328750534692),(1468,4612149939770501816361),(1469,21476155457),(1470,76776124706047714859458758),(1471,1139548159443738805),(1472,140203907670214),(1473,1387155418031357977),(1474,9335174021313602289812),(1475,544992733073653796),(1476,609136019610519935533660307606),(1477,25569009712),(1478,1396172513025081385),(1479,1121523315238314150),(1480,9187446923244502040729),(1481,14094420484827164696698),(1482,1387141124380270633),(1483,2629913),(1484,3514649),(1485,15238118617397156896890),(1486,767547912445632570012693823492),(1487,8707786544080424902813),(1488,16980598910),(1489,206716307038281),(1490,12544168821175362166809),(1491,7932955738440927092889),(1492,105793553434647972016275476),(1493,1121520014622908569),(1494,1121531562246463641),(1495,10330505466592283009044),(1496,136905708282057),(1497,138005421236425),(1498,84628386370159656615223316),(1499,1039908020563951809190045425712),(1500,10330613566177009647636),(1501,1148555359906701527),(1502,175926222757913),(1503,12987016787981905764384),(1504,2695489),(1505,31434469602905265302405128),(1506,1445708812874547232),(1507,74357424237336549335040150),(1508,846779546430840985),(1509,1531277205727518740),(1510,4464580493529634439197),(1511,74357461157846844609806505),(1512,2292174757820739162940200003551238),(1513,9261256434031359631513),(1514,7859159753297432559773),(1515,2398315440155648008200),(1516,136904298913976),(1517,1582191373794443236556237485244420),(1518,169328482099236),(1519,1531291499445788692),(1520,136904298799288),(1521,12544348973407935283220),(1522,959372835784401053),(1523,29319845686869884097691656),(1524,6936804533563976556697),(1525,116011094679700),(1526,8120705056),(1527,72845935074565467380719792),(1528,9335025395928627650708),(1529,16711876823),(1530,154485746171936),(1531,2398292919958219440136),(1532,102816485318804),(1533,2576170576490284032236265043787782),(1534,1148553160010981566),(1535,1711436584387567645),(1536,544988886930464797),(1537,136904701575352),(1538,3394583760614417907732),(1539,12483289211),(1540,16711614647),(1541,1121499673456353428),(1542,1837537923575791646),(1543,3088753),(1544,69822882502625414641688729),(1545,1396146124410462255),(1546,66497856833785376866992273),(1547,210015244755038),(1548,9076770979996205498463),(1549,9076770979996205047831),(1550,1531291499445788740),(1551,8191327264457341984921),(1552,175933403701289),(1553,102767587029306436452261908),(1554,9076798002144061571095),(1555,66526023950356),(1556,68727665008732),(1557,69827377963100),(1558,1148553161084821670),(1559,9334881263146218266772),(1560,1878069770264944708),(1561,1697925785170124868),(1562,15369666760),(1563,900812293511520361),(1564,1035937876733272169),(1565,16712130662),(1566,9076798002144061317270),(1567,1396172513025105961),(1568,65289927187904618030112916),(1569,121504558719097),(1570,1148550411634475184),(1571,132507057365127),(1572,102768029805238195992567828),(1573,945879890841889149390168711221),(1574,936859236700323909),(1575,7969714099905612644361),(1576,8523395679932774949014),(1577,208915733127260),(1578,13577880060690558484528),(1579,1148553160682168510),(1580,132506990280815),(1581,8191322758108935512214),(1582,1071983719337214118),(1583,972886381230612575),(1584,38387896287255459245973545),(1585,131957234630768),(1586,855784546460819582),(1587,12545173129390964776980),(1588,1148519072331473055),(1589,1062975420973654229),(1590,436900846270685209),(1591,1878051627853185044),(1592,75263602232841539813818520),(1593,136904701649111),(1594,3137851),(1595,1387155418434150425),(1596,8052879209406021828303816793202694),(1597,10293634499191645536262),(1598,186922681524244),(1599,9408852908468806017184),(1600,16711876710),(1601,16711868617),(1602,27038940035551093305113510616247447296829231792132),(1603,12544200348022356475909),(1604,139104798605500),(1605,1108007568621101206),(1606,572025879401078816),(1607,292763116193030185),(1608,1008892082800304153),(1609,1387155418031472665),(1610,402940850404171992543989549803229946257416),(1611,2832529513955956466673449845479218570885218454),(1612,1139531664621740180),(1613,1531274456545263635),(1614,16711606324),(1615,14093884496544566927454),(1616,122609909039255),(1617,2398315445104255696916),(1618,2398315447851960950793),(1619,101167217917973),(1620,153933305774087),(1621,227057338966066),(1622,1026915284315185189),(1623,139104127131760),(1624,1720444884227678255),(1625,27917819936),(1626,292766414929133588),(1627,3136239258945552908313),(1628,7951650389209365051927854758100998),(1629,1720444883153936415),(1630,210015244730447),(1631,12544736298369857265684),(1632,1720444884831445023),(1633,462798143642137751395727896168924090253316),(1634,12987070831177568067609),(1635,292751569643028488),(1636,1531276106215890964),(1637,10330604558978157584404),(1638,1441187618107891729),(1639,1441187617638129681),(1640,1139548160853319900),(1641,9335178527112722612397),(1642,175926222905385),(1643,175926222774297),(1644,1139541009933140020),(1645,175929444278313),(1646,238051851247657),(1647,544997682218278953),(1648,66528037314601),(1649,139104127590512),(1650,4686035998008270135321),(1651,16980484208),(1652,153933775577095),(1653,175928370536473),(1654,66526963572761),(1655,12986944728738533384224),(1656,1860086709849972795),(1657,1720444884831576111),(1658,119997251088368065889599494),(1659,10920940892388331929605),(1660,175928370536477),(1661,2150158270771006118239079124484100),(1662,9297933700459605139497),(1663,864785694038827049),(1664,10920940892388331905032),(1665,2576145827663652890332513010057222),(1666,2629753),(1667,66524815925289),(1668,1135039612617457708),(1669,1010261835289819438783794733076),(1670,12961311729173830436795617726582358022),(1671,517249969199395741771411336494911381028870),(1672,136904701305001),(1673,6287740115727451741438544630120452),(1674,419240837358325359305714266051415610802180),(1675,425883413369146834369548369936),(1676,3791507817615253956627998588333557120564887568),(1677,103366240927795),(1678,186923151433795),(1679,193520556802127),(1680,14020088513050473832525),(1681,8264992624863697272860),(1682,8855288435223476666396),(1683,594245072691046850945888796688),(1684,119997251088368065554096134),(1685,7971749565248537874576325514248198),(1686,972894631594459229),(1687,7708078285741688073339318464585778),(1688,945870819507426018180575993876),(1689,777511577077821967731574161436),(1690,71330534472372498725060624),(1691,6789090952341407989793),(1692,140204444418232),(1693,4685981958109330333737),(1694,386269332112014665571836854288),(1695,144295842289536806560234485344763241545734),(1696,14093884498192760545313),(1697,314474552489265624405592317985),(1698,1950094376470749225),(1699,980563363679120083354257047618),(1700,9335025395927688126617),(1701,37783433282878050377572393),(1702,118780098020886115820675078),(1703,9187446939738518765720),(1704,12987070831177568526368),(1705,106390084249006641368277017),(1706,77077323008161509486805144),(1707,1121517267924459668),(1708,27649384480),(1709,1148555360108077215),(1710,9408668240540568248489),(1712,12987016787982040137801),(1713,959366238379024541),(1714,1148557008569860269),(1715,115461640136146265840803923),(1716,84628386370172851560062996),(1717,28682973272333631131866567129660690736785626628102),(1718,17114816570),(1719,6346364570626215518232),(1720,828761848849604756),(1721,990910679573217414),(1722,8486367059600433004593),(1723,963875884917202993),(1724,139104999669853),(1725,6899911045416557453465),(1726,1720444884832018479),(1727,1711437685778685997),(1728,12148170806),(1729,74356870952116175569674390),(1730,9076626847213796245663),(1731,208922578247805),(1732,12986944727637813633041),(1733,1121527164602605737),(1734,196),(1735,12148170810),(1736,15369568341),(1737,563003285439946777),(1738,16712130686),(1739,4645206653716252167107339212734612),(1740,1139548159443689653),(1741,1121532109049372820),(1742,1081692321194664008250424543110471812535959558),(1743,99516339626008),(1744,99516339626068),(1745,16711876734),(1746,2029313002487754702856),(1747,115463853326536569940009001),(1748,154485075099670),(1749,572024230267854880),(1750,193134968324319695793813585926),(1751,117110539198621),(1752,1139548159376588957),(1753,103366643851412),(1754,74357424408490929508909206),(1755,1531339877957410836),(1756,1531274456545304595),(1757,12544200348022960726041),(1758,9335083946572678275229),(1759,534850549461091679044652662928),(1760,1878069770264682516),(1761,136904701288617),(1762,136903761911961),(1763,115461271246279345634754612),(1764,8855446054062535483441),(1765,8855247895676850700337),(1766,139102516633757),(1767,7971828801270250571536676159537156),(1768,8377244298097395597152884615471157),(1769,846777897163399321),(1770,176475307679764),(1771,72543814273084859612110960),(1772,136904298930375),(1773,136904298897534),(1774,572025879401078832),(1775,846777347407757481),(1776,144294678971646624732516993322805295824902),(1777,4686036004053637767209),(1778,572025880273756189),(1779,1396172513025007638),(1780,11806353092075116109849),(1781,9334894775594569318548),(1782,846777347407552660),(1783,103366375415961),(1784,117108257234972),(1785,1062975420369567944),(1786,14124629646585805067005501169647878150),(1787,982944340424155119391864954886),(1788,9261242909487575277717),(1789,1139511323186667673),(1790,869298094323679385),(1791,12961311711839042777250506621497425924),(1792,1441214010481254465),(1793,71335257280268613717442733),(1794,1441214007527866385),(1795,9076640358562769715350),(1796,139104127467564),(1797,1116983975106887752),(1798,118760746311816),(1799,8154280603887161753628),(1800,14757800599428658323474),(1801,1067479014090604588),(1802,139104127590444),(1803,42207532678108844387468964806379626630),(1804,1135026411431460960),(1805,1085493419310841900),(1806,229263543361661),(1807,8486276949120951590949),(1808,84628386424216047893815318),(1809,9224480051020600803506),(1810,136901412847718),(1811,1139548158973812893),(1812,1148557007495995549),(1813,1139548160047554717),(1814,279800141245680150874616569881),(1815,8892362091001128157228),(1816,136904567349460),(1817,16711852216),(1818,104465954168967),(1819,68010268698602295073677446),(1820,1108004270019068039),(1821,1080973869852729385),(1822,1148553159004086455),(1823,972894627433594973),(1824,128658230165717),(1825,1148555909394112725),(1826,1026930674324283433),(1827,8302034750498034753696),(1828,1080989268317249641),(1829,9408947465916823945366),(1830,1148553160681996466),(1831,3434420939639644749682442562602438121987555332),(1832,1148557009711120606),(1833,9408852910117938725015),(1834,1121531561642369177),(1835,1108004270019092628),(1836,1148557009711120574),(1837,1139548160517431469),(1838,1108004270019068101),(1839,175929444278319),(1840,77078245480485830384099543),(1841,42208120937321059761590064915854639254),(1842,524947030216845904905967476884),(1843,1182062011298844228272158004467860038370869254),(1844,6652887872356479466164778501799944),(1845,628947897159993720094240202902),(1846,1108004270019092630),(1847,65287787225962336526409864),(1848,7464553203440997404137482848174121),(1849,1924905699427054138844654218362020541764606027419533492228),(1850,292766414929240105),(1851,15768827489707067046187572944603357425887812334075331485941764),(1852,11807055748187334123561),(1853,1139537711868608695),(1854,4169256927073287872548),(1855,127005875183736),(1856,1121496924677185689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1186035,get4 s1186035 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1186035 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a537ce790d5d 0x21bc4f089ad049e 0x25c405b86890712 0x20243be8a3d057e) (w 0x19ac40a8abf0f22 0x93c1518970849f 0xe461c88a96849f 0xce73f803303ed)) (q (w 0x357e394880112c9 0x2a24562c67d1589 0x19ac73d880b001a 0xcc05781111abe) (w 0x32416240339cfe 0x2afc1278e7983aa 0xf52127c66b102a 0x20f446d82a30d12))) (q (q (w 0xe1c1c488e511be 0x1e44404877d049e 0xf563358815157e 0x73473dcdcf0e01) (w 0x3a0e0cc854d03aa 0x28ac357843b1ce1 0x174a515cba114ae 0x1a0416183ab19be)) (q (w 0x13f461886ab0cfe 0x28ac161ca2f038a 0x2044544870d143e 0x275c2d5866b1016) (w 0x24fc4e089ed11f2 0x23fa019ce7f0066 0x153473d4a2b9076 0x1afc0cc81cd1082)))) (q (q (q (w 0x20ec65d8a97197a 0x28ac344838916ee 0x296455f880915a6 0x20543c88cd51016) (w 0x205455f8e790cd6 0x8d41c34cdf8cd6 0xa8c3448b770642 0x1df466f88db11aa)) (q (w 0x205455f87911012 0x188446b4cdf8cd6 0x19ac40a879119be 0x24745ca897a8c43) (w 0x188449f88f9123b 0x205455f8359068a 0x20ec48d497b8cd6 0x39da73cc34119bf))) (q (q (w 0x2ddc54b838703aa 0xa8c3448e778712 0x27ac73c89791cf7 0x24f447b89bd10fe) (w 0x1e44404877d0452 0x39e63358815157e 0x27b447c82c313ad 0x25ec73c893f1382)) (q (w 0xcc335880b1512 0x34c36f40339cfe 0xe1c0ea8e728587 0xe245bb8a970646) (w 0x218c4b682a30d12 0xeda73cc9d91342 0x1a4c5e983b30836 0x14a406981590d22))))) (q (q (q (q (w 0x28ae5ca8a2a97a7 0x3a1647484a911d5 0x39e42548a2b121d 0x1e4455f8e85123a) (w 0x19ac40488150efa 0x28ae25487d8923b 0xce0198e878dbe 0xe2273cce7911d1)) (q (w 0x20ec4584d419a82 0x22bc46487351d13 0x19ac40a87911802 0x3a3667c88c29d17) (w 0x193a747ccf91161 0x3a2c74686b108f2 0x19ac40a87910d2a 0x3a2e39a893488f3))) (q (q (w 0x3a2c47d82771799 0x235c49488b30b56 0x198415b869508f2 0x22da23cc0331cfe) (w 0x22ec41c88c11cf6 0x39ee60088d3115e 0x12a4745ccf91189 0x33e44694e8d9cf2)) (q (w 0x22ba746ce8d11a7 0x39ec7464e9199f2 0x1df43c88abf1d1b 0x3a4e3358809102a) (w 0x19bc535ca6b19f1 0x24a445985ab1d2b 0x11e47498e9791ae 0x22ba23cc0331cfe)))) (q (q (q (w 0x20543c88c011d12 0xfc0664e898cd6 0x22fc45d88390b56 0xb1415282a70322) (w 0x9dc0e88aa5071e 0x31415f403f9d1e 0x1e4401f8e90818b 0x19ac40a8753157e)) (q (w 0x3a3407a83431d12 0x20543be8791157e 0xcc73f866b1012 0xcc73f8e9708f2) (w 0x11e611488d0807f 0x12a44624e899802 0x1e447448cf91186 0x1e44469866b102a))) (q (q (w 0x22ca469c66b102a 0x234c49f893d1bca 0xce73f8033007e 0xcc01fc4b30fb1) (w 0x27bc1148a068067 0x24fe1a18cd291a7 0x1b92744c73b0189 0x120c6c17d031a)) (q (w 0x332019c97f0066 0xd6457b4e8d814e 0xce308803295ef 0x3a4635e867d140d) (w 0x23da019ca830065 0x1e445448c5319be 0x392541c8151016 0x20543c88cdf99f2)))))) (q (q (q (q (q (w 0x3a5e13b838e9d27 0xb2a019c0331d25 0xcc33541098212 0x3a4c33540339cfe) (w 0x25fc01980049cff 0xcb413081fa8067 0x216c0d1426185d2 0x1e441a287c11076)) (q (w 0x3a6661c866f102a 0x3a6e3948b7712c9 0x3a76174808503f5 0x12a4310891d125d) (w 0x33543ac8d9c8c43 0x1b7c74d8389016e 0x357c1cc8785085a 0x2afc3c884a90e52))) (q (q (w 0x12cc61c866f102a 0x12cc08a84a91d32 0x1b7a08ac1110066 0x10b607287291802) (w 0x33e44598e7b1185 0x12a408a842c8f0b 0x2a8c1714115967e 0xcc3318bc6923b)) (q (w 0x334c1ea4aa3822a 0x1a2428b892112da 0x14c40bb86bf085e 0x36c421743d586b2) (w 0xf5416f81fb010a 0x1284310878506b2 0x2a8c325864d056e 0x2b4c3c88abf022a)))) (q (q (q (w 0x19bc40488150efa 0x12a425983c51872 0x308208ac0330cc6 0xf5633588150f22) (w 0xa0c31185f50f99 0x179c2f58caf101a 0xd1434a86af0b8a 0x19ac408870d07aa)) (q (w 0x20ec48743d58066 0x136015804c8c43 0x18821eac3d5167d 0x3a0a406c8150f22) (w 0xe2454b86bf1afa 0x25bc3448b771976 0x219c4ee89ef1402 0x1e444048ad31262))) (q (q (w 0x202c52c8815157e 0x23ac0198aa38cd6 0x268a1eac11507aa 0x2f4c35849a38d2a) (w 0x322424a8055022e 0x34c25f8359182a 0x203447544958a52 0x12fc61c866f092a)) (q (w 0xf5608a803307aa 0x24c44628c0113dd 0x20543c88e8a892b 0x12fc61c880d8cde) (w 0x4540198495178f 0x6445f643d587aa 0x18825e9c8af092b 0x19bc40a87911c4e))))) (q (q (q (q (w 0x308655184bf1872 0x1df43c88abf0f09 0x36763358809102a 0xadc4758c21178e) (w 0xcc08a83d50c96 0x24c1c341159386 0xe2466a80750336 0x121eac6890546)) (q (w 0x3b43ec4115822a 0x4564bf8115178f 0x61421a85ff17f5 0x155c2a986bf0d82) (w 0x1f5c6c4880915a6 0x4540fb4c219026 0x2dc7338b869b63 0x18ec33f86811866))) (q (q (w 0x275c0e284fd1b82 0x220c4e089ed145e 0x454335880b1b62 0x220e01984b31872) (w 0x27062e48d3f1d2d 0x220e25488830dbd 0x327c4ebc5f90ba5 0x1f6235dc67d0d76)) (q (w 0x8a474248839106 0x45444188f911ee 0x37944fd41158e52 0x45400248839186) (w 0x23e617e8c08822b 0x1a54130c2b704c1 0x281426089ee93db 0x45447c89ba945f)))) (q (q (q (w 0x1d8c52c8c66822b 0x13fc0638cb311f3 0x396a5c3c8cf0322 0x116c5f14c678d2a) (w 0x7340ea873b1b9e 0x362405587010dca 0x13143eb8d7d0eb2 0x20844118ad30f22)) (q (w 0x13f4629881b104a 0x27245038a010cfa 0x2ae43389dd134a 0x327e15b891d1c0d) (w 0xfca56fc2ef15bd 0xacc48ec0ed123a 0x37ec7458cb385de 0x34fe33588150f22))) (q (q (w 0x64474b8b5d121d 0xacc69f8663118a 0x20543c88dfb05de 0x198c48e4d3f8cd6) (w 0x247617782b3140a 0x34fe08a80331a7e 0x33f61c3835319f9 0x281c6d8c6631965)) (q (w 0x247408a80330452 0x247669f81150066 0x231469fc5a11d29 0x37ec6598a011bcb) (w 0x9dc1aa890e9967 0x168406a8bcd1bda 0x198c50089ef118a 0x27e2659cdfb1966))))))) (q (q (q (q (q (q (w 0x32cc713ca050952 0x396e6fd80e49967 0x2f365e68277121d 0x36c2733c54d0711) (w 0x243a6d8c1150066 0x140c4e088c506a6 0x30ac3ac850109ea 0x19f406a8d7d1bda)) (q (w 0x27744d28a0113de 0x2a246d88a0710ce 0x20544058ad30f22 0x2474659866b1012) (w 0x24747138033022a 0x156c2fc831e923b 0x2b4c3eb8d7d0d7a 0x9dc1c587870f1e))) (q (q (w 0x2c3c6f78355121e 0x2724462819109fe 0x12d443389a51402 0x25943448dfb0992) (w 0x17e474849c195be 0x644553855b063e 0x1f5c6be8e81118a 0x314c40d882315a6)) (q (w 0x28044e4867d09fa 0x12d45038867134a 0x12d451789c10992 0x454019891d0cca) (w 0x24746d888ea923b 0x270625a88ea923b 0x128248ec91d0009 0xb2c0bb80af1b6e)))) (q (q (q (w 0xb8c1e2826706fa 0x3b42598adf07e6 0x261c17782b30cc6 0x29646fd88b909fe) (w 0x23742d086671016 0x2b144c94aa7931a 0x199c4058a89154e 0x23742d08989022a)) (q (w 0x2636019891d131a 0xacc4c68a7f1309 0x263648e811505de 0x24744c68c091321) (w 0xb3a08ac11505de 0x36c4504491d867a 0x360c3f44115822a 0x99c08b804b074e))) (q (q (w 0xa7417182e50216 0x12e076866305f2 0x2594085c6890d7d 0x167c333880915a6) (w 0x1a240ad42679376 0x28265118973131b 0x14c4504826714e5 0x12c32682b70942)) (q (w 0x132c0768663078a 0xdbc217426788ce 0xe9c1fc8d5f0942 0x198c14e82e31376) (w 0xadc6af89ba87f3 0xbe413380af07f2 0x119c26580ed078a 0x24dc60088ca84cf))))) (q (q (q (q (w 0xcc133842c87f3 0x161a133c11508ce 0x48a216c6370d72 0x161e35e8d7d0bf2) (w 0x392133c2671375 0xe9c250463789fe 0x7cc16f46b98a62 0xfc13341f39c6a)) (q (w 0x99e6828386807f 0x15ba504c0af1a6d 0x1b022b7c93519b2 0x39cc1c34a7f8bea) (w 0x1df43c883230712 0xa8c3448809102a 0xfc7434aa78032 0xacc068804a807f))) (q (q (w 0x13fc61086668097 0x21fc4ea88d10b3e 0x1b042148c17137a 0x2b1456f8964958b) (w 0x2b5a562c6bf0d12 0x1f5c56586670b3e 0x2b165628831105a 0x1a245128adf12e5)) (q (w 0x64427f8b0f0cfa 0x25b2562cac51196 0x1afc4fd868915be 0x20246108ad30a06) (w 0x199c4d0886313b2 0x27d44e388c30b3e 0xf1402586b9158a 0x198c25484b3053a)))) (q (q (q (w 0xacc08a82f90066 0xce4dd803f0fb2 0xca025c7d71025 0xacc08a82f90212) (w 0x66a019c97f007e 0xe241c3809304e2 0xce0198004807f 0x19ca084c4b50fb1)) (q (w 0xcc32b811505f2 0x67c6df40339386 0x198c1e28ab100fa 0x7ec174411581da) (w 0x1ae61d28ab08ccf 0x25b607686630066 0x4640cf8e0d1561 0x15ec08a866301da))) (q (q (w 0xdbc333419f8066 0x25a2333c085056e 0x5de015866302ee 0x15ec33180ed1d39) (w 0x19341d2870892d3 0x3b40bb8968958b 0xcc0cf8ac512da 0x67e2338d9c82ef)) (q (w 0x2e1c0cf866712d9 0x198c177857b02ee 0x14cc677417781da 0x199e298810a833f) (w 0x1f640bb82ef0e51 0x1d641c88b7682ef 0x1e4455f838919aa 0x25a633589ba8723)))))) (q (q (q (q (q (w 0xdb43f4804d1cdd 0x1e0c73b436d86de 0x25b61518791157e 0x126a4f6c34513d9) (w 0x192434f8085085e 0xd0c130408583f6 0x5dc4bf41fb8d2a 0x27b41b786b882ef)) (q (w 0x343ec86630af6 0x8a40bb81070066 0x357c177817705a6 0x26ec0bb80af05de) (w 0xb4e6e686de82ef 0x102c27a8c190d75 0x19f4615870f08be 0x246c48689091206))) (q (q (w 0x1aee560880915a6 0x1aea387c179189d 0x20543c886631076 0x1c3c10846bb9582) (w 0x1c3e13b81d11d2e 0x1d4c38786bb121d 0x168456088150f22 0xdb40188ab08d77)) (q (w 0x9821b6c66306de 0x4541b682e9010a 0x1f641a082b70cc6 0x2162bd80330d76) (w 0x46208ac17705a6 0x2ac41e2804d16f6 0xd0c01b81fb06de 0x1a542bd86631d1e)))) (q (q (q (w 0x1e443a9870f1bca 0xcc2d08ac1102a 0x644468404d822a 0x20245698c170712) (w 0x126c29888150f22 0x198c560888308be 0x4540268cf9118a 0x20543c881770066)) (q (w 0x8c008404d9582 0x84416282a5054e 0x4613b81d1154a 0x33e2026cbc70099) (w 0x34fc07241158f22 0x5dc02681fb8586 0x1361778729167e 0x1e44404877d1cf1))) (q (q (w 0x1ac2130c815157e 0x14a4487899d06b2 0x5ac08c42c38e66 0x122c27183d9085e) (w 0x117c1e2849b0912 0x39fa1a0c66315ca 0x1d4c38782610586 0x168456088150f22)) (q (w 0xdb602681770066 0xdb4474834111d5 0xdb60bb857b0066 0xb0c73a89630021) (w 0x1d4c73f80f5027a 0x2b0440a8261157e 0x3b4008c8eb0b42 0x1340bb803306da))))) (q (q (q (q (w 0x1aee2bd834086db 0x1c3e5038d4118a5 0x20543c8880915a6 0x1aea441c80b1512) (w 0x2b04130888301da 0x3b41a046bb8066 0x1aec47488eb0683 0x5dc2bd803306da)) (q (w 0xd04498436d809a 0x15ec019836d125e 0x25921b6c17705de 0x205455f86bb952e) (w 0x22ba4f6c0af1582 0x23a465a80d30322 0x27b605789ed11b6 0x117c3c386f70935))) (q (q (w 0x22cc4988cf90cc6 0x24bc49080d30d12 0x1341b6810713da 0x26ec0bb82ef0066) (w 0x2674359404d92fe 0x1d22083c52906b2 0x3b408e811b0136 0xadc3ec811b8cc6)) (q (w 0x28120bbc033009a 0x3b4735436d892a 0x2a8c47546f78cc6 0x15ec01986f70e93) (w 0x1bdc50249ed8576 0x134019817713da 0xcc37b893082ef 0x16845e680e493db)))) (q (q (q (w 0xb241aa88eb1547 0x27b41598dfb0236 0x46c50249ed8066 0x5dc4f6893b0566) (w 0x28120bbc04d0066 0x5dc37b89ed91a6 0x327a0bbc033009a 0x1343ec866301da)) (q (w 0xcc37b4ab18af6 0x1d262bd87488def 0x37ec6f783551545 0x26ec37b874911d6) (w 0x234a3a4cab1009a 0x32fc24d46f78dee 0x2b4c2628c170a62 0x206c410866301da))) (q (q (w 0x28b427e8c53140a 0x2bc3a486f713f2 0x5de026803302ee 0x46c0bb8dcd1019) (w 0x168402682b70066 0xb471f46f7967e 0x281c49880851856 0xadc08d84670066)) (q (w 0xadc08d8de50066 0x1f7446240858066 0x19bc4058a89140e 0x46c0428d7b0b42) (w 0x1bdc4758033056e 0x13415b811b02ee 0x7ea042c9bb0066 0x2f4c042817708ce)))))))) (q (q (q (q (q (q (q (w 0x26ec0bb808501a6 0xa140088930810b 0x1342bd80330682 0x46042817708ce) (w 0xd0408dc8830cd5 0x5dc2bd80330022 0x2b1464b82e28023 0x7ee33180ed08be)) (q (w 0x7ec0728d3f11d5 0x134019801101a6 0x2812008c08502ee 0x5dc042801103f6) (w 0x464bf804d0066 0x13666a818d0711 0x13474482a70169 0x460088004809b))) (q (q (w 0x4c433180ed0d71 0x1f641a282b70d2a 0x13c41af86de810b 0xcc006822918a6) (w 0x2143ec880b1512 0x13c41af40858066 0xd0c39a88c8816b 0x2d462941778d2a)) (q (w 0x5dc23c88d11186 0x21446281db1162 0x202c54488150066 0x279402640858cd6) (w 0x2afc3c888731362 0x218c4d0804c816b 0x5de55f879113b2 0x198415b845f1599)))) (q (q (q (w 0x219c4d2804c83f7 0x2d40bb81fb13ba 0x5de55f87911802 0x11bc5df83a90add) (w 0x126c62884571252 0x64456a84ff0a62 0x204c3eb880b14b2 0xd0641287dc83f7)) (q (w 0xe42042c4950109 0x23fc42089091206 0x19ec07e849a88f3 0x29bc12740fd8c92) (w 0x76c23c835901fa 0x198c01980ed15a6 0x20243be80850f0a 0x93e40a8abf0f22))) (q (q (w 0xd6407e8a6f1269 0xcc127883b11f6 0x1e14076866315a6 0x1e44404877d010a) (w 0x24ba07ec815157e 0x21407e824f84c2 0x2a5c5538b7681fb 0x22ec41c88c104c3)) (q (w 0x205455f88b3116e 0xcc39980fc88f3 0x21fc1c8893c81fb 0x8a44bc89eb137a) (w 0x26f443f82608723 0x2afc68f8c5312f2 0x1f5c4058a89102a 0x15be22f8d2d1026))))) (q (q (q (q (w 0x14c42b78c171279 0xe44127845f0936 0xcc33180ed01fa 0x20245698815010a) (w 0xa040cc8b4a81fb 0x1a2465e896c8723 0x269440a8ad312de 0x93e404824f10ce)) (q (w 0xcc12781db0585 0x21407e8931102a 0x21423c80fd0e1e 0x20543c8880915a6) (w 0x1e4467c880b1512 0x2163358a71102a 0x3f640a8abf04c1 0x1ae2042c085167d))) (q (q (w 0x198c01983450262 0x4c634a82b701da 0xb043ac8d0d0589 0x20e44608cd50722) (w 0x205455f879102ee 0x5dc0fd88b282ef 0xcc63e813107f2 0x198c04280af0022)) (q (w 0x1b7c4058a5901da 0x214057866b1abe 0x205408a84788023 0x3b47368010822b) (w 0x463ec80330cc6 0x1b7a098c2291449 0x5de5358df103ee 0x2d651280b50681)))) (q (q (q (w 0x21400881770cd5 0x440688e7e8023 0x464dd8b3f010a 0x744042cb691075) (w 0x1e4455f804c82ef 0x7de3ee8825009b 0x25fa0fdc4ed08c9 0x267435840118022)) (q (w 0x93e06983590a52 0x1f0a008c0110009 0xa0c258426181da 0xbf401986768683) (w 0x41a008c0110cae 0xd04501410781a6 0x32bc08343919402 0xfe64128c52820f))) (q (q (w 0x292c3be878b07a9 0xdf21eacb770eca 0x2040418e351c0e 0x2412232c02d005e) (w 0x4543354479809e 0xf1413087d8822b 0x11e400882f90066 0x4417c84650066)) (q (w 0xcc33187d88067 0x9860698bf08067 0xca08ec02b0239 0xe8a008c0110c22) (w 0x202433540338056 0x4600889c288f3 0x332276c0af1b6d 0x2502066c0190382)))))) (q (q (q (q (q (w 0x193415a84a10cce 0x19bc4dd456f859a 0x1c141408cf68af7 0x1c5438c83af0c23) (w 0x17fc1ce853501ce 0xab459a80250852 0x379c51b863d0b12 0x29ec53a81e5171a)) (q (w 0x20543a9880915a6 0x18f632382cc8b13 0x1ae65938db312c1 0x9dc2b7835311f9) (w 0x202456983870b12 0x2de22b7c8150f22 0xd5c4b28a2d09fa 0x27e44ad82cd067a))) (q (q (w 0x15bc2bd46f78cde 0xd54166456f8b46 0x8a447e895d0e1f 0xe1c4ad894f04ee) (w 0x1bdc40a87910b12 0x15be2d1856f0c8e 0x128427885311841 0xb34325864d0d62)) (q (w 0x18f441e88df11ca 0x2e8c11488f706ae 0x3d42b788e911ea 0x1ae22b7c0110626) (w 0x20244c98a7506ae 0x26140f2866b0452 0x15bc4a188dd1322 0x4441e484cb078a)))) (q (q (q (w 0x132e0088313021a 0x274c3358c390b11 0x16222b7c94911c6 0x23ac2c4c66b0b42) (w 0x15bc2598b2f12a2 0x12cc4c3456f81ea 0x132c2b789810c7b 0x14c44c644cb8022)) (q (w 0x193415a84a112e6 0x22f4512456f8c8e 0x12cc1e2856f0452 0x132c5118a0113ea) (w 0x44189810d0222 0x29d45698da68997 0x1ae60f087a88adf 0x246a37bc1110599))) (q (q (w 0xe1c13b890d0452 0xd4c33588150f22 0x11c237bc6f706ae 0xebc22d82d7014e) (w 0x34744048a750db2 0xb523a4c80b14b2 0x1bdc1894785875e 0x13f454646f78022)) (q (w 0x28b448c86891076 0xcf41ab835312ca 0x1bdc4fc82cd0f87 0x1bde00883130222) (w 0x56a3eec83b120d 0xe9434484a10a62 0x203632686471b1e 0x7745c94883821a))))) (q (q (q (q (w 0x25444b782d50d12 0x202453a8ad31106 0xad4323829f0cd6 0xc4c37b89bb0022) (w 0x23da265c4cb0022 0xc4c0888229117a 0x132c47a88e90022 0x23d408688eb101a)) (q (w 0x25fc00883130996 0x19ec0ca8a02821b 0x18841ac8e2b037e 0x1dd43c3882d13fe) (w 0xa840558b8d14ea 0x2ae4988a0112a2 0x2aa265c5eb18cd 0x261c59f86df03f2))) (q (q (w 0x12d42648dc50612 0x1b62055c011021a 0x39c38a87190c22 0xaac15681650bfe) (w 0x2e342b78de7146e 0x43653d8a7503ca 0x596166864b0e69 0x29d4308cd1b05a9)) (q (w 0x2ac00246f79012 0x1c5c00180e68157 0x40438086e50e92 0x1a5439a40039b12) (w 0x250447e895512f6 0x8a407e883b12ba 0x247c42489451296 0x1c5e33588150f22)))) (q (q (q (w 0x1ca23a4c69512c9 0x220e33588151a8a 0xa38bc0110e2e 0x2052001c8130fae) (w 0x153c35f48bd9a8a 0x81421a838d17f6 0x40401483d3079e 0x15441c649059b12)) (q (w 0xf3e1e983cf040a 0x154633e84fd1a95 0x25fc36f87171375 0x25861ab82ce8e2f) (w 0x1e441148cfd059d 0x3444b0866b102a 0x20ec6b8890c92db 0x16ac33788150f22))) (q (q (w 0x25b6068896d138e 0x12cc068896111a5 0x1f0c16748d392da 0x1c5c06888d313f2) (w 0xad46f540ab8156 0x2cfc055897e8e2f 0x76e0ed88248157 0xb3c1a986a9121e)) (q (w 0x27bc503867d09fa 0x1408480aa8f87 0x234e34a86b08157 0x192434983b30919) (w 0x19aa246c6b10de2 0x336c50148bd917a 0x20ec48789ff153e 0x281433588150f22))))))) (q (q (q (q (q (q (w 0x12a447584a90982 0x251a055c97f0156 0x9c16d496d8022 0x307435e4979804a) (w 0x26ec0558e7e92f7 0x27965488c52931b 0x2972537c4b51189 0x2a364988a71818e)) (q (w 0x2bc450085a30219 0x2a3418489c90e8a 0x1d8c3a787d712f2 0x1e2c3c78a75134a) (w 0x3d467c87870f12 0x4364a889ef0322 0x29ba546c22b121d 0x263426484b5021a))) (q (q (w 0x23d2086c0ab0022 0x22bc4e0819117da 0x22e2086c0ab021a 0x13264c889851802) (w 0x1b0c4c78a571315 0x1b0e4c2898109fe 0x1a1c16a84350d71 0x1b042a98d610d0a)) (q (w 0x29d435f856f166a 0x173c681443595a6 0x240467f8b470c4e 0xed22a9c85112fa) (w 0xd5435a8577082e 0x295c4c78e710aa6 0x10d429988110e1a 0x26042d588130fae)))) (q (q (q (w 0x250c4c8866b1012 0x153c4c5897d0022 0x1b0c0c7817f086a 0x25f44c084c91246) (w 0x202445c84ff1286 0x261433588130fae 0x5fe31e89910022 0x26440bf82291325)) (q (w 0xc2438b417f930a 0xed615a8adc831f 0x23740bf84b5130d 0x592086c0ab021a) (w 0x282c1aa87351bf2 0x20ec488804d1266 0x20544d489df0f22 0x26244358a110cd6))) (q (q (w 0x27c450881ed1426 0x43447680ab118e 0x2ac25a89fc8157 0x2532055ca2b021a) (w 0x2442ad410d8c8e 0x25b444189ba82ff 0x77431d89f283db 0x132632f82db05ae)) (q (w 0xfe20f6c1ed167d 0x19ec6bc43f99a8a 0x1f5c404815b086a 0x347221ac66b1026) (w 0xb541ce839b079e 0x2b4c53a8b35086a 0x296440a87911012 0x19ac40987a31016))))) (q (q (q (q (w 0xd5c5e443cf8b56 0xebc31f8b64886b 0x3624001870105ae 0x204c3eb880b14b2) (w 0xe4048a7512f2 0xe3414082051cd1 0xa2a5c54d0a96 0x7840ef854b1a3a)) (q (w 0xf3c21385350dee 0x20543c885890b56 0x204c3d1880b14b2 0x3d40b287dd0cd6) (w 0x19ac40a879101a2 0x2034166416586ae 0x10d44b9860101be 0x16240688165134e))) (q (q (w 0x19ac4048a7501ea 0x285a0b2c3570022 0x301c0ad43cf8b12 0x77c2a580028a9f) (w 0x1e8c40a879103c2 0x29d430884271026 0x153c4d685351012 0x3d42c480d1086a)) (q (w 0xe72283570cd6 0x180429880df1915 0xc21a89670a9e 0x29d407a83cf0cbe) (w 0x1322001c66b1012 0x77402b43cf81be 0x1a2416a85f112e6 0x15e0ad8b350d82)))) (q (q (q (w 0x37c16686471879 0x29d42c489730c02 0x3142264c66b1012 0x13241e7c3c1079e) (w 0xc21a80570a62 0x344055835702ca 0x3d44b6858903da 0x19ac4048ad314ea)) (q (w 0x305c36b815a8007 0x2a0c1c4854d00af 0x2024569833d06a6 0xb5a0b2c8150f22) (w 0x10d614f864d184a 0x4c4298865f059a 0xc0b28bc900ae 0x16244048a7515a6))) (q (q (w 0x25b405580f50cd6 0xf3a001c1ed01a2 0x1b7a02bcad314ea 0xe59f89bb0006) (w 0x20543c8883b1519 0xc4dd89ff0cd6 0xc475800313da 0xe22001c49501ca)) (q (w 0x59606381319baa 0x26ea0f6c9f91276 0xb32001c97f0006 0x116c60243cf89da) (w 0x344184891c8993 0x152e184867689db 0x8ac4aa454f923e 0x1dd441686c08aa7)))))) (q (q (q (q (q (w 0x26dc7128c3f0bea 0x440018345037e 0x3440c745cf8f82 0x18f61e181f88c23) (w 0x173c308c6110e51 0x23ea2e7c96d0006 0x24da35cc35706b2 0xc2416746c395f6)) (q (w 0x1ae436186d781a2 0x1dec41d8b8d1a8a 0x1a2435f88330f22 0x2ac2e789650552) (w 0x2eda2e7c00312da 0x30fc2fa859d0eea 0x4471246f78506 0x26da37bc6f70006))) (q (q (w 0x244a38bc345037e 0xf1239aca1915d2 0x1c5c39a47dd95f6 0x1a541a282a1191e) (w 0x2b400546f78dee 0x25e430083230642 0x75453a877d1956 0x31842f98787039a)) (q (w 0xa846478cdb1cfa 0x16e43ab47178d12 0xc8466a80b7039a 0x1e1c54b8bdd0646) (w 0x1dcc53a87630efe 0x203634482a1191e 0x16dc29c856d0fe1 0x116c5aa87808adb)))) (q (q (q (w 0x77c2b68641073e 0x1804593899f171a 0x1af438b880d12f2 0x25943448d451066) (w 0x25b407a82a10dee 0x173c29a8533084e 0x167421681948adb 0x20b43bb870b03ca)) (q (w 0x184400145b78eea 0xc2449b46118ada 0x1dd6570883a8def 0x1dde06883090591) (w 0x1b0c0688309185d 0x10d632a8435171a 0x20ec35c86d70e51 0xaa421a8a750f0e))) (q (q (w 0xd5c40b8776886b 0x259421a89310612 0x173c298856d0c22 0x1b7c001896d0156) (w 0x2bec37b8674886b 0x35144198c168adb 0x152c49e45cf801a 0x1ae627687288c23)) (q (w 0x184427e8b7912ca 0x2b1c35f46c38caa 0x314a36bc689164e 0x13f460b882b1512) (w 0x2ac32a86110def 0x25b421a85cf0006 0x259427689308eef 0x18423c0c1e50dae))))) (q (q (q (q (w 0x1bdc3f8ca250ca6 0x2ac2e787770f02 0x173e21a896d0006 0x28da2a8c5510019) (w 0x16740ca85b70fc6 0x184433e856d0bea 0x23ec0ed86a88adb 0x24d433b8309153e)) (q (w 0x152c32a867d09fa 0x154436187f10caa 0x152c49c45b78156 0x2ac32a856d0b6e) (w 0xc243e1456d8aa2 0x15442b6893101a2 0x10d44b680030b9e 0x15b61848d708aa3))) (q (q (w 0x24346a2892f01a2 0x16de41987911076 0x48c4e386150089 0x7841df80570a72) (w 0x29dc3cc87ef0f0e 0x15346a380350712 0x2dbc62985b10a02 0x35144fa87a5104a)) (q (w 0x27644d08863142a 0x14cc29889fb0cfa 0x152c497404593de 0x27bc32a804500af) (w 0x19f42db8c170d7a 0x2ac21a855113f6 0x22ca022c96d0006 0x11407241238a96)))) (q (q (q (w 0xa0c59a8b32808b 0x1a541a18ae912b2 0x328c419896511fa 0x644063804d196a) (w 0x10d64a589451092 0x10d42a5cb13123d 0x15461848ad8886b 0x10d44ae81f70a95)) (q (w 0x252c4a288490156 0x4bc0a444358022 0x1e2437087310e5a 0xe3c15282a703aa) (w 0x25641418b330f7a 0x23f434a834315d2 0x31c65a8ca312ca 0x13fc4a288490322))) (q (q (w 0x5be0b78138825f 0x4be32a812f0a9d 0x4bc4ae81f70a9d 0x14cc29a89510caa) (w 0x25144a5894f086a 0xc05580111092 0xc24601412f808a 0x10d657d89f4871f)) (q (w 0x5945898bf31261 0x2efc49441658322 0x10d22a7c7d70a97 0x33e43c38a75187e) (w 0x5944f7865500ae 0xc0558045025e 0x11605b8c9a8007 0x2cfa02bc45b01cd))))))))) (q (q (q (q (q (q (q (q (w 0x2fec35e40038006 0xc4bf412f9a06 0x5963298b7c8007 0x2ca44ab89a71291) (w 0x22d402688151582 0x256c42489451296 0x37c0578d96886b 0x29d43b187f50582)) (q (w 0x6441c487870f12 0xa8415d831301ca 0x117c0088733086a 0x3922dbc0ab0006) (w 0xc05585cf8e66 0x286c10186688c23 0x20543c4876317ba 0x64453b8d450712))) (q (q (w 0x2ac39984350c22 0x10d62db80110006 0x1ccc21a8bd311e9 0x122221ac0030156) (w 0x7dc45a80d31886 0x21244a2894b12ba 0x285451645b792b6 0x18462c489e91372)) (q (w 0x1fd43f981e11209 0x2b4c3c887a30fae 0x202440a881314ea 0x27ac4ea85ab1652) (w 0xfe451689bd10fe 0x122c27883a90762 0x18446f883f98912 0x2bc09846c381ea)))) (q (q (q (w 0x184436183f90322 0x19ac50d43f981ea 0x16dc1fc8d45102a 0x399c0ad43f988be) (w 0x19f440a87911856 0x23d447b866b0b6f 0xc055843507f2 0x34c24643f98022)) (q (w 0x250445a8e0f068a 0x19ac40a80fd009a 0x256c42489451296 0x22f407ec6a108ce) (w 0x93c48c44358022 0xa846478435119e 0x15ea21ac01101fa 0x1e243b18bdd0406))) (q (q (w 0x35141c48a77102a 0x4407e84350322 0x93c68388fc81fb 0x19ac40a804d116a) (w 0x256c42489451296 0x2054335424f8022 0xc45e824e886b 0xc07e8a1b0156)) (q (w 0x3f61fc88eb0156 0x3f408dc11b1409 0x338c2b840fd87f2 0x29ac33485a7049f) (w 0x144c21743f98b9e 0xf0424480eb157a 0x285c06a865f16a6 0x29ac3348e45126a))))) (q (q (q (q (w 0x251c2c485cf07f2 0x117c07e80ab01ea 0xfea075c0110006 0x26ea1e0c65f1c72) (w 0x2892075cb3f01d6 0xf0407a85890b6e 0x18b4052862e8783 0x273c71d85d70c06)) (q (w 0xec41e08b290cd2 0x105c07a85890766 0x117c24485150916 0x1ca407287c101aa) (w 0x64428189e4814b 0x251c052800d0783 0x1e5460b40a59376 0xfe653a8ad305ae))) (q (q (w 0x3f405580110149 0x29659f80eb0006 0x337c06a883b0585 0x24c433588150f22) (w 0x29407e80030156 0x1fe421c86e881d7 0x3f65e885390f52 0x46c59f80eb1375)) (q (w 0xf6402a40a5814a 0x10bc03e816b0232 0x126c6ab848b09c6 0x297406f80af093a) (w 0x1e2453a87630fea 0x117c0c883890f0e 0x2944a385cf0caa 0x15600880ab0006)))) (q (q (q (w 0x29d42b78c1b1bcd 0x154402a872880fb 0x98202ac0a50156 0x2ba44ac40eb874e) (w 0x3ac2ef83fe82d7 0x1acc20c826108c2 0x352434a83450a52 0x3ac64781a281d7)) (q (w 0x323c48740eb8542 0x5bc19842618542 0x334c3e0416f865a 0x1184272816e8587) (w 0x5be1a186950c9a 0x39c4d28d2b0e29 0x122427885570a6a 0x297405380af02de))) (q (q (w 0x1f6c53a87630fea 0x35143c38789004e 0x3940c88cf914ee 0x3ac15080f504c2) (w 0x243c38b810681d7 0x323c6a288330d7a 0x41e4b286890542 0x7940b7cafb1401)) (q (w 0x41c462819114ee 0xc055896d01d6 0x63a075c055014a 0x1882083c72901aa) (w 0xaa45c68a750f0e 0x24c461d8a84831f 0xd541674261831e 0x98449880d50612)))))) (q (q (q (q (q (w 0x3ac083896512a2 0x15405280030022 0x34c72b4055967e 0xc05280ab0caa) (w 0xe1c6a1838881d7 0x32aa130c00d020f 0x3a32196c9bd0cfa 0xa8415f8a5d03aa)) (q (w 0x1fcc0ef832d0663 0x29d43b189790fea 0xa8413087870f12 0x119c00880f512a2) (w 0x3ac001813d00aa 0x25740fb88b481d7 0x7de42489451296 0x41e67c810711a1))) (q (q (w 0xcb41988afb0169 0x1fd43f981df187e 0x1e2453a876312f2 0x2ac07a81070f0e) (w 0xa84052800308ce 0x4402a80eb03ee 0x3ae32a8a84816b 0x247c083c3090f3d)) (q (w 0x3ac39441f79096 0x98600180a5016a 0x63c47d838f1229 0x63c2b68930831f) (w 0x34c41d86b912ca 0x4400181f704c2 0x63e05580a5016a 0xaa45c68c3b0ced)))) (q (q (q (w 0x24c418484ed12ca 0x9840c7878714ea 0x294055801103ee 0x22ca0c7c0b50006) (w 0x117c71c8cf9020e 0xf0409141078caa 0x41c3c3807d0fe2 0x440fb845f0caa)) (q (w 0x2e346018a00820f 0x24c428183090de6 0x29d45448a07118a 0x41c74587870f12) (w 0x4405a818f03ee 0x15405280030156 0x41e40d86a8816b 0x13c407588d71ba2))) (q (q (w 0x2ac22f86551aae 0x23dc33e801111b2 0x29400188eb01a6 0x22ba001c0b500aa) (w 0x15447b80030782 0xe002897f016a 0x1563ff81cf057d 0x2afc3dc80c91b9e)) (q (w 0x2964058a59102a 0x13ec2a68bfb0d7d 0x9f43728701014a 0x2b4c1c3838904e2) (w 0x20543c887591012 0x9f41388a62814b 0x2f741c380c9039e 0x2ae3b2878714ba))))) (q (q (q (q (w 0x2d621484270d81 0x7b2075c22b0f81 0x1a1444941238322 0x1dc03781011972) (w 0x1b8436c871901ce 0x6c4bd406f8dce 0x1c4438280cb04b2 0x29c07387150e32)) (q (w 0x9643824077816a 0x18e402b86bd0e32 0x15e05a807708e2 0x2aa203bc30517d1) (w 0x63e1ab80cb81a2 0xb24057863708e1 0x73e182829f0c7e 0x296468e80a50345))) (q (q (w 0x2d453a89791016 0x7b6335880915a6 0x1ac4052867b1955 0x29d44bc82a10346) (w 0x19ac4048ad3016a 0x2964b681ed09e2 0x6641c680970ab5 0x1c640f3870503db)) (q (w 0x11408080e700de 0x296440a87911a3a 0x25e440987d71016 0x2d453a87f30fea) (w 0x7de335880915a6 0x31ea052c0eb0149 0x3ae03780e703ce 0x382a0f3c0b70991)))) (q (q (q (w 0x1bc07581e91b12 0x21ec4dc89e90202 0x31ec073406f83ba 0xe1c3ac827d04e2) (w 0x1f5c064806e81d7 0x3ac3c4878f11f2 0x29d456987f50fe6 0xa840f3887b13d2)) (q (w 0x1e1c3ac80aa80df 0x27a415081e700de 0x2b9a037c87b1372 0x2944dd40eb8a6a) (w 0x1d6405b80aa814b 0x2ae3b2878714ba 0x1afc05684db16a9 0x2b4c3fa83231976))) (q (q (w 0x1a241508a750efa 0xb5402b82d684c3 0x296052872880af 0xa8451e80c903ed) (w 0x7dc037891883ef 0x34f41a2896280df 0x1a24342825917f6 0x25e43f980b50d82)) (q (w 0x153453a8ad302b6 0x2fb440481850332 0x13cc27d84ff0cd6 0x259413080aa83ef) (w 0x21ec48c88cf068a 0x13fc0fb89e91372 0x48c467406f80de 0x1bc1ac8343022a))))))) (q (q (q (q (q (q (w 0x1be052896d01ea 0xaa40ad854d00ad 0x22cc1a289210d12 0x64453a8ad314b2) (w 0x202440581850332 0x24ec422866b17da 0x25b407a80a500de 0xa7c03b81ce80df)) (q (w 0x7b467c805680ef 0x296440a879101d6 0x25e440987d71016 0x19ac4048ad314ea) (w 0x13fc0c780e4814b 0x202c52c8077014a 0xaec07a89bb0cd6 0x1dc1ab8e7e80ef))) (q (q (w 0x9f404c40a58006 0x1c1402e84390002 0x1c5438c80350db2 0x884111822501ce) (w 0xc8c59e8cbb024e 0x1df456981290c02 0x33e43c3878d14ea 0x24640c886890552)) (q (w 0x26e443d88cf12ca 0xcfc1aa80a513d2 0xc07a807706ae 0x1b7c4bf896d00de) (w 0xc32a8e548003 0xc4d5800080bb 0x26ea000c0010212 0x24ea037c00d0452)))) (q (q (q (w 0x1de59c88cf1ba6 0x11ba000c00100dd 0x18fc1d78be30036 0x7b412980570e02) (w 0x1e4453a8979070e 0x2b4c35e80b5104a 0x131468e867d1036 0x208c3eb80eb1042)) (q (w 0x43200dc4fd18a6 0x42402e4057874a 0x6a000c7d90002 0x436f405d8782) (w 0x2f7405380cc8003 0x1fcc3fa8cf90133 0x29d44d28791157e 0x19ac51e8809102a))) (q (q (w 0x26ec052c2a110ce 0x119c25480f50157 0x298a066c96d0002 0x66412881c10032) (w 0xe1c5ee80a71176 0x2d43ac8cf90712 0x2afc3f987f505b2 0x205453a8ad30f22)) (q (w 0xa843358a3d1012 0x2ac39989bb01cf 0x4233801101ea 0x26aa055c0cd12da) (w 0xc05580cd8982 0x295c50140ab8002 0x2b2c33785a513fe 0x23140c883890f16))))) (q (q (q (q (w 0x28bc49889c9031e 0x43605587288213 0x456069830512c1 0xc25484bf0211) (w 0x2ae055800108ce 0xc1406a80330241 0x2d5c3238e5c8067 0x42606a845f0916)) (q (w 0x42408a836d01c9 0x43400080030156 0x2ae0008003019a 0x3d44a880a5145d) (w 0x12a449884a908ce 0x1fcc04c87f48213 0x29d41968abf10fe 0x28f440488150b6e))) (q (q (w 0x119c07a82a10cd6 0x26409e80e68133 0x1d9440d8d2e8133 0x98a073c67d0542) (w 0x1dc40d38151029a 0x191c32180df0912 0x37443fa8965009e 0x39c53a826107f2)) (q (w 0x19f41e088cf01a6 0xa8404c8a2d10fa 0x42400180f5128e 0x422f80110156) (w 0x3d4052404f8e52 0x24c44a88a0508ce 0x460008011009e 0x400880cd0005)))) (q (q (q (w 0x138c02b8b568023 0x105c16781510a5e 0x117c24584890066 0xce18280d50952) (w 0xcc08d8afd1509 0x2ac00880d5060a 0x64bf80010006 0x66a008c3430d61)) (q (w 0x40024033818e 0xb0403a80328003 0x1e4455f87830712 0x12c4419828704ea) (w 0x1fd2027c689152a 0xfc0ae8cc1158e 0x15f43f9403f8712 0x1fca02bca7515a6))) (q (q (w 0x29d45698aaf07e2 0x1dec3f940998542 0x1f942b481c10c82 0x6405b84f70a0a) (w 0x2f7452e803f18a6 0x2643b287871036 0xfe33e82a10dd6 0x29653a8ad31895)) (q (w 0x270a055c26d0439 0x9446ff40018002 0xe1c1c487f30126 0x33600c87f5014e) (w 0x944318e211069 0x26845d2889481cf 0x225a084c39f0736 0xa9c0f3410d8002)))))) (q (q (q (q (q (w 0x46e29a8d02822b 0x156a090c1f50429 0x2dd2091c4fb086e 0x39c5dc8535003a) (w 0x1afc5d28b830212 0x2b4c3b18a590e42 0x18fc15082a5054e 0x1e1c3c4878b0c76)) (q (w 0x65c06183891602 0x4d2073c10d0002 0x39c00241278a2e 0x101426b850a81cf) (w 0x4d63c58a308253 0x53622c845b0259 0x33ea073c0e70dbd 0x1d8c6e082c109ee))) (q (q (w 0x61601d810482a3 0x102c2d884f70069 0x2dbc62981810e02 0x1af41c48cd5199e) (w 0x292c569878b1042 0x27920d3c67d0eca 0x14144eb41cf8a12 0x370435e8b6f09ee)) (q (w 0x1e1c3c48ad31512 0x17246f041e78cfa 0x39e073897e83ef 0x46e35e811b0d7d) (w 0xb2210acd6f070d 0x2b7210ec2b305e2 0x1ca2114c2b305da 0x2bac1c4426181ce)))) (q (q (q (w 0x21ec1b08ce884c7 0xcb6565896884fb 0x432198ca9f121d 0x1a142fe436199d6) (w 0x1ed43d980350dde 0xcb43c5436d8886 0x33cc144432d86c2 0xf3408d836c8513)) (q (w 0xacc1768b5c86c3 0xe3e3a486b086db 0xf441eb859f077d 0xacc17682c8877f) (w 0xfc61d78d1287b3 0xb6a1fcc70f1205 0x3e60f0820901f2 0x23ca0b5c16b11f9))) (q (q (w 0xfc40f0c8d515d2 0xad4529441782d6 0x100c1cd83608833 0x2d4082847717be) (w 0x4bc20b436199d2 0xd82097c0b50e02 0x156c0cf82b514a6 0x35343f385ac8807)) (q (w 0x84410481e503be 0x5ac18381e10853 0x2bc10e82c907f2 0x36242208091020a) (w 0x33a4075855b0806 0x2964390874f0fae 0x1e243c5878f15a6 0x19940cb838d0f0e))))) (q (q (q (q (w 0x5aa048c2b50d2a 0x28fa164c8d90506 0x38c58787d10c76 0x100e0cb853501d6) (w 0x9401180271b49 0x29643908360886f 0x1e1c3c4878b15a6 0x1221b0c55b033e)) (q (w 0x1c041d586f907e2 0x14cc129812f0dca 0x5600a8b0f0d7a 0x1260cb836119d5) (w 0x11dc5ef839b0029 0x1bd452c80b5020a 0x1f6c3e98a7515a6 0x65c16480490fa2))) (q (q (w 0xad434a8a65000e 0x2f7a00ac0910832 0x2c3c3e9804994b2 0x21da075c53501d6) (w 0x1bf4574883d0506 0x412097c6951082 0x23c5f3436b86d6 0x3ac0978015012e)) (q (w 0x560cb80910832 0x14cc0918d1d0235 0x4fa048c689161e 0x1c0420b800907de) (w 0x5ac1548b2704b2 0x224459f40098d12 0x2432583f9128e 0x2cc0488c0b043a)))) (q (q (q (w 0xd8405780bd0182 0x1c843eb86bd19d2 0x29d43be8ad314b2 0x1e1c3c4878b0f1e) (w 0x2c3c29a8533084e 0x91c48b40098d12 0x87c39a8995037e 0x105c3b9877f0652)) (q (w 0x24615484270d12 0x25e4818ae91369 0x1c04396812d0121 0x14cc21382730e0a) (w 0xb241368bbd0a6a 0x78404b8197071a 0x25940048cea8123 0xe32004c197002a))) (q (q (w 0x561438441178a 0x10a404b864b07f1 0x1d3c3eb8d89128e 0xa041c6878b0f1e) (w 0x8746058b3f0082 0x540368665015e 0x5fc082406d832e 0x1e2c3c787210fae)) (q (w 0x2341b581ec812f 0x65c004806d012e 0x2bc2788c988013 0x434130832d0012) (w 0x236278838e80db 0x3462097c283167d 0x1af4658813f8be6 0x296439080b51976)))))))) (q (q (q (q (q (q (w 0x1e1c3c4878b15a6 0x18ca0b5c68919d6 0x17c448b890f1906 0x32bc35a417f8d7a) (w 0x814593417f82fe 0x20cc37a877b020a 0x9b4532894702fe 0x2cfc3448197071a)) (q (w 0x1c1470887f682ff 0x1af435f82590b0e 0x1df45698b27016a 0x384675878714ea) (w 0xaa41f1843701c6 0x5ac5328399128e 0x65c036808d0d12 0x2427984fb09fe))) (q (q (w 0x1b60868261065a 0x1cbc157812d0391 0x33c444987ab14c2 0x304059846b043a) (w 0x13cc27d84ff015e 0xa045fa408d8efa 0x29f202dc19700b6 0x16c59f8d790c86)) (q (w 0x13c40368c99015e 0xcb408682610012 0x1b606d8db28013 0x3e43808d1d07e1) (w 0x2b4c52c874f016a 0x1e1c3c4878b14ea 0x10dc0608277071a 0x26c207cc403032e)))) (q (q (q (w 0x10a44d28997171e 0x8246c481dd03ca 0x10dc33280f90082 0x1e3c3eb878b0e9e) (w 0x3e60cb8277071a 0x344c1f8863b1971 0x3ac1b0416b816a 0x3ae3c787d7032e)) (q (w 0x1a5413b838d1af2 0x1c59f805b032e 0x1e15a8db3015e 0x156c02f86170489) (w 0x1e1c060808d002a 0x1c8467487890eb6 0x1f5c091827f0f16 0x17e0cb83890f1e))) (q (q (w 0x4fc02d8b19128d 0x32c409185f300be 0x32ec05a878914b2 0x1a243c38ad30d7a) (w 0x1f5c0cf878b0e42 0x17e0cb83890f1e 0x26944cb8307046d 0x1c1421e812391be)) (q (w 0x1cb42ad80f914c2 0x2cc096808d0e56 0x33a465d80b50182 0x1f5c0cf878b0e42) (w 0x1af412c83230f1e 0x2c9c0e3868915a6 0xaa459e822514ea 0x1e1c3be805f128e))))) (q (q (q (q (w 0x224a02fc1970712 0x25c02d80430246 0x414396872f0e0a 0x89402f80e1025a) (w 0x2c9c59e832304b2 0x29d44a382a90c02 0x1af465d80b50efa 0x33a4344878715a6)) (q (w 0x1f5c0cf878b0e42 0x29940cb83890f1e 0x3aa003c00712ca 0x13fc02fccf9012e) (w 0x240cb8007017a 0x1e196810d04c2 0x260cb8bed119d 0x13fc05e819700bd))) (q (q (w 0x4341ab800900bf 0x19d2004c261000e 0x22bc1b280471556 0x29f4178865506ae) (w 0x19541c4878b0e42 0x224c060809681f3 0x1cb43978a610e0a 0x71c112812d0e56)) (q (w 0x38459e832304b2 0x22d41548601164e 0x231435e819f01f2 0x1df456987d71976) (w 0xe243c3878f14ea 0xcfc4b28689032e 0x20e445d88c10f5e 0x3e602f809786ae)))) (q (q (q (w 0x98408680070012 0x17545ef4007800a 0x48e33e824c8013 0x4fe02385ab0421) (w 0x1ba0e4cd9f059d 0x76c445406f800e 0x76e455835318a6 0xf04568801b111d)) (q (w 0xbc402e888e8037 0xf0444381db0036 0x407388ab09fa 0x39c03787290037) (w 0x76e0008889000e 0x5aa0c2c0c10309 0x32ea0b5c28104e6 0x5aa0f0c983158e))) (q (q (w 0x1e4437a8aef030a 0x1f443ed8a7515a6 0x16ec0d14205832e 0x17e465383268413) (w 0x94c1598d8b114a 0xe1c3ac888f0be2 0x17444c86bd03da 0x2b4c3c884c50fae)) (q (w 0x20944108823046e 0xc1c354889f1036 0x48c41a81db1136 0x1bc07387290002) (w 0x19f435b838308ce 0x946d6406f89fa 0x1c037800c83b7 0x1e35b838308ce)))))) (q (q (q (w 0x6440a5823d0715 0xcec19e888b110e 0xad416582c7015e 0x314c41286ed0f22) (w 0x16e43d4406f89fa 0x2cf408d858704ae 0x2f8c23b863f0756 0x362441084c50efa)) (q (w 0x1af429988230fae 0x314c40d8ad30cfa 0x1bc4b28c1709fa 0x1744478aff015e) (w 0x206c11b8ad31132 0x20d444a8c53113e 0xe0c23380e70002 0x93427e80070d6e))) (w 0x5d8cfa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(1,9371954901325375021183),(2,1835104),(3,8264713355506573910052),(4,3791295484243229327861710073166652096009961492),(5,2150098839976533167854894152990724),(6,2064508),(8,1139548159443689645),(10,4169401060404110819345),(13,23204148725481558822482277131654725585285050343448),(15,66498742336049359281422377),(20,459406197741830160),(25,130682553527254769333944541379124088930310),(26,14499618272979467206722),(27,9224218816401341014189),(28,3514653),(31,95044101595965339310260406950184999366977493418573830),(34,1531274456545533971),(36,1878068670753316884),(37,3088737),(38,1072079650509884784176798081030),(39,1416251144852300601199129109972548054522462214),(40,75264524615074624495222936),(41,900821091886612632),(42,983017480915911197967628943364),(43,124826276897702070326845493),(44,89464679944441726964629529),(45,3578961106817098350609),(46,5050874644064131781579523935084609),(47,4685909890619687542809),(49,544757697216952384430357291049),(54,7822266266799280717976),(56,1711436583582261277),(57,77077322999097679409889352),(58,96725650673923516201844767),(59,74960337553071181341818908),(60,14942214005766452543494),(62,8377244298097395597152883340402729),(66,2398315445104255729684),(67,5172611207969905655086658834776198),(70,2531868974605851058313210846498004271261287422556081659910),(72,1078501957404632201692855337859261039169570615873510430309131256643588),(75,42041886154685317175639657648648060953),(76,124826276897700969405931573),(78,101166412513425),(79,7969898772232433631384),(80,1076457628526428294),(82,124830667713696068486488117),(85,1121506819476496433),(90,25636626511),(95,10330505473189352775685),(98,119997251088368065554128902),(101,846776247090651289),(102,435612938825829275540284432597376827564038),(110,64079857652130375701569671),(114,1277980),(115,9371954912322101698613),(116,1252030385236402194),(117,6510967948862010402082916216766480),(120,77077655090088882575163550),(121,117658348617879),(124,5132066180991860006791950396563481),(126,151102985252886795056965713345359145844742),(128,1585320401322631191),(131,226507784929372),(132,1531340431739609141),(133,210015244501051),(134,139653010685976),(138,50583239565331),(142,7969822186296669536391),(144,594281041407443764039315194025),(145,4686035998007666155545),(146,85837127659277656353087508),(147,76472638611309125105328268),(148,57828314142947229433182057222967091220),(149,563016480385048635),(151,92366560567345),(152,292764215905878036),(154,230905025667117),(159,89464975092337560468619289),(160,16711950551),(163,8301940138067320078360),(166,10404346509172259651611),(168,567611759361705387738036231617834309959684),(169,56826376431345803499569292),(173,69827176636510),(178,76776124719558513741570246),(181,4259864304157792973972842728569593447781023748),(182,77076917049169904617586839),(183,136903694925926),(184,122610177753243),(186,74356907868128918665347224),(187,292763115857453076),(189,15237560105068705497138),(191,131653070966142101514215077502104904292565971949379816339510861844),(193,10330613560679854186504),(194,10330559509787811454981),(195,10330361344806667583505),(198,119686534126683053747314694),(199,1139510222869733529),(202,1720444884832100455),(205,1947304454500553425822304321011718),(207,12987079838376621940768),(209,1409068),(211,51344007512722741726054617409961271302),(220,1008911880453062808),(223,139104396026044),(226,563017031751573589),(228,846777897163399192),(229,540417582215828345356596821566431277760518),(231,4686035991409253941277),(233,28992020584),(237,23576045938027306615455760),(240,4685909876325365309465),(243,436943663156496602784690224940746396762132),(247,10847144907794660253730),(248,1139541008322527260),(249,57430765657765662059315344),(251,4237311743859676034839742205266676305816174598),(252,1121523314097307816),(253,117661972979867),(258,58654761420215136384317893980937461766),(260,102816686710828),(261,4464580466589988864036),(266,11806690909880488304664),(267,1085462629294850184),(269,101166882300039),(270,1121499673590669460),(276,1139513522344337577),(277,16980418733),(278,619042866131027395395489865862),(279,16040427691),(285,3137657),(288,309519165554800374005033672729),(289,9408852908468738850976),(292,8707786544080223551645),(294,4612235510913945837593),(295,16980418672),(301,137455463710854),(304,9371954912322102132863),(305,23689961504),(307,8120705072),(311,11806425149668885504025),(316,54405499188271749445918728),(318,136341589532679),(322,101167352160404),(324,519972560624358351501683926580834131378182),(325,1085464828318040198),(326,140204444491977),(327,945862963924879538129466015802),(328,7121258459103539544200),(330,1121520014555685017),(332,9408965512754080579751),(333,1148557009375518910),(334,1107986675685277831),(344,84627943648315082530856985),(348,619044377214654560521313239220),(350,68010047216041584393093256),(353,1139548159443697837),(361,139100771557460),(364,170436516528135),(367,855785096552431766),(371,9372067517708566831302),(385,14610226646838981910546),(390,1139548158973976733),(395,9187564039927376715936),(398,1139536611886137388),(399,2576128492272047016320048250077190),(402,1148553161084854494),(407,1139515171880214682),(408,132506520829996),(409,8744815141316914987162),(416,4685981958109330366505),(419,136901480062997),(431,990910679707459732),(434,84633994675830989344940040),(436,427441510614278955070829866640233979936786),(438,1139511323186798761),(455,139102986403898),(456,72544035642991800484323369),(457,8523395679382683590806),(459,77078097811945552831226054),(460,67),(465,1613958),(466,199),(467,1728646),(471,14499438109751106387972),(473,1053968221517553861),(474,139100771778741),(475,125358017413317),(476,125358554316997),(478,21878079559),(479,99143945030515191230005256),(481,14362935495),(482,15436677319),(483,16711876807),(485,99136086609449551411879961),(487,102766480040018832974905429),(490,172879394713975057553417917618655452135430),(492,846777347407683732),(497,29318849468126955990859796),(505,9076622342513851834518),(507,5172640920948847739931797361426613),(509,1925254),(511,128657491853447),(514,1531270608053706772),(518,980472087565787576298069237766),(520,995414278663643334),(527,8707854109071897624645),(528,1387141124380139545),(530,10330361346456203501573),(533,1080978823225868432),(534,108203546882503969046519846),(535,1144037465621479582),(536,1121500773102297238),(538,3539065),(539,30238717452295),(546,12396716473473078755344),(548,8892344075504718553248),(553,1008921229187940496),(554,1576312652513886238),(558,1769964137217679378),(562,9372053980518251159687),(566,9408852907919050186912),(572,3375225),(577,1121522214719889577),(585,77078245480487479651541207),(586,66526963572765),(587,77078208586990535065616582),(588,999917878962077846),(591,563017031751630940),(600,4685981958109330366512),(613,139103590375597),(616,614085967448973804700899147924),(622,65289853292827638014066824),(623,1926992330709070757955680296026116),(624,124834135071054884078067732),(627,1148553159742546110),(628,1013405584475791494),(636,6896256978444235106676896467910662),(646,68916889258322026468835528),(652,1013427027905683616),(667,1576329145188302878),(674,1008928926708973726),(675,1080995317913796782),(677,871570240589225271613538598944),(679,1062213006639173833948003729440),(681,139100436144182),(684,12987016787982039982112),(692,255045572327589054522597621764),(693,1878047778421514265),(695,15237582618667923202089),(697,132506520682669),(712,15973802119),(714,9408947495606859382950),(734,124826092376219787239112746),(736,136904298537113),(739,208915598811243),(740,208915598762029),(741,1711436585461579853),(745,277331515939624790701357154348),(750,129207985799341),(756,1148557008570163405),(768,170428262178838),(773,1148547113099649225),(775,1139532766214004890),(786,34156213156227836360917024),(789,1139536611080765480),(798,9187518997882446725288),(819,210021687222331),(822,4612231007312170688537),(844,1148553160883396823),(861,169337273360404),(872,140203706269886),(873,1148522920622030982),(874,14351864145614343290884),(875,572008833682432038),(877,1139548159779242141),(878,1825580282690812405835944039596036),(879,1736788),(880,14794586003383372529668),(881,14794766178158820032578),(882,14610172612439680614406),(883,15089733908562725355524),(884,15089787958356128956422),(887,14351918195407746891782),(888,1139539913710731452),(889,208915598639155),(890,3547417),(895,129660245848911147956273160),(896,14462598659850004201478),(897,1121518367436087494),(898,14794640053176776130566),(899,1878068121400131634),(900,7969961829224420925593),(901,3481959),(902,3481969),(907,314470926228360653877146984489),(909,3023169),(912,3449113),(913,544997681681211424),(914,15053020595190753755202),(915,77078356066362034874646680),(916,1474612),(920,3416349),(923,7822266263500544508056),(924,279800141245680150874348093465),(925,119988322805682997972582406),(926,29319587364910404303265800),(927,3350817),(930,193520556695584),(931,3252519),(935,3449129),(936,1531274456545517588),(937,3547433),(938,3219755),(939,17614096474918247351157474233877225490),(940,175928370536479),(942,3121433),(943,89464311009554755215458312),(944,15839568006),(945,3416373),(947,8302025743848334500000),(948,968391031162069145),(949,140202431144114),(951,1085497267669541040),(954,4686022494354267283497),(957,3547447),(958,3383611),(961,3547451),(962,118788399055730830863286276),(968,3547457),(969,1139543212245614718),(971,3219805),(972,3252551),(973,7121222428107295891592),(975,7969952807730373927046),(976,3449161),(977,3514697),(979,130857387614409),(981,14610298737421724516418),(982,9408852908468738793632),(983,1139514621720625180),(984,869298094323605652),(987,9408960997608910413984),(989,4612235508165166907412),(992,228),(998,1884262),(1002,11843278096073809510408),(1003,3514721),(1004,214),(1006,136903694811335),(1007,127006882062505),(1008,66498742336053757865033852),(1012,95668115996806),(1013,990909030103941254),(1014,1396172513293557801),(1017,170427993727014),(1018,170427993726998),(1022,1112493574183149722),(1023,14647012061241271173124),(1024,66524413337620),(1025,1148520721598988442),(1026,67103352950441143750934551),(1027,8302034752697527656605),(1031,382836208453230614),(1036,1697253593662491852804),(1038,139104999809212),(1039,933445177628067898627167993862),(1043,3137845),(1044,8707705472689861009553),(1053,175926222889001),(1063,13577880128860883583024),(1066,1085497267669303441),(1068,20771479616322655426023469252228661254),(1069,5132016670342313305401236894490772),(1072,554626153516774707917492453380),(1074,111225861386506744732852297),(1096,6287740115727599337909132443385860),(1099,1245208),(1102,954846687443263509),(1104,136905708019895),(1110,8117414157133614899221),(1129,139102986404027),(1136,8634089657919538003996),(1139,16711606441),(1148,1878051627853062164),(1157,1121531562246447257),(1171,9408947465916891193494),(1174,1387138925356941332),(1183,9335178527112722604205),(1187,1490998),(1199,1126035161202991282),(1202,1523770),(1205,837765198806908986),(1211,544759510679549847462653173900),(1212,20804198407),(1215,1572928),(1217,1396148323769114649),(1226,139104126631980),(1228,136904298659993),(1229,1121531562246709432),(1230,1130524467246309524),(1231,1396148323769245737),(1233,139102986395805),(1239,1582191373794258791633498526580740),(1241,2251510887994791519974630409420804),(1243,1966192),(1245,2031736),(1247,135255433986087),(1249,2080894),(1261,954858789118541908),(1265,139104395673658),(1284,6789090952340601839637),(1290,2576175535806301333335538858893353),(1304,175929444278317),(1305,1080990369707925609),(1306,8449599696438547857609),(1307,108210298332288151586267177),(1308,1013405584475758726),(1309,1026913077574344741),(1310,66524010659860),(1311,227052842532886),(1312,1387155418434150429),(1313,563016480854868027),(1314,563017031751663720),(1315,1085498367180873873),(1316,37782068178780597851987990),(1317,3449141),(1318,1876077),(1319,1139548160517742805),(1320,2150158270771006118228631549427716),(1321,103366241173525),(1322,864796144299327633),(1323,16980517093),(1324,3416405),(1325,77076068507949713904205980),(1326,169328482099220),(1327,17114579163),(1328,14647012050793696116740),(1330,136901815623861),(1331,16711606453),(1332,1080995317913796799),(1334,25300574240),(1336,1387155418165714973),(1337,1638472),(1338,3383607),(1339,292764215905927200),(1340,34155733455309678701781017),(1341,3383655),(1342,136905707921577),(1343,1720444884228038750),(1344,8892344075504718184593),(1347,136903493345433),(1348,3416445),(1349,3121473),(1351,1445702213187289113),(1353,11807001704440640577568),(1354,1720444884228038715),(1355,169328750534676),(1356,3514709),(1357,6789194545579406074001),(1358,17114800312),(1359,16175112365),(1360,1085493417700032556),(1362,1387137825644060713),(1366,959370086871089309),(1367,1860053722890649650),(1369,1711436586065502237),(1370,563000536660877337),(1371,2793753),(1372,1955580069388444925960),(1373,72846599242925462586622112),(1375,3547445),(1376,206716307038249),(1377,12544222866021097381913),(1378,972895729294401689),(1380,136905708200149),(1381,3449209),(1383,628941247846624910751009652919),(1384,103366442541237),(1385,3383679),(1386,12986944728738130567197),(1389,136903694672041),(1391,1139513522344337561),(1393,139104060530876),(1394,9076770979996407218326),(1396,1139548160852983981),(1398,1445708813008863264),(1399,1441205211434975257),(1401,9408965510005369086167),(1402,140204713017532),(1403,1139527815324213374),(1404,8302007727800892956829),(1405,16711999704),(1406,135802035544212),(1407,136901480063124),(1408,3578961113415845879828),(1409,262472306053458110236139733022),(1410,2150158270771006118235229424582662),(1411,2547993),(1412,136903627808952),(1413,122610177507483),(1414,31434100668023791245508616),(1416,136903694655657),(1417,136903694655641),(1418,136903694672053),(1419,572017630178074672),(1421,1130524467044843668),(1422,1878069770600488980),(1423,206716307120231),(1424,89464347821972611783745544),(1425,1085498366040219817),(1426,1139534413400612990),(1427,170428262178854),(1428,206716306792489),(1429,869294245227577480),(1430,3219739),(1432,140204444131497),(1434,210015244501043),(1435,15369674953),(1437,3137917),(1438,1414200105942532138),(1439,1376296),(1440,2629941),(1441,208915598639163),(1442,405353655156563991),(1443,111225344864155832655675433),(1444,127008023060646),(1446,5172633493308537641615927313563680),(1447,9408839395470833500310),(1448,140204713017564),(1452,130857387352233),(1453,9408852905719020109974),(1454,1139511872942653613),(1455,139100301926452),(1456,1040442027123482777),(1457,139104999809221),(1459,17114800344),(1461,1148555359034204350),(1462,139653010940059),(1463,208915733127276),(1464,1107994371125469286),(1465,1148522920890466438),(1467,169328750534692),(1469,21476155457),(1471,1139548159443738805),(1472,140203907670214),(1473,1387155418031357977),(1474,9335174021313602289812),(1476,609136019610519935533660307606),(1477,25569009712),(1478,1396172513025081385),(1480,9187446923244502040729),(1482,1387141124380270633),(1483,2629913),(1484,3514649),(1485,15238118617397156896890),(1486,767547912445632570012693823492),(1487,8707786544080424902813),(1488,16980598910),(1491,7932955738440927092889),(1492,105793553434647972016275476),(1493,1121520014622908569),(1494,1121531562246463641),(1495,10330505466592283009044),(1496,136905708282057),(1497,138005421236425),(1498,84628386370159656615223316),(1501,1148555359906701527),(1502,175926222757913),(1503,12987016787981905764384),(1504,2695489),(1505,31434469602905265302405128),(1509,1531277205727518740),(1511,74357461157846844609806505),(1514,7859159753297432559773),(1515,2398315440155648008200),(1516,136904298913976),(1517,1582191373794443236556237485244420),(1518,169328482099236),(1520,136904298799288),(1521,12544348973407935283220),(1522,959372835784401053),(1525,116011094679700),(1526,8120705056),(1527,72845935074565467380719792),(1529,16711876823),(1531,2398292919958219440136),(1532,102816485318804),(1534,1148553160010981566),(1535,1711436584387567645),(1536,544988886930464797),(1537,136904701575352),(1538,3394583760614417907732),(1542,1837537923575791646),(1543,3088753),(1544,69822882502625414641688729),(1545,1396146124410462255),(1546,66497856833785376866992273),(1547,210015244755038),(1551,8191327264457341984921),(1553,102767587029306436452261908),(1555,66526023950356),(1556,68727665008732),(1557,69827377963100),(1558,1148553161084821670),(1560,1878069770264944708),(1561,1697925785170124868),(1562,15369666760),(1563,900812293511520361),(1565,16712130662),(1567,1396172513025105961),(1568,65289927187904618030112916),(1570,1148550411634475184),(1571,132507057365127),(1572,102768029805238195992567828),(1574,936859236700323909),(1577,208915733127260),(1578,13577880060690558484528),(1579,1148553160682168510),(1580,132506990280815),(1581,8191322758108935512214),(1582,1071983719337214118),(1583,972886381230612575),(1585,131957234630768),(1586,855784546460819582),(1588,1148519072331473055),(1589,1062975420973654229),(1590,436900846270685209),(1591,1878051627853185044),(1592,75263602232841539813818520),(1593,136904701649111),(1594,3137851),(1595,1387155418434150425),(1596,8052879209406021828303816793202694),(1598,186922681524244),(1599,9408852908468806017184),(1600,16711876710),(1601,16711868617),(1602,27038940035551093305113510616247447296829231792132),(1603,12544200348022356475909),(1604,139104798605500),(1606,572025879401078816),(1607,292763116193030185),(1608,1008892082800304153),(1609,1387155418031472665),(1610,402940850404171992543989549803229946257416),(1614,16711606324),(1616,122609909039255),(1617,2398315445104255696916),(1618,2398315447851960950793),(1620,153933305774087),(1621,227057338966066),(1622,1026915284315185189),(1624,1720444884227678255),(1627,3136239258945552908313),(1629,1720444883153936415),(1630,210015244730447),(1632,1720444884831445023),(1633,462798143642137751395727896168924090253316),(1634,12987070831177568067609),(1635,292751569643028488),(1636,1531276106215890964),(1637,10330604558978157584404),(1638,1441187618107891729),(1639,1441187617638129681),(1640,1139548160853319900),(1641,9335178527112722612397),(1642,175926222905385),(1643,175926222774297),(1645,175929444278313),(1646,238051851247657),(1647,175932330221633),(1648,66528037314601),(1649,139104127590512),(1650,4686035998008270135321),(1651,16980484208),(1652,153933775577095),(1653,175928370536473),(1654,66526963572761),(1656,1860086709849972795),(1658,119997251088368065889599494),(1659,10920940892388331929605),(1664,10920940892388331905032),(1666,2629753),(1667,66524815925289),(1668,1135039612617457708),(1669,1010261835289819438783794733076),(1671,517249969199395741771411336494911381028870),(1672,136904701305001),(1673,6287740115727451741438544630120452),(1674,419240837358325359305714266051415610802180),(1675,425883413369146834369548369936),(1676,3791507817615253956627998588333557120564887568),(1678,186923151433795),(1680,14020088513050473832525),(1681,8264992624863697272860),(1682,8855288435223476666396),(1683,594245072691046850945888796688),(1684,119997251088368065554096134),(1688,945870819507426018180575993876),(1689,777511577077821967731574161436),(1690,71330534472372498725060624),(1692,140204444418232),(1693,4685981958109330333737),(1694,386269332112014665571836854288),(1698,1950094376470749225),(1699,980563363679120083354257047618),(1702,118780098020886115820675078),(1703,9187446939738518765720),(1704,12987070831177568526368),(1705,106390084249006641368277017),(1706,77077323008161509486805144),(1707,1121517267924459668),(1708,27649384480),(1709,1148555360108077215),(1710,9408668240540568248489),(1713,959366238379024541),(1714,1148557008569860269),(1715,115461640136146265840803923),(1716,84628386370172851560062996),(1717,28682973272333631131866567129660690736785626628102),(1718,17114816570),(1721,990910679573217414),(1722,8486367059600433004593),(1723,963875884917202993),(1724,139104999669853),(1726,1720444884832018479),(1727,1711437685778685997),(1728,12148170806),(1730,9076626847213796245663),(1731,208922578247805),(1734,196),(1735,12148170810),(1736,15369568341),(1737,563003285439946777),(1738,16712130686),(1740,1139548159443689653),(1741,1121532109049372820),(1744,99516339626068),(1745,16711876734),(1746,2029313002487754702856),(1748,154485075099670),(1749,572024230267854880),(1751,117110539198621),(1753,103366643851412),(1754,74357424408490929508909206),(1755,1531339877957410836),(1756,1531274456545304595),(1757,12544200348022960726041),(1758,9335083946572678275229),(1759,534850549461091679044652662928),(1760,1878069770264682516),(1761,136904701288617),(1763,115461271246279345634754612),(1764,8855446054062535483441),(1765,8855247895676850700337),(1768,8377244298097395597152884615471157),(1770,176475307679764),(1771,72543814273084859612110960),(1772,136904298930375),(1773,136904298897534),(1774,572025879401078832),(1775,846777347407757481),(1777,4686036004053637767209),(1779,1396172513025007638),(1780,11806353092075116109849),(1785,1062975420369567944),(1786,14124629646585805067005501169647878150),(1787,982944340424155119391864954886),(1789,1139511323186667673),(1790,869298094323679385),(1792,1441214010481254465),(1793,71335257280268613717442733),(1794,1441214007527866385),(1795,9076640358562769715350),(1796,139104127467564),(1801,1067479014090604588),(1802,139104127590444),(1803,42207532678108844387468964806379626630),(1804,1135026411431460960),(1805,1085493419310841900),(1806,229263543361661),(1807,8486276949120951590949),(1809,9224480051020600803506),(1812,1148557007495995549),(1813,1139548160047554717),(1814,279800141245680150874616569881),(1815,8892362091001128157228),(1816,136904567349460),(1817,16711852216),(1818,104465954168967),(1819,68010268698602295073677446),(1820,1108004270019068039),(1821,1080973869852729385),(1822,1148553159004086455),(1824,128658230165717),(1825,1148555909394112725),(1827,8302034750498034753696),(1828,1080989268317249641),(1829,9408947465916823945366),(1830,1148553160681996466),(1831,3434420939639644749682442562602438121987555332),(1832,1148557009711120606),(1833,9408852910117938725015),(1836,1148557009711120574),(1837,1139511323186634780),(1839,175929444278319),(1840,77078245480485830384099543),(1841,42208120937321059761590064915854639254),(1842,524947030216845904905967476884),(1855,85770027933761),(1865,207268411613249),(1867,1441187617906696224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1186035 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4037cc2b1151 0x17427e83830d6e 0x81c0758aee80bb 0x48c02e411b80b6) (w 0xc1c00d888880bb 0xe0c35b800108ce 0x4037805d0d42 0x48c27e86b70706)) (q (w 0xe0c23380e70e52 0x1f5c3a2401b8d6e 0xcf402f88d080bb 0xed416388ab00df) (w 0xe0c35b8001056a 0x1adc08641238036 0x53c0dc410d8706 0x16c07584f1003e))) (q (q (w 0x299457f80af19d6 0xe0c35b800108ce 0x35e42ab41918036 0xe943ec84a10a62) (w 0x10dc10280df001a 0x2bc4a3839907c6 0xb3c323864b0c9a 0x25940cb801b058e)) (q (w 0x6e6091810d0322 0x38410181cb0605 0x1804593891b0646 0x25740b583530552) (w 0x29d434489bd11a2 0x32ec3c5874f0efa 0x25c675878715a6 0x33a40c2819f012f)))) (q (q (q (w 0x1e2c3c787210fae 0x17c0c881b919d6 0x6c003810d032e 0x29f2091c12312ca) (w 0x222444f81918caa 0x6e407c800c8373 0x48c1c186b70002 0x29f459f40f98036)) (q (w 0x3e416386470373 0x7423b40f98246 0x29d45698a5902d6 0x414577871d0e3e) (w 0x16c0cb811b01d6 0x3ae00d800c80b7 0x48e07c82f1128d 0x4141cd8c6f0e3d))) (q (q (w 0x65c21b811b00b6 0x16c34a8d7880b7 0xad416680af0246 0x46e075810d000e) (w 0x2bbc41d828302fd 0x2c9c10081048247 0x1e1c3c58a750e42 0x16c278801f0246)) (q (w 0x423380af128e 0x6c00383830d6e 0x3ac0cb82f1060e 0x43407c811b12ca) (w 0x2e640c28090803f 0x1b5c6d2877901c2 0x7fc1408283164e 0x10dc577883b040e))))) (q (q (q (q (w 0x7c166864b128e 0x3ac08d8965000e 0x65c07c830705e2 0x1cb41b4405b821a) (w 0x29ca048c6e101fa 0x26944d883d30f4e 0x232075c39d0736 0x2442ad846b02f6)) (q (w 0x8042f8810501d6 0x67c07081df0406 0x2e3465e86bd030a 0x1f5c300899f164e) (w 0x1df456987210f42 0x1e1c3c5878f14ea 0x251c21b81e100b6 0x17c00f82cd053e))) (q (q (w 0x1c08d89650d12 0x4340cb80f905e2 0x16e19f806e803f 0x16c4b2805f012d) (w 0x1f5c6748185033e 0x33ac3c5878f0e42 0xbc400d8007003e 0x2cfc086819701f2)) (q (w 0x33b44dd80f9060e 0x119c1304007821a 0x1400386b70706 0x6e0c98700800f) (w 0x10c200fc661179d 0x1aa202dc0df1712 0xe842c2405f89ee 0x12bc60f406f873a)))) (q (q (q (w 0x1de1a98076811b 0x1fa2048c2951445 0x36142c7826b013a 0x19840fa846505c2) (w 0x1ab2048c2b30122 0xa8c02740978a3e 0x2765458ab2809f 0x3ae1588b9704dd)) (q (w 0x54207cc189039d 0x3fa07eca890b8e 0xeb407e410d8eba 0x2ad428280c30ad6) (w 0x46e0ae80cc81fb 0x1f34091cd3b128d 0x141427b8b0282a3 0x1af435480e30bf2))) (q (q (w 0x2b4c2b78a891bce 0x19f43c3878914ea 0x379c07b87ba82d7 0x1164354881b14ea) (w 0x11542b7417b89ee 0x162c2d183bc82ff 0x20bc3bd870b146e 0x16c42d986bd1066)) (q (w 0x2dbc3548505160a 0x1f3c0bd817f1036 0x333c0c086e90f3a 0x15240b58cd50712) (w 0x5ae0f2867d000e 0xe2466a8ccf1c9d 0x2e0c15281d503ce 0x5ee0d381771926)))))) (q (q (q (q (q (w 0x2a2452e846b0d51 0x654419882b157e 0x743ff403f807e 0x89c1528c9282ff) (w 0x20942b385bd157e 0x9fc68780351036 0x216414387010eaa 0x348427b82750302)) (q (w 0x69e63c8c92833f 0xa0c1c38b17151d 0x11c10741cf8bea 0x17142b887c083c3) (w 0xe1c3c48a8916de 0xb9a0f3cb3f0506 0xbc439441ed9bb2 0x8064bc884883ff))) (q (q (w 0x7be19081c703dd 0x26da101c619070d 0x213c2c741e783ce 0x79c00642058ae2) (w 0x1c843a78c9483cf 0x87e0c0840c8423 0x195c5338bad1119 0x89e2638b12844b)) (q (w 0x18f211bc15f0335 0x9165d8823d8282 0x1c0a08227113d 0x43455942278e52) (w 0x1e2a086c189017a 0x26940b542118422 0x28044ee895110ce 0x9860a089fe82d7)))) (q (q (q (w 0x3274003814102d5 0x2fbc18b416b844e 0xe1c1c4826d02f2 0xc5a113c44d0986) (w 0xe2411381790a22 0x130c1e380508503 0x1c533824480a3 0x19ca122c7290ca6)) (q (w 0x9140b542958622 0x195c5d6416b967e 0xb260038897048b 0x26942638a151901) (w 0xb3e44f89dd12a2 0x1c0a080070592 0xc0e6e887648593 0x5ea164c2c902d5))) (q (q (w 0xc9e0618a1710de 0x30c309886702f5 0x5dc54f891482f7 0x30c309832702f6) (w 0x26c42d1827882f7 0x27740bd4279808e 0x1c0a082bb04f2 0x27340bb8aa082f7)) (q (w 0x87a0bdc17b0186 0x324c65483ad0ffe 0x1bd42b5838919aa 0x20cc4158791157e) (w 0xf0c2c685f10d7a 0x5ec32980c30cfa 0x27720bdc0070282 0x5044d242798282))))) (q (q (q (q (w 0x5ee003827902f6 0xb240bd81411391 0x5ae0b581e7000e 0x44c1dc8411062d) (w 0x130c5f083df07ca 0x97c51c417b889a 0x13c431a862d062e 0x11345b78c530b8a)) (q (w 0x5ee1e3817a84bf 0x20942718791044d 0x44c12f83170ac6 0x1441e383e50056) (w 0x5ac22684c317c2 0x3459f800703ce 0x38645f98a068227 0x34220b5c6650a92))) (q (q (w 0x89400341e783a2 0x247c69d8936844b 0x266418482279272 0x9e629189a284bf) (w 0x97c329890b0e51 0x8961128007112e 0x229c4478d3b1149 0x6ac60a8dbe84bf)) (q (w 0x31c464852306b2 0x1fd452e80df015e 0x1e244898a750ec6 0xa841c38c8f0f0e) (w 0x914263828312aa 0x2bea164c8a31432 0x5dc47e41ed83da 0x9e445a80c70996)))) (q (q (q (w 0x21244ab804f12ca 0xc5e00385491296 0x259434487170d79 0x323c41989150996) (w 0xc5c1508d3b1a8a 0x148c1ac86b4862f 0x265448b88cd064f 0x1d8c52e8aa5018e)) (q (w 0x28841508c3f0ee6 0x91418bc31712b2 0x89416481ed112e 0x89600381130d6e) (w 0x44c164ca570f81 0x2e5c5de4225844a 0x9e439b432d8562 0x232a19dc33f056a))) (q (q (w 0xcb41b0c8cd0682 0xda61ab833f12ca 0x1abc67180eb01c9 0x1f321b5c69504f2) (w 0x1ad467182830962 0x259419683610a46 0x1adc0f6836906d6 0x34ec5338948865b)) (q (w 0x7b419689cf13a2 0x1ca4196c6b714ae 0x89400381130f82 0x1f840bc8cb686d3) (w 0x148c4d18359071e 0x1ce40758cad1192 0x3d435084671432 0x1e2c137891686d7))))))) (q (q (q (q (q (q (w 0xac45eb872103a2 0x38b4458426f808e 0x9e4265826f119a 0xd8429187e084df) (w 0xa8c55c81790312 0xdac0f6826f12ca 0x3d435086b708ce 0xda416480470186)) (q (w 0x29cc11280070226 0x89619f893483db 0x285c1228d3b12a9 0x212122c8a31432) (w 0x912042c1d1018e 0x1c0f684c315f6 0x9140bd8050848b 0x1c0f684c308ce))) (q (q (w 0xc2418b822682f7 0x295c32b800704be 0x2bec0bd8bb117c2 0x44c00381ed0986) (w 0x894036872882f7 0xd0450c406d84f2 0x1c2618afb142e 0x144233806d12ca)) (q (w 0x1c0f6817b01ea 0x73c50b406d8226 0x2bec07a80511432 0x1b40bd81ed0986) (w 0x544671406d800e 0xe444b241cf8d5e 0x195c18881cf067e 0x2ec46418bb317c2)))) (q (q (q (w 0x5ec07a805100da 0xe0c0f684c315f6 0x14659f80070226 0x3812036cdd51461) (w 0x44e3ff8d15043e 0x6a0bdc2a11925 0x130c56d401b8302 0xe1c0cf8388839f)) (q (w 0x20ac3c88a891b82 0x19f42fa81951066 0x209c63b419f8186 0x67e33e819f032a) (w 0xa020f6c30314b9 0x89652588c50f16 0x1c02885c1112d 0x9161ab86da844f))) (q (q (w 0x1f0212fc4c315f5 0x120a137c3c91b22 0xa06394830717c2 0xb2602887c1000e) (w 0x25e403789dd0235 0xe2452e8bdd0fea 0x1e4455f877b0e16 0x19f40ca8833105e)) (q (w 0x26940cf406f8bea 0xc0e503886713ba 0x252c4248945033d 0x209c52e419f92ba) (w 0x226218bc67d032a 0xe1a0e7c1cf1756 0x65441987910156 0x223c4a4895d0cfa))))) (q (q (q (q (w 0x187c5b740ab839e 0x15c3c3881b070e 0x2ac006867d00de 0x1c02882c917b2) (w 0x9bc0038bd91406 0x223c33e803e80df 0x22ac41a88951136 0x1bc18782fb114e)) (q (w 0x1440fe80070a92 0xc0c501403f8592 0x32037c03f0592 0xb24061819f062e) (w 0x14400384ad15b6 0x115c04c87648157 0x256433e81ed14ba 0x12b456d80ab1452))) (q (q (w 0xfc061806f0caa 0xfe1648051000e 0x221c445889d00d9 0x13c4b282790996) (w 0x229c41a889b111e 0x2542036c54908ce 0x1c02888e70282 0x280c09a890e80df)) (q (w 0x8ac0378a5d1496 0x239c2e0806d0186 0x1f04003803f0282 0xf4a01fc2c900a2) (w 0x1fcc35e84690b06 0x2b4c04c80570f46 0x1d943b68ca514ea 0x19f455a8a5d101e)))) (q (q (q (w 0x15e50382a10186 0x3e452e82251391 0x227c03780570186 0xfc0a080510b82) (w 0x50450382c9000e 0x1f0401f8a57000e 0x15e40d8d86807f 0x2802036c1411261)) (q (w 0xfe0038141007e 0x15ac3b987f312a1 0x164c0ee85750752 0xfc3298afb1bb2) (w 0x1f0447381410592 0xfe113800700a2 0x1464758d3b12a1 0x19a2037c03f1375))) (q (q (w 0x2b4c56586bd0c2a 0x22055c7870f16 0x17dc27c40098c72 0x2207cc6bd0d7e) (w 0x72209ac6850d0e 0x67e446888705da 0x67c17c8ad10e51 0x219c5d3884c833f)) (q (w 0xe0c04841c9906a 0x24618280070d6e 0x1de46780771275 0x20543c882031489) (w 0x202456986bd0cd2 0x2e2c6bf41cf8cd2 0x19f40e7420384fe 0x1af430d8386839f)))))) (q (q (q (q (q (w 0x20945698791044b 0x2ac70042279036 0x2ae0e782270d4e 0x44a0e7c1931c09) (w 0x17c45ac4113854a 0x19f4055806e844f 0x9be129881e8157 0x2ae00680ab136d)) (q (w 0xa1c13a80330581 0xe1c1c4863b02be 0x1e4455f86bd0d82 0x19a4404881515a6) (w 0x1c2a485f50b32 0x297408d8bdc8067 0x1e4455f87f50712 0x46e404881514ea))) (q (q (w 0x3fe0c480bd01fd 0x3dc0afc3af05ad 0xb261c48e5f0036 0x18fc089801d08e5) (w 0x2afc3c88a3d1706 0x19ac4058a59102a 0x6245f641138186 0x1afc66580f88607)) (q (w 0x3140bf82c081f3 0xb407787e8818b 0xc3e56f872881df 0xed2114c2291119) (w 0x1340e9431785f2 0x169c10741d38b4e 0x8c013883d0506 0xd8615382c08047)))) (q (q (q (w 0x169c59f40b7816e 0x232466988b086d3 0xe2e16181a286d7 0x67a1c7c52301c9) (w 0x8a418b88b3068a 0x23d4042893a833f 0xe1c3c58acb0cd2 0x74a042c03f04fe)) (q (w 0x23ec48489031082 0xd0c042891911aa 0x2120e9c03f067e 0x13c423a408595be) (w 0x23bc31f822999a6 0x372c06380c50582 0x237c46a818d15be 0xe24011828304ea))) (q (q (w 0x1d4c52c80b5070e 0x202c5698791157e 0x26ec3348809102a 0x74c34a803f010a) (w 0x2d646ba40238156 0x2d841eb89cc810b 0x3164d68a17018a 0x4c062801d0451)) (q (w 0x1e40c6874303b2 0x9d4143827f03fa 0x1e441c4817d070e 0xb04152863f058a) (w 0x1fa2009cabf018e 0x21cc1b781f51536 0xd0c01b80130392 0x1af42f8861d010a))))) (q (q (q (q (w 0x374160863b032a 0x5e418782bb018e 0x2d41c3838904da 0x1e4455f8a590f46) (w 0x2054405881315a6 0xe0c4dd86691012 0x1a5418d803f08ce 0x225c01182f9027a)) (q (w 0x9fc13340138156 0x169c477862b0047 0x85201bc03f1376 0x19ac40a822b0f22) (w 0x1e601f88a91146 0xbe46ba8c11120d 0x3044724408584da 0x1d82062c2f91466))) (q (q (w 0x86c04280c50bd6 0x16942cc82f904da 0x26ec011826701bb 0xfc1c1803700f2) (w 0x23ba009c0130156 0x2354291834519a6 0xe1c141827f115e 0x19a440a87910d2a)) (q (w 0xde003803f1376 0xb0a03cce5b0e51 0x5f634a80e50a46 0xde00980370155) (w 0x320e4cdd9078d 0x196462b41d38bc2 0x86e32e8926842b 0x3962114c65d1c95)))) (q (q (q (w 0x196c34c42c38ca2 0x3460688728861f 0x36f218bc34f1ac9 0x197471e434f8a2e) (w 0xe6634786b086df 0x18a093c345024d 0x197c730406383fa 0x4d633e81348737)) (q (w 0x521cec68f0619 0x9c40fb40158332 0xe1c04982368333 0xacc5ae41f78712) (w 0x29046e5423785de 0x9fc46d88d5046e 0x19a211bc6130506 0x2b4c40586bd0c36))) (q (q (w 0x236c3b287630d12 0x184c0558283046e 0x225c009806f04ce 0x7d45cd42378c26) (w 0xb0451187650cc2 0x24ec15180c7009e 0x27a448c868906da 0x152401f896510f6)) (q (w 0xe1c13f8237000e 0x13e30980ab0026 0x1a2435e82271b8d 0x2ac0d1836d1242) (w 0x2024569827f0c26 0x31c35d42278cd2 0x19a440a8abf044e 0x3141158084844f)))))))) (q (q (q (q (q (q (q (w 0x89c042c5990b4a 0xe1c136827f009e 0x184c05580130706 0x24ea027c897046e) (w 0x259454a80911482 0x2b4c3b18acb0cd6 0x13c3c387890f16 0x184c01f8013046e)) (q (w 0xda44dd4013912e 0xde309803f006e 0x2dc027c16309bd 0x2b4c3b183230d7e) (w 0x1e240e681d50efa 0x336c1ea82a30f0e 0x233c3448dfb1276 0x23d443d89b913d2))) (q (q (w 0x184c055803f12ca 0x4c44b80070a92 0x1e40554091806e 0x1e600988970c26) (w 0x1afc03acc7500e9 0x66c0fb86890546 0x239441e88db02c7 0xe2466d828704ea)) (q (w 0x1c2a48079070e 0x24468280370026 0x2ac009819e806f 0x22c203cc0370c26) (w 0x10b2048c3450686 0x65401986c1004e 0x2b4c05a8a7b0bea 0x35da013c6691012)))) (q (q (q (w 0x19840fa82e501da 0xe1c17c8383122a 0xe1c06e802702fa 0xdc4dd82b70706) (w 0x244003803f112e 0x2ac00980791462 0xfc4dd8d050c26 0xce03b8918804f)) (q (w 0x1de34481f70d7d 0x68c1b68921108a 0xe1c13f8275016a 0x37ec18e80c480f3) (w 0x20b456580e50cd2 0x9b413f803300f2 0x184c055803f070e 0x4c44b80070a92))) (q (q (w 0x58a019c027006e 0xe244b2887b13d2 0x23fc420807680f3 0x1dc45b4091816a) (w 0x310203bc0b51072 0x28f44b780af095e 0x5e442681f7166a 0x1c2a480790712)) (q (w 0xc8a062c0b5007e 0xa8c06eca97115a 0x148c1ac80c50d12 0x2b4c55f809100ee) (w 0x19a440488150efa 0x225c01b82f90156 0x1e41c481791462 0xcc1c3828704ea))))) (q (q (q (q (w 0x1c2a48013004e 0x1e4042803f0c26 0xe1c136828704ea 0x1524055803f0706) (w 0x225c01b8013000e 0x184c0198a31004e 0x233c6fd893a8067 0x184c055803f0cd6)) (q (w 0x3240e1804e806f 0x2ddc35f83210646 0x26e434482a3152e 0x2dc01f896510f6) (w 0xdc565866b009f 0x1df456987631596 0xcc3c387890f16 0x4e44b8013004e))) (q (q (w 0x23ea013c3050411 0x4bc013803396be 0x225c30980ab04fe 0x8ac50d4027870e) (w 0x184c055803f1232 0x29742a988fc806f 0x2ac3348815157e 0x1de06380130c26)) (q (w 0x186c35e863b1479 0xdc11d80c700ee 0x9e0138a31070e 0x1e2c565866b00dd) (w 0x4c4a34027804e 0x1de670806e806f 0xaa434481ef164d 0x2d40c68747152a)))) (q (q (q (w 0x29d43be8ad312f2 0x1dc01b806f08f2 0x9c1c48e5f12ca 0xb5a013c06f1a0a) (w 0x1e60ae8cc10c76 0x3472042c02701c9 0x28c41c540c58a16 0x1a540428523068a)) (q (w 0x341400386130156 0x242042c03f1376 0xaa4344819b00ea 0x210447e828704ea) (w 0xe1c1c4890911fe 0x8ac451407586b2 0x184c0558a311116 0x3b603b8b3e8123))) (q (q (w 0x25e4481811b11f5 0x202456980b514ea 0x32c3348b5f025f 0xdc03a809101da) (w 0x9c0728a311376 0xfc00385490026 0x58e30980850156 0x25e433d8cab0235)) (q (w 0x29d41508ad3016a 0x1e40cd417d9012 0x25e41c38389050e 0x1e656980b514ea) (w 0x9c4dd86691012 0x1c01b803f0a92 0x6346588970831b 0x4bc0b1817d19a6)))))) (q (q (q (q (q (w 0x148c334880915a6 0x3b406580371376 0x39451880750122 0x15240098027010a) (w 0x184c055803f000e 0x58e3448224825f 0x20cc3b2878301b9 0x1a240b18e5f00f2)) (q (w 0x4bc01982a112ca 0x6ac07680370196 0x148c51880750122 0x152430980ab01ca) (w 0x2140138013000e 0x63c027893a8027 0xfc45488cf11ea 0x2b4c3b18acb0cd6))) (q (q (w 0x1e1c3c4878b0efa 0x9c03b80850026 0x2aa009c6130156 0x36a407f40278c26) (w 0x119c09e87368067 0xcfc15a801301ea 0xbb400f4037804e 0x152409a80f8803f)) (q (w 0x202c52c86f5000e 0x73c4048ad3016a 0x4c33588150f22 0x205437a8ca918fa) (w 0x4c335880b14b2 0xcfc01b8a53009f 0xde0378027056a 0x1d603783030025)))) (q (q (q (w 0x251a03bca310f5d 0x1a24678407987b2 0xb2403c408592c6 0x30456980b514ea) (w 0x1e4403b83d9010a 0x1d402780af102a 0x202401b802701da 0x80403780130cd6)) (q (w 0x13c057807707b2 0x29d43c8807501da 0x1bc3358809102a 0x76a013c729004e) (w 0x13a01bc161015a 0x9c061806f0606 0x387440540138026 0x13e06b8284804f))) (q (q (w 0x2ba203ac4b91629 0x1bc36f407786aa 0x35457e899a80df 0xe0c001889700de) (w 0xe0fe88970d6e 0x19da03cc83f0f3d 0x35426080791b36 0x26ec44b806f0006)) (q (w 0x26ec18488968007 0x267452740038006 0x355c05781ec80f3 0x41a042c67d08be) (w 0x117c0428dd109e2 0x2042c6550cfa 0x17040004091898e 0x32e5a08bdc8157))))) (q (q (q (q (w 0x29744ca80af00f1 0x1e6150851b154a 0x376338864319a1 0x121a076ca4d1bb9) (w 0x1a7434f80f98766 0x50416741078c92 0x1adc1c18001150e 0xc44b806f0e52)) (q (w 0x236404288ea825f 0xe0c048812f150e 0x225c03787290d6e 0x79c15f40858006) (w 0x34ec3b98a290ec6 0x2a1c4ae82a1187e 0x1f04394808511ee 0x216001889700de))) (q (q (w 0x30fc3b9876300f1 0x37459f812312b2 0x244042851b150e 0x1ca435b83830002) (w 0xc44b806f0f82 0x1be14180ec8007 0x4048814102dd 0x225c00183830d6e)) (q (w 0x1adc1c188970156 0x179c19340039376 0x21634a893e80f3 0x19da048c03f0dbd) (w 0x2ae32b84b903fe 0x348c15982f117a9 0x143206ec933118e 0x1c0c56783f509c6)))) (q (q (q (w 0x2bea076c4a708be 0x2be446641238972 0xcf45ea412f9272 0x58e28e8d7282c3) (w 0xa0c1e58bc115dd 0x12e432b867082df 0x63647388ec82fb 0x277c418819700b9)) (q (w 0x4c202ec67d197a 0x33aa098c1890176 0x2c467a40cb8196 0x1e220c7cd290e76) (w 0x30d43e041959c3a 0x299419e88c68337 0x934002419f9266 0x7562988702839f))) (q (q (w 0x3562055c0ab0335 0x1954097807d0312 0x28844ac8a0308be 0x1f659f84b902a2) (w 0x11f424281070c9d 0x41e15a8bf90aea 0x77422f880505b5 0x16342c785910786)) (q (w 0x305c35e85310be2 0xe1c3c38a7515a6 0x1bc4ac891704ee 0x12e432981070cfa) (w 0x235410188f2825f 0x1f43298107025e 0x168c0e5407d8972 0x13544e489a50f56))))))) (q (q (q (q (q (q (w 0x378c15686f30816 0x1e245448b8d0bf2 0x29d44bc878b0e9e 0xe1c3c38ad3016a) (w 0x1af461d810784ee 0xe1c3c38ad3182e 0x243c33e827712a2 0x19c454f88eb025f)) (q (w 0x1f625c807d0282 0x1f40a8c3110cf1 0x2ac25c80f50706 0x1f60cd87c10006) (w 0x2ae10781dd0409 0xe420e5c17d0335 0x25640f286d703aa 0x2a7c09741d5878a))) (q (q (w 0x4be25c81410ce2 0x28820eac34103a9 0x1be09781d500de 0x194c02385a90155) (w 0x48c03740ab8506 0x1bc0a088ea80df 0xc03e89650396 0x2b92037c19b0f82)) (q (w 0xa04037407d8caa 0x1674471406f8f82 0x16a44e741238b36 0x542091c12311e2) (w 0xc07a838302fa 0x1bc15d819b0972 0x54625c8c70825f 0x5f60c481950711)))) (q (q (q (w 0x212c338864502c5 0x1f1a0b1c4b915b6 0x26426c845508ba 0x305c07180e11402) (w 0x15c53a8ad30fea 0x19f40be88c502c6 0xf140a8854908ce 0x2b6c037800301ea)) (q (w 0x1f040cd84b9025e 0x251c05280568133 0x12e43298adb0cfa 0x1f04037812f0132) (w 0xbc40b040578336 0x11c1b2406f856e 0xc7a04cc9cb1266 0x28044e485b11afa))) (q (q (w 0x140c4d286ab0ab6 0x19f456986bd182e 0x29404c88ec814b 0x2a2439087d719d2) (w 0x1e1c3c4878b0f1e 0x324446280998712 0x1bc49840a5894e 0x29625380a500df)) (q (w 0x4be33e81891b55 0x4bc037c06f1189 0xf0c052858d0be2 0x351a052c657094e) (w 0x2a2435e818f0bf2 0x1e1c3c48ad30ec6 0x33ac50089a510ce 0x54602e867d13fa))))) (q (q (q (q (w 0x21ac4d4818f043d 0x2afc6758cd50712 0x17c435e88330f22 0x17447581510b1a) (w 0xf0c33e8657014a 0x41c19840a5894e 0x1e1c53a8a7b146e 0x28042d18ceb19ca)) (q (w 0x28040288a031392 0x294028c9fd12a2 0x2940fc88eb094e 0x331a052c4a70786) (w 0x11c32b818900b6 0x20ea02dc2b305e2 0x16c06e82770422 0x283402382f10b46))) (q (q (w 0x54432b89cb1266 0x24c41a38d6880b7 0x33ac3c587211392 0x16e0a8805b020f) (w 0x376083877501b9 0x21ac4d48df7043d 0x33541c48a9716ee 0x20cc3c88abf19d6)) (q (w 0x4bc06e805d0d7a 0x19f402d858d0be2 0x16e59f86570786 0x29d44a887ed1401) (w 0x3764fe8ceb0f0e 0x259402d88eb03f2 0xc25383c3014a 0x29602b819b0f82)))) (q (q (q (w 0x41e0cf81890131 0x41c0cb809900dd 0x1be57d88eb02a2 0x193c34e869f1c81) (w 0xadc037845f0133 0x144475406f8cae 0x262028c06f15f6 0xf146018311056a)) (q (w 0x14422f86551a9e 0x14607a838300de 0x117c71c8e170e05 0x1adc02d87dd0cae) (w 0x23ac57d80dc80b7 0x1bc3ee8d4e80df 0x294028896500b6 0x66c3e0800301ea))) (q (q (w 0xbec719405180ae 0x29842d88d4680b7 0x640e086bd0162 0x29dc5698a891602) (w 0x1e2415080cb191a 0x25444d288670f0e 0x1be0cb867d19d6 0x27f403784831261)) (q (w 0x353a02ec05b00ba 0x16c02e806f874a 0x66c02b805101ea 0x14600687c10006) (w 0x15e37787b30889 0x1b9a028c0511375 0x16e5d781850166 0x2be202ec2b31ac5)))))) (q (q (q (q (q (w 0x50407340998946 0x29635b8383126a 0x2ce0c480bb1945 0x9e426588c3121a) (w 0xe0c474892f01ce 0x353a065c03f0d6e 0x3d419d40dd878a 0x23ac69d8a00820f)) (q (w 0x54601f89f6825f 0x10aa0b0c03f13dd 0x15745c2840f0146 0x41429880af0abe) (w 0x1e2c56987210d7e 0x146c25c838d0f0e 0x9143248af882c7 0x2ef4072417d8972))) (q (q (w 0x6561418a02831f 0x27f446281450ab5 0x25444d7843f0dfe 0x83c00c89a51406) (w 0x1f5c05a810506ca 0x1e3c56987210e9e 0xe345fb87870f16 0x11c64881951786)) (q (w 0x1adc073892e828b 0x25440978a0281cf 0xf0c35b8a6502ca 0x24da0cac33f037e) (w 0x16431185f51c3e 0x1e2c3c6874f0e1a 0x1662d48283070e 0x24e40f880b31c25)))) (q (q (q (w 0x66e2e286a100b2 0x2ce45f80b3120d 0x2bec668819b1252 0x12e428d8a4f0996) (w 0x23120cdc69504f2 0x1c8408289310176 0xb4c64883890f16 0x66e0cd8467008e)) (q (w 0x24a416984cb0165 0x65406584670336 0xd044fa40b3967e 0x1adc065c15105ce) (w 0x6240b141518786 0x11c50188c50506 0x34ec4e841638d12 0x5940b18949139e))) (q (q (w 0x1adc0a8807502fa 0x1d652b832d0786 0x8740b2812f12a1 0x16a40a2835701ae) (w 0x1d40b083c30d6e 0x156a097ca031392 0x27f446284330286 0x17c4154862d0646)) (q (w 0x1f5c35e8951020a 0x1e3c3be8ad30e42 0x1a241c487870f16 0x22444a441439922) (w 0xec53a89a5138a 0x50c3c380470082 0x299c1ab89fd19d6 0x1d409785e1037e))))) (q (q (q (q (w 0xfc1e180ca8077 0x1a4c07c40418d6e 0x293a03ac6490d22 0x12e428d807519c6) (w 0xd0402c89ce8197 0x293c2e285eb0196 0x12e428d8afb00ea 0x10601d8a570082)) (q (w 0x1b745a281df14ed 0x2fc26d80ad0176 0xc8c35f8cbb1ad2 0x1e2c3be8ad30e42) (w 0x65c6758cc70f0e 0x219c49889fd0546 0x27240238689134a 0x2594475803b0082))) (q (q (w 0x14400189ff0166 0x271c00989d08077 0x1660a0803a8083 0x2c2457d82f101b9) (w 0xc07a8091094e 0x29401d40758076 0xf1407640a580ea 0x129c5848afb0622)) (q (w 0xe0c02c8075014a 0xec00180f50d6e 0x1d600989b680b3 0xeec2fa82e713e9) (w 0x10ec0b781970c4a 0x27dc4f882830b52 0x50435b804100ea 0x295c001803b00b2)))) (q (q (q (w 0x39a020c05900a2 0x102028c141007e 0x10601d86551592 0x10401f8ac911d1) (w 0x58201dc03b0caa 0xfe01d830717b2 0xc07a84cd1621 0xec01f81910076)) (q (w 0xfc0288160807f 0x9e406c403f8706 0x2c2417d806e8083 0x3d401d803f0fb2) (w 0x2352001c9bb0006 0x27fa01dc8af06a6 0x320c0018091166e 0x11846b940038006))) (q (q (w 0x1461d8809e807f 0x14202cc3a71ae5 0xc4dd406f897a 0x1d6324825a8007) (w 0x24634a833f0d65 0x27e15983571559 0xb5c0f581e917b5 0xcf446240a585aa)) (q (w 0x309c23940ad92de 0x235403c88ae8167 0x22cc03c88fa8197 0x15602a8a6081bb) (w 0xc3e080270cd5 0x93c3e04027801a 0x24e2073c0270026 0xc0c00140dd81ba))))))))) (q (q (q (q (q (q (q (q (w 0x1c233810681db 0xdac03c8a1881f3 0x30c47c84f1010a 0x8cc1a180ed01ba) (w 0x19ac40580070026 0x41e07c86950006 0x245c47981d11705 0x9e4072412f9272)) (q (w 0x240c0d386e48287 0x9dc0c088fb1082 0x335405a83870712 0x1e444048ad3199e) (w 0xc3358815157e 0x28ea0a2c10701f2 0x32c2918b8319a2 0x4bc0a288af11ae))) (q (q (w 0x1a5407c810701da 0x205455f80070026 0x1f82065c0030cd6 0x2ef41c48179071e) (w 0x119c06586a101ea 0x19ac40a8791000e 0x13e435f40cb8006 0x3b40a140f9826a)) (q (w 0x18044ac4107800e 0x3e405780f707b2 0x1a241ab86bd04a6 0x26d443b8975119a) (w 0x2d44058a5914ea 0x24c335880915a6 0x1e603c80e4825f 0x23fc42086890511)))) (q (q (q (w 0x3e203cc0b500f2 0x2cf20a1c0b518fa 0xf620a2c2af0446 0x22dc4a0815186ae) (w 0x2bc6a6815f028a 0xfb4062415f8182 0x50c07b815f07d2 0x1df453a801b0f2e)) (q (w 0x2d4350880b14b2 0x1524097807904e2 0x7f41c480930302 0x4c003880915a6) (w 0x41c06580ed070e 0xc33588150f22 0x2124057815080f3 0x1e44bc8ca91072))) (q (q (w 0x1bd44048a7501da 0x32c001866b102a 0x3164f1897480f3 0x94c07c81451be9) (w 0x211449280dd0126 0x2d41c383890d7a 0x3143448c7719ae 0x4c083807901da)) (q (w 0x2b4c3be80070a92 0x205455f87911012 0xc335880b14b2 0x5fc5c14007801a) (w 0x94c2d88d348027 0x1af427b85050b8a 0x2a2433e8c2b16de 0x24c4048ad31016))))) (q (q (q (q (w 0x1e441c48181070e 0x1c001866b102a 0x17e340805e800f 0x1b8a03cc5050b95) (w 0x30c468e867f080e 0x17c52c86a90d56 0x1e468740939512 0x43431c8a48816b)) (q (w 0x281459888ea818b 0x3762e886aa8197 0x372076ca531639 0x219c58240dd8a0a) (w 0x7ec1b740f9934a 0x4362758b0a820f 0x196290806512ed 0x1e45828d0f1999))) (q (q (w 0x50e02f812f8b8e 0x36d20a8c0071385 0x14f4321864916b6 0x13a42908a8082bf) (w 0x158430484e882c3 0x12b46aa41638da2 0x58c2788c2882cb 0x3bc228867b01ca)) (q (w 0x1b44304860702be 0x37c06280ef8a7a 0x14f4368860702be 0x57e325800718ca) (w 0x14fc362828b010d 0x6d40508854810f 0x1b440b1856118d2 0x3942678e368143)))) (q (q (q (w 0x171404380a1089a 0x2a2435486a709e2 0x19ac06f880b018a 0x3d417682e31aba) (w 0x19ec32184670706 0x192c0038c650cca 0x2864ee80f8810f 0x3163c588210285)) (q (w 0x284207ccd930009 0x254a0a1c93b1b26 0x24a20b1c91f1b26 0x5f62d4816f851a) (w 0x4ba0bfc05f14a1 0x7ca097c78b1042 0x1fe03f82fb01e6 0x170c079c1071005))) (q (q (w 0x21ec4f4812e820f 0x4ba0c8c82100be 0x208402f886713ba 0x11cc2e2841e825f) (w 0x324c31d863f0d4e 0x30c3b18a591512 0x28f20cacab509e2 0x65c13e419b8186)) (q (w 0x12c335419f90d6 0x27a44ef81970e8a 0x52627f81488097 0x168471d860b1441) (w 0xd5c59241a791e6 0x1abc2df8e228397 0x1ac427381d5903a 0x1fc2a341df8d9a)))))) (q (q (q (q (q (w 0xa64174407f9a22 0x97c49441e78cba 0x17942958b5083db 0x7c6150819a83df) (w 0x26e0da809b07cd 0x2d420c6c1d10319 0x3ca0f9c51f0bda 0xadc0ef8343045e)) (q (w 0x37c07f40f38586 0x37402f819883eb 0x1e402f8d0e8333 0x65c5b5800483ef) (w 0x19ac40a87910712 0x3c20fcc7d91376 0x14440b081fb8c0a 0x14da0b0c4e91502))) (q (q (w 0xb5c3e58d5301c6 0x1e3c53a80930fae 0x18ec34087870f12 0x65c27e824d0712) (w 0x806290844883ff 0x80e36586051c46 0x3742e482711a4d 0x3c2102c05f04fe)) (q (w 0x345c5cf82470b86 0x26dc03c8e5f0b8e 0x1b2c4038203040a 0x5e415a865b0a7a) (w 0x9b41c481930302 0x17c40a8791070e 0xdd43ec880b1512 0x2dcc41489108413)))) (q (q (q (w 0x12c4d4886d0332 0x25e44058a890412 0x65c0c0880914ea 0x1e441c3826d0712) (w 0x6664dd866b102a 0x28a413f88291235 0x196c29e86cb02c2 0x22045038a1316e6)) (q (w 0x65c1b983750332 0x1e441c3826d0712 0x5864dd866b102a 0x18143b7876b01e1) (w 0x196c29e86cb056a 0x66405a88cc8333 0x22ec4608c9100be 0x9b40b088d1118a))) (q (q (w 0x25e41c483870302 0x202c53a87911512 0xdd43358809102a 0x33b44a940b59376) (w 0x2d605a894682c3 0x256a0ccc00703fd 0x2d40fc416182c2 0x16fc2258e22816b)) (q (w 0x1b2c2b0880716e6 0x346432d853d10be 0x3dc1288d3d0142 0x18ec33f82d705aa) (w 0x6040c984f10a0a 0x17c35586a702f2 0x29645448389070e 0x202c53a87910dea))))) (q (q (q (q (w 0x26ec3358809102a 0x2864a385c5056a 0x18ec33f8c131609 0x1a9c04481810a0a) (w 0xe241c3805f0d56 0x29d43c88a8916e6 0x205440589a910da 0x12c33581991012)) (q (w 0x2840b0819f1376 0x10742b0404b8b8a 0x201c2df8e230826 0x196c274853d0d96) (w 0x2246768a128113 0x22044688a2d140e 0x2d41b982b50096 0x12e6b6896503f2))) (q (q (w 0x16d4044c2390ead 0x1a9c0708251038e 0xc8c190838700be 0x2a244c182d705aa) (w 0x202c53a877d0f22 0x26ec3358809102a 0x12c4a382a90d06 0x53426b84708097)) (q (w 0x2cb46858323025a 0x9440c9801b0dd2 0xe241c380e101ee 0x296416b82d51306) (w 0x202c53a877d0f22 0xaa43358809102a 0x12e025800c8143 0x2d61c38cd703ed)))) (q (q (q (w 0x9540e383eb0111 0xe1c02f86a701c2 0x260c19183210142 0x2a244bc82d705aa) (w 0x29d43be8cf10f22 0x19ac40488151016 0x2d2044c6830552 0x205440587911512)) (q (w 0x2d604489468143 0x1f620b0c53d0fb1 0x31940b086cf01de 0x67e159865d000e) (w 0x1a5c3638a4711c1 0x13a454085110406 0x7e61bb865d0da6 0x7fe14e82ed107d))) (q (q (w 0x7e6159865d03f2 0x20845398acb1651 0x12ac101867b0d52 0x2a042b184f10a22) (w 0x197436984e908a2 0x5e4536420986ee 0x192442e82031652 0x297c24c84a10956)) (q (w 0x1974104802d0062 0x5840fc87d90413 0x2c7a0b0c2b3033e 0x239447988f10142) (w 0xb84176883d11be 0xacc32e860d04d2 0x151c00f8b3e833f 0x14f436882b3033e))))))) (q (q (q (q (q (q (w 0x209200fcb6b0d2e 0x13c435489b719ba 0x1834510419f8cf6 0x1e2c5658ac109d2) (w 0x18c0bc83890e46 0x1b4434d801f033e 0x119c07a8c6516d6 0x7e29e82b3000e)) (q (w 0x7fa032c3f500c9 0x377c59f41ff8566 0x69c52142118566 0x13c42888e2312ea) (w 0x1b4c274806300ca 0xddc1bc82b30cba 0x18a032c1fd06e2 0x21e42748065033e))) (q (q (w 0xddc1b8821119c2 0x3d40b087d9003e 0x33b400280e508ce 0x7e006804b1376) (w 0xcf4025c0b512c9 0x18e00689bb01ca 0x19740ff80ef16d5 0x1b3c72982e280cb)) (q (w 0x194475808705da 0x196159865d01ea 0x14f43648a4711d5 0x7fc03281f90da6) (w 0x33b400240658cba 0x1964dd8065010f 0x2452011c023136d 0xbb458f8d5d0242)))) (q (q (q (w 0x240c48488410142 0xacc1c18d250076 0xd4c4dd80650046 0x8240af86ce8047) (w 0x341c6918d250a7a 0x338467682b30cba 0x2b0459480728077 0x1e2c5448acb0d4e)) (q (w 0x243c341883b0f12 0x33b401d89fd015a 0x26ec0118ce106a6 0x7c031800d01ca) (w 0x8e0e48164803f 0x23b201dc141003d 0x199459880cb0046 0x1c6ca81b88047))) (q (q (w 0x1966ca8a7c80c7 0x18c00f4073800e 0x2b60cc88c680c7 0x20ea05ac263177d) (w 0x1f62065c2770faa 0x168c065403b8076 0x272c506804703ca 0x108c2138c6c8197)) (q (w 0x181c1cd40ef8332 0x368c0778e1b0196 0x2bea065c69b000e 0x32c3e041218926) (w 0x40407440cb9906 0x24c3eb8db90e32 0x331c3c4878f14b2 0x65c27e80470712))))) (q (q (q (q (w 0x32c4a589531292 0x17ec52840939906 0x101427b83ad17b6 0x64c07b847108e6) (w 0x28dc1c2863f0556 0x29ec52c878b171a 0x1d343a780e114ea 0x11c1078b0d0e96)) (q (w 0x73a065c5a303ca 0x24e04989650d06 0x27744a8819913f9 0xab41558a5081d3) (w 0x171c03c805f19ee 0x29d4544874f171a 0x7943c387890f16 0x372450683870b3a))) (q (q (w 0x26a44ef886b141e 0x2ac505410183fa 0x57c64189ca82bf 0x1e2c3c6874f0e1a) (w 0x283c6e48101070e 0x1e22080c1fd01de 0xe1c15a833d01da 0x254c120828312ca)) (q (w 0x3a4049810112b2 0xee031801f0076 0x22d446281410159 0x299c00f803b1182) (w 0xe1200fc00d003e 0xf4052403b8faa 0x2ae453a80638086 0x5ec049c2a10eca)))) (q (q (q (w 0x274c51180c3015b 0x24ec4f489b912b6 0xdd40fd40ed97da 0x1a6c4038b6b1776) (w 0x12c4dd41018a7a 0x5e410081010097 0x2542076c53d01da 0x57e4988a0503e2)) (q (w 0x22cc46781f11169 0x2bcc34d804a82c3 0x12e0af816101da 0x5ec72f8a4b0321) (w 0x24ec4dc895b144e 0x24940fb893881db 0x2a244bc817b1256 0x20544058a75157e))) (q (q (w 0x44a0afc66b1012 0x21244a5895904ea 0x3b40af891f128a 0x5ec4ad4113870e) (w 0x7c4508415f9276 0x1eb20c8c93302c6 0x248449881010a42 0x5e455f808902f6)) (q (w 0x19ac40a87910712 0x2260b089bb128e 0x4060a18ced0321 0x292c071878b01d9) (w 0x24ec4ad815f101e 0xe240c0811281db 0x3b433588150f22 0x3b4044804a81db)))))) (q (q (q (q (q (w 0x5ec498404b8202 0x292044c7890ec6 0x2e6405f81050086 0x26944e48a0114ea) (w 0x5ec3b2876d13ba 0x254439480c30542 0x3b607a83c502ca 0x15c1eb857f07a1)) (q (w 0x7ac02bc4770a0a 0x2a6405287f3075a 0x27245008a750f46 0x1d943b689dd134a) (w 0x203c0bd802501f6 0x184c39480c30542 0x6040c989510a92 0xf1407a816501da))) (q (q (w 0x21841d68056814b 0x2ae40f481eb0326 0x1e8c54c80630fe6 0x3843b2876d14ea) (w 0xa84407817b01c6 0x26a44ef886b0186 0x3bc4e58933141a 0x15e30980a502c6)) (q (w 0x280c052ce5f0189 0x38c52589dd134a 0x24c4407817b004a 0x3d40b289510112) (w 0x1e240524025878a 0x5ec07e80e31496 0x26a44ef886b101e 0x58c07789cb1266)))) (q (q (q (w 0x3d402b80251bae 0x320c074405788ce 0x2e0202bc057051a 0x397c09740898392) (w 0x292c3c589a51406 0x1b4407817b01c6 0x1b60448c7312a2 0x77461680a51bad)) (q (w 0x292c53a878b0fe6 0x203c0bd80e30eca 0x24cc4d489df10d6 0x119c07a816301de) (w 0x1b4052c0071b2a 0x12e00f804b00ae 0x15e226853d1c8d 0x8b2062c1ad0da5))) (q (q (w 0x21c448989710d36 0x171411f85711192 0x2afc5448b830d4e 0x18ec15188151016) (w 0x26ec0cd82670cd6 0x28433540e98e52 0x2114492893b1272 0x279c10f40a19256)) (q (w 0x1d040ec828304e6 0x81400e80130daa 0x2e0c65480b30212 0x296454481810326) (w 0x202c1c48abf0dea 0x341415282a7102a 0x26ec0cd82670cd6 0x3d407480a10186))))) (q (q (q (q (w 0xb745b5401388ce 0x14f424b84990c92 0x28632e8bd9095a 0x724050857113fd) (w 0x23ac0bb890f0bc6 0x28449880c313fe 0x4c074c8e70392 0x259434d81e681db)) (q (w 0x3ee6498c77053e 0x3f61c388e71b95 0x83c02d81e30035 0x5f40b780471a02) (w 0x1c9447388d71b96 0x17c03c85c7006a 0x1e2c54487210e9e 0x211449580fd0f12))) (q (q (w 0x24d200dc939124a 0x1d3c38681ed0156 0x235c66d878b0f1a 0x24e400d89371a22) (w 0x280c66d88ea8037 0xf241e280a100b7 0x336c47140ab91ce 0x239c055828d13a2)) (q (w 0x7c025801301da 0x3ec132816c8157 0x41c29f807f0a8e 0xdc45b586cd0d9e) (w 0x1d8c63b89650d36 0x119c07a80ab0f12 0x4c076801b0cba 0x16a03fc01f0096)))) (q (q (q (w 0x344455a84f10f6e 0x3b400d838902f2 0x19c0ca405b8026 0x17142b88cad1192) (w 0x18ec5c18a890d4e 0x1fa422587631926 0x1b3429f8e230c1a 0x1b3c5fe8c65042a)) (q (w 0xa7c4b2869b06e2 0x1e243b18c9318ee 0x6c03f8d1100b6 0x7c003801301da) (w 0x1b3a009c04b0cba 0x1f5c1b88d530a62 0x19ec341878f12ca 0x24cc0cb824d0712))) (q (q (w 0x634717401b8cba 0x1d8c2b58b830752 0x4c07c801a80b7 0x1cf2009c01f0096) (w 0x284c150880f194a 0x4e009800c803f 0x1c00981cb01c9 0x19e67386ae8097)) (q (w 0x29e45398c830fb1 0x1abc6718005167e 0x1f040038ba106ae 0x26ec0038d9514fa) (w 0x5a41bd407f8026 0x21c025807e8157 0x10aa025c0e50096 0x12c394407f8826)))))))) (q (q (q (q (q (w 0x1584314807e8097 0x14f43d68a551ca2 0x394203fc65b16d6 0x176415c853b1576) (w 0x148c5a8827903de 0x3e61508a3c81db 0x3ee15082a31281 0x5a4728826b06f5)) (q (w 0x196c5b5853d00fe 0xdec3048e5080ff 0xae40d0853b17fa 0x9e40f785d901da) (w 0x1f62076c52316a2 0x148c13c8b5100fe 0x4cc1bd40fd9742 0x150427786090d9e))) (q (q (w 0x176415c830f08c6 0x196c4d18b5103de 0x3f404389ba8203 0x1c009838301ca) (w 0x2d4403f8a02810f 0xaec291827901da 0x10143968d3281db 0x2f6c6b58705038e)) (q (w 0xe1405f808f04e2 0x1fcc0cb873d1796 0x245c40780e301c2 0x256450789b513ce) (w 0xaec641810113a2 0xe0c6ca80ed0186 0x1c5d086b106b2 0x1db454c8b990efa)))) (q (q (q (w 0x29d416c8a4b0f16 0x21c4b28c770eca 0x12c00989a301f6 0x280c3c989fe81fb) (w 0x3f6009800701fa 0x18c2033c34500cd 0x29541bd845304ba 0x176419286cd0a86)) (q (w 0x14ac03382b90c0a 0x19e15d8c830a2e 0x11dc1d48ce718c5 0x25640bd876d1532) (w 0x365407680c300ce 0x13c41c180071742 0x12c00980fd0fb2 0xae2033c0e5010e))) (q (q (w 0x1582043c5e90bb6 0x9ac215837b02d2 0x14ec5fe8e5114aa 0xa344ff85e9010e) (w 0x202c3358a051b2a 0x3ec03f8c930ec6 0xe0c291827916a2 0x184c15d80071742)) (q (w 0x21e675800480ff 0x324c076ca4b0f16 0x3ee03f89a301f6 0x30c47c8789010d) (w 0x39407d84f100fe 0x19e025801300ce 0x1fe2918ce716a1 0x26345868d0011))))) (q (q (q (q (w 0x2dac3db80310189 0x4a043c5230142 0x4a4602407f80fe 0x1c1439687c5029a) (w 0x2419083230442 0xe140c081930546 0x27744d2890f1aee 0x4c350838310ce)) (q (w 0x1d943be85490186 0x292c3c5876d1532 0x26ec043804b18ee 0x31dc3b1880b0cd6) (w 0x9e41ac807f12ca 0x1c0098ba1164a 0x2607280670096 0x1fe32e837101e5))) (q (q (w 0x77a043c3790a89 0x19741a28371056e 0x25940768c768187 0x1c0098ba10186) (w 0x39400480670096 0x4e04e83888013 0x18fc25080df0065 0x2e5c158403388ae)) (q (w 0xc0c004404b870a 0x179404b40679376 0x13bc19586b0812f 0xdd4078850f08c6) (w 0x196c29e832516d6 0x118c711409d812e 0x5cc1e284a10c9a 0x274055837b00ae)))) (q (q (q (w 0x9ac1928af3012e 0x2dac29e865b1ca2 0x27655b80fe80af 0x1bba055cc490f25) (w 0x1e22061c965024a 0x14241c480130092 0x12607a80228027 0xaa41588b071719)) (q (w 0x3164a88a011392 0x29d452c87511719 0x2724158871d0e3e 0x12405e89511402) (w 0x2ec40b2816b0a12 0x365407a80890392 0x23da024c549000e 0x2f400940ed8026))) (q (q (w 0x2752078c0090312 0x28a414682830096 0x12403980ed01e2 0x19c00480bd0312) (w 0x23e43b980628093 0x2804025c2a11572 0x27744d289311392 0x2f40c4850912a2)) (q (w 0x2240e4816502d6 0x19c024828d0012 0x1b4012407381ea 0x1cc0b58067051a) (w 0x12c0670092 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139653010686105),(1,8523808833),(2,1835104),(3,69824693149721),(4,1148464638585962521),(5,2150098839976533167854894152990724),(6,2064508),(8,1139548159443689645),(9,4612068860131990020116),(10,508960090381361169),(13,5172569101383773446702211094970393),(15,623989484220905449769056772121),(17,77078208298735965429301288),(18,77078319172855736922808345),(19,16912474177),(20,459406197741830160),(25,40878264097692235619730952781692117017),(26,14499618272979467206722),(27,2877935295169147625488),(28,3514653),(29,31434469602905265436622856),(31,990912329042010246),(32,9335065914029609517205),(34,1531274456545533971),(37,140211623017576130501300663313313160175636),(38,1072079650509884784176798081030),(39,959367887982076061),(40,69218973125754597615665304),(41,900821091886612632),(42,983017480915911197966488092676),(43,631425893818092093568313721014),(44,120960776315014),(45,69291060197036367344738292440263729177),(46,959367338091978909),(47,208915598630997),(49,6287802016356857624148122951426057),(50,136901345747070),(51,1148554250126106649),(55,75264081839173659937538200),(56,1711436583582261277),(58,135254091645062),(59,1139548160852926637),(60,1711436585461522509),(62,9187451444438664528022),(63,631425893818128116317817364663),(66,1139536614571597997),(67,77077286146200209800552631),(68,1148554810352263393),(70,8302034750497363517593),(72,1139540462862295221),(73,51343520618522263172908448985284550676),(75,1139548160853287117),(76,8302003224201265586333),(77,4381515518200857953858624232325272),(78,12581062299974314958870),(79,1139527815995498653),(80,9408960997608574730423),(82,42374193257631507425914078637570138137),(85,102768029805238189617225748),(86,17115534643687813715567786132542529556),(89,12544330952411214946324),(90,4169401060404647960608),(91,169330495365139),(95,10330505473189352775685),(97,529526554295586604484688896697426084233222),(98,38219645809702537778639012226681511961),(101,1393936785367965036915940692288417853138477062),(102,435612938825829275540284432597376827564038),(104,86321931657268),(110,1711436583582408749),(114,1277980),(115,8523522113),(116,5172631015916822568355719476158489),(117,34155290679404314486874137),(118,623972557820494721473279402004),(119,4612122914324849549337),(124,66524144902164),(127,10330559522981749661718),(133,210015244501051),(134,14966554779),(138,50583239565331),(141,113944136488027611631886342),(142,7969822186296669536391),(144,77078245494001027983925463),(145,1035937876733206633),(146,85837127659277656353087508),(147,9335038892430503157900),(149,563016480385048635),(152,292764215905853465),(154,6896333739189557541592742880313364),(159,89464975092337560468619289),(160,16711950551),(162,1414200105942491171),(163,8301940138067320078360),(164,85837312243812533516058644),(168,139643681513497),(169,56826376431345803499569292),(173,69827176636510),(177,67706561323978722168455193),(178,77078208492409444191617176),(184,122610177753243),(186,74356907868128918665347224),(189,1387155418165714969),(191,517249969057406495145456789707487119982596),(193,10330613560679854186504),(194,10330559509787811454981),(195,10330361344806667583505),(199,175932329959449),(205,544982287713189913),(209,1409068),(223,139104396026044),(226,563017031751573589),(233,132507057823868),(234,76473782570679064679907506),(237,23576045938027306615455760),(240,89464347903039054343880729),(249,1148557008301564077),(250,10330856771554688344089),(255,1107986125794893864),(257,42374213577184451777488465662691246237),(261,4464580466589988864036),(266,140203505017022),(267,1085462629294850184),(269,1148520721666203798),(276,1148520721598955670),(277,16980418733),(286,9187519003929760678056),(289,9408852908468738850976),(292,8707786544080223551645),(294,4612235510913945837593),(301,137455463710854),(303,136904701649097),(304,16711975137),(311,7646782895129685708947912885936134),(316,139103321940125),(326,140204444491977),(327,945862963924879538129466015802),(328,7121258459103539544200),(330,75264708933886127319089304),(333,1148557009375518910),(334,1107986675685277831),(344,84627943648315082530856985),(350,68010047216041584393093256),(367,855785096552431766),(385,66524815794201),(390,1139548158973976733),(395,1148557008569901229),(407,1139515171880214682),(409,8744815141316914987162),(413,9335065927773974864024),(423,1139536614504374429),(431,990910679707459732),(432,169328347611155),(457,8523395679382683590806),(459,77078097811945552831226054),(460,140204712886460),(462,1148557007496159389),(465,1613958),(473,1053968221517553861),(474,139100771778741),(475,125358017413317),(479,99143945030515191230005256),(481,14362935495),(482,15436677319),(483,16711876807),(487,102766480040018832974905429),(505,9076622342513851834518),(507,5172640920948847739931797361426613),(509,1925254),(511,128657491853447),(528,1387141124380139545),(530,10330361346456203501573),(533,1080978823225868432),(535,1144037465621479582),(538,3539065),(539,30238717452295),(566,9408852907919050186912),(586,66526963572765),(588,999917878962077846),(591,563017031751630940),(613,139103590375597),(616,614085967448973804700899147924),(622,65289853292827638014066824),(624,124834135071054884078067732),(652,1013427027905683616),(674,1008928926708973726),(677,871570240589225271613538598944),(679,1062213006639173833948003729440),(684,12987016787982039982112),(692,255045572327589054522597621764),(697,132506520682669),(712,15973802119),(714,9408947495606859382950),(739,208915598811243),(740,208915598762029),(745,277331515939624790701357154348),(750,129207985799341),(756,1148557008570163405),(768,170428262178838),(775,1139532766214004890),(819,210021687222331),(822,4612231007312170688537),(873,1148522920622030982),(879,1736788),(880,14794586003383372529668),(884,15089787958356128956422),(888,1139539913710731452),(890,3547417),(898,14794640053176776130566),(899,1878068121400131634),(900,7969961829224420925593),(902,3481969),(909,3023169),(912,3449113),(913,544997681681211424),(915,77078356066362034874646680),(920,3416349),(925,119988322805682997972582406),(927,3350817),(937,3547433),(940,175928370536479),(943,89464311009554755215458312),(947,8302025743848334500000),(948,968391031162069145),(958,3383611),(962,118788399055730830863286276),(968,3547457),(969,1139543212245614718),(972,3252551),(973,7121222428107295891592),(977,3514697),(981,14610298737421724516418),(984,869298094323605652),(992,228),(998,1884262),(1003,3514721),(1004,214),(1007,127006882062505),(1013,990909030103941254),(1017,170427993727014),(1018,170427993726998),(1022,1112493574183149722),(1023,14647012061241271173124),(1024,66524413337620),(1031,382836208453230614),(1036,1697253593662491852804),(1053,175926222889001),(1069,5132016670342313305401236894490772),(1074,111225861386506744732852297),(1099,1245208),(1104,136905708019895),(1129,139102986404027),(1139,16711606441),(1148,1878051627853062164),(1174,1387138925356941332),(1199,1126035161202991282),(1202,1523770),(1205,837765198806908986),(1215,1572928),(1217,1396148323769114649),(1241,2251510887994791519974630409420804),(1243,1966192),(1245,2031736),(1247,135255433986087),(1249,2080894),(1261,954858789118541908),(1284,6789090952340601839637),(1305,1080990369707925609),(1306,8449599696438547857609),(1307,108210298332288151586267177),(1310,66524010659860),(1311,227052842532886),(1319,1139548160517742805),(1321,103366241173525),(1323,16980517093),(1324,3416405),(1325,77076068507949713904205980),(1326,169328482099220),(1327,17114579163),(1328,14647012050793696116740),(1331,16711606453),(1332,1080995317913796799),(1336,1387155418165714973),(1337,1638472),(1338,3383607),(1340,34155733455309678701781017),(1341,3383655),(1343,1720444884228038750),(1348,3416445),(1353,11807001704440640577568),(1354,1720444884228038715),(1355,169328750534676),(1356,3514709),(1358,17114800312),(1362,1387137825644060713),(1366,959370086871089309),(1367,1860053722890649650),(1372,1955580069388444925960),(1375,3547445),(1376,206716307038249),(1377,12544222866021097381913),(1378,972895729294401689),(1381,3449209),(1385,3383679),(1386,12986944728738130567197),(1393,139104060530876),(1394,9076770979996407218326),(1396,1139548160852983981),(1398,1445708813008863264),(1399,1441205211434975257),(1402,140204713017532),(1403,1139527815324213374),(1405,16711999704),(1421,1130524467044843668),(1422,1878069770600488980),(1424,89464347821972611783745544),(1425,1085498366040219817),(1427,170428262178854),(1429,869294245227577480),(1430,3219739),(1432,140204444131497),(1437,3137917),(1438,1414200105942532138),(1441,208915598639163),(1443,111225344864155832655675433),(1444,127008023060646),(1446,5172633493308537641615927313563680),(1447,9408839395470833500310),(1448,140204713017564),(1457,139104999809221),(1459,17114800344),(1461,1148555359034204350),(1462,139653010940059),(1464,1107994371125469286),(1465,1148522920890466438),(1467,169328750534692),(1469,21476155457),(1471,1139548159443738805),(1472,140203907670214),(1473,1387155418031357977),(1478,1396172513025081385),(1480,9187446923244502040729),(1482,1387141124380270633),(1486,767547912445632570012693823492),(1488,16980598910),(1492,105793553434647972016275476),(1495,10330505466592283009044),(1496,136905708282057),(1498,84628386370159656615223316),(1517,1582191373794443236556237485244420),(1521,12544348973407935283220),(1522,959372835784401053),(1525,116011094679700),(1526,8120705056),(1532,102816485318804),(1534,1148553160010981566),(1535,1711436584387567645),(1536,544988886930464797),(1538,3394583760614417907732),(1542,1837537923575791646),(1543,3088753),(1547,210015244755038),(1553,102767587029306436452261908),(1557,69827377963100),(1561,1697925785170124868),(1563,900812293511520361),(1570,1148550411634475184),(1571,132507057365127),(1574,936859236700323909),(1578,13577880060690558484528),(1580,132506990280815),(1581,8191322758108935512214),(1582,1071983719337214118),(1583,972886381230612575),(1589,1062975420973654229),(1593,136904701649111),(1595,1387155418434150425),(1599,9408852908468806017184),(1601,16711868617),(1602,27038940035551093305113510616247447296829231792132),(1603,12544200348022356475909),(1604,139104798605500),(1607,292763116193030185),(1614,16711606324),(1616,122609909039255),(1617,2398315445104255696916),(1633,462798143642137751395727896168924090253316),(1634,12987070831177568067609),(1636,1531276106215890964),(1640,1139548160853319900),(1641,9335178527112722612397),(1647,175932330221633),(1653,175928370536473),(1654,66526963572761),(1672,136904701305001),(1673,6287740115727451741438544630120452),(1684,119997251088368065554096134),(1688,945870819507426018180575993876),(1692,140204444418232),(1699,980563363679120083354257047618),(1704,12987070831177568526368),(1706,77077323008161509486805144),(1709,1148555360108077215),(1715,115461640136146265840803923),(1724,139104999669853),(1728,12148170806),(1734,196),(1735,12148170810),(1737,563003285439946777),(1738,16712130686),(1740,1139548159443689653),(1744,99516339626068),(1745,16711876734),(1751,117110539198621),(1753,103366643851412),(1755,1531339877957410836),(1756,1531274456545304595),(1757,12544200348022960726041),(1761,136904701288617),(1773,136904298897534),(1780,11806353092075116109849),(1785,1062975420369567944),(1790,869298094323679385),(1793,71335257280268613717442733),(1795,9076640358562769715350),(1796,139104127467564),(1802,139104127590444),(1804,1135026411431460960),(1809,9224480051020600803506),(1812,1148557007495995549),(1813,1139548160047554717),(1816,136904567349460),(1818,104465954168967),(1820,1108004270019068039),(1825,1148555909394112725),(1830,1148553160681996466),(1832,1148557009711120606),(1841,42208120937321059761590064915854639254),(1842,524947030216845904905967476884),(1855,85770027933761),(1865,207268411613249),(1867,1441187617906696224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1186035 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259407a80c50045 0x152423380f50676 0x2e8402b8d951762 0x8e1c18089000e) (w 0x2724500809314e1 0x25444ee89a51262 0x8c024c189017a 0xe0c0448bb100ae)) (q (w 0x2e840338d950012 0x19a011c007004a 0xea012c00700ca 0x48c0f28283008e) (w 0x280c4e48a0111d6 0x240c4802512a2 0xa3403380230282 0x97c11e402380ce))) (q (q (w 0x8e03380231b86 0x241e281650091 0x3d40338023051a 0x29d44df87f28093) (w 0x25444988a710eca 0xa340248c730786 0x1c6ca80090046 0x299c033402380ce)) (q (w 0x3a403340498046 0x19a02bc0490046 0x1b6011806591ce 0x272447580eb1405) (w 0x19c00483c50142 0x8c02b806d051a 0x4c70c405780ce 0x6245b385490cca)))) (q (q (q (w 0x1b60338009017a 0x24c44758ca31c11 0x98457d84ad0ae2 0x2405e818900da) (w 0x15c0118d110092 0x3bc49e402380ce 0x2ae2024c91f1266 0x2834150877300c6)) (q (w 0x58c47c89a913be 0x2f40c485091b26 0x8c00f895c80af 0x364c02b89ca803f) (w 0x8c0048049003e 0x2b0c06f809c80af 0x150423180330942 0x17845b185788067))) (q (q (w 0x24d4031c7930a5a 0x119c48f89330066 0x8c6ca8009027a 0x2cc402b8ba1078a) (w 0xce00380671906 0x23e4250871f03e9 0x18c278854108c6 0x2f409e84670f26)) (q (w 0x19c0118d950012 0x254a031c0071742 0x1b64d489df015a 0x7ac1cf89e117b5) (w 0xa843f98c0503d2 0x2f427f88f90ee6 0x41405f804312aa 0x13fc47c871f01fe))))) (q (q (q (q (w 0x285c05e818900da 0x15c0198063139a 0xf1401180091662 0x308a019c0671906) (w 0x9dc38f891114b2 0x23b428480cb0562 0x277c4358a1312a6 0x28da02bc0bd1352)) (q (w 0x29d453d826d18b2 0x168c0f2871d0076 0x23dc0e98bb5008e 0x2405e818901de) (w 0x1ce009895c80c7 0x2f40c4805700c6 0x15e01980230012 0x28344ab80ef1449))) (q (q (w 0x252407789d480c7 0x4c50e40899396 0x624031808900ae 0x19c6418009017a) (w 0x9dc01d40578046 0x244c02385a303ca 0x285c0c4895511de 0x2e8452b8077139a)) (q (w 0x320c004800700ae 0xcc14a803300ce 0x1c6ca838301ea 0x1334338403380ce) (w 0x1c6ca846701ea 0xee03380230066 0x1cc4fe80ef140d 0x2a4a02bc0bd0312)))) (q (q (q (w 0x15e43df83dd0f22 0x15c4ff85e10156 0x2f40c4803b0ce2 0x19c0038d950012) (w 0x122019c0230066 0x330a00fc023003e 0x7ac047814b001e 0xe1401c8a9903d2)) (q (w 0x1db455c82d501c6 0xa8440787890ee6 0x277449888f902f6 0x13fc0c48437017a) (w 0x2bb41c4400f93fa 0x284c53c8a288077 0x2f400980ed0112 0x3ac50740498312))) (q (q (w 0xea02bc9cb11da 0xfdc298805709fe 0x240c484670092 0x8c00380671b2a) (w 0x19a031c0250066 0xea031c0631906 0x272a01dc3f70a62 0x12a036c93300da)) (q (w 0x24e44ac89b513ce 0x13fc05e8189016a 0x252409889288097 0x624641806d0096) (w 0x8c0338009017a 0x254a036c0630066 0x255a039c9330262 0x18c03689370262)))))) (q (q (q (q (q (w 0xec50340638012 0x365423389fd09fe 0x18c009800700ce 0x62405e80230066) (w 0x3c4a840138012 0x4c50089fd0096 0x8c004803300c6 0x4e0118004801f)) (q (w 0x19ec347824d0019 0x1c0338d950242 0x245a006c013001e 0x1e2c1c2822b04ee) (w 0x23cc5da87211432 0x62405a80bd0312 0x320c0248a7309fe 0x24009800d004a))) (q (q (w 0x1552006c02300ce 0x9441e686e9181a 0x11641c287f308ee 0x1dcc3e98a990086) (w 0x2ae460280e30f12 0xa8440788f90eda 0x21dc4f389d102f6 0x624003893912b2)) (q (w 0x153a009c4ff017a 0xe243c4878f11f2 0x48403984ff0026 0x29400f8ba11906) (w 0x2405e8189001a 0x8c00380671b2a 0x138c6cc400d801e 0x1b2c12e854506f6)))) (q (q (q (w 0x281c5d0829b1ab6 0xe143c489fd163a 0x2e041ed8c4504da 0x3d457d8607099a) (w 0x2f40c484670706 0x1c0338d950012 0x4e011800d001e 0x1c840c28b9d1585)) (q (w 0x1e243c58a7514b2 0x23ac00a83890f0e 0x13fc0c489dd1406 0x4c4fe8dc312a2) (w 0x3400780670012 0x23e4498400f8046 0x27f427f83890f12 0x2f40c4800d001e))) (q (q (w 0x299c006c0230012 0x16c38f400f80ce 0x272c4768a0b0562 0x364c00d40139266) (w 0x23e438f8bb4802b 0x2f449e89d511ee 0x295c477401b89fe 0x52200fc71f0562)) (q (w 0x2e0c01b876d0072 0x238c4e2820704e6 0x414047801f1252 0x2f40c4871f01fe) (w 0x132c061401f9906 0x18449a88fb0df6 0x5c204827704e6 0x211449588d70116))))) (q (q (q (q (w 0x296447c814b08ee 0x2f40c4801f0e62 0xac446b401789fe 0x1e2c47c87211252) (w 0x6c00b83850f12 0x3c00984ff002a 0x2f40c488e71906 0xb4401180670012)) (q (w 0x1940064013801a 0x5c6418056802f 0x4c01180670012 0x1f5c2a58938802f) (w 0xe243c4878f11f2 0x320c27f80bd0312 0x24009800f002e 0x3274006400f80ce))) (q (q (w 0x4940ed401380ce 0x1db4475803904e6 0x2e8403f896518ee 0x3fc082808f140e) (w 0x1e2438f838513ba 0x5400988f9022a 0x2f40c4800709fe 0x299c47382d10012)) (q (w 0x19c011800d001e 0x8c00789fd08ce 0xde4400896a800f 0x542004c37106ee) (w 0x128c1cb4007800e 0xb040588054801b 0x18ec28087ab001f 0x4e2e486a70d56)))) (q (q (q (w 0x3a00ac68f19a1 0x31ac00a400f8ffe 0x31545a640158bc2 0x28c0da40178876) (w 0x7e2518c7e8037 0x7c2ae81670035 0x128c29e845f169e 0x3c0eb8d288037)) (q (w 0x7e22f8098801f 0x1af41c38ceb04dd 0x202440a8ad30f22 0xacc55640238cfa) (w 0xce6f488aa804b 0xde354868312e1 0x388a01ccb81136d 0xacc3e08e4d1c86))) (q (q (w 0xee29385150cba 0x26ec12d82f10539 0xec324865d0566 0x246c01988f68093) (w 0x1e4454480371426 0x262c33588151016 0x1b3404386ca8067 0xcc32e85770b7e)) (q (w 0x12402782ed05de 0x192422f847b1c46 0x9419e83530076 0x14a428e85150a4e) (w 0x19745f282b309e2 0x19741598074804b 0x9601280d70fd6 0x2b042e680390f99))))))) (q (q (q (q (q (q (w 0x1e2c5448acb0d4e 0x259441d86830f12 0x22040ff88530346 0x36bc32e80250062) (w 0xbc44dd8be500ba 0x35c15982cb013e 0xce016811c804b 0x351a01bc503093d)) (q (w 0x95c35e40398b92 0xf1c037403b8642 0x14ec7284049897a 0x12c5348bfc8097) (w 0xd2406b81588097 0x4634a8010809f 0x78200bc197002d 0x30464340578b46))) (q (q (w 0x1adc00a8da280b7 0x18634486bc80bb 0x12d45c8864d0e11 0x14ec442803e80c7) (w 0x12dc28d844d0aba 0x1661ff8058807f 0x293c04b85d9007e 0xfe28d84b71742)) (q (w 0x183c06c81a5026d 0x2bdc50f853b08da 0x1ac42f783550686 0xfd401f8ba1149e) (w 0x12dc2308a3507fa 0x6c3ec40658a36 0x35406b89c316fe 0x211a00dc51b1742)))) (q (q (q (w 0x16fc36686d30012 0x159428c844f00b2 0x197405784b7029e 0x86c65086ce8013) (w 0x1974004835b14b6 0x1d9c223809a80cf 0x14fc2df805916c6 0x146c25b86cf0d9a)) (q (w 0x20c1fd406d949e 0x303c313406f86f6 0x28cc50c827f0cde 0x1642ed806f042a) (w 0x157c28c84330a7e 0x1041ad814f0aca 0x293c2e284b700ce 0x8cc393851b0d62))) (q (q (w 0x25fc25b8d391376 0x7cc2ef80588083 0xa8447e406f8a36 0x246447d8067147a) (w 0x1ac40578d390082 0x12dc527806f0a36 0x296c03640418e4e 0x199418a865d0012)) (q (w 0x293c037851b0d62 0x2d9a004c041096e 0x2600489bb096e 0x26004839d01b1) (w 0x146402c85db0f81 0x146c25b8a4f0366 0x1b3432383328083 0x21c45b940678b7e))))) (q (q (q (q (w 0x113c086806780ce 0x19a036c5650abe 0x1b40d281b10272 0x43c1f340678bb6) (w 0x1645b18767088e 0x34c020835b00ce 0x293c358806f0012 0x6c4e1851b096e)) (q (w 0x265d0803f00ca 0x146c24783b10f81 0x26ca004c009096e 0x2cf435e80a70382) (w 0xec00c8601164e 0x70c054800a8037 0x2cf419186bd0b72 0x6fa005c03b0032))) (q (q (w 0x13ac0b8403b86a2 0x37402f87aa807f 0x2dc0bf40418b92 0x196058836080b3) (w 0x3212033c5b3155d 0x11ac033406d9642 0x1aa4205880900b2 0x2a5c151880b1512)) (q (w 0x33202cc815157e 0x202453a80678eb2 0xb32037c8150f22 0x146c5bf4073867e) (w 0xa6128802880eb 0x1de1b1869b16d5 0x1a9203fc3350599 0xe2043c68109ea)))) (q (q (q (w 0x12a4244400f801e 0xa4c125403988be 0x15402040898bc6 0x2cc00e82c48083) (w 0xecc58d401d8192 0x156378834f19a6 0x6a045c4fd1685 0xff4025401b8d12)) (q (w 0x1a9c0e680588097 0x205455f868316ee 0x10202cc80b1512 0x14c460b4041816e) (w 0x29fc442408f910a 0x24e32f865b0f9a 0x39204bc0e70dbd 0x198c43440998606))) (q (q (w 0x137204ec84b0137 0x205402680e50356 0x211c41f84bb0cd6 0x41f982f9012e) (w 0xac42b885f0042 0xd744bf80031c0e 0x8a444282b705d2 0x262000c02d005e)) (q (w 0x138c008806b024e 0x12840de842f07ea 0x276c572845f0946 0xc40008897000e) (w 0xc041808100f6 0xadc174835d12fe 0xb40178229110a 0x8c335400190d2)))))) (q (q (q (q (q (w 0x217c0108769112e 0x25fc04b80030062 0xd7443480011102 0x8a4442809d05d2) (w 0xbc016896b056e 0x212c041808100f6 0x9473f80048003 0xdf400389db001a)) (q (w 0xbc4175887d12fe 0xfcc174829d112e 0xc4017802d1b02 0x212c041808100f6) (w 0x380a006c0010636 0x21e42e982930b5e 0xd340aa81790ab2 0x13c427a8ced10a6))) (q (q (w 0x1aa40d185c50816 0x2a243eb800f0d4e 0x202c40980af157e 0x19ac51e80e5102a) (w 0x21f4298803f0cda 0x225c250800510ba 0x117c25184a5094e 0x840168ae50ed2)) (q (w 0x20c018885710be 0xa8c341831b1096 0x46000800d108e 0x19341b3808f0941) (w 0x21f417b82e505be 0x31dc3b28ad30336 0x212c018802f005a 0x400688470546)))) (q (q (q (w 0x22a006c0110dbe 0x14c40028c171676 0xd9c25084af110a 0xb9416f864d158a) (w 0xb4006883705ea 0x44258031005e 0x232006c0110dbe 0x21f40e2886d0a7a)) (q (w 0x20dc01380631386 0x1b7c006897f000e 0x212c018802f0022 0x3600088810d06) (w 0x2afc1c48a09152d 0x46015802d0f22 0xa72006c00d10d1 0x8e4258d8105d6))) (q (q (w 0x21c2012c57110e1 0x2a7443e402794ae 0x176c02583fe807f 0x1c6ed89da8097) (w 0x13603d80830102 0x16a400b871b15dd 0x12443c885d0506 0x276c41f868f00ba)) (q (w 0x20c0408897000e 0x134002887100f6 0xfc17e82fb112e 0x270c4bf884b10fa) (w 0x3a4c3374017801a 0x344258319013e 0xfe00b866512fe 0x2e540d18e2b19bd))))) (q (q (q (q (w 0x19ac40a8791157e 0xbc01683f3108e 0x12600680011096 0x30dc028801510f1) (w 0x21c4024803f0b4e 0x1a3c4bf803103fa 0x5600680171386 0x20fc17c8ced112d)) (q (w 0x5c4bf884b002a 0x21c471581a2802b 0x39440a8abf172a 0x20fc600866b007f) (w 0x20dc1f982f9108e 0xb400a86df000e 0x25fc000884b005e 0x5c00689c30d1e))) (q (q (w 0x17a452b804a802b 0x212c41f88710fbe 0x270c3478031149e 0x27c0c74049801a) (w 0x199442588970632 0x19bc40a879103fa 0x21744bf80490b56 0x54436800d0012)) (q (w 0x3854438404b802e 0xfcc42382a3154a 0x19bc40a8abf0096 0x293c42e80490b56) (w 0x212c017802d0012 0x21b400b868f0002 0x264e1800d002a 0x28f433580c7007d)))) (q (q (q (w 0xbe4423883f0546 0x1b7c003883707e6 0x212c017802d0012 0x270c347897f0002) (w 0x10d2004c017001a 0x400388370022 0x5642582b3108e 0x38a441f8c8f1085)) (q (w 0x9b40c480e50426 0x441c38389112e 0x276c33588150f22 0xa7c1598847002a) (w 0x270c00b800905ca 0x1ec017802b005a 0x442580830102 0x2a004c97f001a))) (q (q (w 0x2cf41c38b77046a 0x1df45698791157e 0x28f43358809102a 0xc34488570042) (w 0xba414f82b3108e 0x25fc00486b706fa 0x20c040802f005a 0xe000831b1096)) (q (w 0xbdc44b819b10f9 0x9c43c400985ea 0x17c42cb87cd152a 0x31dc3b28ad30d7a) (w 0x1b7c344800d0062 0xc01188470002 0x18c434400b805e 0x392008c02f0062)))))))) (q (q (q (q (q (q (q (w 0x2bc06381170352 0x20dc008887d147a 0x1b7c004802b0016 0x8c42380010546) (w 0x2e425802d0006 0x4600188a11095 0x21a200ac0bb1479 0x39400a88370ed2)) (q (w 0x192c4238031061a 0x5e016802f05ca 0x2e540d1805510e1 0x19ac0578815157e) (w 0xd4429482a3147a 0x20fc44b801501ca 0x21f400b82f305ea 0x34425800b0022))) (q (q (w 0xc01188470546 0x2436f400b8002 0x8c42382a3073a 0xd9c71a800d0002) (w 0x212c00580031386 0x2400a80e48013 0xbd417b889710fa 0x2c4e183671c6a)) (q (w 0xc01188470546 0x212c04d80011096 0xe2c888748003 0xce4423811b12fd) (w 0x215c42f80210122 0x2634a86b30002 0x354005c0f9108d 0x10bc2718039015e)))) (q (q (q (w 0xb457284990cb6 0x3600080810062 0x21a2008c0f90001 0x3a5c421400d801a) (w 0x1c8c5748878802b 0x192c6c7812b1102 0x20fc4bf8353059a 0xaec0688033060a)) (q (w 0xcc182883f002a 0x1ec0bc81bb01a2 0xaec00686df0102 0x25fc33588150f22) (w 0x317c56a4015800a 0x5408c80d101ca 0x25fc33588130fae 0x14018802b005a))) (q (q (w 0x5615d800d0dbe 0x204c3eb8c5f0aad 0x19ac00bc031005a 0x5e40d480e509fe) (w 0xb400a8301023e 0x3436f80050056 0x6a45f6897e802b 0x1b7c00284ff01ca)) (q (w 0x5e400b8179001a 0xffa006c66b000a 0xd3c2f582310492 0x21c40d186f1010a) (w 0x5e041883f03a2 0x464011c0af14b9 0x19ac40a8abf001a 0xac0168015108e))))) (q (q (q (q (w 0x1924358400d8002 0x9e3218d66802b 0x24019c5e110e1 0x305c049888110f2) (w 0x196c442810b12d6 0x20c040807b15ca 0x1264298880915a6 0x38e2004c031005a)) (q (w 0x22041a880151912 0x13fc27e885301ca 0x1400486df000e 0x225c335886909e2) (w 0x2ffc0724009801a 0xd2c1a489651102 0x138c0aa4015866a 0x127201ccb6d085e))) (q (q (w 0x5401c865b17d6 0x5e44058a890102 0x62c072819710a6 0xb424c85310aae) (w 0x204c3eb80090062 0x1400688970cd6 0x1b7c22b8dba807f 0xc40168ae5093a)) (q (w 0x42c19b896a8093 0x12432d88850072 0x214c072803f108e 0x155c0bc81970316) (w 0xb443484990a62 0x20c040807b0062 0x29644048ad3000a 0x19ac40987d71016)))) (q (q (q (w 0xe6004800d112e 0x2e057800b0001 0x2b940ba8db70dbd 0x41688031005a) (w 0x138c013403f815e 0x22145b6842f08e2 0xfc072865b1b42 0x126429885570316)) (q (w 0xb4057800b10d2 0x2b4c00280810062 0x1f5c4058a591012 0x3444b866b1026) (w 0x2022004c0390012 0x2e000866b147e 0x42006cb4910e9 0x2e44b800b01ee))) (q (q (w 0x46015802f1655 0x20fc0068b8d0001 0x202453a802f0022 0x65c42988690cd6) (w 0x2c4238897000a 0x13c20d84d0801b 0x4ea008c0d70a4e 0x13c0aa806b17f2)) (q (w 0x4406b808100f6 0x1ac2ee8870804f 0x36bc0a9403980f6 0xffc013847f0072) (w 0x2a2400a80d70102 0x134c008866b1016 0x214c0c580e50012 0x5e444b8005032e)))))) (q (q (q (q (q (w 0x316c16640118cca 0xe60aa84eb004f 0x117c06b80110a2a 0x211c00a800d09a6) (w 0x62c42980e50016 0xc40168179032e 0x2a2400480050cca 0x21a444b866b1016)) (q (w 0xb406b80388017 0x68a006c45f0062 0x10ec03688790112 0x109408183d7087a) (w 0x1ec441f8c37008e 0x217c26883a9076e 0x225c002866510ae 0x1a4072885d0002))) (q (q (w 0xbc029401180f6 0x2ebc41f82ff094a 0x1bd40068011015e 0x204c3d188150ea6) (w 0x24252885d0016 0x2a2400a83f510d2 0x1444b866b1016 0x1d7c014820c801b)) (q (w 0x344a008c047027e 0xf4c21e80110032 0x11c5d7818307ae 0xea43d8883f186e) (w 0x340db80d709a2 0x1ec42b885f002a 0x29d400286650102 0x20543a986f51012)))) (q (q (q (w 0x204c3d1880b1512 0x2c00088970cd6 0x21a400484a510ba 0x1e440058388801b) (w 0x464bf866b102a 0x1fc429400d801a 0x2ffc24a864712d6 0x138c07288810942)) (q (w 0x3428a84810a26 0x20403d8031005a 0x202c54480050106 0x21a4004845f0cd6) (w 0x155c2988026801b 0xc401684f10902 0x2422f88130fae 0x202c544801510d2))) (q (q (w 0x21e200cc0050cd6 0x14c421785590b2a 0xbc016865f0942 0x117c00280810062) (w 0x1ec45c6883e804f 0x220466280e501ae 0x1284298842f0732 0x40408031005a)) (q (w 0x9c3e6845f000a 0xbfc5d7883e804f 0x191c16682c7015e 0x1400a8019004e) (w 0x205437a880914ea 0x204c3eb880b1512 0x217400588970cd6 0x344348009094a))))) (q (q (q (q (w 0x2194442400d8022 0x128432f865b0f9a 0xc401685590a62 0x21e462381a28023) (w 0x171404380110026 0x6642b885f0042 0x1eac39d8217107d 0x19fc28088790346)) (q (w 0x1a9c35580110026 0x215c42f8021010e 0x4e032802f0056 0x270c013c65b0941) (w 0xb42ab8c2b0a62 0x19ac40987d70062 0x220400c80248053 0x202c5448abf000a))) (q (q (w 0x204438688130fae 0x3442380bf08be 0x217433588150dea 0x225c4348009094a) (w 0x190c73140198016 0xc40168b510d66 0x2b8c1ff40258102 0x117c01285130a4a)) (q (w 0xcc43c402590d2 0x6401285c50022 0x1c3440987d7000a 0x117c005866b1022) (w 0x21a400484a510ba 0x66037897e8023 0x215c42f802106a2 0xd3400c40258002)))) (q (q (q (w 0x4c351800f0346 0x39401288810052 0x4451e82bf0176 0x21740068847017e) (w 0x217c010845f094a 0x2afc004800510ae 0x202c54488150dea 0x204438688130fae)) (q (w 0x21a400088970cd6 0x5ec423400d8016 0x1c4298001002a 0xad41e786de801f) (w 0x20fc17f83b48023 0xe4c3e68001171a 0x155c298802d0022 0x1f5c52c880914ea))) (q (q (w 0x134c00588691026 0x1c42986650012 0x2a2400686df001e 0x19ac40a8abf1016) (w 0x1a546bc8005112e 0x2a2400686df001e 0x19ac40a8abf1016 0x2dfa008c005112e)) (q (w 0x2c8c41f40139742 0x75200cc87903ca 0x297c25086cb0c9a 0xb44e18ba10cb6) (w 0x15a2012c8690062 0x1c1c3e680c10802 0x19142c7847108de 0xbc42f802108ae))))))) (q (q (q (q (q (q (w 0x62014ca591b72 0xa41c987cd0bea 0x2c9c34480610be2 0x14c421980250a66) (w 0x401685570ab6 0x66003885310d2 0xb4250864316fd 0x16043e640298062)) (q (w 0x115c322858f0e0e 0x42c2f885310052 0x4c593868900c2 0x444b2801909e2) (w 0x20245698a75005e 0x2c43488130fae 0x214c332800909a6 0x3436f800f000e))) (q (q (w 0x205455f880b1512 0x1444b80010cd6 0xac626846e8023 0x11da00cca590062) (w 0x191c1f083a914a6 0xb400c84570942 0x3c52c80310056 0x205455f880b1512)) (q (w 0x10cc29884fd0cd6 0x220427e8d510ab6 0x21a440987d70022 0x199400484d30016) (w 0x225c335800d0dbe 0x66c423400b800a 0x225c00686df0016 0x13c446988808017)))) (q (q (q (w 0x3c52c847117c6 0x205455f880b1512 0x2afc0078a530cd6 0x19ac4058a89102a) (w 0x211c31f829f112e 0x2c154896b0542 0x20403d80830002 0x36bc072400d800a)) (q (w 0x220200cc0b90023 0x1c4c067803700e6 0x8405780190dc2 0x18ec14f889710ae) (w 0xa8442382ad0556 0x400582a912d6 0x197c3e6859f000a 0x14c4016845f0942))) (q (q (w 0x276c252885d0062 0x1ec0418081001a 0x206200cc8690012 0xf402186bd0bfe) (w 0xab4155863b020a 0x62c00840298002 0x197c3e680190052 0x117c25284a110ba)) (q (w 0x14c429a800d13b6 0x240028031005a 0x205437a880915a6 0x211c43488970cd6) (w 0x2c154896b0542 0x20403d80830002 0x19ac4048ad30d7e 0x134a006c00b0c76))))) (q (q (q (q (w 0xa7c004866512be 0x270c34d88690cb6 0x2c154896b001a 0x20403d80830002) (w 0x6614f864e8023 0x124401281c51101 0x129436f800f0032 0x2afc00480050022)) (q (w 0x19ac4058a89102a 0x21a432d863b112e 0x25ac00689c30d36 0x20c000800b0552) (w 0x21a2005c08100f6 0x3600580090952 0x3e017802b0f35 0x211c0688301022d))) (q (q (w 0x460d4802b005a 0x14ac0d185eb1be5 0x20fc00b81d110e2 0x242598351001a) (w 0x205455f80af125a 0x400580110cd6 0xac01681170432 0x5e00581a9005e)) (q (w 0x7942f88c5d10e9 0x74413d820b168e 0xec43c885b1086 0xd440d48031005e) (w 0x30dc0888acb0ff6 0x5c185883f10e2 0x4008866b000a 0x24259885d001a)))) (q (q (q (w 0x2607288690016 0xa8451e8067057d 0x841828847002f 0x202453a885710be) (w 0x19ac40a8abf0f22 0x45c000800512fe 0x66005802b005a 0xa7c3238b8d16e1)) (q (w 0x20fc1898357059a 0xac01681170032 0x29d40058031005e 0xb44332866b1012) (w 0x1e440728b7b0002 0x244bf866b102a 0x205455f80228013 0x34400080198cd6))) (q (q (w 0x2607280090016 0x215c42f8021002d 0x2afc3c8880914ea 0x44bf866b102a) (w 0x2c06882cc802f 0x5c423833d1b1e 0x1b7c002812b12d6 0x20c0048881001a)) (q (w 0x5e072808100f6 0x1eac007873b107d 0x10433f84070346 0x30cc02f86ab057e) (w 0x217c010801d038a 0x205455f82a110ae 0x202c52c80451512 0x220427e80010cd6)))))) (q (q (q (q (q (w 0x5c00880050012 0x3436f800b01ca 0x115c01388688013 0x1282007c031005a) (w 0x25fa008c65b17d6 0x5e0028009092a 0x5c00a8dfd0015 0x14335880b1512)) (q (w 0x150420e852c8017 0x42c4e1801315ea 0xc401684a10a62 0x363c5ff888110d2) (w 0x5400586470c9a 0x340028009027a 0x2a244048ad3002e 0x211a002c66b1016))) (q (q (w 0x205455f800514e2 0x1b7c00480010cd6 0x10542154005801a 0x126433388848013) (w 0xb44018802d1aaa 0x141c02d400b8002 0x1f243e38a61006a 0x5140708ba90b72)) (q (w 0x1804030810b167a 0x1df442b885f0042 0x29d44c182a915a6 0x202405e84e10002) (w 0x92006c80b14b2 0x4e43489c30a7a 0xa443828187107d 0x9645d481a30f96)))) (q (q (q (w 0x12ac42e8b27001a 0x225c05e89830016 0xbc015885f0042 0x1bd453a88690a92) (w 0x42c0308a59102a 0x1c4440834b0026 0x2b4c002880b1512 0x2e000866b1012)) (q (w 0x14c400584af0931 0x22041a580130216 0x14018802d00e2 0x2a244048ad310d2) (w 0x47a005c66b1016 0xb425781b30602 0x36c03f400d8056 0x25ac6c78467027a))) (q (q (w 0x20403d80830016 0x2e0028869001a 0x4e018802f18b9 0xa5c41f81e500ad) (w 0x56000839504da 0xd404a83ab077d 0xca402185b9020a 0x1c14255812d10ba)) (q (w 0x1f2c24c8799165a 0x332412c87c90f8e 0x1845d480e10a62 0x260c3008b270216) (w 0xc4010802d0552 0x215c09a800110d2 0x5e002854910be 0xeac01a85f90005))))) (q (q (q (q (w 0x10c0828095077e 0x205437a885710be 0x296466488130f46 0x12ac42e85f11016) (w 0xc401685310932 0x1e643e3800510d2 0xf43c240038f92 0x674382810504b2)) (q (w 0x1f2c3e7873f0006 0x29d40108ba90f8e 0x435e88150dea 0x215c09a880915a6) (w 0x202c52c854910be 0x1264255885d0cd6 0x21a4018802d0a62 0x220460b8d31000a))) (q (q (w 0x4d400b896b04f2 0x20403d885710be 0x1df453a85490106 0x205437a880915a6) (w 0x204c3d1880b14b2 0x21a400688970cd6 0x2c0728001000a 0x24121400390a6)) (q (w 0x192427881570406 0x12ac238813b0c9a 0x12640078a5f0942 0x270c29e865b00ee) (w 0x1ec018802d0006 0x202c52c88690102 0xd2400281af0cd6 0xe429800b01ca)))) (q (q (q (w 0xb44e1853d0021 0x261a488690062 0x1f3454a801510f1 0x1264255885d0026) (w 0x42c03085310be2 0xc401689650702 0x416880830102 0x2bc0048db30d6e)) (q (w 0x3940d783490006 0x1d4c00688970016 0x19ac4048ad3102a 0xe002886910a6) (w 0x126429e80971109 0xc0038837095e 0xc4016846710d2 0xcbc4b54003800a))) (q (q (w 0xdfc33e86891102 0x4168838302b6 0xb424c810d0a62 0x196c442801f0062) (w 0x276c251845f1c72 0x1ec04180810006 0xcd43fe4007800a 0x2b4c085896b051e)) (q (w 0x19ac03a88091102 0x434442800710a6 0x1264321865b0a62 0x7c22f84a31c72) (w 0x276c0028031005a 0x1ec04180810006 0xe244bf400390d2 0x2bc08c81790366))))))))) (q (q (q (q (w 0x108441b8a3d0976 0xa84002802b005a 0x19ac40a8abf0f22 0x1e0008003108e) (w 0x39428e835f10d1 0x144b280070013 0x2e2518868800f 0x8c003400d800a)) (q (w 0x19ac40a8abf001a 0x1e0008003108e 0x40018019108d 0x220418b89c2801b) (w 0x16443881a30036 0x45c185883f172a 0x28f400e82bf106e 0x217c010802d02f6))) (q (q (w 0x29d4150802b10ae 0x2afc4048ad30efa 0x19ac4058a59102a 0x25940008003108e) (w 0x140d780070dbe 0x5741c4400d801a 0x2ddc54b80cd0fea 0x29d442b885f0042)) (q (w 0x205455f87911012 0x400188470cd6 0x29c4072400f92ca 0x1b7c0078853001a) (w 0x19ac40a8abf000e 0x1e0008003108e 0x276c41b84bb0579 0xac01680c70176)))) (q (q (q (w 0x2bc041808100f6 0x2c0578009001b 0x211c00082a1147a 0x2642980050006) (w 0x17c2e380790f55 0x217c43c885b1102 0x39942b986df10ae 0x2a9439d88710346)) (q (w 0x51c08b830b107e 0x1b7c0bd80b7106e 0x3940d783370012 0x28f415f80af001a) (w 0xac42b8021005a 0x205455f82a1000a 0x211c335880b1512 0x214c00380010006))) (q (q (w 0x217c010811a800b 0xc423866b10ae 0x643e80050002 0xe3e087d91c62) (w 0xc401684a700f9 0x600187d90002 0x83a31b19 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h50 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1186035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R Z4142 u43 43),Z973,Z973⟩,(R u37 Z1906 37),Z2829⟩,⟨⟨(R u71 Z327 71),Z3936,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1199,Z2156,(R u57 Z3111 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4002,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1432,Z2343,Z3384⟩,⟨⟨Z764,Z4067,Z764,Z764⟩,Z1605,Z2607,Z3593⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1025,Z4158,Z1025,Z1025⟩,Z1958,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z368 71),Z3953,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1239 57),Z2222,Z3158⟩,⟨⟨Z598,Z4018,Z598,Z598⟩,(R (R Z1469 u30 30) u31 31),Z2370,Z3434⟩,⟨⟨Z788,Z4085,Z788,Z788⟩,(R u37 (R u1 Z1678 1) 37),Z2656,Z3654⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,(R Z1097 u30 30),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z455,Z3969,Z455,Z455⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2265,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z656,Z4034,Z656,Z656⟩,Z1534,Z2420,Z3488⟩,⟨⟨(R u1 Z814 1),Z4101,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1799,(R u101 Z2736 101),Z3733⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3920,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u121 Z3040 121)⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,Z1389,Z2299,Z3323⟩,⟨⟨(R u7 Z716 7),Z4050,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1582,(R Z2485 u128 128),Z3534⟩,⟨⟨Z922,(R Z4120 u50 50),Z922,Z922⟩,(R Z1867 u116 116),Z2790,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z991 u28 28),(R Z4146 u43 43),(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1912 37),Z2841⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,Z1205,(R Z2166 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z576,Z4006,Z576,Z576⟩,Z1436,Z2348,Z3390⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z2618 u59 59),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u5 5),Z4163,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 (R u7 Z1974 7) 37),Z2888⟩,⟨⟨(R u1 Z392 1),Z3957,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1248 57),Z2253,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z609,Z4022,Z609,Z609⟩,(R Z1473 u31 31),Z2374,Z3443⟩,⟨⟨Z796,Z4089,Z796,Z796⟩,Z1712,Z2666,Z3663⟩⟩,⟨⟨⟨Z164,Z3905,Z164,Z164⟩,(R Z1127 u82 82),Z2051,(R u121 Z2940 121)⟩,⟨⟨Z460,(R Z3974 u50 50),Z460,Z460⟩,(R Z1337 u122 122),Z2269,Z3257⟩,⟨⟨(R Z675 u30 30),Z4038,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1538,Z2435,Z3503⟩,⟨⟨(R u1 Z830 1),(R Z4106 u43 43),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1818,Z2762,Z3753⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3924 u43 43),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1174 71),Z2122,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z519 u43 43),Z3990,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1393,(R u101 Z2311 101),Z3328⟩,⟨⟨(R u71 Z739 71),Z4054,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1588,(R u57 Z2503 57),Z3566⟩,⟨⟨Z932,Z4126,Z932,Z932⟩,(R u37 Z1874 37),Z2796,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u28 28),Z4150,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1933 101),Z2856⟩,⟨⟨(R u7 Z341 7),Z3944,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,Z2197,(R u121 Z3136 121)⟩,⟨⟨Z588,Z4010,Z588,Z588⟩,Z1441,Z2359,Z3413⟩,⟨⟨Z774,Z4076,Z774,Z774⟩,Z1633,(R (R Z2643 u113 113) u116 116),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1075 u69 69) u81 81),(R u101 (R u71 Z2000 71) 101),(R Z2909 u128 128)⟩,⟨⟨Z443,Z3961,Z443,Z443⟩,(R u57 Z1254 57),Z2257,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z628,(R Z4026 u43 43),Z628,Z628⟩,Z1498,Z2382,Z3452⟩,⟨⟨Z802,Z4093,Z802,Z802⟩,Z1752,(R u37 Z2703 37),Z3670⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3909,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1135 7),Z2057,(R u121 Z3026 121)⟩,⟨⟨Z478,Z3978,Z478,Z478⟩,Z1341,Z2274,(R Z3261 u128 128)⟩,⟨⟨Z694,(R Z4042 u43 43),Z694,Z694⟩,Z1542,Z2450,Z3512⟩,⟨⟨Z875,Z4110,Z875,Z875⟩,(R Z1840 u44 44),Z2773,Z3758⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3928 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1184,(R (R Z2140 u44 44) u58 58),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z540 u73 73),Z3994,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1424,Z2329,Z3335⟩,⟨⟨(R u71 Z746 71),(R Z4059 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1592,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3572⟩,⟨⟨Z943,Z4133,Z943,Z943⟩,(R u37 Z1885 37),Z2806,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4154 u50 50),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R u101 Z1937 101),Z2863⟩,⟨⟨Z360,Z3948,Z360,Z360⟩,Z1227,Z2218,(R u121 Z3143 121)⟩,⟨⟨Z594,Z4014,Z594,Z594⟩,Z1446,Z2366,Z3427⟩,⟨⟨Z778,Z4080,Z778,Z778⟩,Z1659,Z2652,Z3645⟩⟩,⟨⟨⟨Z154,Z3897,Z154,Z154⟩,Z1080,Z2026,(R u57 Z2924 57)⟩,⟨⟨Z451,Z3965,Z451,Z451⟩,(R (R Z1282 u73 73) u81 81),Z2261,Z3225⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4030,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1530,(R Z2408 u43 43),Z3458⟩,⟨⟨Z807,Z4097,Z807,Z807⟩,(R Z1763 u66 66),(R u37 Z2716 37),Z3708⟩⟩,⟨⟨⟨Z261,Z3914,Z261,Z261⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3982,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2287 37),Z3319⟩,⟨⟨Z704,Z4046,Z704,Z704⟩,Z1546,(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨⟨(R Z887 u50 50),Z4114,(R Z887 u50 50),(R Z887 u50 50)⟩,Z1848,Z2781,Z3763⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3932,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,Z2144,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z548,Z3998,Z548,Z548⟩,Z1428,Z2336,Z3353⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,Z1598,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3578⟩,⟨⟨(R Z964 u81 81),Z4137,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u101 Z1898 101),Z2817,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z4143 u43 43),Z974,Z974⟩,(R u37 Z1907 37),Z2833⟩,⟨⟨(R u71 Z328 71),Z3937,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1200,Z2158,(R u57 Z3112 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4003,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1433,Z2345,Z3385⟩,⟨⟨Z765,Z4068,Z765,Z765⟩,Z1606,Z2613,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,Z4159,Z1028,Z1028⟩,(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z3954 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1242 57),Z2250,Z3166⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,(R (R Z1470 u30 30) u31 31),Z2371,Z3436⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,(R u101 (R u65 Z1692 65) 101),Z2657,Z3658⟩⟩,⟨⟨⟨Z159,Z3902,Z159,Z159⟩,(R Z1098 u30 30),Z2034,(R u121 Z2935 121)⟩,⟨⟨Z456,Z3971,Z456,Z456⟩,(R (R Z1312 u28 28) u58 58),Z2266,(R (R Z3237 u31 31) u59 59)⟩,⟨⟨Z659,Z4035,Z659,Z659⟩,Z1535,Z2427,Z3495⟩,⟨⟨(R u1 Z817 1),Z4102,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1813,(R u101 Z2742 101),Z3743⟩⟩,⟨⟨⟨Z287,Z3921,Z287,Z287⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨⟨Z499,Z3987,Z499,Z499⟩,Z1390,(R u101 Z2304 101),Z3324⟩,⟨⟨(R u7 Z720 7),Z4051,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1583,(R Z2486 u128 128),Z3545⟩,⟨⟨Z924,(R Z4121 u50 50),Z924,Z924⟩,(R Z1868 u116 116),Z2792,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z992 u28 28),(R Z4147 u50 50),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1913 37),Z2843⟩,⟨⟨(R u7 Z337 7),Z3941,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1215,(R Z2167 u122 122),(R u57 Z3123 57)⟩,⟨⟨Z579,Z4007,Z579,Z579⟩,Z1437,Z2353,Z3395⟩,⟨⟨Z771,(R Z4073 u50 50),Z771,Z771⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2620 u59 59),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u5 5),Z4164,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 (R u71 Z1988 71) 101),Z2895⟩,⟨⟨(R u1 Z395 1),Z3958,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1250 57),Z2254,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z620 u5 5),Z4023,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1476,Z2375,Z3445⟩,⟨⟨Z797,Z4090,Z797,Z797⟩,Z1723,Z2667,Z3665⟩⟩,⟨⟨⟨Z184,Z3906,Z184,Z184⟩,(R Z1128 u82 82),Z2052,(R u121 Z2941 121)⟩,⟨⟨Z461,Z3975,Z461,Z461⟩,(R (R Z1338 u82 82) u122 122),Z2270,(R Z3258 u128 128)⟩,⟨⟨(R Z678 u30 30),Z4039,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1539,Z2437,Z3508⟩,⟨⟨Z865,Z4107,Z865,Z865⟩,Z1830,Z2767,Z3754⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3925,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1175 71),Z2124,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z526,(R Z3991 u43 43),Z526,Z526⟩,Z1421,(R u101 Z2317 101),Z3331⟩,⟨⟨(R u71 Z740 71),Z4055,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1589,(R u57 Z2506 57),Z3568⟩,⟨⟨Z935,Z4128,Z935,Z935⟩,(R u37 Z1880 37),Z2797,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u82 82),Z4151,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u101 Z1934 101),Z2859⟩,⟨⟨(R u7 Z342 7),Z3945,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1223,Z2201,(R u121 Z3137 121)⟩,⟨⟨Z589,(R Z4011 u50 50),Z589,Z589⟩,Z1442,Z2361,Z3417⟩,⟨⟨Z775,Z4077,Z775,Z775⟩,(R Z1655 u128 128),(R (R Z2644 u113 113) u116 116),Z3620⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z1076,Z2011,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z444,Z3962,Z444,Z444⟩,(R u121 Z1265 121),Z2258,(R Z3209 u122 122)⟩,⟨⟨Z629,Z4027,Z629,Z629⟩,Z1499,Z2385,Z3454⟩,⟨⟨Z803,Z4094,Z803,Z803⟩,Z1755,(R u37 Z2706 37),Z3689⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3910,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1139 7),Z2059,(R u121 Z3027 121)⟩,⟨⟨Z479,Z3979,Z479,Z479⟩,Z1355,Z2275,(R Z3262 u128 128)⟩,⟨⟨Z699,Z4043,Z699,Z699⟩,Z1543,(R (R Z2456 u44 44) u64 64),Z3515⟩,⟨⟨Z876,Z4111,Z876,Z876⟩,(R Z1842 u44 44),(R Z2776 u50 50),Z3759⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3929,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1187,(R (R Z2141 u44 44) u58 58),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z541 u73 73),Z3995,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1425,Z2330,Z3337⟩,⟨⟨(R u71 Z748 71),Z4060,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1594,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3574⟩,⟨⟨Z948,(R Z4134 u50 50),Z948,Z948⟩,(R u37 (R Z1888 u5 5) 37),Z2808,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1021 u116 116),(R Z4155 u50 50),(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u101 Z1938 101),Z2866⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,Z2219,(R u121 Z3144 121)⟩,⟨⟨Z595,Z4015,Z595,Z595⟩,Z1447,Z2367,Z3430⟩,⟨⟨Z780,Z4082,Z780,Z780⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3647⟩⟩,⟨⟨⟨Z155,Z3898,Z155,Z155⟩,Z1083,Z2028,(R u57 Z2925 57)⟩,⟨⟨Z452,Z3966,Z452,Z452⟩,Z1288,Z2262,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4031,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1531,Z2411,Z3469⟩,⟨⟨Z808,Z4098,Z808,Z808⟩,Z1765,(R u37 Z2719 37),Z3710⟩⟩,⟨⟨⟨Z264,Z3915,Z264,Z264⟩,(R u71 Z1161 71),(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3983,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u37 Z2291 37),Z3320⟩,⟨⟨(R u7 Z707 7),Z4047,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1547,(R (R Z2461 u44 44) u64 64),Z3528⟩,⟨⟨(R Z889 u50 50),Z4115,(R Z889 u50 50),(R Z889 u50 50)⟩,Z1849,Z2784,Z3764⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3933,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1195,Z2148,Z3105⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,Z1429,Z2340,Z3372⟩,⟨⟨Z759,Z4064,Z759,Z759⟩,Z1600,Z2594,Z3579⟩,⟨⟨(R Z966 u81 81),Z4138,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u101 Z1899 101),Z2819,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R Z4144 u43 43),Z976,Z976⟩,(R u37 Z1910 37),Z2834⟩,⟨⟨(R u71 Z330 71),Z3938,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1201,Z2161,(R u57 Z3116 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4004,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1434,Z2346,Z3386⟩,⟨⟨Z768,Z4070,Z768,Z768⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z2615 u59 59),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4160,Z1032,Z1032⟩,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1244 57),Z2251,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z602,Z4020,Z602,Z602⟩,(R (R Z1471 u30 30) u31 31),Z2372,Z3437⟩,⟨⟨Z791,(R Z4087 u43 43),Z791,Z791⟩,(R u101 (R u65 Z1698 65) 101),Z2664,Z3660⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,(R Z1102 u30 30),Z2035,(R u121 Z2937 121)⟩,⟨⟨Z457,(R Z3972 u43 43),Z457,Z457⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2267,Z3251⟩,⟨⟨Z670,Z4036,Z670,Z670⟩,Z1536,Z2430,Z3500⟩,⟨⟨(R u1 Z821 1),Z4103,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1814,Z2753,Z3746⟩⟩,⟨⟨⟨Z288,Z3922,Z288,Z288⟩,(R u71 Z1171 71),(R Z2112 u73 73),Z3052⟩,⟨⟨Z514,Z3988,Z514,Z514⟩,Z1391,(R u101 Z2307 101),Z3325⟩,⟨⟨(R u7 Z723 7),Z4052,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,(R Z2487 u128 128),Z3563⟩,⟨⟨Z926,Z4122,Z926,Z926⟩,(R Z1869 u116 116),Z2793,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3860,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R Z994 u28 28),Z4148,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1915 37),Z2850⟩,⟨⟨(R u7 Z339 7),Z3942,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1217,(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z582,Z4008,Z582,Z582⟩,Z1438,Z2356,Z3397⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2641 u113 113) u116 116),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z4165,Z1051,Z1051⟩,(R u101 (R u71 Z1997 71) 101),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R u1 Z398 1),Z3959,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1251 57),Z2255,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4024,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1495,Z2377,Z3446⟩,⟨⟨Z799,(R Z4091 u50 50),Z799,Z799⟩,Z1727,(R Z2668 u50 50),Z3666⟩⟩,⟨⟨⟨Z185,Z3907,Z185,Z185⟩,Z1129,Z2054,(R u121 Z2944 121)⟩,⟨⟨Z462,Z3976,Z462,Z462⟩,(R (R Z1339 u82 82) u122 122),Z2271,(R Z3259 u128 128)⟩,⟨⟨Z682,Z4040,Z682,Z682⟩,Z1540,Z2439,Z3509⟩,⟨⟨Z866,(R Z4108 u50 50),Z866,Z866⟩,Z1831,Z2768,Z3756⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3926,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1182,Z2135,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,Z1422,(R u101 Z2320 101),Z3333⟩,⟨⟨(R u71 Z742 71),Z4056,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1590,(R Z2511 u50 50),Z3569⟩,⟨⟨Z938,Z4130,Z938,Z938⟩,(R u37 Z1882 37),Z2799,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u82 82) u116 116),Z4152,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u101 Z1935 101),Z2860⟩,⟨⟨(R u7 Z343 7),Z3946,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1224,Z2205,(R u121 Z3138 121)⟩,⟨⟨Z591,Z4012,Z591,Z591⟩,Z1443,Z2362,Z3424⟩,⟨⟨Z776,Z4078,Z776,Z776⟩,(R Z1656 u128 128),(R Z2645 u116 116),Z3632⟩⟩,⟨⟨⟨Z152,Z3895,Z152,Z152⟩,Z1077,Z2022,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z446,Z3963,Z446,Z446⟩,(R u121 Z1268 121),Z2259,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z635,(R Z4028 u50 50),Z635,Z635⟩,Z1527,Z2392,Z3455⟩,⟨⟨Z805,Z4095,Z805,Z805⟩,(R Z1760 u66 66),(R u37 Z2710 37),Z3690⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3912,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1141 7),Z2060,(R u121 Z3028 121)⟩,⟨⟨Z482,Z3980,Z482,Z482⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u37 Z2278 37),Z3317⟩,⟨⟨Z701,(R Z4044 u50 50),Z701,Z701⟩,Z1544,(R Z2457 u44 44),Z3519⟩,⟨⟨Z878,Z4112,Z878,Z878⟩,(R Z1843 u44 44),(R Z2778 u50 50),Z3760⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3930,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1191,(R Z2142 u58 58),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z546,Z3996,Z546,Z546⟩,Z1426,Z2332,Z3339⟩,⟨⟨(R u71 Z749 71),Z4061,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1595,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3575⟩,⟨⟨Z952,Z4135,Z952,Z952⟩,(R u101 Z1891 101),Z2811,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1022 u82 82) u116 116),(R Z4156 u50 50),(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u101 Z1939 101),Z2869⟩,⟨⟨(R u71 Z366 71),Z3951,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1232,Z2220,(R u121 Z3149 121)⟩,⟨⟨Z596,Z4016,Z596,Z596⟩,Z1467,Z2368,Z3432⟩,⟨⟨Z782,Z4083,Z782,Z782⟩,(R u37 (R u1 Z1672 1) 37),Z2654,Z3651⟩⟩,⟨⟨⟨Z156,Z3899,Z156,Z156⟩,Z1088,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z453,Z3967,Z453,Z453⟩,(R (R Z1309 u28 28) u30 30),Z2263,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z652,Z4032,Z652,Z652⟩,Z1532,Z2414,Z3470⟩,⟨⟨Z809,Z4099,Z809,Z809⟩,(R Z1787 u43 43),Z2722,Z3713⟩⟩,⟨⟨⟨Z267,Z3916,Z267,Z267⟩,(R u71 Z1163 71),(R Z2086 u43 43),(R u121 Z3038 121)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3984,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1373,(R u37 Z2294 37),Z3321⟩,⟨⟨(R u7 Z710 7),Z4048,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1580,(R Z2482 u128 128),Z3530⟩,⟨⟨Z917,(R Z4116 u43 43),Z917,Z917⟩,Z1855,Z2786,Z3767⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3934,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2152,(R u57 Z3106 57)⟩,⟨⟨Z557,Z4000,Z557,Z557⟩,Z1430,Z2341,Z3380⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,Z1603,Z2601,Z3589⟩,⟨⟨Z970,(R Z4140 u43 43),Z970,Z970⟩,(R u101 Z1901 101),Z2821,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,(R Z4145 u43 43),Z982,Z982⟩,(R u37 Z1911 37),Z2837⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1202,(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z575,Z4005,Z575,Z575⟩,Z1435,Z2347,Z3388⟩,⟨⟨Z769,(R Z4071 u43 43),Z769,Z769⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z2616 u59 59),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u5 5),Z4162,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z389 1),Z3956,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1245 57),Z2252,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4021,Z605,Z605⟩,(R Z1472 u30 30),Z2373,Z3439⟩,⟨⟨Z795,(R Z4088 u43 43),Z795,Z795⟩,(R u101 (R u65 Z1703 65) 101),Z2665,Z3661⟩⟩,⟨⟨⟨Z161,Z3904,Z161,Z161⟩,(R Z1124 u82 82),Z2048,(R u121 Z2938 121)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R (R Z1336 u82 82) u122 122),Z2268,Z3252⟩,⟨⟨(R Z673 u30 30),Z4037,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1537,Z2432,Z3501⟩,⟨⟨(R u1 Z823 1),Z4105,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1817,Z2755,Z3752⟩⟩,⟨⟨⟨Z293,(R Z3923 u43 43),Z293,Z293⟩,(R u71 Z1172 71),Z2117,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z515 u43 43),Z3989,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1392,(R u101 Z2310 101),Z3327⟩,⟨⟨(R u71 Z736 71),Z4053,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1586,(R u57 Z2499 57),Z3564⟩,⟨⟨Z928,Z4124,Z928,Z928⟩,(R Z1870 u116 116),Z2794,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u28 28),Z4149,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1932 101),Z2855⟩,⟨⟨(R u7 Z340 7),Z3943,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,(R Z2169 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z583,(R Z4009 u43 43),Z583,Z583⟩,Z1440,Z2358,Z3412⟩,⟨⟨Z773,Z4075,Z773,Z773⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2642 u113 113) u116 116),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u69 69) u81 81),Z4167,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 (R u71 Z1999 71) 101),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,(R u57 Z1253 57),Z2256,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4025,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1496,Z2379,Z3449⟩,⟨⟨Z800,(R Z4092 u50 50),Z800,Z800⟩,(R Z1735 u50 50),Z2700,Z3668⟩⟩,⟨⟨⟨Z187,Z3908,Z187,Z187⟩,(R u7 Z1132 7),Z2055,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z465,Z3977,Z465,Z465⟩,(R (R Z1340 u82 82) u122 122),Z2273,(R Z3260 u128 128)⟩,⟨⟨Z690,Z4041,Z690,Z690⟩,Z1541,Z2444,Z3510⟩,⟨⟨Z869,Z4109,Z869,Z869⟩,(R Z1839 u44 44),Z2769,Z3757⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3927 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1183,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z538,(R Z3993 u50 50),Z538,Z538⟩,Z1423,Z2325,Z3334⟩,⟨⟨(R u71 Z745 71),(R Z4057 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1591,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3570⟩,⟨⟨Z940,(R Z4132 u43 43),Z940,Z940⟩,(R u37 Z1883 37),Z2802,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u116 116),(R Z4153 u50 50),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u101 Z1936 101),Z2862⟩,⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1226,Z2217,(R u121 Z3142 121)⟩,⟨⟨Z593,Z4013,Z593,Z593⟩,Z1445,Z2365,Z3425⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R Z1658 u128 128),(R Z2646 u113 113),Z3633⟩⟩,⟨⟨⟨Z153,Z3896,Z153,Z153⟩,Z1079,Z2025,(R u57 Z2923 57)⟩,⟨⟨Z450,Z3964,Z450,Z450⟩,(R u121 Z1274 121),Z2260,Z3211⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4029,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1529,(R Z2404 u43 43),Z3456⟩,⟨⟨Z806,Z4096,Z806,Z806⟩,(R Z1761 u66 66),(R u37 Z2712 37),Z3699⟩⟩,⟨⟨⟨Z247,Z3913,Z247,Z247⟩,(R u7 Z1145 7),Z2064,(R u121 Z3029 121)⟩,⟨⟨Z485,Z3981,Z485,Z485⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u37 Z2285 37),Z3318⟩,⟨⟨Z702,Z4045,Z702,Z702⟩,Z1545,(R (R Z2458 u44 44) u64 64),Z3522⟩,⟨⟨Z881,Z4113,Z881,Z881⟩,(R Z1844 u44 44),Z2780,Z3762⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3931,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1193,(R (R Z2143 u44 44) u58 58),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z547,Z3997,Z547,Z547⟩,Z1427,Z2335,Z3341⟩,⟨⟨(R u71 Z751 71),Z4062,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1597,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3577⟩,⟨⟨Z961,Z4136,Z961,Z961⟩,(R u101 Z1892 101),Z2815,Z3824⟩⟩⟩,⟨⟨⟨⟨Z61,Z3875,Z61,Z61⟩,⟨Z1023,(R Z4157 u50 50),Z1023,Z1023⟩,Z1957,Z2872⟩,⟨⟨(R u71 Z367 71),(R Z3952 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1235,Z2221,(R u121 Z3150 121)⟩,⟨⟨Z597,Z4017,Z597,Z597⟩,(R (R Z1468 u30 30) u31 31),Z2369,Z3433⟩,⟨⟨Z785,Z4084,Z785,Z785⟩,(R u37 (R u1 Z1677 1) 37),Z2655,Z3653⟩⟩,⟨⟨⟨Z157,Z3900,Z157,Z157⟩,Z1089,Z2030,(R u57 Z2928 57)⟩,⟨⟨Z454,Z3968,Z454,Z454⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2264,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z654,Z4033,Z654,Z654⟩,Z1533,Z2418,Z3475⟩,⟨⟨Z810,Z4100,Z810,Z810⟩,(R Z1791 u43 43),(R u101 Z2729 101),Z3715⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3919,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨⟨Z493,Z3985,Z493,Z493⟩,Z1388,(R u37 Z2296 37),Z3322⟩,⟨⟨(R u7 Z714 7),Z4049,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,(R Z2484 u128 128),Z3531⟩,⟨⟨Z919,Z4118,Z919,Z919⟩,(R Z1865 u116 116),Z2788,Z3769⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3935,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2154,(R u57 Z3110 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4001,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1431,Z2342,Z3382⟩,⟨⟨Z762,Z4066,Z762,Z762⟩,Z1604,Z2604,Z3591⟩,⟨⟨Z971,(R (R Z4141 u43 43) u50 50),Z971,Z971⟩,(R u101 (R Z1904 u69 69) 101),Z2824,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
