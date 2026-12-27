import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2080775) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 35738356211759) (lf 68726792478821)) (node (node (lf 918828891648401540) (lf 138550008840236) (lf 918828891648401540) (lf 918828891648401540)) (lf 1333091880732508168) (lf 7896134315035445444742) (lf 208915598770268)) (node (node (lf 118207768879251) (lf 2080963) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 5839151123) (lf 3375401)) (node (lf 990895282651873420) (lf 11437512780695877238806) (lf 6510321745) (lf 3359079))) (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 105015911309471) (lf 138554371768492)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 1044949476249747592) (lf 3252619)) (node (node (lf 18143619751945) (lf 123159664394326) (lf 18143619751945) (lf 18143619751945)) (lf 4362477609) (lf 103367511432038389123694614) (lf 3506485)) (node (lf 855771900802187414) (lf 106115288703129) (lf 15369789603) (lf 3375481))) (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (lf 8412526040113757855906) (lf 7121298999747529801888) (lf 202317387923504)) (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 11068262641749675245580) (lf 5436448837) (lf 3326221)) (node (lf 10404369013426501148690) (lf 3557187619) (lf 6241869851) (lf 3473729)) (node (lf 106113677910169) (lf 855787295844221082) (lf 1044961022799544484) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 55530505183301) (lf 974903)) (node (node (lf 29139004465171) (lf 125357211287616) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 647239) (lf 3522841)) (node (lf 51129505521691) (lf 29140480991253) (lf 123709890977949) (lf 3178833)) (node (lf 1335331) (lf 139101174472885) (lf 1044962122311188646) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 11732417495893935505438) (lf 7315693613)) (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 128104447402149) (lf 44535120453641) (lf 16980345020)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 14698602707) (lf 3522857)) (node (lf 2214846487) (lf 855785096552530086) (lf 15101296848) (lf 3244399))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 140200551833775) (lf 7449960551)) (node (node (lf 3288473609) (lf 109963377180726) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 876621) (lf 3326211)) (node (node (lf 88520954929289) (lf 17047404630) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 14430027926) (lf 3473719)) (node (lf 53330676293663) (lf 864792845495992472) (lf 59930162520133) (lf 3473785))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 869299194036617376) (lf 1007715)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 97318390292621) (lf 7315497029) (lf 3260687)) (node (lf 102814874558611) (lf 3959840803) (lf 120960977617050) (lf 3195205)) (node (lf 106113677893785) (lf 106115557187765) (lf 61029808365607) (lf 10470088732))) (node (node (node (lf 6198790635083801870468) (lf 100067101294636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360931) (lf 125907840344261) (lf 3080310)) (node (node (lf 10182728842672787832836) (lf 13422362691) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449485359) (lf 1958095) (lf 3522845)) (node (lf 10477894764999764770828) (lf 169328347742228) (lf 15101305037) (lf 3359063)) (node (lf 87650737709102135901454371) (lf 103915996946589) (lf 128108608659625) (lf 13422362631)))) (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 106115691405471) (lf 68726792429645)) (node (node (lf 9961593105864873607174) (lf 12080242740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104984289445) (lf 5436416009) (lf 2089198)) (node (node (lf 7895918115861830975622) (lf 14362001487) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477615) (lf 14765670596) (lf 3326251)) (node (lf 4228112407) (lf 855784546461073558) (lf 123709823778976) (lf 3408241))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 1441187619047604256) (lf 139654017630414)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 876611) (lf 3482023)) (node (node (lf 101165338640520) (lf 17047486560) (lf 101165338640520) (lf 101165338640520)) (lf 106114751766673) (lf 712777) (lf 3522875)) (node (lf 35736342700049) (lf 1531963) (lf 1603336999258325028) (lf 3195259))) (node (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 581699) (lf 811059)) (node (node (lf 1812127763) (lf 17047175226) (lf 1812127763) (lf 1812127763)) (lf 130304812916909) (lf 14832771277) (lf 3178773)) (node (lf 120409073901723) (lf 12148170899) (lf 68725987057741) (lf 3227975)) (node (lf 123708011454621) (lf 103916399665325) (lf 13208400238163494748198) (lf 11543830572))) (node (node (node (lf 24740957888517) (lf 13087637548) (lf 24740957888517) (lf 24740957888517)) (lf 6715398561535624495238) (lf 15369609413) (lf 8255135803)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 6510223433) (lf 3359011)) (node (lf 88521223397517) (lf 846777897163571364) (lf 123709890863261) (lf 3514795)) (node (lf 15235063971) (lf 7084401006900703232156) (lf 128108541542568) (lf 14362001415)))) (node (node (node (node (lf 873787397950718084) (lf 10201194520) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 140200686117047) (lf 139104127590573)) (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 8560081976655523119240) (lf 1044949476249747652) (lf 17114710206)) (node (node (lf 18143619768341) (lf 16912449615) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605713) (lf 1802436) (lf 3375413)) (node (lf 12819112095) (lf 106115288719529) (lf 6778806307) (lf 3539313))) (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 175926222913568) (lf 202317522370640)) (node (node (lf 10805715081) (lf 17047142454) (lf 10805715081) (lf 10805715081)) (lf 102266259726498) (lf 1794253) (lf 3211529)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 864788446912512144) (lf 598041) (lf 3350935)) (node (lf 87046201075363972919787536) (lf 11585104749883086422042) (lf 128108474179749) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 13892911144) (lf 92918464454789) (lf 92918464454789)) (lf 88859811084653856798556166) (lf 1630403) (lf 1728691)) (node (node (lf 12013756563) (lf 12885549120) (lf 12013756563) (lf 12013756563)) (lf 8707655931444491223180) (lf 15906611405) (lf 3211543)) (node (lf 981886983952629915) (lf 12550824099) (lf 12839492372788972978204) (lf 3244363)) (node (lf 123708011454609) (lf 139100906021037) (lf 131407143526599) (lf 12214919222))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 1630279) (lf 1711436586065690716)) (node (node (lf 47832447049751) (lf 15302418532) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 123709085524113) (lf 3211559)) (node (lf 846764701413228684) (lf 103366442524836) (lf 16980353181) (lf 3391845)) (node (lf 8338730055520019054755) (lf 1564735) (lf 1941613) (lf 15301640199))))) (node (node (node (node (node (lf 286739) (lf 2080903) (lf 286739) (lf 286739)) (lf 29140078338083) (lf 35738356211743) (lf 59930565189677)) (node (node (lf 918828892453732493) (lf 17047060524) (lf 918828892453732493) (lf 918828892453732493)) (lf 1333091880732491784) (lf 8486430125394151096454) (lf 139104127525053)) (node (node (lf 100615985504407) (lf 13422420040) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 1761491) (lf 3408169)) (node (lf 990895282853224588) (lf 11437512784544503480342) (lf 6510321697) (lf 3457383))) (node (node (node (lf 1409392645) (lf 138548666662936) (lf 1409392645) (lf 1409392645)) (lf 125905424130211) (lf 140200551866551) (lf 130307430383788)) (node (node (lf 2214731789) (lf 105565330604086) (lf 2214731789) (lf 2214731789)) (lf 32438747504683) (lf 1044949476249731208) (lf 3260675)) (node (node (lf 2214797333) (lf 125358687682646) (lf 2214797333) (lf 2214797333)) (lf 3288670225) (lf 14430126278) (lf 3522869)) (node (lf 1318945) (lf 101716973658265) (lf 15504007331) (lf 3408249))) (node (node (node (lf 1237127) (lf 138548935098396) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 869299194305118384) (lf 1007735)) (node (node (lf 14027202705) (lf 12482895930) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786292772) (lf 6241787981) (lf 3162383)) (node (lf 87421711769747) (lf 3557187603) (lf 14832853203) (lf 3522881)) (node (lf 123705863954585) (lf 855787295844155546) (lf 1062975421309026468) (lf 10200743943))) (node (node (node (lf 110511187435657) (lf 138549740404776) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 55530236715013) (lf 7986798679)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 3288719403) (lf 909391) (lf 3244315)) (node (lf 51129237069845) (lf 169328347856932) (lf 16980353243) (lf 3211601)) (node (lf 2617548835) (lf 106115557073053) (lf 1071984270166769830) (lf 1597447)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 11732412989545260630046) (lf 8389501005)) (node (node (lf 385055) (lf 12080144436) (lf 385055) (lf 385055)) (lf 97318121824393) (lf 4899528713) (lf 139104060407996)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 14430134419) (lf 3195179)) (node (lf 4228128799) (lf 855785096552530070) (lf 15101296800) (lf 3285391))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 140200551833759) (lf 7449927727)) (node (node (lf 5435957257) (lf 12214460470) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318601250) (lf 745551) (lf 3350935)) (node (node (lf 828750302635278472) (lf 125359358771296) (lf 828750302635278472) (lf 828750302635278472)) (lf 106114751783081) (lf 118211594469526) (lf 3522871)) (node (lf 35736342732825) (lf 833265998702641304) (lf 59930162520101) (lf 3506553))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 869298094524989600) (lf 1007699)) (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (lf 130304007577771) (lf 7315628109) (lf 3293455)) (node (lf 120407060603027) (lf 12282405043) (lf 1810525) (lf 3227973)) (node (lf 123705863938201) (lf 106115557187757) (lf 61029808136231) (lf 11274616839))) (node (node (node (lf 7379382255801213173892) (lf 102266124582956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338427555) (lf 15369576645) (lf 8389615723)) (node (node (lf 10182836929063844724740) (lf 13423370312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 4228243499) (lf 1712209) (lf 3178785)) (node (lf 10478164982626875818004) (lf 103916265447603) (lf 16980386013) (lf 3244381)) (node (lf 11208532131) (lf 139100905971885) (lf 128108608430249) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 140200686117051) (lf 68726792429613)) (node (node (lf 1187975) (lf 13893009460) (lf 1187975) (lf 1187975)) (lf 128104447385737) (lf 12101424440460528091144) (lf 17114710206)) (node (node (lf 7896026205551489900678) (lf 15033172047) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737416605737) (lf 1802450) (lf 3440941)) (node (lf 6375858207) (lf 106115288719541) (lf 1859683) (lf 3441009))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 175926223028272) (lf 131407076245678)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 876635) (lf 3514795)) (node (node (lf 828750302635278472) (lf 126459138850916) (lf 828750302635278472) (lf 828750302635278472)) (lf 106114751733905) (lf 712729) (lf 3244351)) (node (lf 53330676293657) (lf 11584834533905444192282) (lf 13134568224772871192612) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 13087604776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540137507) (lf 680003) (lf 13651140118577370775602)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304007577741) (lf 14832738501) (lf 3227925)) (node (lf 120409073868947) (lf 12550856883) (lf 68725987057693) (lf 3342663)) (node (lf 106113677861009) (lf 103916399665309) (lf 13208400242012120989734) (lf 12080021511))) (node (node (node (lf 42334217805837) (lf 109962706092076) (lf 42334217805837) (lf 42334217805837)) (lf 8486285992611741450374) (lf 13758931077) (lf 13946297033705294348346)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 5436416017) (lf 3178789)) (node (lf 121506840682651) (lf 103366442524850) (lf 139103322218653) (lf 3228003)) (node (lf 11476983971) (lf 9298023808194401632412) (lf 128108541313192) (lf 14362402902)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 140200686117039) (lf 130307497500845)) (node (node (lf 1433735) (lf 126455917625396) (lf 1433735) (lf 1433735)) (lf 8560118005452542083208) (lf 936859236700815496) (lf 3162371)) (node (node (lf 1677910037) (lf 16913129596) (lf 1677910037) (lf 1677910037)) (lf 4362477613) (lf 1761367) (lf 3391797)) (node (lf 10671579287) (lf 106115288719513) (lf 6913024035) (lf 3359091))) (node (node (node (lf 188423) (lf 117658213859356) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 106115691421881) (lf 202317522370608)) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 1794243) (lf 3227913)) (node (node (lf 32437539397651) (lf 17047535718) (lf 32437539397651) (lf 32437539397651)) (lf 1466419) (lf 1794139) (lf 3375425)) (node (lf 88521357631641) (lf 94905178124557991190806554) (lf 130307497435301) (lf 3441021))) (node (node (node (lf 92919001325701) (lf 117659019165736) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952352403462) (lf 1728707) (lf 15168323762)) (node (node (lf 14161240211) (lf 13893107776) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486540) (lf 15906480269) (lf 3277079)) (node (lf 981886983952621714) (lf 12550824083) (lf 12839492374438441746460) (lf 3260747)) (node (lf 7084274890716363292816) (lf 139100906021021) (lf 131407143526567) (lf 12482723847))) (node (node (node (lf 112711552868493) (lf 123156845821996) (lf 112711552868493) (lf 112711552868493)) (lf 26940786647049) (lf 56630687899719) (lf 208915598884972)) (node (node (lf 84023517438318590189256710) (lf 16912449603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11745452199) (lf 941365585509941392) (lf 3227943)) (node (lf 990879889489084556) (lf 1499191) (lf 139103053652125) (lf 3424613)) (node (lf 1351717) (lf 35738356244535) (lf 7315742821) (lf 15301927012))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275619) (lf 34638576148527) (lf 68726792478765)) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (lf 97318121824421) (lf 8486466157489704943750) (lf 16980476124)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 1794259) (lf 3424553)) (node (lf 1302559) (lf 105015642742935) (lf 53332555735073) (lf 3162479))) (node (node (node (lf 2483200005) (lf 17046896664) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 140200551866543) (lf 138554371571884)) (node (node (lf 3288473613) (lf 12214362166) (lf 3288473613) (lf 3288473613)) (lf 32438613270563) (lf 647245) (lf 3285391)) (node (node (lf 2214797321) (lf 126458199326806) (lf 2214797321) (lf 2214797321)) (lf 4362477585) (lf 14430126230) (lf 3359031)) (node (lf 35736342749213) (lf 106115288604825) (lf 1035953273856082082) (lf 3424633))) (node (node (node (lf 1368199) (lf 17046929436) (lf 1368199) (lf 1368199)) (lf 8412526037914533249156) (lf 869299194305118368) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 13893058618) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786292748) (lf 7315529805) (lf 3211535)) (node (lf 102815008792731) (lf 3959873587) (lf 14832853147) (lf 3547567)) (node (lf 123708011454623) (lf 846779546229620890) (lf 1062977070777794724) (lf 10201653272))) (node (node (node (lf 110512261177481) (lf 17047027752) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 11953832472922519257092) (lf 7986798647)) (node (node (lf 29138736029701) (lf 138551351017536) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 1712335) (lf 3326235)) (node (lf 18143888187405) (lf 169328347856916) (lf 14832853149) (lf 3244369)) (node (lf 2885984291) (lf 139101174472877) (lf 1071983720075411622) (lf 1105987)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 106115691405495) (lf 8389500973)) (node (node (lf 647199) (lf 13087703092) (lf 647199) (lf 647199)) (lf 128104984289447) (lf 5436416069) (lf 139104060407996)) (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622121) (lf 14698569875) (lf 3244331)) (node (lf 2080595991) (lf 828762948696850582) (lf 123709823778976) (lf 3309935))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 9371810785588751483038) (lf 13503516619794991923246)) (node (node (lf 3288604689) (lf 13893025846) (lf 3288604689) (lf 3288604689)) (lf 96218878664867) (lf 876623) (lf 3416479)) (node (node (lf 87971199107208) (lf 126458870415456) (lf 87971199107208) (lf 87971199107208)) (lf 106114751766697) (lf 6510272585) (lf 3359035)) (node (lf 35736342732817) (lf 864792845495894168) (lf 1603340847750594628) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 102265856147496) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 1597507) (lf 1007667)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 130303739125925) (lf 6241755149) (lf 3326223)) (node (lf 120409073885339) (lf 12550840499) (lf 68725987057755) (lf 3293509)) (node (lf 106113677893777) (lf 106115557187741) (lf 13208400242012121219142) (lf 11275395112))) (node (node (node (lf 7379454313395251101828) (lf 105564659515436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875298467) (lf 13490495621) (lf 8389615707)) (node (node (lf 10182836931263069331460) (lf 1597519) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 4228243495) (lf 5436448841) (lf 3244321)) (node (lf 10478164982626875817996) (lf 103915996995749) (lf 15101304989) (lf 3277149)) (node (lf 11476967587) (lf 139100905971869) (lf 128108474212521) (lf 1105999)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 106115691372719) (lf 68726792233005)) (node (node (lf 1302673) (lf 117659824472116) (lf 1302673) (lf 1302673)) (lf 6789194545579406164104) (lf 114912455614661) (lf 2089150)) (node (node (lf 7896026205551422750854) (lf 15301640271) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 26941055115281) (lf 1720516) (lf 3457325)) (node (lf 10805829787) (lf 101717107974313) (lf 6913040483) (lf 3457393))) (node (node (node (lf 882795696314450053) (lf 13087506460) (lf 882795696314450053) (lf 882795696314450053)) (lf 125905424130181) (lf 175926223028256) (lf 139654017433774)) (node (node (lf 11879456909) (lf 126456051843126) (lf 11879456909) (lf 11879456909)) (lf 95669055742114) (lf 12175328519692063703106) (lf 3547567)) (node (node (lf 101165808427144) (lf 138553766936676) (lf 101165808427144) (lf 101165808427144)) (lf 797232803100295312) (lf 794697) (lf 3277119)) (node (lf 53330676293649) (lf 11585104751532957909034) (lf 1603340847750348836) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540203047) (lf 811075) (lf 1859795)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 6936768500368374268044) (lf 15906480325) (lf 3277077)) (node (lf 837756402579759250) (lf 12282388643) (lf 68725718491165) (lf 3490121)) (node (lf 123705863905425) (lf 139100906021045) (lf 131407277777123) (lf 12080701492))) (node (node (node (lf 9887797121270329483268) (lf 11543371820) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707295297670) (lf 15369543813) (lf 2072701)) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (lf 11879702695) (lf 6510223377) (lf 3227941)) (node (lf 121508719730843) (lf 101167217918116) (lf 16980353229) (lf 3309923)) (node (lf 12013854883) (lf 9298010295745849426076) (lf 7449976939) (lf 15033171975)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (lf 88255274414894044026257412) (lf 140200686117023) (lf 139104127393965)) (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 3195139)) (node (node (lf 18143619768329) (lf 2080847) (lf 18143619768329) (lf 18143619768329)) (lf 3288702993) (lf 5839052823) (lf 3424565)) (node (lf 12819095707) (lf 101717107875993) (lf 106993846205060452603936802) (lf 3391859))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 106115691421873) (lf 1657385143260282928)) (node (node (lf 14026940553) (lf 12482797626) (lf 14026940553) (lf 14026940553)) (lf 59926672416811) (lf 119860593524930) (lf 3326217)) (node (node (lf 50031738724379) (lf 17047715964) (lf 50031738724379) (lf 50031738724379)) (lf 3691421747) (lf 6241869907) (lf 3408193)) (node (lf 106113677910173) (lf 105016045559987) (lf 1062977070778040516) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 123156577386536) (lf 110511187370117) (lf 110511187370117)) (lf 96218610196643) (lf 1859779) (lf 974951)) (node (node (lf 945853788618670227) (lf 117660629778496) (lf 945853788618670227) (lf 945853788618670227)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 3326231)) (node (lf 1286173) (lf 6863008549520194945170) (lf 15101305051) (lf 3293515)) (node (lf 8265006124671624773776) (lf 106115557138605) (lf 1071984270166999238) (lf 12483354682))) (node (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (lf 1333091880732508196) (lf 98530627489893313900199942) (lf 208915598884956)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 12819226795) (lf 1008921229322190992) (lf 3309863)) (node (lf 990895282853224602) (lf 11437512784544503578662) (lf 9298167940976811278492) (lf 3457381)) (node (lf 24741763391523) (lf 35738356244527) (lf 8389501035) (lf 16912449543))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 34638576148511) (lf 8389501029)) (node (node (lf 385041) (lf 102266661453876) (lf 385041) (lf 385041)) (lf 92919941079177) (lf 1646665) (lf 16980476092)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 1728659) (lf 3457321)) (node (lf 2214846491) (lf 7010591510958326464662) (lf 6510223393) (lf 3211631))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 140200551866527) (lf 1957999)) (node (node (lf 2214731785) (lf 13087719478) (lf 2214731785) (lf 2214731785)) (lf 58827831894059) (lf 745549) (lf 3293443)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 97318524526761) (lf 118211594469526) (lf 3408183)) (node (lf 35736342749209) (lf 864792845495992488) (lf 1876069) (lf 3449251))) (node (node (node (lf 1630343) (lf 94569274638376) (lf 1630343) (lf 1630343)) (lf 8412526040113757855876) (lf 869299194305052832) (lf 974899)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 11068532859376786243596) (lf 6241755205) (lf 3244303)) (node (lf 120407194837147) (lf 3691405331) (lf 14698569883) (lf 3178821)) (node (lf 88521223381137) (lf 855786745484361882) (lf 1892455) (lf 10469212167))) (node (node (node (lf 110512261243017) (lf 98967589650476) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 13758963909) (lf 7986667575)) (node (node (lf 29139004465157) (lf 17047224384) (lf 29139004465157) (lf 29139004465157)) (lf 4228259887) (lf 1695943) (lf 3490077)) (node (lf 51129505521685) (lf 1387137825643986964) (lf 139103053766813) (lf 3342673)) (node (lf 6644080675) (lf 139101174472861) (lf 128108608659657) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 106115691405487) (lf 7315497005)) (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (lf 97318121808009) (lf 44535120437257) (lf 139104060407996)) (node (node (lf 6715326495144419672198) (lf 17047289928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288719401) (lf 14832787653) (lf 3309867)) (node (lf 4228112411) (lf 855785096552431766) (lf 15101198496) (lf 3342703))) (node (node (node (lf 11074117765) (lf 102265050841116) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 1581121) (lf 140203773452463)) (node (node (lf 5436088337) (lf 117659958689846) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 745539) (lf 3449251)) (node (node (lf 101165808427158) (lf 138553498501216) (lf 101165808427158) (lf 101165808427158)) (lf 97318390276241) (lf 794711) (lf 3391803)) (node (lf 53330676293661) (lf 864792845361676440) (lf 1603340847750594596) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 56628003282983) (lf 565315) (lf 811091)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 130303739125901) (lf 14027432133) (lf 3358995)) (node (lf 102815008776339) (lf 12148170915) (lf 68725718605853) (lf 3211591)) (node (lf 123705863938193) (lf 139101174472891) (lf 13208400242012121219110) (lf 11543085063))) (node (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 125907571875973) (lf 8389615675)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 6510223437) (lf 3277089)) (node (lf 10478164982626875768844) (lf 103916265447589) (lf 139103322218701) (lf 3318163)) (node (lf 12013838499) (lf 139100905906333) (lf 128108541542600) (lf 1695879)))) (node (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (lf 55528357404677) (lf 106115691372703) (lf 139104127590605)) (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (lf 8560118009301034123428) (lf 114912455598217) (lf 17114710206)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 14765670596) (lf 3522861)) (node (lf 10805829783) (lf 101717107974297) (lf 7181475939) (lf 3482023))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 1441187619047604256) (lf 7449976881)) (node (node (lf 14026940557) (lf 138550679928886) (lf 14026940557) (lf 14026940557)) (lf 102266259734699) (lf 1679555) (lf 3178761)) (node (node (lf 1269787) (lf 17047519332) (lf 1269787) (lf 1269787)) (lf 864788446912544912) (lf 794649) (lf 3326271)) (node (lf 87046200935750735069642768) (lf 11585104751532957909018) (lf 125909316706469) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 11274936360) (lf 84122371432581) (lf 84122371432581)) (lf 88858040197222780681601030) (lf 1614019) (lf 1859763)) (node (node (lf 12013723795) (lf 109964048269376) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 13758931085) (lf 3326229)) (node (lf 981871590655615122) (lf 12282388627) (lf 12839366271999406604316) (lf 3195211)) (node (lf 123708011454617) (lf 103916399599773) (lf 131407277777095) (lf 12214255623))) (node (node (node (lf 95117487743109) (lf 13892943916) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 8412634141899923931268) (lf 68727732019293)) (node (node (lf 47832446984211) (lf 15301640259) (lf 47832446984211) (lf 47832446984211)) (lf 12819243183) (lf 101553310987325458780586000) (lf 3326245)) (node (lf 121508719763613) (lf 103366241173668) (lf 14832738461) (lf 3375461)) (node (lf 15235113123) (lf 9298023808193998979228) (lf 7315742763) (lf 15033491552)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 105015911309487) (lf 138554371768524)) (node (node (lf 927837191354318982) (lf 17047126068) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034107016) (lf 1044945627757707400) (lf 3227907)) (node (node (lf 2214797335) (lf 2080975) (lf 2214797335) (lf 2214797335)) (lf 35737416572945) (lf 47834326425623) (lf 3473717)) (node (lf 12819095703) (lf 106115288703145) (lf 15504023779) (lf 3252619))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (lf 6641602578041397330052) (lf 106115691421857) (lf 202317522141232)) (node (node (lf 11879587985) (lf 13087752250) (lf 11879587985) (lf 11879587985)) (lf 59926403964965) (lf 1679437) (lf 3260685)) (node (lf 10404368998033204142098) (lf 3959857203) (lf 8255152219) (lf 3440961)) (node (lf 123705863954589) (lf 855787295844221098) (lf 1062977070778040484) (lf 3539325))) (node (node (node (lf 110512261111941) (lf 125355600674856) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 1613893) (lf 974935)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488437388) (lf 663631) (lf 3490073)) (node (lf 18143888236565) (lf 1482805) (lf 139103322218715) (lf 3342667)) (node (lf 8265006124671624741008) (lf 106115557138589) (lf 1071984270166999206) (lf 12885426183))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 1333088032240467976) (lf 127008023060679) (lf 1711436586065690716)) (node (node (lf 100615582834835) (lf 2080835) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 6107619411) (lf 3326247)) (node (lf 8117414157133615939724) (lf 11437512784544503578646) (lf 1843297) (lf 3539301)) (node (lf 29139809902627) (lf 35738356244511) (lf 7315742765) (lf 16912539772))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfec49fc31b0865 0x250e23585109283 0x251629785371035 0x251e4908531120d) (w 0x14bc4a4c5351209 0x173a4a3c9471297 0x27a4a6c2550c56 0x1c6a4a7c1cf037e)) (q (w 0x254e3d189518f72 0x1edc4aac7b90f45 0x19ec4acc66912af 0x2576337867a92b7) (w 0x1a124afc6af0e39 0x1e7c3ac49618ad6 0x258e00284b50d3e 0x25962b185750979))) (q (q (w 0xd924b3c6b50e85 0x14242954969867a 0x25b619f836292d7 0x1c7c4b7c7970ef9) (w 0x1a7a4b9c5af12e3 0x1b1234fc0050d42 0x14048869d0f66 0x1c409d81390d43)) (q (w 0x1cfa4bac16f02d6 0x25e63d289778f4e 0x25ee00480130485 0x1cec392c7c10e49) (w 0x944218837d12fb 0x1e02218c6650626 0x143432d47818f82 0x26063dc87b692ff)))) (q (q (q (w 0xcfc1b249838e7a 0x261e4af87ba930b 0x10ca4c4c20f06c5 0xaf61da867b057a) (w 0x14aa4c5c6b50f59 0x76404f498d8a06 0x8541b1498f838a 0x264e10383629323)) (q (w 0x1aae04886ab0d99 0xe02366c3a306f1 0x265633285cf0ca2 0xdfa4cbc3d306ed) (w 0x194a4ccc34507f6 0x75404f479b8f36 0x267628385129337 0x1a524cfc7c10f69))) (q (q (w 0x17e433d49a18832 0x269628185229347 0x24124d3c6b50e45 0x9442e749a98a66) (w 0x26b62bc868c9357 0x10e24d7c5030a49 0x17a42ef49b18356 0x141c32d49b38b3e)) (q (w 0x26de3d387a4936b 0xdca395c6b50e55 0x26043c849b986a2 0x26f639e84389377) (w 0x144a4dfc9830871 0xfe434a49c18ad6 0x27162bc86889387 0x144a4b2c9650d11))))) (q (q (q (q (w 0x168432d49c78ada 0x1b143d987569393 0x196a4e5c091096a 0x1c9438041f183e2) (w 0x10c61fd84308e03 0x27361d083a3109d 0x24aa4e7c3e10d11 0x624e8c8e103ae)) (q (w 0x1dea45fc8bf0fba 0x141c06e477b8f4e 0xe8c1d2888893a7 0x275e30c868c93ab) (w 0x1cf2385c7b30e15 0x186434349d992a2 0x18641f2868e93b7 0x277e3d1866893bb))) (q (q (w 0x1c4a4f0c7790d5a 0x1782389c71d0f4e 0x262c334471d88fe 0x262e21b87438e86) (w 0x1a1a4f1c6550a29 0x279e30c89e587ca 0x1a524f4c5050a25 0xd3c1b849eb8826)) (q (w 0x27be110837093db 0x1e444f8c7b90ef1 0x27d6195809e93e7 0x1c524aac9550ef1) (w 0x27de3de87158f2e 0x1c7a374c6b50dd1 0x98c14e49f98d62 0xd541c649fb8656)))) (q (q (q (w 0x66404f49fd84be 0xe3a500c2f713ff 0x28161318a03882a 0xdf2208c411013d) (w 0x25c42d84a07867a 0x282e32e86689413 0xd9a506c5950b61 0x27845064a0f867a)) (q (w 0x284623585c0941b 0x19ea509c7970f79 0x19f24fbc2c713ee 0x1d0c21c4a158cde) (w 0x28662838514942f 0x1e94357873f0871 0x1e9623f85268d5f 0xda438d86ad1379))) (q (q (w 0x1c6e34a89308d5b 0xa6a4dec3eb06e1 0x134c3424a1b84ce 0x167c2e04a1d89aa) (w 0x218423f885a943f 0x16fa510c65d0cbe 0x8941bb4a238c32 0x283a513c3eb144b)) (q (w 0x1a22507c66912a6 0x254c3344a2987ca 0x283e3308a0e9457 0x27a516c2fd013d) (w 0x10341c54a2f84c6 0xa740f5829e9463 0x106c20e809e9467 0x210a51bc445146b)))))) (q (q (q (q (q (w 0xf9c344496592ca 0x19542894a398af2 0x28f630986809477 0x28fe131841f070d) (w 0x1a22520c4230715 0x28b2521c57907b6 0x28b61e083c50332 0x1042522c32b0885)) (q (w 0x10841c54411881e 0x291e28185128843 0xac41e24a498af2 0x1094213809e9497) (w 0x70c0cc871a949b 0x293e11983748e37 0xefa359c6b30dcd 0xf441e046e7883e))) (q (q (w 0x1d5e3ab84b494a3 0x145a529c46b0b79 0xabc3734a558a96 0x295e326867c8dcf) (w 0x112a52cc2b1077d 0xbe414e4a5b83ae 0x25c41b14a5d8606 0x1202530c5b114bf)) (q (w 0x16ba531c4850bd6 0x41c3d24a658b2a 0xbe404f4a678a06 0x11fc4d24a69817e) (w 0x29b629c883714d7 0x2014537c107135d 0x210441d882d14da 0x19a432e865f0cc2)))) (q (q (q (w 0x29c6282851094db 0x10d24cfc99f0e59 0x40c04f4a738346 0x29de284852294eb) (w 0x29e611a84750b81 0x170253dc5030cb5 0x29f62cf846b0bce 0x1b4253fc4710a21)) (q (w 0x14074869b0f5e 0x2a0e4ab867a9503 0x2a16364878b0e69 0xdc2543c0910816) (w 0x1122544c3c9069a 0x2a2e0e98333074a 0x91a546c54502ad 0xf02120c2410016))) (q (q (w 0x1da2123c353081a 0x158c53847698f82 0x2a3e4a9836294e3 0x94413e4a9194da) (w 0x16bc324867a9527 0x1de63bc87b7152b 0x1ede01d803d0701 0xfec33d89830865)) (q (w 0x17a414b4a978cde 0x2a6e4a983649533 0x2a5e18d860d152d 0x2a76332825106f9) (w 0x167c23f85e70bc1 0x2a86083838c953f 0x264a0e1c1c31335 0x19242d7499b867e))))) (q (q (q (q (w 0x1702552c67f1547 0x1dc436f4aa788de 0x2aa60cd815a8dbf 0x1016126840506f9) (w 0x1e92555c07f05bd 0x1d6a556c93b01de 0x1a963b684b50d4a 0x170a104c2090505)) (q (w 0x97c1c4475b88e2 0x2abe09482948edb 0x25b2558c2a10771 0x17a42df4a099412) (w 0x41c1ce838a9567 0x2ade32e893a956b 0xe224a9c95312d9 0x41c1c54ab987f2))) (q (q (w 0x2af618d84389577 0x16ba55fc3210871 0x2aa2560c5950c12 0x1241414aa981aa) (w 0x2b1608385269587 0x1c0a563c5950b59 0x1d6425a4ac993e2 0x2b2e33088b88eb3)) (q (w 0x1c12566c10b0719 0x1c04140497792ee 0xd141fd8251153a 0x2b4626b85c2959f) (w 0x1c12569c23906ed 0x25dc14147058f4e 0x25de4aa8a648f4f 0xada56ac2670711)))) (q (q (q (w 0xd1421842f385e6 0x1ac635887068863 0x19a256bc3211526 0x1fc16e4ad98cc2) (w 0x2b761f0837295b7 0x24256fc5950b99 0x1ad437046c58d8a 0x1b86303867a8d6b)) (q (w 0x16b43beca130ef9 0xca404f4a138cf6 0x11ec2e84ae18662 0x2b960e6841095c7) (w 0x199e07a866706fd 0x19ec573c9bb0c81 0x1c1e4fc870695d3 0x27e607980f10d41))) (q (q (w 0x22e2575c33d06c5 0x19c24f4aed95b2 0x1df63be85ae95df 0x19fe32686510cfe) (w 0xde2578c6070d01 0x196428a4af387be 0x12f257bc37515eb 0xdda57cc5770aca)) (q (w 0x2be257dc5150cb2 0x234257cc901123e 0xc044ff4afd942a 0x14624ffc38d0716) (w 0x158c2a44aff8ada 0x2c0e07183649603 0x1de2582c33d0701 0x2b242d747798f72))))))) (q (q (q (q (q (q (w 0xa0a549c5951526 0xf441bb4ac9841e 0x14dc4984b07869a 0x1d7e3af84b49613) (w 0x19f2585c39f06f1 0x2c3e3378b0d8aa6 0x196a502c3991409 0x1e7c35d4b118b46)) (q (w 0x2c4e033829c8d77 0x123a5c79f0e95 0x60a58ac7af0d36 0xa7258bc079038e) (w 0xac40fc4b1980ca 0x87c15882d49637 0x2c7e0778524963b 0x27a590c4230d29))) (q (q (w 0x99c1c74b238fba 0x2c9e5158aea964b 0x18bc2ef4b298cc2 0x13c43204b2b84ca) (w 0x255e4ab8680965b 0x312597c60d0d01 0x25643404b3180c2 0x2cd630686611667)) (q (w 0x2cde27c8a350d29 0x27a59cc1070265 0xe3259dc4290856 0x27d259ec5250cb2) (w 0x268440849f58666 0x2d061038b28967f 0x217a5a1c33d1325 0x27a5a2c215040e)))) (q (q (q (w 0x148a5a3c417082a 0x67c04f45438a86 0xe240818a2e9693 0x8bc50f4a2f8716) (w 0x2d2e2fc85c4943f 0x14925a6c54b1665 0x1c8c4b44b4f8202 0x198433487ad0e8a)) (q (w 0x2d463038b328e47 0x111a5a9c3a50895 0x1e40bc4b5587f2 0x197c33088ae96af) (w 0x2d6e2a283c096b3 0x19e25aec20f10f9 0x17e416f4b5f8bf2 0x1b263c586c896c3))) (q (q (w 0xc8c2048a850121 0x247c2084a85861e 0x1fbc25e4b638826 0x2a6c33447e78fce) (w 0x1b0c3d786ea8fdf 0x189c34c46eb8122 0x2d964f588449537 0x24c25b3c4130d2d)) (q (w 0x10641c74b698832 0x207a5b6c80316d7 0x4d25b7c807041e 0x23145914b7180ce) (w 0x200c48f8b469647 0x1141c34b738832 0x2c8c04f83530086 0x2dd60838528870f))))) (q (q (q (q (w 0x1e6a086c10d0715 0x5241e0479b8f82 0x2de6197809e96ef 0x86c34d87af0de5) (w 0x42c1c5469b800a 0x2df632885ae96f7 0x28025bfc5a103f1 0x1f043964a01817e)) (q (w 0x1cc63a287308e5b 0x285409b87bf076e 0x2e0e02c82949703 0x1215cc2b905a9) (w 0x83434f469d8d3a 0x2425c2c3430682 0x11fc57746c98d92 0x2e1e23f85dc95df))) (q (q (w 0xad25c4c5950b9d 0x11642414b8b85fe 0x120622c84808907 0x1692242c4590909) (w 0x13a431a45a588ba 0x18c627486308c6b 0x9d223bc45708ed 0x1141384275808a)) (q (w 0x18ce274863284e3 0x44a139c04504e5 0x10c08741138086 0x4560218114821f) (w 0x13f2088c0430221 0x139427d44fd89ca 0x1ae020806a89cb 0x1b2034c04100d1)))) (q (q (q (w 0x13a4534406d8082 0x29a6211869889f7 0x13da07dc03b01f5 0xfc23e44f789be) (w 0x14e01c805288fb 0x119202ac03900a9 0x138c3164465889e 0x167622a859c8c5b)) (q (w 0x95a12cc03d04b1 0xf412d4257807a 0x27ee1cc89fa84b7 0x28fa513c34f144d) (w 0xd4c3734a3f86a6 0x298e22c8a628dcf 0x2532580c5051601 0xd4c1c5494d8cca))) (q (q (w 0x2e3e2158694971b 0x27e24b2c83512c9 0xe7451749f98076 0x2a161908a84945f) (w 0x12354c6a90009 0x1a9c00246a38d46 0x1a9e3638090800b 0x242361c6c30121)) (q (w 0x1b3c06940918d96 0x7a637881e881a7 0x167225ac75d0969 0x1dd42ce46c78ee6) (w 0x194e3ce86528b3b 0x34a339c7b10ce5 0x1f040f440d38f82 0x1b2e3cb878283d3)))))) (q (q (q (q (q (w 0x1d52367c7970f29 0x1ee439746f18ee2 0x194e3dc86528e5f 0x1c2238bc7450e2d) (w 0x1ebc3c247098e8a 0x1b0e3d786c28e8b 0x1a723a4c7b30e91 0x1ecc3ab469d8f66)) (q (w 0x19ce3d986728eab 0x1b4a3a8c79f0ea1 0x1e7c37a46d38f3e 0x1bee3cf86fa8deb) (w 0x1afa363c79f0d8d 0x1e2c35146bf8f16 0x1d363b7874c8d47 0x242002c76f0009))) (q (q (w 0x1dbc25a40918ede 0x1af639c86bc896b 0x1b5a360c7390d81 0x1ce436e46d78e72) (w 0x1b9639c86e48dbb 0x1bfa37bc7390ded 0x1ce438846ff8e72 0x1cde39c87368e23)) (q (w 0x62354c7390d51 0x115c00c445d88ba 0x12de25b801888af 0x6222dc45b0031) (w 0x116400c444d889a 0x12ee25d801888b3 0x6239cc7e30031 0x23ac00c475791da)))) (q (q (q (w 0x1dbe43880188ebb 0x623b8c8530031 0x23e400c47739202 0x1e0e41a80188eeb) (w 0x623c2c8f10031 0x235400c478b911a 0x1e5e45380188f2b 0x623cec8150031)) (q (w 0x23d400c479f91fa 0x5600a84bc8033 0x12f2006c00d0979 0x114423e4017802e) (w 0x139c241447d89c2 0x120627384808907 0x1132242c4e70909 0x11c22c444d8fca))) (q (q (w 0x12f601b873888b3 0x298a39cc7ed0ead 0x1fac3ae44e789ce 0x1d763e8876e8eaf) (w 0x1dca3b7c7cd0ee1 0x1fec3ba47719006 0x1dd63e487828ee7 0x1e2a3c1c7f30f09)) (q (w 0x1f843ca47858faa 0x1e563ec87968f17 0x1e7a3cbc7c50f39 0x1fdc00c479d8ffe) (w 0x1e7e41c89648033 0x1bcc3ac86110435 0x145a379cb150d3e 0x19641ac87af88ae))))) (q (q (q (q (w 0x1ece0a984ba8f63 0x20fa3dcc33d06fd 0x145a3e0c827041e 0x19ac3ac47c58cb2) (w 0x1a0433d854f0aaa 0x27c0a283c28f93 0x53c06e47d18822 0x1f8e1ad850701fa)) (q (w 0x1f4240ac60710bd 0x1f461e583290662 0x20d61a98423077d 0x214e26c84d50a2d) (w 0x21c61a083430d3d 0xb3616782cd0069 0xb3e1ad83590975 0x22361a98423078d))) (q (q (w 0x14dc453c535102d 0x207429c890691ab 0x14e440d48eb91aa 0x26a440b48ed8a62) (w 0x14e448748ed91da 0x203247ac82511e3 0x24a247cc8a90a72 0x240649888fd8a5e)) (q (w 0x251449085331039 0x6429b879692cb 0x22c429b880c9353 0x2e46299878294c7) (w 0x187c16f4b938f2e 0x11025cac4750066 0x2e325cbc32d074a 0xe6c2208ae10206)))) (q (q (q (w 0x27a5c6c40d0796 0x1f8c0958a3f00c2 0xcbc14a4b9981fe 0x40c20f809f00c2) (w 0x87c12f838d0712 0xc9c1c34b9b86a6 0x3bc0964387865e 0x1e8439287b9173b)) (q (w 0xc442fe89ca973f 0x244c3fa86a09743 0x24ac1028ba391e6 0x2e9e4d78b58974b) (w 0x5ae2a981af02d5 0x190219ac0950669 0xc5c3204ba98636 0x93412589f89757))) (q (q (w 0x5c00a8774975b 0x5c00a88be975f 0x2ece18984329763 0x1d725dac6550a45) (w 0xaa25dbc015002e 0x14a2387c0050e1e 0x5c22d4bb988f2 0x149402385090a16)) (q (w 0x13bc4e54bbb8a52 0xd3c1128370977b 0x2f061908432977f 0x1e2a5e1c3170c75) (w 0x2f1600b8015001a 0x5c00a800d0f09 0x2ede0068bb6978f 0x9fa5e4c6951105)))))))) (q (q (q (q (q (q (q (w 0x166c0f44bcb8096 0xcc451b41e9854a 0x345d842a58896 0x2ec6313863a946f) (w 0x18ea5e6c30104e5 0x1e524f9c5af13e6 0x22b400b800d002a 0x6cc0d5883c915b)) (q (w 0x2f463138690979f 0x2f1a5e9c20b0b5d 0x2f1e30b88939126 0x2d725eacbb10d25) (w 0x345d74b5d840e 0x2f5e4ec8432975f 0x5ea46dc8db1789 0xfe454d4bc582b6))) (q (q (w 0x2f66219863b1537 0x16ba5edc9d906c5 0x179c2de4bdd8b26 0x165c2d74bdf88d2) (w 0x1b3c38f45fb8bf6 0x2f6618d8bd897c3 0x3400b80150edd 0x2f9611b837897c7)) (q (w 0x1e6a42cc85917c5 0x10ca5f1c45308aa 0x10d25f3c30d07fa 0x9f25f4c1a707fe) (w 0x117432d4beb8612 0xfb4414445d88b6 0x138c31f4bed87d6 0xd2c1d64bef89be)))) (q (q (q (w 0xdca5f8c37706f2 0x20c25f9c34b0726 0x22925fac3e107da 0x24aa5fbcbe3068a) (w 0xa025fcc87b0472 0x10d25fdc27d003e 0xe4c1b84bfd835e 0x8042d74bff8696)) (q (w 0xc5c190886c8403 0x300e33088849803 0x30162d786450cd1 0x5c00680150f39) (w 0x10641c5491b9236 0x302632e85cc980f 0xa02605c25b0501 0x10d2606c28303c6))) (q (q (w 0x16842e14c0f834e 0x304e0d886a69823 0x2eb61be8bad06fd 0x7f60fe824b04f9) (w 0x7f434f804b0411 0x3056284865a8413 0x10ca60bc31b108d 0x26844254c1992f2)) (q (w 0x1fe44e54c1b8cc2 0x16fa60ec91511ee 0x80260fc59f0bce 0x138c31c42018b32) (w 0x1edc3eb4c2189be 0x6440c683ba8f6f 0xeee1a88794831b 0x308e1ef83dd1051))))) (q (q (q (q (w 0x18ea2abc6a50aad 0x6c421c46a58612 0x272a613c31f184b 0x272a614c7f511e6) (w 0x2a72615c80111fe 0x7fc34e4c2d868a 0x30c638586c4985f 0x30ce3ac85990d3d)) (q (w 0x164c2cf8c09122d 0x1012270c4e309c2 0x165c2d64405868a 0x61e0c383b6922f) (w 0x9f2604c9811429 0x10d261ac2ef05d2 0x2f4a0c3c3ff030e 0x11fc4904c378b2e))) (q (q (w 0x244c6144c39920e 0x14341a8865a9853 0x26c619089b09877 0x1d7261ec3e906ed) (w 0x308c5f94c3f9372 0x8e411e875c9847 0xdcc1bc8351069e 0x21ec1f1883c9883)) (q (w 0xa961ee82a49887 0x17dc09f86e50ebd 0x9c209fc3b5076e 0x184c5e942718606) (w 0x19ec4c383628bef 0x3116303820f0dcb 0x311e33d89bb0c71 0x31264b787bd0cf5)))) (q (q (q (w 0x19022fbc5f70c26 0x26ec31d4c4b8d9e 0x25bc3de86809377 0x313e1ef882e989b) (w 0x1702628c9bf0d01 0x2a4a629c46b13c6 0x315610583170c12 0x315e1aa835708ad)) (q (w 0x13fe27f850112c5 0x14061a583970719 0x29d2301c603186d 0x2d1c1c4838b04de) (w 0x15742c54a758736 0x316632c89c6986f 0x2ae262dc9a706d1 0xd4c5184ab98492))) (q (q (w 0x31760f982b49463 0x29625bbc35b16ed 0x8641b34a5986b2 0x317617d8c5c98bf) (w 0x1d3e34e874f08f9 0xc0618083030d25 0x4d2630c6cf0e81 0x6a421a4c638346)) (q (w 0x22da632c4030353 0x115a633c8a10cde 0x16ec3464c6988ea 0x15d451b45bb8a2e) (w 0x31b62828a3698d7 0x31aa637c6590a25 0x1e9c21c4c6b8ac6 0x31c62cf85e08f4f)))))) (q (q (q (q (q (w 0x2bdc1a8834f18d1 0x231451b4c6986ea 0x31d606c854898e7 0x31de1188221117d) (w 0x31ae34488c518d5 0x31e639289c31539 0x23142b7855f146d 0x1a441828632946f)) (q (w 0xccc2254c7b8d2a 0x18ca63fc1cd18fb 0x320634886950852 0x188c641c4d90d11) (w 0x158c3444c858d0e 0x322619e8988990f 0xd92645c6090c75 0x13c431f4c8d93b2))) (q (q (w 0x32461078a64991f 0x14525dec4f51779 0x158c2894c9388da 0x325e2818510992b) (w 0x18f621b8c610c79 0x162a64cc22b1379 0x2b842214c9b8ad6 0x327e0fd8376993b)) (q (w 0x3286113823b117d 0x16b2651c6490cf9 0x193433c4ca588be 0x32a62818942994f) (w 0xae2650cca110d5 0xd9215cc22d00fa 0x19ea5c2c369170a 0x2e844e58cab8cd6)))) (q (q (q (w 0x17f46554cad8622 0x32be315863e9957 0x126a658c20f04f9 0x18043ac4cb38182) (w 0x16b43248678996b 0x2b9e5738680996f 0x7340de8b471939 0x32463038c90993b)) (q (w 0xd9265ccb7d06c5 0x1a9c34e887101be 0x3944384cbb8d8a 0x144a65ec36906c6) (w 0xc5c5734cbf8a96 0x330632485ac95cf 0x330e18f81b50871 0x16d2662c9f11949))) (q (q (w 0x6d44e54cc78c0e 0x10cc21c8c650802 0x2b5e56b871e9993 0xdf413cc27906c5) (w 0x132c2a687589997 0x19f2666c67d0cf6 0x33462a68ccf8cda 0x10ca669c54d0d01)) (q (w 0x259c4d3872b1996 0x193433d4ccb867a 0x335e39f843299ab 0x33661a78351117d) (w 0x142c087819f0d29 0x19f2087c5230a52 0x15443aa4cbf997e 0x182c5d04cdb8a9a))))) (q (q (q (q (w 0x184c4654ba1864a 0x6cc21c4cdd90d6 0x19ac302867a99bf 0x338e0f1836299c3) (w 0x2a7412886510b9d 0x339e29c880e99cb 0x149423f81071182 0x197c46385030a46)) (q (w 0x33a633486611142 0x33b65058ceb919a 0x2d4a677ccc10cf5 0x2ac3204b538392) (w 0x106c34a40a98152 0x33c646287dd131e 0x1f746788b370b19 0x9c45c3458d918a))) (q (q (w 0x27a59bc59f153e 0x16d25c3c1cd037a 0x81434f4cf1841e 0xd8c32885b099e7) (w 0x384073869e99eb 0x33de328859906ca 0x1a7467cc0e106c9 0x33ee102821910e2)) (q (w 0x26041b185ab19dd 0x1eb43d189a713e2 0x1654466865119d2 0x33f64db866899df) (w 0x33ba67fc64512b1 0x192467f867b0b52 0x140c29888c68b53 0x33be464856b0a26)))) (q (q (q (w 0x33fe2d488cf09e2 0x2322636c8c518d9 0x31b4289856b0a5e 0x1284233847f118e) (w 0x23042f580670946 0x83c407884d19fe 0x269c1b2836301c6 0x191432886690f5a)) (q (w 0x16a44678595119a 0xba431645a989d6 0x1e242d586390c82 0x269c3678cf706c6) (w 0x22f433487ad0f52 0x165c32286510fb6 0x19a22d4c5a90b2a 0x1914328820f151e))) (q (q (w 0x2a3e28189c08f13 0x2cf2636c6590a49 0x99c59ec39d020e 0x197c33088c71142) (w 0x99c1ce838899ef 0x33fe19d833d1142 0x1bca677c53519dd 0x1f240b38601199e)) (q (w 0x1e8c4b389810872 0x38434f8ce90f5a 0x8143ed88bd1186 0x33a610782150432) (w 0xfe40d58cff101d 0x269c219843906ca 0x33dc4074d0192ce 0x1eb4681c6690a72))))))) (q (q (q (q (q (q (w 0x33bc4678ce91a02 0x1a9a674c20f109a 0x6940d68b2305c2 0xa5421a810300c2) (w 0x33fc1ce83f9071a 0x99c19d87db1186 0x21c4673833d1142 0x259c3ed88bd06ca)) (q (w 0x33be68187ad134e 0x3fc1aa805b117d 0xe741c78389052a 0xc943534cff84ce) (w 0x33fc45084031a03 0xc240fd87db1186 0x213417383f9101e 0xc443624cff919a))) (q (q (w 0x33fc21a81a5035a 0x384071869f0d3a 0x340c3d6896719de 0x230c4668ce90612) (w 0x7ec46087db117a 0x83c4268219040a 0xba417285ce99d3 0x1a7c4388cf899df)) (q (w 0x6940d68cef0d4e 0x1e044b389a7086a 0x197433487a10f5a 0x5bc2a0814099ff) (w 0x2140d680a502d2 0x14c44d288c6810b 0x1f7467485c70906 0x295c46740a59182)))) (q (q (q (w 0x50628c854b0ad6 0x28ac3d1865d19d5 0x117c0a0416992a2 0x27c44c081418b62) (w 0xd8c32386690f46 0x29429a88c902d2 0x1192052c5a91182 0x27c42d885af0992)) (q (w 0x1d1c32386690f46 0xd041a180e7162a 0x1f6c45e836306d2 0x33a605284870b52) (w 0x33ae09a81970261 0x19844638a671141 0x40c0994d038cbe 0x5a46744d05873a))) (q (q (w 0xe74083813082d3 0x1a7c6804ce980ce 0xcf4632836501c2 0x14bc4638ce91142) (w 0x10e41738537101e 0x1eb44b389a7086a 0x22f446181af1416 0x86410280a50fb6)) (q (w 0x341e0b4820f109a 0x6b4684c3250871 0x38434f86a71a17 0xcf4201840106ca) (w 0x34363ed88bd1186 0x1f7413181c30269 0x3412687c39d118a 0xa5419383870386))))) (q (q (q (q (w 0x3434450839d1a1e 0x19c46287dd07f2 0x259c67f8432870f 0x1f7632e86690f5a) (w 0x15465d8191024d 0x1a7437186b9010a 0x10e41a1887119de 0x203c07181ab06ca)) (q (w 0x1ad437487dd070e 0x1eb43c08967134e 0x341c46486690f42 0x1f6c45e88c30cba) (w 0x7ec05284870b52 0x83c4268219040a 0x1560b4821510d6 0x49c36f87ab0cd1))) (q (q (w 0xe4414c80ef0092 0xcec19e88a104ce 0x38c05285eb03f6 0x10d421c830907f2) (w 0x213402a88cd0356 0x38c3f78169041e 0x197c53588c6810b 0x16a43a180848b53)) (q (w 0x21602a88cd014a 0x286a36fc5371191 0x340c51546e3873a 0xe1c5398b9e8fbb) (w 0x340c33487ad12ce 0x228410a886b0fba 0x21440780670dc6 0x15446680a50bd6)))) (q (q (q (w 0x8640fd820f109a 0x34021c3c169040a 0x319421a84390802 0x1f6c46187ad12ce) (w 0x6bc33486e31142 0x38434f83871192 0x228419e87dd06ca 0x203c0338d030dc6)) (q (w 0x15446685eb010a 0x83c1028219109a 0x1f6c45e816903f6 0x25542d74055814a) (w 0x29652b8362810b 0x1eb43d189a71302 0x11920b4c55319da 0x13241c3cb150e8e))) (q (q (w 0x16c407080e70682 0x1e241b483630b5e 0x1eb43d189a713e2 0x83c24387db117a) (w 0x282c68188cc8fbb 0x326a3eec7dd0cd2 0x14d446448c583ae 0x230402a88bb118a)) (q (w 0x5041b147dd8fba 0x23244d389f11302 0x5a43c487ad0f46 0x83c3ee88cf19da) (w 0x316c3d64141909a 0x1f760a08ce682d3 0x19a450585a91199 0x83c3ee88c102d2)))))) (q (q (q (q (q (w 0x50440780e3109a 0x23042c688d08283 0x28dc02a88bb0a72 0xf941968a5a82d3) (w 0x17e44b0458d874a 0x8541b186510b5e 0x269c0a0858d10d6 0x22ec3d189f10f5a)) (q (w 0x5a4407458d80aa 0x33541b141698b1a 0x32d22c6c2150c26 0x16a633d854f0aaa) (w 0x19341a08a570d3e 0xda41b180e101ce 0x295c43885a88fbb 0x153c66745a98c9a))) (q (q (w 0x18443008759118b 0xd94070869f0f92 0x1f7410282190b52 0x269c4c08169119e) (w 0x22f446187ad0f46 0x1bca0b4cced0fb6 0x16a6102821901c2 0x1a043dd89b719d9)) (q (w 0x5a446485530c0e 0x230467488c69437 0x2daa51bc5350a5e 0x231c4688267020e) (w 0x233632e865f119a 0x85443583e518d5 0x286c467833d06c6 0x22ec33487ad134e)))) (q (q (q (w 0x3fc0984a1b80aa 0x286c51b88a094b7 0x286e0a081691192 0x27c51bc103071d) (w 0xe94199832b168e 0x2e7e29b880e96d7 0x286e0b488c91436 0x22841cc88cd173d)) (q (w 0x15445d8a1b0cc2 0x1560b488c90282 0xa520a0c5971865 0x180433d41698492) (w 0xf741d648cd8cd6 0x2bea50dc37706ea 0xd7422e4b9f88da 0xd7600a800d0fce))) (q (q (w 0x30ce43482071095 0x25aa1aec01706b9 0x12ec3c184590086 0x316e1d0837292d7) (w 0x8a44f64c6b86a2 0x136e26d8ad093db 0x178e2f5847f0bc5 0xd8a41cc839175d)) (q (w 0x2b464a88981194e 0x1782528c34d14a1 0x167c11a822308b2 0x2b361ab8acc975f) (w 0xa6a5bcc2f716f1 0x91264dc2970176 0x1162122c0090026 0xa9c3534ca786aa))))) (q (q (q (q (w 0x66c08842a78eb2 0x333e3038a64996b 0x110a66ac9a1116d 0x11414e4ce7881a) (w 0xf7c5f94ced8082 0x237418d887899ff 0x340e1e983729a03 0x27ba683cb8b0d31)) (q (w 0x34363c189ef869e 0x343e11082310ee1 0x8d414f4d119372 0x1945a34d1380be) (w 0x33b66768389053a 0xe3265ac0d51969 0x11bc24e4d1584ce 0x195428b446f80be))) (q (q (w 0x1db268bca79093b 0x8b414f476d86aa 0xa7268cc32f00b2 0x333a68dc2970056) (w 0xdd2624c6071892 0x10a41c44d1d83f6 0x326c19b4d1f84c6 0x32d44464d21852e)) (q (w 0x32d61a88374911b 0x348e02180450719 0x145428984d308ed 0x152c62685ac9a4b) (w 0x313628a851308be 0x32693c54b0d01 0x11d468b85770aca 0x884118845a9a2f)))) (q (q (q (w 0x34a432c83749a53 0x1141c74d2b8a0e 0x18cc3494d2d8086 0xe340cf83889a5f) (w 0x118423189629a63 0x34d64668ccc9a67 0x60269bc59515c5 0x14aa69cc3d70292)) (q (w 0x1a02295c50b0216 0x9842ef4d3b9302 0x7ec6674d3d8b46 0x11141958b86999f) (w 0x8545604d3f8886 0x98c20f83889583 0x1ac14d441f86a6 0x43404f4d419936))) (q (q (w 0x11c240410d968e 0x43632b810c8903 0x31c26a1c6070cf1 0x31fc5a34c718bd2) (w 0x17ac6764b479a7e 0x17ac38e865704ce 0xcac086471d84ce 0x11fc38e85e10666)) (q (w 0x3292086c5eb04ce 0x8b45c1471d8bf2 0x31fe1a983889707 0x99c6384ced881a) (w 0xf04546868c9a8b 0x133c2724a8d879e 0x5c00a877089cb 0x8642d84d47923e))))))))) (q (q (q (q (q (q (q (q (w 0x15a400b446388c6 0x261c3404d498aba 0x35362fc86809a97 0xd941b180e7185d) (w 0x353e2358514985f 0x2a02034c0bd00d1 0x33ac08a4d51803a 0x355611883749aa7)) (q (w 0x9ca383c70706c5 0x346a34d5783e6 0x6d43534d47923e 0x3566219843907fa) (w 0x5f403e81490ee1 0x120a6adc3d70306 0x11c2424483808e 0x139e02384e6890b))) (q (q (w 0x2eda66cc34d19b1 0x167c5ef487790ee 0x2f7e1a88c3c976f 0x11ba689c5ed1a25) (w 0xcbc5c1446f8bda 0x1ec61ad87b09707 0x2c0a0f4c34903d1 0x179c59b4349867e)) (q (w 0x2cde1878cae9607 0x27fa5d7c5e9175d 0xe745cd49ff9a46 0x30ae48e8c2a9737) (w 0xae2229c45309fd 0x113c1c342b98016 0x13fe1cc8b46870f 0x2e62086c3990219)))) (q (q (q (w 0x19946724b47873a 0x2ef626f8bbc9733 0x34ca64ec3e31939 0xc45ca4caf889e) (w 0x32b61928cac972b 0x2d1a5cdc0111735 0x11cc5ca4b47801e 0x339604b8632972b)) (q (w 0x34ce1d280610255 0x16f26aec5630d09 0x5340c04d5f8caa 0x1cae395877e9ac3) (w 0xd642d1821f1635 0x89411b879c9637 0x1bae37581b69ac7 0x1a7a6b2c39b0715))) (q (q (w 0x10b26b3c20d03fe 0x34c41c481f905fa 0x35ae2a886809ad3 0x83c3794d6d8c22) (w 0x35c62858b4e9adf 0x111417b80bb1691 0xf0205dc0410896 0xabc16a4b49829a)) (q (w 0xeee1a783ba9ae7 0xdda6bac07d05bd 0x82c4fb4d778452 0xafc33d49f78c26) (w 0x269c4c083b906c6 0x1e843d687a30e5a 0x25bc5324d79867e 0x35f611c8c3c9af7))))) (q (q (q (q (w 0x18ea6bfc4750f89 0x103c1e14d818f26 0x361620983be9b07 0xeec6c3c0330a29) (w 0x36261bc83730cb2 0x362e3bd89b71809 0xf5c0a682cf1495 0x36361f789d69497)) (q (w 0x22b26c7c0e710e1 0xdca6c8c5630aea 0x295c1b24d93869a 0x2026cac9511302) (w 0x365e0be81810166 0x1b1434e832117f5 0x190c33d4d9989c6 0x320e64186869b37))) (q (q (w 0x367621989d91911 0x1ab607181ab0d59 0x367e23385770a21 0x5a6d0c3d714b1) (w 0x1cac54e4da38aee 0x186c00b472b867a 0x369e1128c3c9b4b 0x15e4346861d002d)) (q (w 0x440058a4b07ae 0x2c52580169b53 0x1fc00b4dab8022 0x292c1eb8b1d1b5b) (w 0x36b26d7c0110016 0x36b6008800b1496 0x225c4588d9d11bd 0x60a6cec92b10ba)))) (q (q (q (w 0x368c0bf4db19b46 0x440058a4b07ae 0x36ce190885c9b47 0x1d6e113861b0eb5) (w 0x22dc49a8a931271 0x2b4439e4db590c6 0x2a4c44d4ad18866 0x2b4444c88851092)) (q (w 0xc844244a939b6a 0xcf433f88b295a3 0x1a043df89a706c6 0x19fc19088628cff) (w 0x24da33fca9315a2 0x2f0439e89f11922 0x89c6d282dc9527 0x23941908db495a3))) (q (q (w 0x228c3958c909b6b 0x10ca395c88911c2 0xc843208c6198c2 0x1cac4714db78e56) (w 0x36ee190898a9b73 0x24bc6dec5371045 0x227c549893a9b7f 0x21941fc893d11ce)) (q (w 0x19fc2c08d9c9b83 0x36fc3958db70642 0x22d43308dba8e57 0x201a395c72b11c6) (w 0x1cac42e8d9d8a6e 0x2934211894f038e 0x68c1fc8dc1084a 0xb542fc81fb15ca)))))) (q (q (q (q (q (w 0x369c5008daf05b6 0xac46d68ad106b2 0xf5c008800b1496 0x19242d789368e57) (w 0x1e8c4f889810cf2 0x25dc5054ae58cd2 0x2b9449a893912ef 0xeac58b854b156e)) (q (w 0x10346c284110896 0x227a6d7c3d7138a 0x1cfa549c8e71526 0x24cc4718bc11b16) (w 0x2a4e432893d1526 0x2f026dacdb510c5 0x282c6dbc7ad12ce 0x36fe2a581829b77))) (q (q (w 0x19fe6da8db90cfe 0x212c532895515b1 0x108c33f885f10c2 0x36ba33fc3f91526) (w 0xf5c4e2867f15c2 0x13762bb84dc8cff 0x27c42d8845f002e 0x24e450585950f46)) (q (w 0xbdc04f80c30c0e 0x368c2fc82db033a 0x292c1588dad0e56 0x25561eb80110016) (w 0x2a4e4708dbb1265 0x1f441fc895510be 0x36b456885f905b6 0x440058a4b0562)))) (q (q (q (w 0xac4568867f07ae 0x674008800b1496 0xf5c4e2872b1b46 0x19fe1ac8da71b5a) (w 0x36624aac20f1525 0x9441a383830312 0x221454e8b99129a 0x108c39287810e12)) (q (w 0x227c4c587a10f5a 0x226c32e8a0b0b2a 0x1f4c44588991112 0x10ca4aac3f912aa) (w 0x2184427865d0e86 0x27c05083f912aa 0xb5418482f70fa2 0x2b440f0867f03f6))) (q (q (w 0x440058a4b0562 0x27143958da3033a 0xd646d38dad07ae 0xbdc5bc8b1c85ef) (w 0x27143958da3033a 0xbde6d683d70022 0x296233fc1fb0b5d 0x2b6217bc3d705ee)) (q (w 0xefc42583f91832 0x1f444278865106a 0x212a395c3d70612 0x7ec43288351652) (w 0x21241eb82b105aa 0xd6439583591b4e 0x2c6a395c0110562 0x123c1c3486184c2))))) (q (q (q (q (w 0x152c58b49558042 0x193408e86791016 0x26041be83830502 0x1eb43d187250e12) (w 0x1984334898b0f42 0x301208ec8851112 0x1c0c35889f10f52 0x1eb21c1c20f04fa)) (q (w 0x22cc3308ad91996 0x47608e838311c2 0x19846588701140d 0x47444e8935116e) (w 0x17e46d1819d013e 0xb7418487d11402 0x7ac135826d05aa 0x292c1588ad10492))) (q (q (w 0x369c1eb80110016 0x36b43958da906b2 0x36841fc82f710c2 0x2c5258db0823b) (w 0x36846d68a0107ae 0x1de439e426b8022 0x36fc57242dd9782 0x10342088acb039a)) (q (w 0xb7447343839b0a 0x2eb45404411926e 0x1ee467880c9004e 0x1e843d1872513e2) (w 0x198419e8a0f0cd2 0x1f7c46c88d31146 0x25e456c42dd85ba 0x23844598bc10e03)))) (q (q (q (w 0x20d452680a105ba 0x7840ae83830822 0x9ac16d85f907f2 0x168c08e81f903f6) (w 0x2c5258ad11b42 0x441ac83d70562 0xbdc4308dad0e56 0x1c2456180c485bb)) (q (w 0x262c3d684eb0346 0x198456c87930c82 0x22244428d8b0642 0x227c6c28835149a) (w 0x17e41fc82dd1132 0x4740fc81fb05b6 0x369c1358da10b46 0xbdc430872b06b2))) (q (q (w 0x292c1588dad15a2 0x9ae1eb80110016 0xa0c06481191aa1 0x1eb439287090f72) (w 0x2b64507898b0f42 0x239445b83210cc2 0x23ec3fe8d85106a 0x7ec135889d127a)) (q (w 0x36841fc811d03f2 0xbdc2d188610e56 0x7840ae8da71b52 0xf5c1588dad06b2) (w 0x1a743b184f6823b 0x1944322837c84d7 0x936126862c85bb 0x25a217bc3591621))))))) (q (q (q (q (q (q (w 0x13c431c438393b2 0x34c420f809e8823 0x170426a86248e57 0x1de610a8a5e8ec7) (w 0x1a4448f498b9582 0x278456044e989d2 0x2a0c505491f8cba 0x25c64b8896c93c3)) (q (w 0x3c61a380f10701 0x292e18982070585 0x1c7a52fc39506e1 0xc644e54a839af6) (w 0x2b0e06483809527 0x9fa568c9a712d9 0x8ac5854ae585ca 0x2c6e1168d74962f))) (q (q (w 0x2c1a58ec31319bd 0xfec5fe4b798472 0x30161278280975b 0x30661a5839706e5) (w 0xe326a8c20706d1 0xe5c1ba4d7581fe 0x15044b14d7b8696 0x79410680cb0c16)) (q (w 0xd9433d867d1956 0x26041db83b512da 0x1cec39e872d12a2 0x141c22d4d999782) (w 0x368e114823d1b43 0xdf26d4c3ef0d19 0x140c28a4dad868a 0x363e6c783689b5f)))) (q (q (q (w 0x19ea6d8c1c90881 0xbac3874db58c1a 0x182c2aa86809b73 0x36fe1f48c189b77) (w 0x60216cc03105b1 0x182c6b54dc180fa 0x1a860f186a09ad7 0x61c33e85411959)) (q (w 0x259c4c083b70866 0x8c41bc4dc38e5a 0x371e0f283b29b8b 0x18fa684c1b51a11) (w 0xd4c55a4dc98156 0x372e1f789c4956b 0x1a1a6e6c3d90d11 0xfec2194dcf87b2))) (q (q (w 0x374e1ec868c9ba3 0x15e42b185751071 0x15dc2b2891a9bab 0x186443c4dd79086) (w 0x11ac28c4dd99246 0x190c3238c449bb7 0x191c5ed84389bbb 0x377e2b18dd697b7)) (q (w 0x191c0718c8d1361 0x191c3838282991b 0x19143048bd28e0f 0x181c4b9836697a7) (w 0x37863228647041e 0x378e05e80c30539 0x167c5d78a791a81 0x2ebc54c4de58bd2))))) (q (q (q (q (w 0x37a622f85189bcf 0x1f9c22e45b38b66 0x13a45ad8015001a 0x37b623985189bd7) (w 0x5e40c1854502b5 0x25ce4b983628a8b 0x157c6a34def841e 0x13a44a74df18ade)) (q (w 0x27e274809e929f 0x263a516c4e91459 0x13a40e1498f89d2 0x27fe27489fe8387) (w 0x28d2517c4e9145d 0x13a45264a3589d2 0x2cee2748b3a949b 0x2e32500c4e91401))) (q (q (w 0x13a400b4b8d89d2 0x1f4627487d0802f 0x2e6a5ddc4e91775 0x13a45704b9b89d2) (w 0x2d1e2748b4695c3 0x3200ac4e90029 0x13a453a400d89d2 0xa9627482a494eb)) (q (w 0x32725c3c4e9170d 0x13a427f4c9d89d2 0x345e2748d1689ff 0x34fa1aec4e906b9) (w 0x13a45b54d3f89d2 0x476274811c96d7 0x36926a4c4e91a91 0x13a44fa4da589d2)))) (q (q (q (w 0x436274810c93eb 0x36aa05dc4e90175 0x13a43954dab89d2 0x1cae2b68ca889d3) (w 0x62586c6431619 0x143c2e14df386b6 0x2d74423450f8caa 0x5c3c14b45968a)) (q (w 0x37d62a5851896bb 0x276a6fbc57511b5 0x339459d49db87de 0x339602386950d22) (w 0x1c1a6fcc3e510d1 0x337a6fdc2070626 0x117c6fa4dfd8636 0x38064d088b09bff))) (q (q (w 0x149a701c6430dc1 0x2592702c043008e 0x38265358e07822e 0x197470485371259) (w 0x28844d2885a925b 0x382e08b88ea9c13 0x17e4372492d925a 0x167c53e8a5303f6)) (q (w 0x383632186470bce 0x145a707c3530cb5 0xd541ab875708ea 0x5c3ab4e119152) (w 0x3846708865a9c27 0x127c24c8c9300d1 0x140c23585e708fe 0x126670688ea80d3)))))) (q (q (q (q (q (w 0x210270ac46d0a31 0xd4c520472b8e56 0x24e453589269083 0x37ec0928bda9273) (w 0x20ec6e58879040e 0xc846468939151e 0x2412520c65f0cba 0x197c520890d151e)) (q (w 0x37744914a418a72 0x19744928e0d1bf7 0x1cac4994e178cbe 0x385c6ee8c8d14d6) (w 0x1cae4968a410cba 0x20dc2cf856d1c21 0x140c6ee8c8d1212 0x290439589051216))) (q (q (w 0x198432f865d125a 0x29ac46b472b8a72 0x14e439588e311ba 0x2152395c65f0cba) (w 0x216c4d28a210a72 0x1cae39588e38cbe 0x1712485c5771bd9 0x275a499c4710c36)) (q (w 0x158c6a34a418af2 0x38463448c83191b 0x15d470bc6170d09 0x1cac29b8e009c33) (w 0x14dc4974e018cc2 0x2c267008b089c37 0x2852700c9a11169 0x5c22b4e1d8a96)))) (q (q (q (w 0x11c43f38e1f802a 0x3411f4e2188ea 0x2a463e08a90847f 0x5400680170031) (w 0x3400a8b5c9c47 0x38964d08b5896bb 0x24a270bc56f1c2d 0x2c2449e865f151e)) (q (w 0x43e23f810e9c4f 0x198466a8a8f1c49 0x3356584872b1c4e 0x2adc08b8e0d11e9) (w 0x15a41ae4e2799aa 0x106c4c7858b186e 0x381434a84190826 0x1a5420c8b590a06))) (q (q (w 0x1cac5848e2706be 0x133c0e885909c0b 0x37840718519108a 0x11fc47a4e279a8e) (w 0x2adc08b8e2714ee 0x3782713c65f1252 0x389c2b6884501c6 0x3354584872b126e)) (q (w 0x378634a8cd59c0a 0x19843ec898f0b15 0x33546f084190836 0x26924c7c72b1612) (w 0x3524006801508b2 0x38162ae8de18ad2 0x263c34a841916b2 0x263e3958b0919aa))))) (q (q (q (q (w 0x263c4328c1b0e55 0x263e1ab8ca68e57 0x3232584c50b0cb5 0x140c6cf4c1b8aea) (w 0x65c05981de991b 0x25b2653c17d0302 0x159400a4cd583f6 0x117c5384d9f8aee)) (q (w 0x375e6ea8dd69c4f 0x38a6133898f18e1 0x38ae21183530721 0x23aa716c5751c45) (w 0x38a432d4e2f94d6 0x38c62f4859f14f2 0x38ce706848118e1 0x29a271ac5031c61))) (q (q (w 0x346c4c74e378c4e 0x346e32b82670bc2 0x249632e865f1249 0x10425dcc0ef1771) (w 0x2a3c49644118c4e 0xd8a71cc65f1252 0x340410a863b17c2 0x191c2fc861d10f2)) (q (w 0x76c1f78d009c77 0x68c27584f90c7a 0x1a44313858b0b12 0x15ac34488dd07f2) (w 0x2a3c47689610bf2 0x1a5432f892d022e 0x11fc5da85e08c7b 0x10ac31e4e3d8bd6)))) (q (q (q (w 0x313231ece390d2a 0x146271cc6450c0e 0x2d742b48e3f88ce 0x38cc4918e390a0a) (w 0x197c49388ed0cbe 0x390629c890c9c67 0x38d429c8e391211 0x38cc53585031c82)) (q (w 0x1cac133892d022e 0x139c2ef463d8c7a 0x35c32d492d8bca 0x29ae2818a790f2a) (w 0x2d644d2847f11f1 0x18f631e81170cc2 0x198445a8c81156d 0x23d231ec63d0cba))) (q (q (w 0x2b2c55b8929021a 0x18f439581171006 0x14e4454472b8cbe 0x45c71289a1021e) (w 0x380431e872b0cc2 0x18f432e86610e56 0x18f602d8130821f 0x4aa395c5e914f1)) (q (w 0xe3c1c68d1b1402 0x23e602d839d04ce 0x207a640c1af17b5 0x43c40388231bba) (w 0x26ee4dd867a9c03 0x27a719c1c70269 0x18c7194e3980c6 0x390602b81349c67)))))))) (q (q (q (q (q (q (q (w 0x2986322864714c1 0x390e28c85051c41 0x140c6a74e458a26 0x348c59d8a2e9c8f) (w 0x1bbc46281b6945f 0x62c30586c91396 0x2f0433d8cab05da 0x1ac439f87bb04fa)) (q (w 0x2f6c38f895f009e 0x190c32383630e0e 0x170a383c321021e 0x6c0294e498c32) (w 0x41c67285289c97 0x39362bc851899cb 0x195c727c62f1259 0x99c1ce8a2f013e))) (q (q (w 0x4e434f82a69ca3 0xedc1da813b027a 0x38b209cc6430c8e 0xa9e4b086851aba) (w 0x1dca729c5651c41 0x39560068015002e 0x10ca72bc1c7013d 0x396e2008e598622)) (q (w 0x4d40828061013d 0x543cb4e5d825e 0x288e1178a229cbf 0x3492730c1010261) (w 0x70404f4e63805a 0x8ec2e14e6583a6 0x1df433d4e6788ea 0x39a61338b6a8efb)))) (q (q (q (w 0x1452735c535121d 0x29bc4944e6d88ea 0x2b2c08788250cbe 0x2c961ce8b249cdf) (w 0x23e4638898f0719 0x280a47cc39d04ce 0x280e1cd8e6504de 0x197c40d827700d1)) (q (w 0x144a034c8eb021e 0x206c28180691c0a 0x144a034c10f0cbe 0x380464088050af2) (w 0x204413b8b6f0642 0x43c32f881b0a06 0x39c6087881d00d2 0x1a47388a8f1c01))) (q (q (w 0x9dc32f810f1036 0x3934640883a80d3 0x197c53e846b03f6 0xc8432f8921128e) (w 0x39c670689469c03 0x380632f8e01124e 0x391c739c5351151 0x1a43308a6f1162)) (q (w 0x29bc4514e019c02 0x197c7008e7591ba 0x21da700c0690cc2 0x185c00b4e779906) (w 0x7d40f58c15183e 0x7d62cf8b03153e 0x320254fc53511ad 0x393441d8b038642))))) (q (q (q (q (w 0x83c32f8a6108be 0x1eec6fa867c983f 0xd8c530895f08be 0x191c60f89271903) (w 0x83c32f89210c86 0x307e700865f1246 0x83c5248b031521 0x191c53788b31162)) (q (w 0x380403482770cc2 0xfe409c4a91983e 0x83c640413980aa 0x2a4453788b3116e) (w 0x1a433086430c8e 0x36ba548cc1f1c02 0x197c46e8a6108be 0x380454888e1041e))) (q (q (w 0x2a4659088c694c3 0x81c61b81a317b5 0x18646ec8b5d1a02 0x258432f85a71c2e) (w 0x37bc4914b0394c2 0x191c4b085f91606 0x2c0e530865f0c8a 0x162c2b7800d1775)) (q (w 0x14a428480470386 0x15bc45645098a4a 0x41c0e1858b0abe 0x1a4431785090086) (w 0x1a473786611606 0x186c2e141c394c2 0x25aa284ce2116ba 0x39b432d835506ae)))) (q (q (q (w 0x21e42cf85090a0a 0x241438381fb040e 0x1fc45ac857f1c1a 0x37ec32f88ef1222) (w 0x142632f89270cbe 0x11a4456452994de 0x179c53b85231abe 0x1c1c454446988fe)) (q (w 0x1eec33d85f908d2 0x190c323836312be 0x22ac45287d70afe 0x35242a444698cc2) (w 0x196c62c8155002e 0x1e543ad870785ee 0x140c5d38e6d020a 0x11a4619859f1ae2))) (q (q (w 0x14a445b82770cc2 0x1a40e18a610a12 0x377445944698cc2 0x11a429488b70a13) (w 0x298403486610386 0x198432f80691cea 0x70e2bc8da880d3 0x11a67378e2500d1)) (q (w 0x14a600680171cbd 0x25ae73789a100d1 0x9dc33081f51ce5 0x1a1c5e98df883eb) (w 0x1c7c4b785af0bf2 0x7d4459820f06c6 0x191c234896b1162 0x7d603486610c8a)))))) (q (q (q (q (q (w 0x191c6228499103d 0x43c0fa88230c86 0x1266083812e88d3 0x191c6228e711245) (w 0x197c0fa89270c86 0x41c501849894c3 0x10641cd8d2d14c2 0x11a623480691cde)) (q (w 0x14243308e0d1ce5 0x198423488b1116e 0x30dc6f041f583ea 0x2d6440681d70b16) (w 0x1a40fa8661021e 0x15d4294406992d6 0x197c717881a83eb 0x8544f94469821e))) (q (q (w 0x248c68088790c12 0x24b43958b830c4e 0x40c32b87831ca2 0x34b41c4876d01fe) (w 0xe747378645164a 0x197c034885b04ce 0xc245eb896c8a13 0x17ac371829d03f6)) (q (w 0x25ae133839d00ce 0xfe421188c7128e 0x197c46e885b0a12 0x27ce23480691cde) (w 0x11a2501c53510a9 0x38a2234c9f314de 0x11a2395c6570e56 0x22b2234ce6f1342)))) (q (q (q (w 0x2bbc25084cf14ee 0x128623f80670bd6 0x128445485351161 0x43c40680691096) (w 0x11a6330846916b2 0x43c32f85091035 0x201c537885a8943 0x1426034865f021e)) (q (w 0x24b45ae86271c75 0x258428986550a0a 0x120463889230ad6 0xfe42118cf712d6) (w 0x2374087881b0942 0x11a432f850904ce 0x57c54049f39cde 0x25b423180cb03ca))) (q (q (w 0xedc1da8435130a 0x1cb44b389a70ef6 0x380c3da87bf0f76 0x31c449189f3124e) (w 0x33dc4b58481120a 0x191c25083f90846 0x142413386450c86 0x23bc3f8810f1036)) (q (w 0x1286737865f11ba 0x2a2c69681031ca1 0xe742508419164a 0x39bc32f810f1036) (w 0x142471a84a18a12 0x11a454784a092d7 0x1a64534813893e7 0x15b41928627100a))))) (q (q (q (q (w 0x123428c8ae9188e 0x16b4102845f08c2 0x269c3bd836308c6 0x1ed43df87bb0e5a) (w 0x27cc41186071c06 0x190c323896b103e 0x1f0c40988190c8a 0x12847378e3d102e)) (q (w 0x2044284826708d2 0x2cf473789a1021e 0x4e628482670942 0x88c2e084710e0d) (w 0x140c5d38a6b020a 0x17a45ac8d710cc2 0x1a442584690b3e 0x198409c810f101a))) (q (q (w 0x15a42ae88ac80d3 0x1dec2d6845f0a32 0x22dc3038e030f76 0x11a432285031382) (w 0x198403488b316b2 0x339445a40698272 0x1a44928ab71042 0x1a6087865d0cc2)) (q (w 0xd2c2d182211ad1 0x1492082c39504ce 0x3492085c50b0216 0x1b42087c3750462) (w 0x363c1b14139962a 0x11a61ec89d688c3 0x1a9a246cd6708c1 0xaa2250c1a5035a)))) (q (q (q (w 0xee42cb83fd1862 0x1426396879b076e 0x10e2323c0551195 0x6b435546d18626) (w 0x3384368875f034a 0x2d5c04f4707918a 0x38e2410c00f0292 0x11ec41b48b58082)) (q (w 0x249605386ea88f7 0x355a4b5c1bb02f1 0xd4c1df838905f6 0x275e5e6850085f7) (w 0x27ce11e82290031 0x4aa530c1bb1cad 0x1eba535c061038e 0x6ec04f47af88b6))) (q (q (w 0x2ba602d8a6b0256 0x2c0e11082310f05 0x2cf634e86f904ad 0x2d5e11082310031) (w 0x27a5aec2630529 0x87c14a8327065e 0x19644c78ac4974f 0x2b1618f86a6931f)) (q (w 0x25b25ddc46d0069 0x13241c34bcd841e 0x27fa5ebc3410993 0x2e6098812f0172) (w 0xf541b84bdb820e 0x12341a18cf8983f 0x25ae0a2896a891b 0x219a618c5631bed))))))) (q (q (q (q (q (q (w 0x19244b94c3387b2 0x10409849738c9a 0x11ac2f6849e986f 0x1b8a62cc067188f) (w 0x1b8e13385e9175e 0x88469484570a29 0x4c41ba8d550086 0x8cc6d08d249903)) (q (w 0x16c02083750442 0x296c6404ce580ce 0x33de1a5839d19ca 0xda267cc0ff0ee1) (w 0x29bc4804d2d842a 0xd041a18a809a93 0x1b12231c36908c6 0x85467a4cdb99b6))) (q (q (w 0x357e6c38d249aaf 0x373a6b8c3eb15a5 0xd3432d4d878c32 0x36a605786ea9b1f) (w 0x17842ee81eb04e1 0x177626585b484e3 0x2126eec03108ed 0xc846e84de18c92)) (q (w 0x37de2b18e2c9bdf 0x14a6fcc23706ed 0x9445c44dfb97f6 0x174c5dc89949c03) (w 0xd346814bb984a2 0x25fe1ad897e9a07 0x196a706c19d02ad 0x38341e24e1786b2)))) (q (q (q (w 0x187441c4e0d877e 0xf642828dd50d1a 0x116c485800c9c4b 0x242e08e85050a0e) (w 0x38a6438820306c5 0x38b641683ed06f1 0x26e411082310f29 0x38b64168e2d07da)) (q (w 0xa626b9c3271ae5 0xe8c1b94e2f845a 0x26e46e2878a9c6b 0x13c45d44dc593de) (w 0x33ec2304ba98c12 0x43a230c6c50d4e 0x3202087c3750466 0x43a67dc3a319ca))) (q (q (w 0x32066728c810a0e 0x325271cc1770269 0x32d400c4c958a0a 0x38f60d284609c77) (w 0x2b12728c65706e9 0x259c4d38439091a 0x395e30e868a958b 0xb943504e5f8af6)) (q (w 0x10cc21a8a07015a 0xb964db8ad8815b 0x325428a84671a8d 0x24042818535121e) (w 0x325471046a19262 0x368e6d185149cdf 0x29f257dc46b15f6 0xde26d1c46b1b46))))) (q (q (q (q (w 0xe8c738c9b91a1e 0x1dc411e83789ceb 0x353c4874e7993da 0x240429a8e7b8a06) (w 0x291c4804e7d9262 0x83c5944e7f8a96 0x3a0e73e89371d03 0x943dc80c90159)) (q (w 0x33845498cc8815b 0x184c6a54a9398ca 0x260457e4e859322 0x1ee43b887271b56) (w 0x323409680ef0202 0x2ff421a88450346 0x1dc257ec5031926 0x1bcc52c8dab818e))) (q (q (w 0x233410c82050cda 0x26045758cbf0d02 0x247447f880112a2 0xfe419e8e851106) (w 0x1dc265fc3fb11a2 0x24ec43087a50202 0x234465f87a31416 0x140c649886507f6)) (q (w 0x32fe19e8e851106 0x220c65f874315f9 0x14d448780671d0a 0x219419e89311202) (w 0x39fc73e89371d06 0x32fe3d0866895fb 0x68c5ce4e838e4a 0x24ea5cec4350f72)))) (q (q (q (w 0x1cfc3d289b71416 0x2e763dc8b9d01de 0x26dc3dc8a0b1559 0x10d439d873f0e4a) (w 0x2e762818b9c955b 0x1a0446688c50b51 0x269c4c08d9515d6 0x3a1474087ad0f46)) (q (w 0xf5c4228669067a 0x19c5ce83fb11a2 0x3a1474188651106 0x243c73e89371d02) (w 0x23fc40089010a6a 0x2bf419e8931123a 0x1cfc3dd8a928b53 0xf5c441899112be))) (q (q (w 0x2ab420083fb11a2 0x39f4281890f126e 0x211448085350b06 0x16a42a985510a9a) (w 0x23fc400833d15fa 0x24c4350893d123a 0x15364738d491172 0x234444181fb160d)) (q (w 0x192433786130b62 0x27c44c0867d0d02 0x145422f86690f46 0x39f449b89010a06) (w 0x1a8449e854d113e 0x7ec5a5454d9cfe 0x16a626385dc8b07 0x1d9a2eec74b08c9)))))) (q (q (q (q (q (w 0x185c34646a18d7a 0x240617685ce8ecf 0x2a4e11082310f2d 0x2ab61a583951931) (w 0x2bf61a5839506e5 0xdc22bdc57b0ecd 0x307a1b8c3d10472 0x143400a4767869a)) (q (w 0x329c69c80dd00fe 0x6c4362450d8292 0x8dc112876e9697 0x8c43ae4b9d908e) (w 0x2e765ce822b0442 0x307e41382310ee9 0x326642683d3104d 0x329e22884550b99))) (q (q (w 0x35262418b751209 0x39f62d18d5508b9 0x363c70685470789 0x39fe18d8c8a9b1f) (w 0x2e72740c0610269 0x50c06e4b9d9372 0xabc19c40dd8212 0x50e02882808213)) (q (w 0x304a19ccc0d1815 0x1fc00a4c0b834e 0x8dc5834c139a72 0x540068e129a73) (w 0x3a1630b88769c27 0x10d419283111c79 0x38f64b389a70866 0x224a5a5c1a71695)))) (q (q (q (w 0xe44924e878c36 0x3a260d68438924b 0x18ec31f84c509ed 0x1f2c1908280898b) (w 0xd9201cc039007a 0xf546194e8b8686 0x3a3603082949867 0xeea511c59f1445)) (q (w 0x135c6ee43bb8696 0x369e1a78da69bbb 0x2c5a747c3a115e5 0x15ac6fb4b1787ba) (w 0x3a4603486689bef 0x1ee2503c069140d 0x16843ad47b980d2 0x34ce0e98d328eb7))) (q (q (w 0x37026c4c3df1b11 0x17a450f4dc187d2 0x3a4e1d18d54943f 0x34da74ac39714b5) (w 0xfbc72f46638cc6 0x3761ab80dc9a6f 0x3392517c39d145d 0x445d34ce58746)) (q (w 0x2ba60038ae8974f 0x356a6e2c3a31b89 0x348c2744d5b823a 0x23e62f488f889d3) (w 0x502410c3d71041 0xe8c640414188aa 0x36a626f8da89903 0x363a665c0691995))))) (q (q (q (q (w 0xd546b44d8f869a 0xdc61a683709ad3 0x3802577c5eb15dd 0xd4c2744e018cca) (w 0x362e3038d8a89d3 0x39f26bcc66f1af1 0xf546c74e5f8746 0x19963328bb89b1f)) (q (w 0xd2c1f58b9d1379 0x17a451149bd872e 0x2ee66d486409447 0x38d61ed834d1c69) (w 0x117263bcc7706f1 0x2c1a73ec00d002e 0x7dc2d24e978456 0x16961ca8d1483ef))) (q (q (w 0x113c22a85b111ed 0x26c460b84389a2b 0x1bfc3c74c178356 0x1e3e02481348dff) (w 0xdd255ccab904f9 0x132c09f4e99847a 0x19c02d8d24827f 0x14366cf850c9d37)) (q (w 0xd4c1eb8b490a51 0x27664ec848c9d3b 0x146274fc3550f09 0xcc22b4ea19c42) (w 0x3a9618f8e889d47 0x35a2753c5ed18a5 0x1e9a6b4c1f90562 0x37c5c24ea98626)))) (q (q (q (w 0x3ab665e8eab9ace 0x3aa2757c34f0031 0x18143af4ea98416 0xd2c6be46058c2a) (w 0x265e1a689969afb 0x20a2758c53b1c41 0x219a759c3d307a2 0x3ace759882b07ae)) (q (w 0x3ad641383e9108d 0x21a408e80150f29 0x3ae66fb86889d6f 0x3aee2f6823318a5) (w 0x1a3275ec22b0759 0x94c4fc4ebf87aa 0x3b061be837f04aa 0x3b0e1a583971575))) (q (q (w 0x3b1610787890b61 0x2252231c46306c5 0x1d9a44dc89b08fe 0x31da763c82f183e) (w 0x26e44f78ec71c6a 0x38a434f4c778746 0x97612e81f89c53 0x2a5271ac88b1395)) (q (w 0x29445e44ec78c0e 0x2f264c08db494a3 0x272a30ac6150d01 0x29a2764c8ef0fe2) (w 0x8f41bb4b8b9716 0x3b3633686529d97 0x30964e58cad1849 0x38d2764c9111d91)))))))))) (q (q (q (q (q (q (w 0x309271ac7b71122 0x24ba612c66d0cd6 0x9f22b8c8430ae2 0x5473e4ecf8416) (w 0xbfc3194ed18fce 0x3b4e69b8ed085ff 0x196a76ac3fb116d 0xdca5eec60917ba)) (q (w 0x22c275ec3771d7a 0x24c276bc8c907f6 0xfb457e4df19be2 0x348c1ca87cc9db3) (w 0x8ac52f4edb8696 0x2a5c4254a5f8696 0x3b7e21183889dbb 0x2282697c4231a5d))) (q (q (w 0x3142770c33d067e 0x19343704ee38c0e 0x18ce2e386329dcb 0x3b9e02c822d0069) (w 0x2a964f889811549 0x2ce0c080b302f9 0x2ddc1e284250569 0x7b468342b58292)) (q (w 0x33ce10c8cf2878b 0x25f649f897d0f71 0x341e57582131975 0x1cbc4c0873b0579) (w 0xaf633787270e4a 0x341e57582031a0d 0xb1416381e50555 0x1a0433d8c25099a)))) (q (q (q (w 0xe0a155cce10c1a 0x4664be893f0232 0xb1639e89511a0d 0x32a21c1c66f1b69) (w 0x37c714497d8a96 0x8545754c2586ca 0x3ba626185569b6b 0x3332612c8711849)) (q (w 0x39f2775c7590cda 0x108c2bd8b4916ee 0x388a776c3db06a6 0x2b02777c5770aca) (w 0x2c7a4b8c21512e2 0x3040ed4ac18a06 0x2c3c4c18bfc83b7 0x38842e1498387f6))) (q (q (w 0x17e02f8bba963f 0x5ba5ddc1e50d3d 0xae2037c54b00de 0x6540ef8097065e) (w 0x6561ab8b7a82df 0x77e28a8e530a25 0xd215cc5051da1 0x2dee1eb807d172a)) (q (w 0x17e116807d00bd 0x14325cac5651ac1 0x34ba286c3d706b6 0x34be211841f15aa) (w 0x17826b0c3fd1cb1 0x394e1338ad50cae 0x25a272cc57506b9 0x259c4d384390246))))) (q (q (q (q (w 0x1c4c1554ef18f7e 0x100c0d8870b1a0e 0x396c49f84391696 0x65c0ed42ab952e) (w 0x140c292858b0b12 0x76e28189c71c0a 0x20ea385c42f022e 0xc2c21947138a66)) (q (w 0x47c1bf4d078802 0x47e1a283fb057a 0x38161a283fb0ccd 0x2af2779c533118d) (w 0x2b6477ac7ad12ce 0x3be629988ae9def 0x5245c94efb9dee 0x265c0be82210462))) (q (q (w 0x3bcc389856d07a6 0x6ac0d18117023e 0x47e5ac8efb1df2 0x47c389c53310f1) (w 0x84c65e411f8e16 0x3bd43344c25984a 0xaac20082c49de7 0x23bc44a8ef10232)) (q (w 0x10bc3f88d011222 0x3bcc29981b1034e 0x47c3898b591df2 0x14cc49341198e16) (w 0x10bc08b81db023f 0x33c3cd41198232 0x265c5bb8b5683b7 0x1b7c1fc8bcf07a6)))) (q (q (q (w 0xc6c54b84330872 0x46429b887b0e86 0x36d449542c58cc2 0x152c39e894312a2) (w 0x183477886810556 0x23cc48987f50636 0x14dc475887b112e 0x46408b8503058a)) (q (w 0xb162018c0e8557 0x298c08c82ab1c0d 0x46470d8119022e 0xaae28189c68233) (w 0x1b7e1a583930711 0x1532385c65f15c5 0xe22531c1d51cca 0x1e8a0f7c1eb03de))) (q (q (w 0x19a43d087ad1b86 0xa1c0624ae38cde 0x2cec0f58243050a 0xdbc1c5838d1a46) (w 0x5ec0c18aa907d2 0x34ac289417b8696 0x2bf476d81771553 0x3b42607c277072a)) (q (w 0x197c4ad4dc38aee 0x15941a58dc29c0f 0x1a043378cdc9b87 0xe546aa4cdd8cfa) (w 0x338443e4d558696 0xe5c4b24e1b919a 0xf161e283be9db7 0x3b6e6e18a471db5)))))) (q (q (q (q (w 0x2bfc23382b9138d 0xaac1cb88ed0696 0xae66f0895a8557 0x3b6a4e3c11f1045) (w 0x8a422d42ab8556 0x253c53088ea95ff 0x303c12181ef0852 0x11dc25c84cf02f6)) (q (w 0xf4c6918dc31bba 0xdd4019837307d2 0x4420bdc34b0556 0x2cec1c685031c66) (w 0x7bc0f581f10856 0xaac69183750026 0x2aa412141f18696 0x348c6e1817b03e2))) (q (q (w 0xdd4019837307d2 0x3a8a0bdc34b0556 0x5ec11485b7136a 0xd2c1558d2306ea) (w 0x7c611e8afe82f7 0x5ee6e1817b0a31 0x393a155c3fb1859 0x82c427442b84ca)) (q (w 0x1eba23bc8e110da 0x30da2dbc04100b6 0x354c098494f8086 0x2aa63098a94936b) (w 0x184c57fc66112b5 0x207c406880f0cde 0x303e08c88231012 0x30b61f683d302f6)))) (q (q (q (w 0x33ec6728e391339 0xdbe1b6836f0486 0x198408c8999101d 0x30de08c87969333) (w 0xdbe121836f1859 0x26e41d181191019 0xad46074c2d8f2a 0xdbc08c879706a2)) (q (w 0x22fa15ac24302f6 0x340c4dc8c3f152e 0xdbc61682b50746 0x26e215ac17b0486) (w 0x4643ce88230746 0x5ec121836f056a 0xd441d18c36856b 0xdbe0bd837706f2))) (q (w 0x3bc289817513a5 0xfec1a282bd1332 0x202440783510a0e 0x464411880d0f2e) (w 0xad41b7899702f6 0x2eb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,14631403653),(10,14631403667),(11,14631403683),(12,1008895386771816544),(28,162738995732487),(41,9740205143287027277828),(42,837725059920863261),(47,905318644199956613),(52,974901),(53,900803498022609028),(54,900812294115631236),(55,10478746006902391676948),(66,1697916439925375012),(72,14942214005766452543494),(79,95668115996806),(82,14020912673430140526628),(84,202317387407369),(86,29233489522750069109102477161628479718023365828614),(89,990895282651873425),(92,828762948696744086),(93,7121289990347640987785),(105,124824616366432827151122451),(110,945856537733341331),(120,11437512780695071825939),(125,10256777031044749778962),(130,628943362507443418936215150755),(132,58035339221018021035573392),(133,14429905043),(134,69823399088026170202333318),(135,7748533332050703696041),(136,963857191877664914),(137,963870386419859607),(138,963870386419851410),(140,9297978762851137363993),(142,102815948365981),(143,138552827412505),(156,10219793473103403728900),(159,28683330126454646216349121162268064532652305383442),(160,250093812170447533423001124868),(161,10920801280799883444249),(180,6789194545579271716903),(181,85838345315541998721253396),(183,304924906046613272717538963788144468754565),(186,347129889566062033499486706417719021961281),(189,140200014946461),(195,96725650673923516201844767),(198,94905178111042243969409047),(202,968378385838825619),(212,1441205211435089951),(225,139104060022941),(237,124826092412243082874101779),(239,15369650333),(244,124825391170226766032961571),(247,855785096552423587),(248,8449559144797226287238),(250,1139532216390582296),(251,126459139874987),(254,10920720216006859235363),(256,1603340847750127651),(260,65968943047493840774076926791644233734),(287,65893984251321865720864930),(288,1026919682631073957),(290,1026919682362613907),(291,869298094726373530),(294,110620808149360572291686439),(299,10846928735012546469922),(300,10847144907794660253730),(301,10847144912193109418018),(302,68310876637340193592213667),(309,15952379012785535331404239574199746564),(312,70126220951332925597876389),(313,1035923583082487970),(314,1035927981531652258),(316,11363433067676413796391),(338,77076142272406910624071814),(339,16980476000),(341,11437445232199628939305),(346,42374254097419681823649796443497070657),(348,13909408046408857853988),(354,1441187618577702937),(358,8744639491584524615813),(359,986391134744920196),(364,71333892167156816453861509),(366,1396170314471628838),(370,3448887),(377,102266461061291),(379,127007687401635),(381,69520245237368733807599784),(383,16040902827),(384,17114194087),(410,797232803100295327),(412,732949363068065809792615391240),(420,1387141124380139545),(430,981896881436541108),(440,1031427131354554541),(449,208915598368813),(451,22972247214591635689095172),(477,99517815881782),(482,77076031609960165746770085),(514,11437512782895236112425),(520,1657456061760413769),(527,842274297670394025),(528,6899911046516069097622),(533,9408879933364970578089),(536,31132238197548901095252000),(550,89070240825411),(553,262469585527588075253608267780),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,801729803912790148),(560,51177326554227825285614408649511403526),(561,484613267822020119514802301802496772997126),(562,1459208065542299652),(564,1139536614571597997),(567,8449545644995675234437),(571,8412580083309285474341),(573,7379400247656378327068),(574,179226167279687),(576,14362935495),(577,15436677319),(578,15436792007),(582,119997251088368065889673222),(588,968375087236645017),(590,15235514564),(592,119686534126683053747314694),(602,14942340130748496445506),(603,923326993851793540),(605,986377388634980484),(606,89070240825351),(610,111233572112012157292773392),(612,32945885226412326380421124),(621,1031448573240443021),(622,8707800064226497896588),(624,196827951161423),(626,114912388489360),(627,128107467563177),(628,6899911046515465175184),(635,12396644407632368042000),(637,1076457628526428294),(638,123159329734800),(639,7121289989798489202822),(640,824258248752439446),(644,2531773935528423506101384423571959977234200415936241074182),(646,67706930290411786862788755),(647,1062975420973605028),(660,119860458881048),(661,118210789040275),(673,121510733471942),(674,56826376431345803499552908),(678,1144037463540572278),(683,262472305979671133941301526556),(696,9298154421375527026716),(701,1139536613564973213),(705,1044961020785565733),(710,14020912673430744506413),(718,14905446649199623692322),(722,8523220020303370723478),(724,1603336998922854436),(729,13135072631779628957732),(731,8117328589839939027081),(733,9335083946572074418341),(750,1787970838340345860),(753,8781690628810659405990),(763,4612235513113841344553),(765,195720251220004),(769,1603340297994346537),(770,123315045777652445849600045),(778,1711436584052170797),(790,1648378493627318318),(792,17047609574),(793,16040444007),(794,17047609518),(798,828755250437603461),(803,1026922973514604573),(809,15385134061506068627506),(817,13208332683068834390054),(818,108210298805169410995052585),(819,11437373172956055093273),(825,14499699355916580896826),(831,1603372184301772898),(845,2028404381750012634529708617285636),(846,14499438098204019703812),(847,14647012050793696116740),(848,2760969),(849,14794586003383372529668),(850,202322018680940),(851,14610172612439680614406),(852,15089733908562725355524),(853,15089787958356128956422),(854,2398315446753187569689),(855,207262304305184),(856,3481897),(857,3514653),(858,3547417),(861,3252489),(862,3350793),(863,3285261),(864,3350797),(865,14351918195407746891782),(866,14462598659850004201478),(867,14647192232167689969698),(868,14794640053176776130566),(869,3481959),(870,846776247090708633),(871,3481969),(872,1441187617906696224),(873,3252501),(875,3350805),(878,3350807),(879,869299193969549478),(880,208915598884965),(881,69823915515782244624121992),(882,4612235516959112183844),(883,846779546565206189),(884,3547421),(885,1947304454500553425822304321011718),(888,3514697),(889,11419197076555677939049360733958707010131013451780),(890,3252517),(891,3350821),(893,3252519),(895,3006759),(896,2629687),(898,3449129),(899,4237577169921246848400250581401117624841248774),(900,3547433),(901,13208332681419566948390),(903,2150098839976533167854894152990724),(904,3350827),(905,117659287257113),(906,3481901),(907,3547437),(909,88521357598816),(910,1603411772693061730),(913,3691421716),(914,3383607),(917,1040457420286353577),(918,3383611),(919,3416379),(920,3547451),(923,3350847),(924,89070240825423),(929,2629750),(930,3187055),(932,3219781),(933,3252549),(934,3318085),(935,212947450041573385342862540804),(936,3252551),(938,14499618272979467206722),(939,900808995714924616),(940,14610298737421724516418),(941,125907840114851),(942,774708206148550700),(943,15053020595190753755202),(945,76171071437373599133302948),(947,1139513522411446436),(948,3383639),(950,855785096552456355),(951,756693807639068712),(952,139648849559684),(953,1026909785281298532),(954,729668911339962396),(956,1607840595865649197),(957,3449189),(958,4612235516962333802532),(960,3383655),(961,963859390498111574),(962,810737003167514676),(964,55531981414441),(965,864780198695960640),(967,101165808427017),(970,819744202422255670),(971,729666712316706840),(973,15237560108916392214578),(974,1134996176338190460),(975,103364563009564),(978,1040449725517078678),(979,2398292924906760044552),(983,990880988262350980),(984,990894734372290692),(985,8080516166485946712196),(987,1396215947962236935),(988,1396149973036736534),(992,8412471988114417819676),(994,14765555891),(996,119697676230353639839383581),(1000,58337570675921678262050950),(1006,63144577091456966753701091441725644806),(1009,102815008759955),(1011,14631403655),(1015,64874743218196),(1034,1026913082406707240),(1040,56523702313132271911280787),(1050,1148521271623344298),(1052,119860458913820),(1056,1148520721666203798),(1065,15906521293),(1068,119860459012136),(1072,1040434329870999715),(1080,14647012061241271173124),(1083,119860459044908),(1094,77076917049169904617586839),(1097,119860459110452),(1101,7416487432919978786868),(1107,109961364119576),(1110,119860459126838),(1114,905319193217540233),(1119,837758600931737658),(1122,208915598630941),(1126,208915598762085),(1130,13423018081),(1133,119860459208768),(1137,92366963015705),(1141,15034024088),(1142,14362935448),(1144,17047289881),(1146,17047290008),(1148,69823915515782244624154758),(1150,17047404641),(1152,108203214782563297027153967),(1157,950362337323491462),(1163,1603340848153272388),(1165,138553096503420),(1167,56631627259949),(1170,237708063293524588113074257929),(1174,8781690634858845773990),(1177,1044961021390069924),(1180,1135017615338291286),(1183,175926223028269),(1184,1441187618846335021),(1185,125908847050953),(1186,14362542177),(1187,15034138824),(1188,117661166739542),(1189,14362935393),(1190,1612345298024587311),(1191,12349284487),(1192,3416373),(1193,207261901692964),(1194,24483552063062511833915398),(1195,207266331328604),(1196,3121270),(1197,68727664984172),(1198,208915598770235),(1199,3449141),(1200,16980476129),(1201,2150158270771006118228631549427716),(1202,15034138776),(1203,3547457),(1204,169328482099220),(1205,6936818032266821443724),(1206,169328750534692),(1207,3481957),(1208,463926290916220973),(1209,554002134572900388),(1210,25942680003081725013854013281011702741382419578886),(1211,59380540940324),(1212,3088705),(1213,1026915284316102803),(1214,125908511432797),(1215,124259512311955),(1216,3416445),(1217,4612122903329330618397),(1218,169328750534676),(1219,3121461),(1220,1387164214124494889),(1221,463926290513543213),(1222,14430027926),(1223,968374537212338308),(1224,1387164214124494893),(1225,1387137825644060713),(1226,108210298332287598609088534),(1227,102816485245085),(1229,1387141124380270633),(1230,1802387),(1231,3121467),(1232,17114341559),(1233,208923115102330),(1234,1761478),(1235,3547445),(1236,1008895387174584452),(1237,108203214782563297027088425),(1238,139104060145821),(1239,1761430),(1240,1441187617638162457),(1241,1071983720276500646),(1242,7896035225944951242888),(1243,3449209),(1244,103366442524819),(1245,563017031013466160),(1246,76471310414202923573936168),(1247,209461327560736),(1248,16980386002),(1249,2089023),(1250,16980082845),(1251,138552827641980),(1252,125908175700131),(1253,2150158270771006118235229424582662),(1254,833265447134036008),(1255,139102986444981),(1256,8412440461270913384512),(1257,97866870866067),(1258,833258850064269364),(1259,569510151031485099876788936854),(1260,119997730703713982338015238),(1261,139103590260893),(1262,1139536614571647149),(1263,3407990),(1264,68727664902247),(1265,1859780),(1266,139104060186797),(1267,139103590424749),(1268,1802459),(1269,17114341563),(1270,1031427681110368419),(1271,846777897163497635),(1272,3416421),(1273,8449617691592382103648),(1274,869292046204256390),(1275,37783433323401100503883788),(1276,1582191373794443236556237485244420),(1277,8560158545546373832840),(1278,828762948092846230),(1279,6789226075724264423568),(1280,105015240040582),(1281,109962437861416),(1282,869295345141883030),(1283,1396149973036736550),(1284,3726683693040166936612),(1285,3080295),(1286,531481387657101348),(1287,30240126828564),(1288,1044961022799585444),(1289,4612235516962333802564),(1290,208915598639163),(1291,64875548508192),(1292,1605779),(1293,55012803315556163010199704),(1294,16980222149),(1295,1040457421158719657),(1296,905332937783697448),(1297,1139537714687090857),(1298,846776247694762147),(1299,139100369035427),(1300,139102986444973),(1301,2531446),(1302,56826413405900393277423750),(1303,9408663734191557648528),(1304,869297544769233046),(1305,8560118009301034098824),(1306,1148524020670529670),(1307,7010591510957521100953),(1308,16980123805),(1309,1859804),(1310,1711436584656273453),(1311,6899911046515867852950),(1312,1139536612423999645),(1313,16980074653),(1314,7121298999747529793705),(1315,1802455),(1316,16980304029),(1317,90673421260580225223573545),(1318,1148522920890466438),(1319,1031425481885761705),(1320,855786745685557292),(1321,1062977070778040521),(1322,14094467165),(1323,208915598639155),(1324,855787295844180131),(1325,828762947018973320),(1326,8818588603513530818696),(1327,846777347407716521),(1328,783714856385847430),(1329,76773209737630265895862390),(1330,1603340847884836900),(1331,1040449724912951449),(1332,140203705983159),(1333,6789163013784072274065),(1334,25234210844),(1335,14429905049),(1336,16980336836),(1337,175932665503806),(1338,69822587350213885338714246),(1339,14698602694),(1340,1044961022799323269),(1341,15168364722),(1342,127008962584740),(1343,125908847050957),(1344,163418362088262686699541282820),(1345,1391671665398423588),(1346,23576378033474275484352518),(1347,193137688850243785514731831302),(1348,869297544769216676),(1349,869299193029795985),(1350,5132033995760096718173271728816274),(1351,16980386007),(1352,1148535565005275194),(1353,6678482553739794333720),(1354,14021128846213328445476),(1355,562985691509088301),(1356,69823915520289693616095396),(1357,17113669695),(1358,11437445230550093021225),(1359,109964048474176),(1360,7932928714643804045465),(1361,1603349094557589540),(1362,15385147566807594008612),(1363,8560320698774203957381),(1364,14021128846212858224676),(1365,71334187369106840803901597),(1366,1139511323186798761),(1367,455615133428830169469295992983),(1368,11585325460900047896602),(1369,8707903660214080315556),(1370,7932955738440927092889),(1371,17047535735),(1372,732916120596957402031523700772),(1373,7932955736791659724953),(1374,175926222888992),(1375,175926222856224),(1376,1761303),(1377,93696104699460626340290579),(1378,589382020818824303714407374620712511971334),(1379,1603340847884836932),(1380,10920927384338698674184),(1381,17047142519),(1382,968375087236694163),(1383,31132238197548901296578568),(1384,238048227270692),(1385,1031427680909017261),(1386,8523251547150365376681),(1387,11400551744051941285924),(1388,3080247),(1389,71334187369105191335133341),(1390,1139516820946329778),(1391,13208400242012121243718),(1392,869292046472691846),(1393,20771580951614159565586997725375119366),(1394,10920693193859070722056),(1395,4612172457770047873065),(1396,55617007930405251917725829),(1397,169328482099236),(1398,25235013814),(1399,8523364146487770816665),(1400,208915598712924),(1401,869295895300309149),(1402,1605811),(1403,107764489035940),(1404,17047462045),(1405,1031434828204384390),(1406,103366375415977),(1407,68727664902199),(1408,16980336794),(1409,7896021708000048857174),(1410,11437512780696078565398),(1411,102816485318820),(1412,124259243802771),(1413,869298094323605668),(1414,1711436585864273949),(1415,1711436584387567645),(1416,127007687327907),(1417,70125113957525223174881433),(1418,14351864145614343290884),(1419,106115020202153),(1420,70125113957525223174881425),(1421,71333560125763489614766213),(1422,11806353092075116109849),(1423,1062975421309206692),(1424,17114292407),(1425,837765198806908986),(1426,8523251546599669833878),(1427,64874877460516),(1428,3691421732),(1429,9408884439714182324393),(1430,1657384043010400304),(1431,208915598639149),(1432,62870636635070971071570060),(1433,68727396466780),(1434,68725651202093),(1435,1657381293090267177),(1436,7932928714642595979400),(1437,1148522920622030982),(1438,1338772745269375909803418336673796),(1439,1148518520494489624),(1440,30240126902313),(1441,1387138925357015081),(1442,1026915284315185189),(1443,6899906535218652323987),(1444,8080529691580627828893),(1445,118477608307068424572575750),(1446,121504424444012),(1447,118211594100883),(1448,68727396409436),(1449,7121289985950198505625),(1450,869298093987987519),(1451,8264956589474239889504),(1452,14362787959),(1453,8154447273364238590130),(1454,55617340003333672759754888),(1455,1711498158918287452),(1456,6936768500367971418221),(1457,869299743993495686),(1458,106115422715932),(1459,140203706032315),(1460,1008912432222363744),(1461,58337423101966889293914246),(1462,7121271975399778336903),(1463,8412471985915394564120),(1464,905324691513933977),(1465,106115691372688),(1466,118210789040281),(1467,855787295844049043),(1468,125906632220845),(1469,623978303575931769314864070789),(1470,1603340847750209572),(1471,8449410519962276364451),(1472,46850487745575044143079474),(1473,6789181034780523896965),(1474,119997251088368065889599494),(1475,869290396399935622),(1476,13208400242012121243686),(1477,9408681751339047674018),(1478,58337570702943275355152518),(1479,17114259615),(1480,963859390498111513),(1481,963859390900879492),(1482,986391685037793420),(1483,58337681405925716353351833),(1484,108210298332287599078989865),(1485,6899906537418279641241),(1486,6936804533563103215656),(1487,905326891342528645),(1488,2535571098588731946571302363709446),(1489,554626153516774707917492453380),(1490,37887541377321827859103476480848560132),(1491,55616971036922052972101768),(1492,13577258555143807836205),(1493,1657384041869320233),(1494,11806353092076055748637),(1495,8523427179288354660498),(1496,202326179414064),(1497,1441187619047579689),(1498,15235473606),(1499,1062976521022054601),(1500,61146678544042320883858389470298701830),(1501,119988322760644801400455172),(1502,262472608100405034160608231430),(1503,846777897163530403),(1504,175926223028265),(1505,1657385143259996201),(1506,544759510605645776477924507788),(1507,9335119980317432512564),(1508,229256563998765),(1509,10920657160113913798661),(1510,1387164214527172649),(1511,1008892082800304153),(1512,2089071),(1513,1603346895064113193),(1514,1657464863356452912),(1515,269892691774855364244077068292),(1516,13578244930325969379373),(1517,968375087236792473),(1518,13135027634266261790756),(1519,815246651317002387),(1520,3023157),(1521,1860053724232704050),(1522,846777897163530373),(1523,1441187618846269481),(1524,1441187618846138393),(1525,1333162799232499748),(1526,1139514621720625180),(1527,24696709168),(1528,7084396500551491420312),(1529,106115490046133),(1530,1139514621720789020),(1531,15237830327094399754299),(1532,8264956587270854148140),(1533,1333091880732508165),(1534,1441205211435089949),(1535,869298094457921700),(1536,105564659392553),(1537,100067638698036),(1538,10920936388789107236872),(1539,9408708773487305965718),(1540,229256563753019),(1541,119686534126683053747281926),(1542,1333091880732483592),(1544,1062975419295498403),(1545,8117549279966917795987),(1546,124259512541362),(1547,11806690918673359806489),(1548,103366375415961),(1549,17047724253),(1550,564532698138107373520033136656),(1551,54709981492775205646696476),(1552,24696946767),(1553,869295345543512092),(1554,119997251088368066158075910),(1555,1441187617638129681),(1556,554629177676250378731163729936),(1557,76770700660638330011238416),(1559,7971749565248537874576325514248198),(1560,139103053545536),(1561,1139514622123343916),(1562,1333126515751460900),(1564,8523404677778193956936),(1565,124259512262803),(1566,815249400700108957),(1568,1031427681110368300),(1569,8265010643660253265948),(1570,4612235513110821486633),(1571,1031434828875374728),(1572,563017030543646756),(1573,233653469315120),(1574,945824648473124962),(1575,7121294495048188510236),(1576,4612172457769041264672),(1577,127558718398628),(1578,463926290647719977),(1579,887309743919513732),(1580,1031434828875374745),(1581,869298094323679385),(1582,11544125607),(1583,11363649242107861958661),(1584,202864257908784),(1585,101165338525729),(1586,1441205211435032607),(1587,1135009372893569078),(1588,1031425481885646982),(1589,869298094323474579),(1590,14429872278),(1591,1802419),(1592,1040457421292904614),(1593,119860459159610),(1594,990912328639078547),(1595,626454486070406853806583513116),(1596,15238159079417609338921),(1597,2089190),(1598,7121289990348245041297),(1599,855786745887121574),(1600,900819443223175321),(1601,16980222140),(1602,139103523274924),(1603,16980336828),(1604,1387164214258737193),(1605,1657385142790258733),(1606,118211258949789),(1607,1657385142522028080),(1608,13134644787066249322537),(1609,14094508165),(1610,2072795),(1611,14765711556),(1612,6973684503757633945628),(1613,8560118005452542083217),(1614,58337460022478833164984454),(1615,103366241173541),(1616,8449446546009173213228),(1617,208915598696540),(1618,1603389776487817314),(1619,1612353545167495235),(1620,125908847091913),(1621,25502392427),(1622,63140865323836744350787136037151031302),(1623,2150185509078721673959301611405318),(1624,10920927384338698674214),(1625,7416482938120404344968),(1626,101167217803411),(1627,114861087508179586625798212),(1628,13135468948546837192740),(1629,419240837358325359305714266051415610802180),(1630,119997251088368065554096134),(1631,3375222),(1632,1603349094557589572),(1633,1441205211434917905),(1634,1878109353757417570),(1635,1603350193599184932),(1636,435579043897361967706576557386363226685446),(1637,15975173135896802664489),(1638,980563363679120083354257047618),(1639,1603372185442639973),(1640,208915598680155),(1641,1711436585126076507),(1642,169335864123445),(1643,230901804417072),(1644,99517815881786),(1645,20771337609745775615846075549136060422),(1646,14020552419000424833116),(1647,1441205211434975257),(1648,208915598762029),(1649,1387137825644011555),(1651,7121289991998519304368),(1652,968384433085554841),(1653,101165741318280),(1654,869297544769233062),(1655,13208400238163494576175),(1656,13134568224770857803817),(1657,119989614136321549866778630),(1658,13135468944696331903012),(1659,100617462030489),(1660,9371770237246971764868),(1661,815249400431583378),(1662,3448950),(1663,106115154485405),(1664,963875884916981809),(1665,102816686710941),(1666,6752269527286323290248),(1667,1441187618577834029),(1668,175928370536465),(1669,175926222757905),(1670,529895163116881708804236935254),(1671,1144013822497169554),(1672,9371792767341615718565),(1673,8449514110450958409861),(1674,195728371114020),(1675,1044961018974019717),(1676,8560118007651766509701),(1677,70126220762173494709846185),(1678,101167217917989),(1679,9408668240540568248489),(1680,574462213456943489783199744164),(1682,125358420066436),(1683,208922041360492),(1684,7785341243557791547526),(1685,950360688593019014),(1686,1387164214124453908),(1687,9408681751889541742761),(1688,828762948696850591),(1689,869287647083937937),(1690,980563363679120080605477978178),(1691,139101979648157),(1692,102816485318789),(1693,229256563884124),(1694,1071984270166532259),(1695,58337681405931763667280006),(1696,574464631308560197744541761668),(1697,1711436586065633372),(1698,1040457421293019305),(1699,17047437516),(1700,8486403094447450144840),(1701,169882935984220),(1702,208923115102300),(1703,15369650377),(1704,1387137825308483604),(1706,100617462030469),(1707,13135468944696331903021),(1708,8032626513990533241755717719015430),(1709,9371936884178422071453),(1710,16980476123),(1711,125358420066469),(1712,175926223003695),(1713,9297974259800998035580),(1714,7121298996998347890838),(1715,119988322805682997972582406),(1716,42207573166166096667810051576256823459),(1717,208915598680141),(1718,1711436584656314445),(1719,93546062451159088094922321490890741448934485527674884),(1720,1139536611954278573),(1721,56826413392396192471875724),(1722,6789226075724599992467),(1723,1031427680909017251),(1724,13909408013969573388314),(1725,100617461989529),(1726,1031424932129906845),(1727,125908846796933),(1728,230904824692784),(1729,7121289991997915218074),(1730,9408708775686597656746),(1731,139103590375597),(1732,7121271974851029213238),(1733,231455587082276),(1734,1139536614571483293),(1735,76472896861219259547877522),(1736,139103053463606),(1737,103366643876021),(1738,1878069770264682516),(1739,66498447197157976588894340),(1740,170161455769596328516097280782108167839750),(1741,208915598860396),(1742,92369178075176),(1743,14832345235),(1744,116009349464196),(1745,1040457421494329478),(1746,1067479020399337635),(1747,99517413482653),(1748,237708969987889299084955287558),(1749,139648849444883),(1750,11437512784544772055078),(1751,1761476),(1752,58337681405931764137042073),(1753,1008898681950707761),(1754,1387164214258737197),(1755,207262304419881),(1756,2150098845114467901217068145491972),(1757,208915598516253),(1758,138548666663009),(1759,824258249222234265),(1760,8117382639083049926789),(1762,7084396500551558438976),(1763,94902964501753398487703578),(1764,1657385139233234953),(1765,16979959965),(1766,139102986395821),(1767,139104060137645),(1768,1441187618846335024),(1769,1139540462862295213),(1770,16980353052),(1771,14832074780),(1772,9335119972063175688236),(1773,15369732297),(1774,125357748953229),(1775,121510732726300),(1777,8560230603689764896913),(1778,571997516532545009258778001554),(1779,69823915520289693616095378),(1780,1802309),(1781,66800678661077631243796642),(1782,14765629573),(1783,1441187618846335017),(1784,139654957080672),(1785,8264983616569360810080),(1786,1605725),(1787,16980353120),(1788,846776247694762117),(1789,6004246896784072951436411433779209),(1790,1441205211434950681),(1791,761925),(1792,13208364209366676987945),(1793,208915598860389),(1794,11437373174605591011353),(1795,68727664902231),(1796,905315892064862248),(1797,15034023961),(1798,65893393987040003075834002),(1799,124258908332215),(1800,17047724220),(1801,119860459274312),(1802,14765596805),(1803,124258908332195),(1804,16980418765),(1805,1711493214270103659),(1806,208922041360443),(1807,981896882174345348),(1808,15369715909),(1809,123159933714528),(1810,9335002863634356600860),(1811,16980336709),(1812,983017480915911197966488092676),(1813,1148520721598955670),(1814,76471347312199069740744732),(1815,70124191570778093303955589),(1816,1040457422098325673),(1817,905324690708570257),(1818,3456863261245388522103767670001652303042691088),(1819,140200283398255),(1821,67706635115480062278795360),(1822,8782533445845597685855752194072582),(1823,14765629641),(1824,828750302635237509),(1825,15369732307),(1826,1876188),(1827,15369691337),(1828,9335083949869669654692),(1829,9740479889253112872969),(1830,16980148381),(1832,124806919266468),(1833,70126220825227738119332009),(1834,125358956970084),(1835,1139531665762648237),(1836,9335047916673933164724),(1837,175926222970927),(1838,64986551989824697889136774),(1839,571996911368631905544590999686),(1840,968375085223272584),(1841,1026936177184776329),(1842,869290396399902854),(1843,1062975421308838021),(1844,69822587350213336656715910),(1845,17047289953),(1846,15369650309),(1847,16980418757),(1848,1144017671794630825),(1849,109963377385526),(1850,1144017671593205913),(1851,1139530565110038572),(1852,9371977417125562589330),(1853,139653346418760),(1854,981896880899375238),(1855,1657385142790397997),(1856,828755250907390097),(1857,2547830),(1858,9335119980317432447020),(1859,8744788135111843749940),(1860,1441187618107924497),(1861,169328347611155),(1862,55617081717386495296479377),(1863,869294244891959449),(1864,3080245),(1865,815249400431583365),(1866,824258247879975048),(1867,102816485318825),(1868,1031425481885761669),(1869,1026936175104041097),(1870,505136966904773384462115471384),(1871,6752319077326712242228),(1872,15369732314),(1873,887299847174111366),(1874,1441187617638162449),(1875,125907571646628),(1876,3726535061606871859208),(1877,983017480915911195768740061190),(1878,119997251088368065889640454),(1879,8264956594970522845280),(1880,15369543771),(1881,851283137400242204),(1882,6973684503756694421532),(1883,539803519245128170964003504172),(1884,16980082784),(1885,125907571744937),(1886,58035376137028565107843224),(1887,1139540462862295221),(1888,421969743184182849975524084990973204103172),(1889,968378385771700377),(1890,1603336997244936233),(1891,1711563579859968036),(1892,529870376669163829950157144080),(1893,1031427680909017221),(1894,126035128912322157058080818),(1895,10920927381589718278182),(1896,14631403698),(1897,1139530564438958237),(1898,9297978736455878959163),(1899,8264979114614571147327),(1900,1139511323186765981),(1902,55012323461460085367480360),(1903,9408681751889541742758),(1904,102266795630643),(1905,4612140932571649671200),(1906,208915598712883),(1907,7231902892548143808645),(1908,262472305979671135590703185948),(1909,980563363679048020811141709890),(1910,77078356084361038207885446),(1911,123160134656096),(1913,64875548483616),(1915,35737819258912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec3df89671281 0x1dcc3ce866f0c26 0x32d445f87950eba 0x265c0bd81750746) (w 0x42c4b24175856a 0xad65ce8bfe8217 0x3b3a15ec25f174d 0x366c334436f862e)) (q (w 0x26dc5e986689333 0x1d143164b9d8ef6 0x188a3a2c4650e8e 0x25cc4ad47478972) (w 0x30c4344497380d2 0x303e30d801497ff 0x2042616c60712e5 0x386446d4c378a6e))) (q (q (w 0x18244bb4c3f9aba 0x2a042d581da99cb 0x2c3c33d8219040a 0xcfc337896d130a) (w 0x5bc5f84d2380d2 0x370411b834d0306 0x42a0b7cdf900fa 0x293a085c5071382)) (q (w 0x170a4e0c34b072a 0x6bc21c449d893a 0x2e1c1578d82949f 0xcfc4c84d5387ae) (w 0x10d40d28cac9b07 0x20126e0c8c50866 0x158c0fa4dc3932e 0x19043158da883eb)))) (q (q (q (w 0x62c4924de18c76 0x29e41118da09bf3 0x36862cf8a7d1286 0x140c283846d1725) (w 0x16ca71cc5130a32 0x1a4a2d9c3630ca2 0x31ea727c3bf05fe 0x1d2c3b24ecf8b8e)) (q (w 0x19ac30086788ecb 0xc8c18789ca9db7 0x3bd62818c4c9de3 0x3be60fd8b0708ed) (w 0x289277dc3d31061 0xc245b04a25869e 0x3bf6103827c96c3 0x35a277fc61b11b5))) (q (q (w 0xc8c1404d6986aa 0x18ac12785d29e03 0x11943a686fc849f 0x3254768474d84b6) (w 0x3400a87ae9e07 0x185c3f3c7e7002e 0x1a432f88949e0b 0x21f4506887e9e0f)) (q (w 0x19642338f0290ff 0x15ac784c5130a32 0x29e411184589e17 0x3c3675385ed18b2) (w 0x119e23684671c3d 0x3a2270fcee106c5 0x23146dd89cb195a 0x100c6e04e899956))))) (q (q (q (q (w 0x3c3e72d8dbb1d12 0x3c46303820f12e5 0x3ea789c351021d 0x3c561c0837d0322) (w 0xcfc3f7c0690fdd 0x110c0e98b629e2f 0x39442e14f198896 0x3b0a728c475047a)) (q (w 0x4042934f1b8832 0xc8c36445278a16 0x3846ca4f1d861e 0x81433486f30f46) (w 0x19ac46280690432 0x3c7e34086130cfa 0x1e6a559c59f1565 0x132c2ab85ab0a7a))) (q (q (w 0x1a450a88cd0cf6 0x26043d0866f067e 0x17ac14d4f218f46 0x17e46784f2380ce) (w 0xd8c326895a99e3 0x37c7454f258c1a 0xee46dc83b681bf 0x256c30585570a82)) (q (w 0xcfc0348cab01be 0x3c926dcca150cde 0x170a745c069040e 0x269c7454f259dfe) (w 0x15942334e8b8f5a 0x235c28185130a2a 0x1f84297853511ba 0x268e33789a29e4f)))) (q (q (q (w 0x2b8a71fc5771c7d 0x1a4337895b0c16 0x82c5544f29867e 0x2492795c98113e2) (w 0x9f4141818b05da 0x3cb638489670866 0x1b126d2cda51821 0x10cc21c8e5b0316)) (q (w 0x80c10989670d3a 0x1a43348b290f5a 0x19b42c28ee89e5f 0x32ac4ad86810c82) (w 0x1b3c3d189810c1a 0x32774c6690f52 0x3932798c47514e2 0x354c0bf4e4d88d6))) (q (q (w 0x1f40c1417f87ae 0xedc4cf867a9e67 0x37445b0867a933f 0x1a542a64b618cde) (w 0x2bac05683649e6b 0x1cb44b389a7030e 0xd143d087ad0e4a 0x15040b0813e9e6f)) (q (w 0x10d44ad867d01a2 0x26041bf83b7030e 0x1e8c392872d12ce 0xd1433087a10f5a) (w 0x28ba068c66f07f6 0xe7407f835714d6 0x97c7468a2e827f 0x24ea0b0c39d06aa)))))) (q (q (q (q (q (w 0x275c1c543b798f6 0xe5c1a5801301fe 0x111420b89f49277 0xd346c249d78896) (w 0x3a3601580c498f7 0x146279cc60d1755 0x259c7874e6f9cde 0x3c3e3d189810f5a)) (q (w 0x1c1a79dcee90da1 0xbc6cb47079a0e 0x3cf625c8b95029a 0xee279fc4d50a31) (w 0x5c416d4f41867e 0xb6e5c38d53055e 0x3c627a1cd9f02f9 0x31741df4f45874a))) (q (q (w 0x2b9a62ec40d06a6 0xcc45b14ae78c1a 0xa7a7a3c44b088a 0x27d27a4c067074a) (w 0x3d2e0be84410336 0x3cc6798814d1b2d 0x39227a6c321149d 0x336c50a4e49845e)) (q (w 0x29c266dc3ff07fa 0x8b46b94ca5994a 0x196450e8f029e9f 0xd4c1df4f038a26) (w 0x18245be4f51881a 0x39925bec991042a 0x19c0838b39140a 0x153c6ca87a29673)))) (q (q (q (w 0xd0410c89630cd2 0x1a406f836506d2 0x153e07186010c22 0x360a7a9c48d0eb1) (w 0x27c45be4f559456 0x3d5e3d687a3134e 0x32ac6dd89511ea5 0x1efc39e8f53918a)) (q (w 0x258a665cccb1782 0x38478f82050aaa 0x23144b48aeb01ce 0xbc46d44f1f919a) (w 0x3d6631d86410316 0x1eb44b38f2d0871 0x181c4ad4f5b8cd2 0x1bfe37f862c9ebb))) (q (q (w 0x3c64222833316c5 0x3a42199c3a5079e 0x19bc4ad4b639d16 0x16602c8e2e9d17) (w 0x68c717c7430869 0x3d7e02080430266 0x10c5918e2b1005 0x26c04c8093008a)) (q (w 0x10c4c640938fb2 0x152c6ed4099808e 0x2f3433e87fb0137 0x1eb43d189a71302) (w 0x19bc29887eb1d22 0xe3c1fc8f5e9007 0x1a440187cd073a 0x1f6402185010faa))))) (q (q (q (q (w 0x2643f98093008a 0x1c0078b930ffe 0x2e4a049c0990022 0x44003800f0736) (w 0x1140218b6d0fb2 0x24c3f080990fb2 0x24e4d08770808b 0x44003800f1351)) (q (w 0x14bc3f940998afe 0x1f64023809916ea 0x1fac29887f28133 0x1fdc0238f0b134a) (w 0x2e4a022c0450132 0x26343f94099931a 0x1f3600c852f0a03 0x440038043001e))) (q (q (w 0x14023eccf0b008e 0x10c3ec87eb0a62 0x75c0964501808e 0x253a3ecc0410086) (w 0x1f64022837b074e 0x1fac62c87fa8fb3 0x1fcc3ba85311e3e 0x260409689a50396)) (q (w 0x19a43d687a3134e 0x3c3ea87d904ee 0xdc00880070086 0x11c02087e50fda) (w 0x14043ff80450cc2 0x1fb401b8f0e8fab 0xe843c580450fca 0x4b40e58775129e)))) (q (q (q (w 0x4402080430faa 0x14043ff8007001e 0x26402286610cd2 0x440038043001e) (w 0x10c00787cd008e 0x1e0238011000e 0x16b2007c0e518bd 0x10d2008c9770052)) (q (w 0x2b43dc80378312 0x264410a8a828083 0x171c2f94043867a 0x11e2e38482808b) (w 0x17c204cc5c70bdd 0x171c24241898b8e 0x12162cf83b68907 0xeda280c5db076d))) (q (q (w 0x171c318459f8baa 0x176e2f083b68bab 0xeda2efc5df076d 0x171c13a45e18bca) (w 0x9ce2e3827284eb 0xeda2f2c5e7076d 0x17a41db45e78bd6 0x175e2eb83b68bd3)) (q (w 0xeda133c267076d 0x17641db45a38b46 0x17ae31783b68bb3 0xeda23fc47f076d) (w 0x9841db426d84da 0x99613283b684c3 0xeda137c26f076d 0x2a641db45ef8f4a))))))) (q (q (q (q (q (q (w 0x17ce53e83b68be3 0xeda317cb11076d 0x2edc1db46319656 0x1f3661c83b68f4b) (w 0xeda3eaca75076d 0x31c41db47d9975e 0x178e2f183b68fc3 0xeda3f2c861076d)) (q (w 0x37941db410d821a 0xbde17b83b68fd7 0xeda3f6cde7076d 0x23e41db47f3925a) (w 0x1fee57783b68fef 0xeda3ffca1f076d 0x2c941db48039c62 0x23e62e38ab690c3))) (q (q (w 0xeda496cd1b076d 0x26cc1db472b8e56 0x26a653383b6929f 0xeda4d9ce69076d) (w 0x9c41db4105820a 0x1b8e37183b684e3 0x352217dc5c705f5 0x368c1db4a1f8b8e)) (q (w 0x288e51183b694cf 0xeda53acd45076d 0x16941db4a7d95aa 0x2a0e72f83b68b4b) (w 0xeda54ccd3d076d 0x171c43f4ab79ca6 0x2b5679183b690ff 0xeda577c5c71c9d)))) (q (q (q (w 0x10ac1db4ab39566 0xede6d083b68857 0x7da17fc5c705fd 0x171c49d41f78b8e) (w 0x24ee13385da8b8f 0x2c4622c89a51721 0x148c5c94b238f2e 0x2cae0038e7c964b)) (q (w 0x35ba5b6c3bb08b9 0xd8c007866d040a 0x163452b867d0d02 0x1eba007c8cd01be) (w 0x2db22c6c0071bae 0x11cc26e4b6d800e 0x35e42a0860489bb 0x2604337867b142a))) (q (q (w 0xe6c09746058f46 0x3847144b91820e 0x2bac4b487c90426 0x1eb43d189a71302) (w 0x18845708b7a9727 0x1c23a8033005a 0x27e003809e8067 0x13ea310c0071459)) (q (w 0x1c51a44fb800e 0x28d60038a4c945b 0x2802526c0071675 0x1c5c64a01800e) (w 0x12de00384b69677 0x116a3e8c0070fa1 0x1c25d445b800e 0x115e00384568977))))) (q (q (q (q (w 0x2b823d8c0070f61 0x1c1674ae1800e 0x1ece00387b2859f 0x31a222ec00708b9) (w 0x1c3ea4b8d800e 0xa9600382a48fab 0x2e1a5d7c00718ad 0x1c64e4b87800e)) (q (w 0x13fe00384fe976f 0x34fa61cc0071a51 0x1c5b54c57800e 0x27d600389f496d7) (w 0x1fda086c0070219 0x1c72e47f7800e 0x31a60038e6498bf 0x1eba4d9c0071365))) (q (q (w 0x1c69547af800e 0x2bee0038afa98e3 0x242a533c00714cd 0x1c541490b800e) (w 0x32760038eec9507 0x3a8a68dc0071e31 0x1c5304d29800e 0x119e003846694c3)) (q (w 0x7c2695c0071aa5 0x1c1db41f1800e 0x298e0038a62876f 0xb6a0bfc00702fd) (w 0x1c7a242db800e 0x34fe0038f469a7b 0x2ce26a2c0071e95 0x1c1994b39800e)))) (q (q (q (w 0x1e00389d68667 0x2b724ebc21512ed 0x4747064add8742 0x9726a4c0130562) (w 0x2b8212ec3590566 0xace69f8d1b0382 0xbd40cb80bf013d 0x269c6c142f5888a)) (q (w 0x2b1424684a09a37 0x27643ac4d3f934e 0x32ac4628dbb1d12 0x100c2008d3f0f7e) (w 0xf6475c49d99996 0x81c56b8b429997 0x2d0e3198a6895af 0x240201bc0370159))) (q (q (w 0x40c04f40ad8c56 0x22c476b80409203 0x1a43fa88f31226 0x1eb44b387a10e4a) (w 0xe741338ad48083 0x35be1ce8a7c9aa7 0x37ca6bcc14513e9 0xc5c77e4da186b2)) (q (w 0x37963d686689b47 0x34f26f3cb730891 0x2c844984df3879e 0x16546524e0d9162) (w 0x186430e892b1c46 0x259c4988bd910f6 0x1b3c3d189f10f5a 0x17e403486690f52)))))) (q (q (q (q (q (w 0x20d40fb8e0e994b 0x1b1417582c083ef 0x39c0d681650d3a 0xd0c4588c9d107a) (w 0xd8c57588c90682 0x23cc489896d06d2 0x62c38b89a70fea 0x22c455a894682cb)) (q (w 0x3cba41ac8c907f2 0x2ad618d896901c2 0xff4714c0e11745 0x3a9c55a8835130a) (w 0x244c0d581ad103a 0x20d60c587f511e6 0x20f47268a49128d 0x7ec1098203106a))) (q (q (w 0x24fc495843902ca 0x269c4b38b7d0636 0x19a43d189f10f5a 0xff45d2416580d2) (w 0xffc0d28434906b 0x57c6e38ba2956b 0x1cb421984350622 0x2ad40128d0b0f42)) (q (w 0x173a5d2c7ad12ce 0x371e31381e303ce 0xfe41fe86931746 0x24c401280e1174a) (w 0x232419f898512da 0x342c4d387a10f02 0x1a433487ad12ce 0x15345e7881c974b)))) (q (q (q (w 0x21ec18d81650872 0x10bc0ae8ba51b9e 0x1a433487ad12ce 0x2e962bc868482cb) (w 0x232418d8dcf10f5 0x5940d28ab50872 0x259c6528ba5107a 0x59603486690f5a)) (q (w 0x2f3c40e8bd90a99 0x1ea44b386cf0872 0x21ec18d86690f5a 0x1a415385f91996) (w 0x27a5d2c15d085e 0x17ac0a882cb00b2 0x1a641e083bf0a02 0x16ca02cc59f0cb6))) (q (q (w 0x1eb43d189a713e2 0x1a43348609042a 0x2ad441a836282a3 0x38f407080e71a16) (w 0x1eb478b8967134e 0x23cc489892b0cd2 0xb2e19f80690fea 0xff410982031c51)) (q (w 0x24fc55a8363130a 0xcfc4b389a71a16 0xb2c511887b1bca 0x5940348ba51192) (w 0x189c18d863a8b3f 0x2acc4a7887b0bf2 0x372c43d45b39446 0x99c2d9892b02a2))))) (q (q (q (q (w 0xd8c4c281fb0082 0x1eb44d388c9067e 0x15e433487a90d9e 0x1a40b2859f107a) (w 0x24bc2cf883d1486 0xff467784328083 0x259c4d38ab508c2 0x19a43d087ad0f02)) (q (w 0x34b20b2c59500d2 0x26b22cfc0691456 0x745d145b387b6 0x62c1a08343014e) (w 0x368c1b4828305da 0x81c49f86d11326 0xcfc66588c8906b 0x20f45f38d3e935b))) (q (q (w 0x37dc6e98d8d1192 0x259c3fa88f31226 0xd8c107892b0c32 0x2f0421c818b135a) (w 0x269c384883510f6 0x1a433487ad12ce 0x24bc020885d1b66 0x20d60238b748083)) (q (w 0x28a446f49ad99d2 0x28a649780411bee 0x2e962d183550cb5 0x329630b82231821) (w 0x2974677cc690265 0x10c4a38a9900ce 0x27f44588609074a 0x2f45984a5d874a)))) (q (q (q (w 0x2dcc5198c690162 0x97c3b68b6b082a 0x1a5431a40b1874a 0x10c04e819f1532) (w 0x297405888b1022a 0x179c4a340b18c12 0x2da43b640438086 0x182405880431162)) (q (w 0x10e1d28ca51256 0x140c0218ded096d 0x237c43d85110a0e 0x16d2021cdf71c46) (w 0xcf410a86090ef2 0x200c28387ec8163 0x74c598463584ce 0x251a3bcc9b30faa))) (q (q (w 0x1de65d78779135a 0x24ac3bc80b11161 0x119c23984d7099e 0x10c22f8e231c42) (w 0x282a021c87b11be 0xf3c75c40b18f46 0x168c32c81f889af 0x386400c85110482)) (q (w 0x388c4ce84d51bda 0x17e416182a11bee 0x368c12482a710f6 0x1ac4103835f062e) (w 0x21ec42e871f0e2a 0x266c26b88c88483 0x2544058824089af 0x10c42e887b09ae)))))))) (q (q (q (q (q (q (q (w 0x28a4020892f11be 0x10e6fb85128083 0x9064b280b18a06 0x90226bc0e30fdd) (w 0x3cc2020c92f0082 0x102120c5630972 0x2d5a020c92f192a 0x1de61b9837906a2)) (q (w 0x225c1cf892f07c2 0x100421b4a298082 0x32a447544378622 0x29764b28df71467) (w 0x5246cb4a99925e 0x3afc1188b571e7e 0x259c4a088c9132e 0x2bf44588ad90f5a))) (q (q (w 0x10444b857907da 0xaec51488df125e 0x189c13385e29663 0x2b6473f865d1162) (w 0x1d044db86cf0cd2 0x23ac4b284390e7e 0x207418d8b31179e 0x2a644958a2911be)) (q (w 0x10d474b8ed69533 0x22c456c87ad12ce 0x24bc54c887b155a 0x28a446f8041112e) (w 0x207451488df179e 0x2f7c0b780189663 0x8ac5988da70af2 0x225c54c887b07d6)))) (q (q (q (w 0x5be514892f0082 0x10444b83a30ef1 0x2a663a189408ef3 0x2da64588b318cc2) (w 0x232451488df0696 0x1de41f5887b07aa 0x10444b816f125e 0x225c0b783a306ea)) (q (w 0x18474a4bcf8082 0x169432e854d145e 0xdb45ab8a2901fe 0x225c5e7816f0ef2) (w 0x232443d8b690082 0x5bc3bc83d507d6 0x225c4978a2911be 0x2e7439f416f8082))) (q (q (w 0x5bc42e89410ef3 0x24bc1ea8c849453 0x169c15d8041112e 0x28ea514ca291192) (w 0x2484281865b1bee 0x10444b834b0a66 0x2da651488b1125e 0x259c3848ab91765)) (q (w 0xc4c3348ab98f5a 0x2f6c490865f179f 0xd2c0b7885d0416 0x225c5b4881d072e) (w 0x28a651488b10082 0x2da61cb834b1d31 0x1c2a5e7c1fb179d 0xa8c02983b50c92))))) (q (q (q (q (w 0x2fec58a8ba30d6e 0x1cbc35886cb03fa 0x6940d687270e52 0x9442188acf153a) (w 0x171c4588ed7068a 0x217418987f511e6 0xa8e06381171192 0xa8c218c4850cb5)) (q (w 0xd4428380b11242 0x24bc514892b02de 0x251a151c041112e 0x196c0f886b78be6) (w 0x1b2e2428041112e 0x225c365836d0d6d 0x39b475746b78082 0x121435b850314f6))) (q (q (w 0x24ba35bc041112e 0x1a0c3e246cb8162 0xdac00c8e5108ea 0x10444b892f069e) (w 0x185c32a85c286d7 0x29c46fb8e230a2e 0x10444b823d08ea 0x1cec4a04727925e)) (q (w 0x3b5c1a28a9d0e4a 0x8a41ba83971162 0xa8c35b836b0032 0x217449783ed107a) (w 0x225c39388c902de 0x5be514892b0082 0x5bc57d86cb128d 0x28a44958041112e)))) (q (q (q (w 0xa8e6fb85ba82df 0x28a4495816f14b9 0x141c151416f925e 0x3b2c1bb82290032) (w 0x225c0b7834d07aa 0x28a4495892f0082 0xa8e56c88b082df 0x3ae21b5c47f0a4d)) (q (w 0x225c497887b07d6 0x164c32d45278082 0x5be0b785268b77 0x5bc46f83e11d71) (w 0x1060208897125e 0xf840b7c2bb1909 0xd3c1a880188a4f 0x1b2e3138d808d6f))) (q (q (w 0x1452393c3f91d85 0x19641a787299a52 0x5fa497c37306f2 0x1f4457082c9028a) (w 0xb26523894682ff 0x1f4639287a11d21 0x21ec514cb6310b9 0x314c2404a5d8082)) (q (w 0x32408d80fb0a36 0x1b6c37e82590116 0x1fd406486a3000a 0x17a43f087ef11e6) (w 0x85410982031256 0x9dc124833d03f6 0x2c4a002c069164e 0x1e8c748408b874a)))))) (q (q (q (q (q (w 0x3b0208dc95101f7 0x130c5408641063a 0x260436789630d02 0x2e4c335866d0192) (w 0x27843f787a30f52 0xcf41bf860d1d22 0x84c503825300d2 0x281c52e80051652)) (q (w 0x23cc3fa87d106fe 0x10443d80691226 0x10bc79a4005867a 0x2d32129c3f900d2) (w 0x966020860d00d2 0x20218ec06912b1 0x351425f81831a66 0x20f42ab8a79079a))) (q (q (w 0x23cc3fa8e911726 0xe9400283f91226 0x1a046708b6310ba 0x19ec336895d1192) (w 0x31a4020887b0c1a 0x96418e89310c62 0x2d8c42e84850bd2 0x20646f804110f6)) (q (w 0x152c2208d7902f9 0x232434081c9079a 0x2e4c3378981107a 0x20474889e10f46) (w 0x1fd412988df074a 0x141fc891311e6 0x21ec5b1885d0c1a 0x8544b940818082)))) (q (q (q (w 0x21ec30680811256 0x85461640818082 0x17a43b18ab284a7 0x2d8c42e8675090a) (w 0x10443d82531256 0x1484519892084b3 0x6440c983810b96 0x130c204854b0c72)) (q (w 0x258c08c894d0d02 0x1da43c089810d9e 0x192c335866d0e4a 0x1e8c3d486050c92) (w 0x96474889e10f42 0x84c10186a90e66 0x2bac06f8c2503f6 0x2174129892b0236))) (q (q (w 0x244c47987f516c6 0xcf41bd80690cea 0x10443d860d000a 0x120a002c081103a) (w 0x2062358c591b5e 0x64e26984d10945 0x1041298d4f1255 0x21ec47589650a06)) (q (w 0x104306897284b3 0xd4c76f4409842a 0x28bc54588de8987 0x1b3c1a9842317b2) (w 0x1eb43d488c912ce 0x18344f08e910cde 0x21ec0208b6310ba 0x134e12c80051162))))) (q (q (q (q (w 0x24ac290c7f71451 0x192e02081070812 0x10237ecb630081 0x14458887b0a42) (w 0x2172290c4d304b2 0x2ba441e46fd8dfa 0xd5c46f80190596 0xe3420c84291192)) (q (w 0x99c4fe88611082 0x21ec29086fd073a 0x134c00288b104b2 0x1b8c03384808597) (w 0x192c204892b14ea 0x134c16580ff1452 0x14458804110f6 0x24c2002c93104b2))) (q (q (w 0x225c1cb834b180e 0x3cac3d14259800a 0x251c45a81348597 0x17dc2ca87d5012e) (w 0x10260e987d4871b 0x24ac2fb838d0b2a 0xdd45ab885d13e6 0x40c07f834b072e)) (q (w 0x1444b8259020e 0x3b7a12cc87b0082 0x232449883c918ba 0xe5c02082590cde) (w 0x96600288970696 0x19bc2a68b211191 0xe3612c80410c86 0x259c49087271765)))) (q (q (q (w 0x19ec4ad87bf0cbe 0x225c1c6804110f6 0x183412c88df000a 0x96642e887b0082) (w 0xe5c5b482331c75 0x225c67b8258871b 0xa846c24259800a 0x1c5c46482c3069a)) (q (w 0x19a44ad87ad0cde 0x3a3c0fd860d062e 0x198443d804107be 0x225c12c88b11262) (w 0x1c046e844d3800a 0x96445888c90a43 0xb022fbc87b0626 0xefc05182a1193e))) (q (q (w 0x341c1fc84030dd6 0x259c38b8bb30da2 0xd341e98ad90f5a 0x134c46f83130bee) (w 0x21ec48987f502ba 0x964458885d022e 0x1852051c005112e 0x259c4c087070aaa)) (q (w 0x1fd456c87ad0f46 0x21ec020891311e6 0xb0612c88b110ba 0x23241a683c906e5) (w 0x134e020867b0cde 0x21ec3d189810c1a 0xb0446f83a10082 0x1444b80a3107a))))))) (q (q (q (q (q (q (w 0x96445886610cd2 0x192433f83748147 0x10433788c9069a 0x19ec4ef83a313e2) (w 0x19844ac80410cc2 0x225c05182591162 0x74c7404259800a 0x394442986248583)) (q (w 0x1adc11983750cb2 0x10433a823306ea 0x1444b80a30746 0x24ac30982588147) (w 0x28e43d80410146 0x104c63d82ff0d31 0x168450842598792 0x305c12c88de8bef))) (q (q (w 0x24c433789671192 0x179450589e10f5a 0x28c40e85f70bda 0x10400288970c1a) (w 0x3a2c464425990f6 0x21ec306839f1512 0x1444b865d0082 0xc6c0d586ae8bef)) (q (w 0x19742fb88df0cd2 0x21ec051881d0bce 0x148e23f85228bef 0x259428185f70312) (w 0x26620c4c2590146 0x3cac5ce87a30f76 0x1f342ed45f78c1a 0x197432f85a304c2)))) (q (q (q (w 0x1f2401485dc8c2b 0x26042d685af1b76 0x256c3d1864913e2 0x217430a864b8cd2) (w 0x96449581890bee 0x21ec306891311e6 0x23220c4c4870082 0x18344ad866f132e)) (q (w 0x104002889710f6 0x185212cc189107a 0x964243865d0bce 0x259c18b8f3a84b3) (w 0xdda30ac6690f5a 0x185446f867f87be 0x23cc489804110f6 0x1444b834f107a))) (q (q (w 0x24c40bd88b08dfb 0x217437e86610e0f 0x225c0c4883d04b2 0x17dc42e4189800a) (w 0x6244f98b571256 0x225c009804110f6 0x62605188eb000a 0x1c1a12cc17b1261)) (q (w 0xf7c46488df152e 0x225c43d8377132e 0x2bfa37ec041000a 0x232445887078cde) (w 0x1bf4393c34d0696 0x225c43d860d107a 0x1c9a37ec041000a 0x1444b887b0c1a))))) (q (q (q (q (w 0x183474547278082 0xdda3b1c04110f6 0x19a478788df0792 0x1fd433087631192) (w 0x1444b891311e6 0x1d8e02086fd0e4e 0x3144475854b1c71 0x237c3b4c31b0356)) (q (w 0x28c40e83750726 0x62400288970c1a 0x21ec02086fd0e4e 0x13da37ec7631162) (w 0x130626084650eca 0x24ac4f9846b1431 0x21ec29c89070bee 0x225c051881d0dfa))) (q (q (w 0x17de42e8041000a 0x1c9e1cf83df06e5 0x1c9c46f81751261 0x8c40c480410cea) (w 0x17dc1198b5706a2 0x5d600288970dfa 0x183405187691039 0x20f40c4804110f6)) (q (w 0x117c28a40a382ea 0x1eec3bd8cc702eb 0x28c46f839f09a6 0x2d5c11985071256) (w 0x183437e81fb0bee 0x1444b887b0082 0xd2c1c98374800b 0x2b3420a82728147)))) (q (q (q (w 0xe541ba4189832a 0x5ec08c41958696 0x8ac0ca41198cea 0x34456c4415800a) (w 0x3a5c46484151162 0x104002891311e6 0x269c2a7895a882b 0x19a43f787ad0c9a)) (q (w 0x23aa269c0e300d2 0x1e8c6ca896512fa 0x24ac02081171d22 0x1fd4479891309a6) (w 0x20f420a889701c6 0x7947a044d38082 0x145a2fbc5410a9f 0x17b42e086551dde))) (q (q (w 0x382c002822f08d6 0x1f45b046fd89a6 0x297c46486b71162 0x1041f48997187a) (w 0x26043d68967000a 0x131c1c347278f46 0x26042d680df001e 0x81432489a713e2)) (q (w 0x256c3d687a30432 0x181c0348e91185a 0x1c9c52f82a2801f 0x121c007889707d2) (w 0x244c47987f51c16 0x24ac2698041000a 0x143400c42a38dfa 0x2b42286c005023a)))))) (q (q (q (q (q (w 0x232433487ad1e42 0x8b444b850d00d2 0x1bf449582a30456 0x23cc08b84d302ba) (w 0x10bc00280411226 0x134e37080408547 0x134a286c3571ae9 0x24ac4b6895f0f76)) (q (w 0x7ec115822f112e 0x104464866f000a 0x28bc18082748dfb 0x197432b85a10a9a) (w 0x18413acab30b7e 0xc062178297053e 0x23244588ed71b59 0x6417f82d88e4f))) (q (q (w 0x195c1ab86930b86 0x5840028a2f149a 0xb66217865d0a9a 0x298403c813f1789) (w 0x3a24614883d0a76 0xcfc794818707fa 0xe340508095112e 0x1c9c0b0826305b2)) (q (w 0x244c47987f50492 0x132c2fc86fd000a 0x32ac33e854b0cf6 0x232433784d31256) (w 0x10bc151881d0a9a 0x259c3d0872d0e4a 0x197402086690f5a 0x3b5c1a28ae2827f)))) (q (q (q (w 0xa5403082d91162 0xc042f4865d027e 0x1bf448988f30fea 0x19f433d84cb0bf2) (w 0x232433784d31256 0x4fe02082a3103a 0x40c1c7828d04e9 0x374421988b107f2)) (q (w 0x10bc33487ad12ce 0x1bf4151881d1192 0xcbc193809f0612 0x19745594161800a) (w 0x9d40b0813e84eb 0x19ec2fc84d31256 0x1bf402088c90cde 0xd2c08385a4827f))) (q (q (w 0x198444b89211162 0x586034865d0cbe 0x9d6151881d0cd2 0x225c4588ed71e6d) (w 0x260409f83a3073a 0x1fd40b082750f46 0xa8c40e891311e6 0x4fe02088c90cde)) (q (w 0xdfa13ac0ff1081 0x1eb43928967006e 0x19a459487ef0f42 0x9d201bc33d00d2) (w 0xe74697428d873a 0x19a478788b106a6 0x244c47987f5107a 0x20742a68041027e))))) (q (q (q (q (w 0x225c034842f0546 0x108c57742d9882a 0x18840be430186a6 0x5246cf80b38166) (w 0xf5c08e8da10032 0xcbc04f438d800a 0x1f45bd896b1ae6 0xf5c1c6822d00b6)) (q (w 0xa8c40e813f05b2 0x4fe00280410cea 0x60c0bc854b1701 0x24c2151c33f0cde) (w 0xa8c16cc079145a 0x1041fc800507c6 0xf8c1968b528547 0x1056002813f11be))) (q (q (w 0x237a16cc2d905a9 0x134e002813f162e 0x112c1cf82a3112d 0xf8c19682fd170e) (w 0xa8e09f88df000a 0x141f1832d05b1 0xa8e151813f11be 0x7ec1178c2d1255)) (q (w 0xa8c02084d3112e 0x10544b242a3800a 0x36e42fb855685b3 0x2604072896d142a) (w 0x1fbc30585fd134e 0x3a444f087ad0f46 0x178c47542fd8cde 0x1eb2269c2650bd6)))) (q (q (q (w 0x134c74882fd0e62 0x2e1c44b893105b2 0xa8c62b8447073e 0x1fd427f88b1068a) (w 0xaec020891311e6 0x237c1f1815d065a 0x105440e8005027e 0xb660a48f428547)) (q (w 0x105600c8eef1e65 0x47446f83e305b2 0x3d3c00c42d9800a 0x2e1c695814902e2) (w 0xb64002811d07c6 0x4fc46f82a31192 0x207407187228547 0x34f445882a3107a))) (q (q (w 0x237c00283cb065a 0x104c49842d9827e 0xcb467344d38886 0x237c00283cb0732) (w 0x134a16cc2d9027e 0xf2c16c8897073e 0x4fc46f8005065a 0xaec1ee82b485b3)) (q (w 0x58c2a7821a856b 0x19bc4b6898501ce 0x58c58b889682c7 0x19f446287590dea) (w 0x17f439689a71302 0x1eb43d186070c16 0x584334895b0f42 0x1415d891311e6))))))))) (q (q (q (q (q (q (q (q (w 0x19bc09f88df04ee 0xa8c41e82d91192 0x58e47581618082 0x135a269cb170009) (w 0x20742698897067e 0xcb411785ed1e92 0x2324002813f11be 0x58c151883d05b2)) (q (w 0x198408688b089a7 0x2784325816112ca 0x121c269892b0c0e 0x237c48988f302c6) (w 0xb64464866f027e 0x4fe151883d0082 0x31a41318aaf1409 0x58e0308de682c3))) (q (q (w 0xa8e1978327013d 0x24c216ccb730885 0x2f92269c8c913d6 0x2ddc20a44d78742) (w 0xfe40d1811d07ae 0x37bc5e084391192 0x276441e8db3000a 0x1fd409f885d0082)) (q (w 0x3a4220ac91311e6 0x105620a873f136e 0x23244cb82370719 0x3c3c4b3883d1ba2) (w 0x105444b8ad90f5a 0x10448988f30fea 0xe3609f8db3000a 0x26047a944159c1a)))) (q (q (q (w 0x34fc3df8e8889ff 0x13fc39e8be7156a 0x24843038e068a9b 0xe5c1ba8bdb17f2) (w 0x232433780050576 0x22c41a58041082a 0x2fe42f9454f871a 0x23ac3708a0b1256)) (q (w 0x1cf439f8981136e 0x225c2a7881d1362 0x23cc3fa883d0a9a 0x217400282bb1226) (w 0x1054464866f027e 0x19bc6cc454d8082 0x11ac022454f867e 0x170c2df86c70b4b))) (q (q (w 0x194c15485930e1a 0x155c2a0853d1e82 0x7ec0ff85f90c16 0x25b4655867d0cf6) (w 0xaec4a8872f1302 0x24ac034815d000a 0xff4337833f188a 0x153412c88970a9e)) (q (w 0x244c42e838d1162 0x232409f87f511e6 0x225c07d8041082a 0xe34458854d04b2) (w 0x3044235894684b3 0x31c5238f330032 0x2074540854b0392 0x1cb44c082fd0cfa))))) (q (q (q (q (w 0x256c3d087a30bf2 0x1fd441e8c431d22 0x1415d891311e6 0x24ac034825911be) (w 0x94337833f188a 0x25b40ff81fb130a 0xbf609f885d0082 0x1fd417e84ff01f5)) (q (w 0x2174020891311e6 0x152c16440fb827e 0x3a443d189810cfa 0x25b40fd80fb0be6) (w 0x19bc19f8c451256 0x46c020813f10ba 0x3ee12c88df09a6 0xcc15787c5077d))) (q (q (w 0x3ccc0de8b8705b6 0x31ec498403382fe 0x141ee80190562 0x96446f80fb112e) (w 0x27c4551413f933a 0x19a43dd87a30cf2 0x2fe43308d8b0c0e 0x2fcc58388b103f6)) (q (w 0x96446f83dd0576 0x34e409f854b0082 0x4fe00280fb112e 0x1f142e1854b16bd) (w 0x24aa164c65708ea 0xddc35b82c90dc2 0x260409f88c90cde 0x22c433086690f46)))) (q (q (q (w 0x237c00283dd17e6 0x10407d889704b2 0x141c52a867885fb 0x331c00c860708be) (w 0xbf40fd823717f2 0x19a43d189f11302 0x2fcc51288b10cc2 0xf7409f88c90cde)) (q (w 0x96446f80fb112e 0x1600282bb0082 0xdca00cc20f0fb9 0x1061c9834b07ba) (w 0xaca07dc46b13c5 0x269c00c413f8796 0x663d189810f5a 0x144a12ccf111279))) (q (q (w 0x3b3c48e42b39216 0xe0413c8bee85fb 0x3bc08388ab067a 0x1c9448885030a4a) (w 0x1b3c3d689a70f42 0x14c403486690f52 0x2aca13cc5391032 0x14c4488438d845e)) (q (w 0x181c48c8a8f082b 0xc6c43a838d122a 0x1b3c6108bef0bf2 0xbf403486690f52) (w 0x14d4002827910ae 0xf942b5868a89a7 0x182430388751232 0x18344b0891889ff)))))) (q (q (q (q (q (w 0x13fc48a838d10ea 0x25744f588c289ff 0x308448e87911302 0xbf427f89611232) (w 0x14d4002827910ae 0x1e4a13cc4d311b2 0x1a461084d399fa 0x9e613c85f909ff)) (q (w 0x148a2a6c47f0bb5 0x29dc233454f8a06 0x1ce22b5c47f0ff6 0x178e00b8015001a) (w 0x1e921dbc5e7076d 0xc8431f45f78c2e 0x7460e880048c43 0x122b9c5730009))) (q (q (w 0x72c00241cf839e 0x15b62b680048397 0x122b7c56f0009 0x13e400245698ad2) (w 0x75e0eb800489f3 0x122aec55d0009 0x1584002455f8abe 0x7160e280048ac3)) (q (w 0x120dfc1bf0009 0x75400241d983b2 0x16462c8800483ab 0x122c4c5890009) (w 0x163c002458b8b16 0x13f62bf84fc800b 0x7722bec57f0af9 0x25c53141dd8afe)))) (q (q (q (w 0x163e15d89bc8aff 0x2ce2003c399000d 0xe94160468b8736 0xad61c982b48583) (w 0x58235bc27718ed 0xf459e4161874a 0x1bf62b28f3c8d8f 0x267a120ca410481)) (q (w 0x181c325470d8cde 0x1c9e0eb85908c97 0x1a24641855f0bc5 0x1cc623385148e5f) (w 0x37dc52385331221 0x119c28c47638a6e 0x140c39847659bee 0x244429787648e63))) (q (q (w 0x1cba398cc950e62 0x1cbe39889030a6a 0xd2c1338aa10829 0x105613c8891072e) (w 0xfe42988abb1d91 0xe5c20a88571766 0x259c6e888ab0696 0x2340448bef0f32)) (q (w 0x12b425584a5011e 0x21d418d82791122 0x230c1f088d907d6 0x9e4448872f07aa) (w 0x1d8c40c87311206 0xc14319441585fa 0x162c06085888e5f 0x15a42ae85e28e63))))) (q (q (q (q (w 0x67c182809f0e62 0x140c29286950d22 0x134c31c419f923a 0x17942428a528bc7) (w 0x17e43038c1d0ec7 0x1294047808d0112 0x105448c84ad0956 0x13fc13c890305fa)) (q (w 0x137c32f85e284f3 0x181c0cf891109c6 0x178e48a84151232 0x28b40ec80b70009) (w 0xb5c16f82ff0d2e 0xc2443a823907ba 0x18e45f785f90c1a 0x105448c84e309be))) (q (q (w 0x197c13c889109a6 0xbfe0cf85e31222 0x299c269c5311205 0x244413c889105fe) (w 0xbfe48e819f0bc6 0x8e42df85ed09a5 0x1834190887510ae 0x138431c8bef0bf2)) (q (w 0x1e843d487810d9e 0x137c17f88d90cd2 0x197c13c889109c6 0x24640cf85e31222) (w 0xd3c39c419f882a 0x14d4481427986a2 0x134e0cf846b05ff 0x2242978daf1d91)))) (q (q (q (w 0x12ac252808f011a 0x134c26fc19f095a 0x13862a1846689a7 0x11b413c8c1508cd) (w 0x14bc48188911d92 0x137c303853509fe 0x1294047808d0112 0x24640cf84ad0956)) (q (w 0x2262698915082a 0xbf423f84e11475 0x67a044c4df0112 0xbfc04489110a5e) (w 0x8cc65a4089833e 0x13e40ec8004811b 0x67e0e2809e811f 0x2b8213cc5470cb5))) (q (q (w 0xbf6222844b082e 0x5c11f42ff976e 0x10562ba8516847f 0x253a19ac09d0669) (w 0x2b3424044a584ce 0x162a255ca7504ce 0x2244ba44ad83ae 0x137e0448a8689a7)) (q (w 0x2a12270c08913f1 0x2243e444e38112 0x150e0448ba089ff 0x1a9a2a3c0890de5) (w 0x2243ac45e38112 0x1b0e04486c28d4f 0x1b12048c0890121 0x22436446c58112))))))) (q (q (q (q (q (q (w 0x1aae04486aa8d93 0x1d52379c0890ebd 0x22425a47398112 0x155e0448556896b) (w 0x114a3aac0891395 0x22466444538112 0x1d7e0448cba8eb3 0x32b23b2c0891999)) (q (w 0x2243ee47698112 0x1e960448cae8f33 0x35623e4c0891a69 0x22437547cd8112) (w 0x128604484a08dd7 0x502284c0890a11 0x22456241418112 0x118604484608fa3))) (q (q (w 0x302a3eec0891249 0x2245a547f58112 0x20660448e3c8ff7 0x2b8a40ec08912c5) (w 0x2246e0483d8112 0x215e0448e8890a7 0x3bc242ec0891bf1 0x22478e48758112)) (q (w 0x22460448cda90f7 0x2e4a44bc0891eb5 0x22477448ab8112 0x181604486049163) (w 0x3cb2068c08901a1 0x22478748c38112 0x59604481649193 0x1852325c0890c95)))) (q (q (q (w 0x22400746158112 0xde0448036801f 0x3baa00cc0890031 0x68c2c540898112) (w 0x237e70c8ed091b3 0x19a2475c0d115b1 0x26744da48f38f52 0xbc442b4903948e)) (q (w 0x1b3c6cd863b1162 0x18343d187a91302 0x2212483c4390316 0x1d2c353490b9c5a) (w 0x153c454491188ca 0x24561a5865a9227 0xdc646883711105 0x45c47a854f1251))) (q (q (w 0x351a48cca0b0a66 0x250a48ec5690aba 0x2f6a490c5050aba 0x2b2c492c34b072e) (w 0x4d47318af69257 0x4ba498c3a11abe 0x24ac49449478742 0x24ae034865f113e)) (q (w 0x11ac4a7c56d0a31 0x2094495866892c3 0x7b469449199232 0x2ce0a680b29257) (w 0x12d440e859d03b5 0x1e6c067836483b7 0x1a467985ab0686 0x16764ac8b0e896b))))) (q (q (q (q (w 0x2b622d5c61312ed 0x2b6215cc6610572 0x21433449599192 0x1eec33c86430c92) (w 0x27a042c6071b16 0x187a321c1c503b2 0x164c48a49638972 0x34433449658b5e)) (q (w 0x25d663c87a092d7 0x6a24bec8c90cd1 0x1de436841a987fe 0x8424784c08ef3) (w 0xa0c2da86410152 0x2a6304820b062e 0x110c22281c513e9 0x27c4054448f873e))) (q (q (w 0x1eb43d187930e12 0x2072054c669173a 0x1209dc13b027a 0x843a2413d89d6) (w 0x180c2da84f109de 0x190431d8283186a 0x1e8c3c9870913e2 0x2b645ce80a90f5a)) (q (w 0xc5c10586610c12 0x1344002402198aa 0x22c450b47458b16 0x22c656c86611192) (w 0x10ca4ccc1af142d 0x1eb44b3899f920e 0x371c34949bd8cd2 0x12845dd83b29397)))) (q (q (q (w 0x10cc21a831102be 0xfec01b415f804a 0x1fdc07f86e28767 0x1fd4012869e8dc7) (w 0x261406f82e303ca 0xed4219843512da 0x1eb43968967134e 0x285a0f2c33f0f42)) (q (w 0x33cc3fa85e3064a 0x48c21c42e380d2 0x9242ef41238636 0x130432043b584fa) (w 0x1306367896f0b6a 0x177e1aa83570ee1 0x2323fbc0b11251 0x9c1b4408d8746))) (q (q (w 0x37404f40298052 0x239a06ec0ff14d6 0x2e324b7c84512fa 0x3d724ecc3a30466) (w 0x276449b866f1596 0xdd41a688d1032a 0x2cc447349df8746 0x24f41f583e11106)) (q (w 0x65445c8e7513be 0xe8c1ba834d11a2 0x27ce2438d5e93bf 0x4d4494852f03ad) (w 0x277c68781310202 0x27cc48780670746 0x277c1d18c7113b2 0x37dc4ac893c93e7)))))) (q (q (q (q (q (w 0x5dc2bf884503ba 0x4c407e899d026a 0xe8c47f880100ce 0x239c4ef8d0f1cea) (w 0x357c45c8acb13e6 0x27644ef83a318e2 0x68c50b40fd99ee 0x320c2af8d468aff)) (q (w 0x2af24e7c3e1139e 0x1c0407e88250356 0x34443b349d99172 0x23fc47549df87aa) (w 0x27cc60d893c93e7 0x27642b6884493e7 0x220c07e88250a6e 0x27cc46849d99d2e))) (q (q (w 0x276647388b913b2 0x14cc28985031251 0x23fc40088c893e7 0x20944ec89f293f3) (w 0x183457f49d981fa 0x19bc1ee88831172 0xe7c73883c911a2 0xf8449e4a2993b2)) (q (w 0x27641cf8e711452 0xe7c1f08e7093b3 0x276413b82b49453 0x24dc2ca8c4c856b) (w 0x24a475d8503021a 0x220c30688f50a66 0x276407e8825056a 0x28a4473410d91ce)))) (q (q (q (w 0xad4086893c856b 0xad60ca89d8821b 0x99c56685331251 0x20944ec839512ee) (w 0x184c68781fb01fa 0x8cc49b822b1106 0x42c58842b5856a 0x276415a893d1aaa)) (q (w 0x10bc08280fd104a 0xe5415a893d13be 0x3bca082c10d13b2 0x6ac556888311f2) (w 0xad449e8ed9108a 0x43407e8825020a 0x14c449440fd93b2 0x1264085c90f020b))) (q (q (w 0x25b441281fb1d4e 0x68c4b389a70246 0x3c5c3348a170f5a 0xc6c07e889f00d2) (w 0x79c0f1870a821b 0x24a448786c50d3a 0x57c4d68ea707fa 0x2ad468580e1104a)) (q (w 0x70c01288450692 0x1864511822f12da 0xcfc78b810d1106 0x1e0439688ff1002) (w 0x1eb44d389670f42 0x3f444f80690cd2 0x48e4d68104821b 0xf6c120857b1a8d))))) (q (q (q (q (w 0x3a9c091890e82bf 0x57c42280e3104a 0x102a091c0fd113e 0x84c3518735015a) (w 0xda432883410686 0x1a447f880106ca 0x38c5a38824856b 0x88c11a88450ee2)) (q (w 0x3f444f812302be 0x62c0d18a7d056a 0xc6c49f8a1707f2 0x23441a98d871106) (w 0x1e044b389a7021a 0x1a433487a10f5a 0x4361bd80fd113e 0xbe415187d91a41))) (q (q (w 0x18d43958d310a0e 0x99c40184a50bd2 0x57e2f68a108247 0x1e6215acc1b13b9) (w 0x1eb43d189a71302 0x131c3d2838685f3 0x1fbc2d6868101c2 0x19ac33689f11302)) (q (w 0x256c3d1864d0c92 0x8641c3c0690cd2 0x12663038c2d040a 0x39ec49444a59002) (w 0x3c022bdc52f0a6a 0x1a45824635809a 0x2f945df87708d47 0x8445e547359372)))) (q (q (q (w 0x1e965bb87708f33 0x1dc46a3861d0065 0x2e1c0a4814d081e 0xf2c6ad8d2b05b6) (w 0xce57c817f023a 0x2bca0bfcc690269 0x27b44dc8771047a 0x103e1a88b0885b7)) (q (w 0x253a47cc1690701 0x362441649d988be 0x2f943ba49dd910a 0x29b24efcbbf1372) (w 0x12142df46af8d5e 0x20441cf88069453 0xcac6344a33939a 0x294e62788ba8657))) (q (q (w 0x294e52983c91df5 0x20c252ac3a11b61 0x37dc4ce4a5d9e4e 0xc43e2867e94bf) (w 0x1a7c250402f805e 0x6660cc809e8063 0x153233fc0ef0d45 0x422531c5a304c2)) (q (w 0x137456d8aab017a 0xd45ca800d0c36 0x4261eb847500fa 0xc2e18c830b0bc5) (w 0x1218cc4f90b21 0x75404f44dd89f2 0x1a7c18587cc94d7 0xc2e4b681a90406)))))))) (q (q (q (q (q (q (q (w 0x1b8a53bc50708b5 0x33a4371cc590906 0x1c6c04f4a8580ce 0x11d424e4a8783aa) (w 0x88c0af4a8f846a 0x2ce1eb80b29547 0x452347cdf70d1d 0x4b44ce8a470736)) (q (w 0x139404a80bd026a 0x5840b144e58a32 0x1ca2555c39d052a 0x1f5432c835706aa) (w 0x74c1ce81348e53 0x24b43ea47298e52 0xe7439480610526 0x99c4d98aab1366))) (q (q (w 0xe740b084488527 0x2daa394c06116e6 0x1eba145c7290516 0x154c3404729951e) (w 0x112468289f49367 0xcac0b04a8f873a 0xe14545809e82c3 0x10f451b4aaf8206)) (q (w 0x1c1ce8aab13ea 0x98c557400782c2 0x19c0994007800e 0x5840038132887b) (w 0xe3a003c28b073a 0xe74143806116e6 0x2dcc5474161800e 0xe745028cee8517)))) (q (q (q (w 0x2a3e04c8292940b 0x2a3a555c0ff1409 0x4d2547c0070446 0x8d404c4aaf83ae) (w 0x24a55ec293000e 0x24e5558abd151e 0xc1a547c39d16e1 0x74c6348b730baa)) (q (w 0x1db2183c293151e 0x34a40f683070832 0x296c00382890522 0x13e41454291873a) (w 0x1a2c241849b03ae 0x268447e428b8526 0x24c34582910516 0xa741c28a8a8127))) (q (q (w 0x28da145c9f5013e 0x40c1454291882e 0x24c4fd839d140a 0x58409481628127) (w 0x1c049828f073a 0x33ac5358134800f 0xe7450f80938a5e 0x3345eb412980b6)) (q (w 0x167c4c88d5714ca 0x27c43d689a7042a 0x33632e86690f46 0x285404185791219) (w 0x136c2a5898105a6 0x1f1446087a30b86 0x28bc27486690cae 0x197423a8035016a))))) (q (q (q (q (w 0xa6c04c8295121e 0xcbc1794083873a 0xd545bf8a2f1dbe 0xa6c04c80830eae) (w 0x20e487839d052a 0x98c12f81290ead 0x33443940838106 0x8d4116888f1212)) (q (w 0x2d63f4801b0462 0x87c4848ce510e5 0x7ec05a87570446 0x3361aa8a2e816b) (w 0x4a602d80610eae 0x243c09480b50105 0x2d61938b5c8107 0x4c2094cc630871))) (q (q (w 0x58604180ff073a 0x5840308a2f121d 0x4aa041c08306ae 0xe741c583f914e6) (w 0x1eb44b380ff06ae 0x58632e80610cd2 0x1aa4302810d1279 0x25b449b80250406)) (q (w 0x31c1ce8d83130a 0x1eb44d388ff1002 0xd5c0b08a2f0cd2 0x108404f410d8cba) (w 0x4344688163947e 0x58451780ff073a 0xd5c0b1410d86ae 0x198c2cd869a82c7)))) (q (q (q (w 0xb84216428b8e16 0x78c1c786c7033a 0x274c494828b0492 0xdec13b80e7135a) (w 0xd5c0638007073a 0xa2e47f880101fe 0x2a84285826301b9 0x21140828357073a)) (q (w 0x23444c2896d0516 0x1e044d3810d02c6 0x28bc33487a10f5a 0xe741ab80ff02c2) (w 0x340206ec0830cba 0x75450b809f016a 0x1c1ce81350346 0x1840668782820b))) (q (q (w 0x43608280cd80b6 0x173c0b0c781197d 0x58e76f82491c6e 0xcec328833f118e) (w 0x432145c65d073a 0x14d4066839d19d6 0x1eb44d3836303f6 0x374041865d0cd2)) (q (w 0x4360238b750516 0x2372145ca610269 0xa3e4948007021a 0x11ba149cd55112a) (w 0xa4c14dcd130186 0x35bc3b684830f06 0xd4c211828d145e 0x29d2149c929073a)))))) (q (q (q (q (q (w 0x355444a8481051e 0x23406e8894851f 0x1c46e828f0f06 0xada06ec48114ea) (w 0x347c6988b7f174e 0xd5412f8223019a 0x24a41ce80dd0026 0x19c37140dd8526)) (q (w 0x127a06ec0dd051f 0xade03382938906 0xadc1338de30945 0xcda15bc067073a) (w 0x18c456a892d045a 0x195c003839d04ce 0xd543c18293145e 0x19c15b8a2f06ae))) (q (q (w 0x262c49142939252 0xd2c44a833b01ba 0x29340868ab6856f 0x24a400388dd073a) (w 0xd2c44a82930902 0x21e415b893a821b 0xd543c1810d1a32 0x12041ce865706ae)) (q (w 0x75409a410d8526 0x231a169c535056f 0xb4a179c89512e2 0x28bc0308905073a) (w 0xa4c08682d39252 0x1fc40b28a90821b 0x259c684892911de 0x248c32e86690f5a)))) (q (q (q (w 0xa4e00388dd01ba 0x20ec71f8e3309f9 0x139c1ce849b0526 0x43406e809900ce) (w 0x7ec67581048527 0x13e4517833b06c6 0x139c494839d0936 0x269c086809900ce)) (q (w 0x1c46e86690f5a 0x41614980dd0cba 0xd2c1ce822b06e9 0x1e0a082c105112a) (w 0x28bc6988b83057a 0x24a41ce850d019a 0x27c08188608527 0x10ac3c18b83149a))) (q (q (w 0x1434149865706aa 0x24a41ce810504ce 0x360c5f08e7e820b 0x1fcc44a88c70c4e) (w 0x99c32b834b06a6 0x189c6308e7e860f 0x3d52193c3f90fe6 0xc9c54188951e0e)) (q (w 0xc1c6b78edf118e 0x24a41ce82670a1a 0x21e446e80dd1246 0xcde00381051a02) (w 0x2c0c14a80c30935 0x3b7c4638971112a 0x21e42738923145e 0xcdc04c8067020a))))) (q (q (q (q (w 0x24a4286810d01ba 0xd4c1794421873a 0x2dc01a42f38696 0x225474a849b0f06) (w 0x108412f828913ae 0x26403382f3145e 0x41443c8609066e 0x248c08684e71252)) (q (w 0x6b450b40b781ba 0x594192806902ca 0x23bc3f88aad112a 0x374491800711ba) (w 0x181c3378a12820b 0x414493410d8b2a 0x37449188c7021a 0x41613380b708be))) (q (q (w 0x1ddc3c08e371711 0x249c03486070b5a 0xc041e883d9112a 0x92405b845f020a) (w 0x21e449482670b2a 0x20ea082c0dd1246 0xe7405a81050516 0x41643c8929019a)) (q (w 0x2e0c1518a4d146d 0x34a422b8105052a 0x2dc494839d019a 0x18452d410590f2) (w 0x414086c357145e 0x432082c929073a 0x115a086c929073a 0xb4c05b810d08da)))) (q (q (q (w 0x59610a8a08821b 0xd2c1a98895118e 0x248c1338595021a 0x41405b845f01ba) (w 0x28041798388821b 0x41406e8923026a 0x14340668d29052a 0x2dc1ce8929021a)) (q (w 0x2a0c0b288948513 0xe2446383270b26 0xc2414483071dbe 0x14340668d29052a) (w 0x23741ce8105021a 0x3744918929000e 0xc9a05bc0b708be 0x1c46e85a30636))) (q (q (w 0xe743b680dd1246 0xd5412f829310f2 0x8840ca40cd816e 0xa4c43c8971112a) (w 0x97c1aa8edf118e 0x3341ce8929016e 0x18f205bc0dd1246 0x2f6a066c107073a)) (q (w 0x1c066878b06ae 0x3761ce810713fa 0x2da082cc6d1575 0xe7408240dd81ba) (w 0x2da082c0b7020e 0x75409940cd819a 0x10f441a410d80c2 0x2a84133810d13fe))))))) (w 0x41c1ce80cd131e 0xcd816e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,13959954528),(3,106115154387097),(6,14631403653),(7,37782658429555511650361350),(8,13134568225872584392709),(10,14631403667),(11,14631403683),(12,933444572279579254040194949126),(16,55529028558889),(20,169329421623301),(23,8117436686676624777349),(24,1338799979950018800216235059494916),(25,1144020420774961309),(27,2435262985793991778310),(28,162738995732487),(32,106115154485421),(33,16980263008),(34,128106527785063),(35,13423403111),(41,9740205143287027277828),(42,837725059920863261),(44,190835487593577634169932974801314183357422198263423078),(47,905318644199956613),(52,974901),(53,900803498022609028),(54,900812294115631236),(55,10478746006902391676948),(64,1031434826929086567),(65,7379521881134630494280),(66,68726255484964),(68,119697676230352541602906178),(69,70125113998057619821215897),(70,1031423831812808851),(71,110513871790176),(72,1823983139865886726),(73,828757999216558167),(76,128108407095399),(77,15369576541),(79,11678236816),(81,106115154485412),(82,14020912673430140526628),(84,531480287809740841),(86,13208400238163494690863),(88,16980303968),(89,8117553783566880841885),(90,55617339998828973620756616),(91,963870936913879126),(92,828762948696744086),(93,7121289990347640987785),(102,824251650809790550),(104,13909408017818669506615),(105,124824616366432827151122451),(110,824251650809708608),(111,169328347652115),(120,11437512780695071825939),(125,15369789641),(126,17047134377),(130,855784545856987222),(132,567034573331907166777076064389),(133,17047404744),(135,7748533332050703696041),(136,963857191877664914),(137,963870386419859607),(138,963870386419851410),(140,631404130275322658181872099353),(141,2531381),(142,102815948365981),(143,138552827412505),(145,8449473578054781837414),(148,11806744953627316068400),(156,10219793473103403728900),(157,2150123604822501335320604474130436),(158,10738204753),(159,869297544769151129),(160,30529029805961730265759748),(161,10920801280799883444249),(168,120953057484845),(175,1031448572972048548),(176,2941046),(177,631405944106836999833849225314),(180,6789194545579271716903),(181,85838345315541998721253396),(183,139103523274797),(186,1720389),(189,140200014946461),(191,869295894830456968),(195,96725650673923516201844767),(196,532372554352735994291076358247),(198,94905178111042243969409047),(201,1044956623343788168),(202,100617462030500),(204,105015038714000),(207,869290396399829088),(212,1441205211435065375),(223,88521357631584),(225,139104060022941),(226,106113677910112),(229,88521223381088),(231,88521223315552),(232,106113677893728),(234,88520954880096),(235,106113677860960),(236,106113677795424),(237,309054435489316318992996336413041296484672730868793348),(238,7084274890716363227233),(239,15369650333),(242,7646770497895939762241768792465414),(244,124825391170226766032961571),(247,855785096552423587),(248,1031440325292630162),(250,139103053217816),(251,77077433661589509834727527),(254,10920720216006859235363),(256,1603340847750127651),(260,65968943047493840774076926791644233734),(287,8043699249428938686629),(288,9335083946020842201245),(290,1026919682362613907),(291,869298094726373530),(294,110620808149360572291686439),(295,13208400238161615511593),(297,68726255165485),(299,10846928735012546469922),(300,1144052850595635241),(301,10847144912193109418018),(302,8338770590665645785251),(304,92919941062758),(306,96218610196582),(307,100616656707686),(309,15952379012785535331404239574199746564),(310,100616522457190),(311,100617059360870),(312,70126036357782601903415398),(313,783718705347706983),(314,9408681751889541537939),(316,124259512238235),(326,9408681751338846199955),(327,8449572666592432824473),(328,7121271975399778410649),(333,69218419655869044123377797),(337,97318390276254),(338,9408708773487171707040),(339,16980476000),(341,11437445232199628939305),(345,120958829830301),(346,1144053408942530733),(347,828746453807595616),(348,563009333827657764),(350,55617339989819574940057736),(352,106114214731921),(354,1441187618577702937),(356,114856402278410032751026298),(357,1697925785773776937),(358,8744639491584524615813),(359,120409074065540),(364,7121289990349184696464),(365,76775239023612806093512861),(366,1396170314471628838),(369,16782842246766628977134978689918976006),(370,3448887),(378,58337681405931764204232855),(379,115461271609446),(380,933444572279579254039859404806),(381,57430913249740898260287591),(382,7121289990349184671904),(383,7121289990349184671901),(389,435612606904196111780845518657596449406980),(396,990902429678706784),(398,3121205),(405,869292046204280985),(409,9334921798840795529369),(410,97318323159199),(412,732949363068065809792615391240),(420,1387141124380139545),(430,981896881436541108),(437,968384431072108646),(439,1333121018059104294),(440,9371977414926336999468),(449,208915598368813),(451,309517654544955676075722063876),(454,1062975417752035430),(473,2435262984144724336646),(474,732932442903519312971508817956),(475,1031445274437165158),(477,99517815881782),(482,77076031609960165746770085),(514,11437512782895236112425),(516,7121267469051036377190),(519,124259243827347),(520,1657456061760413769),(522,139102315454660),(527,842274297670394025),(533,9408857408767146664038),(536,125908175700070),(539,1441187618577834016),(550,89070240825411),(553,32039744327097051387052036),(555,108312768168068),(556,109412279795844),(557,116009349562500),(558,97867407704196),(560,6247232241761881723086555094056966),(561,484613267822020119514802301802496772997126),(562,1459208065542299652),(563,14631379141),(564,1139536614571597997),(571,8412580083309285474341),(573,7379400247656378327068),(574,179226167279687),(575,118210990497894),(576,14362935495),(577,14362927207),(578,15369789542),(582,119997251088368065889673222),(583,7121298999747328417888),(588,563005482315522054),(590,1062975420906373284),(592,14610114065644726231046),(594,1143983031607271453),(597,69218382699329952165290086),(598,120959232319584),(602,68629448161616872110954949991909859334),(603,112710814679172),(605,120407396073604),(606,89070240825351),(608,8620291507129364616734062768422916),(609,1148520721666203814),(610,111233572112012157292773392),(612,32945885226412326380421124),(617,3166831053069703132748883200831401373210902534),(619,7121289988699245977733),(622,110511657197664),(623,19042721724462630468452358),(624,163424709612943488351884935172),(625,2324550989006577582086),(626,8117508754718439243929),(628,6899911046515465175184),(635,12396644407632368042000),(636,114912455172192),(637,131403519107230),(639,14611532742963090702365),(640,131406874599526),(644,309054435489309510021877967085213273018297121681571846),(646,828762947891437715),(647,1062975420973605028),(656,35738087776304),(657,118211594494054),(659,1139536063003795501),(660,119860458881048),(661,118210789040275),(673,309517956370640773950334025734),(674,56826376431345803499552908),(675,1393944955634237999951901235275096629882961924),(678,8560307181928007909478),(679,14430052454),(683,32040076413534073833144348),(686,14832853088),(687,139103053766752),(688,121510732996704),(692,14832738400),(693,968384432145899622),(694,14832345184),(695,139103053652064),(696,9298154421375527026716),(697,139103053258848),(701,17047527521),(702,9298154428527721807969),(703,88518605414448),(705,1044961020785565733),(708,14765654112),(709,14765260896),(710,729663412842233884),(711,9334876759546255319080),(712,120960239009888),(718,563014831117393949),(721,15235047526),(722,1049464620480528487),(724,1603336998922854436),(725,563006585048506404),(729,139104060137629),(731,8117328589839939027081),(733,14094319715),(739,6752323574879495544935),(747,131407277514854),(748,131406874861670),(749,1044959371652808806),(750,1787970838340345860),(751,139650259116164),(752,1071980969417031782),(753,1783450743219552262),(754,128108474212454),(755,128106594902118),(756,128108473950310),(757,140203772993638),(759,968389382095683686),(760,69217792367483099658092646),(761,125907571605606),(763,1139536613565079654),(765,195720251220004),(769,1603340297994346537),(778,37783285591831869718339612),(784,1657385141381111849),(790,1648378493627318318),(791,115460667629670),(793,16040444007),(794,1333088032240377873),(798,828755250437603461),(801,106114550341728),(803,1026922973514604573),(805,4612217498713587204125),(809,15385134061506068627506),(818,108210298805169410995052585),(819,11437373172956055093273),(825,14499699355916580896826),(831,1396198901304172582),(839,139104060145760),(845,2028404381750012634529708617285636),(846,14499438098204019703812),(847,14647012050793696116740),(848,2760969),(849,1396146124611698710),(850,202322018680940),(851,1783483732595408962),(852,15089733908562725355524),(853,1841997538375368710),(854,2398315446753187569689),(855,702597279219187740),(856,3481897),(857,3514653),(858,3547417),(859,76471494881641461646311452),(861,3252489),(862,3350793),(863,3285261),(864,3350797),(865,1751925545827958790),(866,1765436344710070278),(867,163424407381515613989675089924),(868,1805968741356404742),(869,230913481736240),(870,846776247090708633),(871,3481969),(872,1441187617906696224),(873,3252501),(875,3350805),(878,3350807),(879,869299193969549478),(880,208915598884965),(882,4612235516959112183844),(883,846779546565206189),(884,3547421),(885,237698391407338813264566026246),(888,3514697),(889,1837526928123854914),(890,3252517),(891,3350821),(893,3252519),(894,8080520683830610534557),(895,1328622920084013102),(896,2629687),(898,3449129),(899,68726724976695),(900,3547433),(901,13208332681419566948390),(902,4612172441275964211226),(903,2150098839976533167854894152990724),(904,3350827),(905,117659287257113),(906,3481901),(907,3547437),(909,88521357598816),(910,1603411772693061730),(913,3691421716),(914,3383607),(915,990906280184062048),(916,8707894648063197986962),(917,1031424931995656294),(918,3383611),(919,16040583271),(920,14765138016),(922,1144017671794630829),(923,3350847),(924,1769972933713297474),(929,2629750),(930,13758627936),(931,130307430506668),(932,3219781),(933,3252549),(934,2068993968221652408009572623859716),(935,212947450041573385342862540804),(936,3252551),(938,262470491963644309505084358662),(939,900808995714924616),(940,53171270007002193249724695823788670982),(941,125907840114851),(942,774708206148550700),(943,51176616607988650182734148460234194948),(945,129757741654118),(946,119697676230361338300080194),(947,1139513522411446436),(948,7707625161601091249870353375412230),(951,756693807639068712),(952,139648849559684),(953,1026909785281298532),(954,729668911339962396),(956,454899299512557600),(957,3449189),(958,4612235516962333802532),(960,3383655),(961,963859390498111574),(962,810737003167514676),(964,55531981414441),(965,864780198695960640),(967,101165808427017),(970,819744202422255670),(971,729666712316706840),(972,10920927377740957687813),(973,15237560108916392214578),(974,1134996176338190460),(975,103364563009564),(978,76773800155056507379228804),(979,2398292924906760044552),(983,120957151887492),(984,120958829879428),(985,986391133604241540),(987,1396215947962236935),(988,1396149973036736534),(992,8412471988114417819676),(994,14765555891),(996,119697676230361337964535874),(998,980545228758551464768329465862),(1000,71945804071840637702660987189910020102),(1002,7121267469050499432550),(1004,8449369985366539518054),(1006,29015916919841163728584713),(1008,1031433177661751398),(1009,102815008759955),(1010,842268249416818790),(1011,14765736140),(1013,567036991072847916094341660774),(1014,69217792367483099657945190),(1015,3557179412),(1018,14610114065644726198278),(1019,139654956056662),(1021,14462540113055049785350),(1023,1031432078418583654),(1025,1031439775671066726),(1034,1026913082406707240),(1036,1072086601833347573243160272902),(1038,262470491963644302907209203716),(1040,56523702313132271911280787),(1052,119860458913820),(1054,2535593377277755988402031183675398),(1056,1148520721666203798),(1065,7708107968794513469805570184945670),(1067,7708107968794144530410048858595334),(1068,119860459012136),(1070,29016544167688114276597769),(1080,14647012061241271173124),(1082,262470491963644311155090112518),(1083,119860459044908),(1085,1805970391362158598),(1087,68915117929476604486320164),(1094,77076917049169904617586839),(1096,63140865363456567636623088149843804166),(1097,119860459110452),(1099,292182865889313420883146276888),(1101,7416487432919978786868),(1107,109961364119576),(1109,7646777938229933442436675477413894),(1110,119860459126838),(1112,37781367125939106940821510),(1114,905319193217540233),(1119,837758600931737658),(1121,8782521062515531727418118790938648),(1122,208915598630941),(1124,113945870481970540329541638),(1126,208915598762085),(1130,13423018081),(1132,14764736545),(1133,119860459208768),(1135,139103590629554),(1137,92366963015705),(1141,562986241667588151),(1142,14362935448),(1144,17047289881),(1145,3473526),(1146,17047290008),(1148,51511317235838538977857715328155795478),(1150,17047404641),(1152,824254399589310608),(1153,990893085306331272),(1155,7647260739983189519147554161664006),(1157,76471347312192464953442332),(1160,32039854976034099578814468),(1161,968373982288478262),(1162,124258908299445),(1163,1603340848153272388),(1164,3080446),(1165,138553096503420),(1166,17047461984),(1167,56631627259949),(1168,125908779868256),(1170,118209782390937),(1173,108313372303506),(1175,103366442524818),(1176,68916520251370861464125593),(1177,1044961021390069924),(1180,1135017615338291286),(1183,175926223028269),(1184,1441187618846335021),(1185,125908847050953),(1186,14362542177),(1187,869294244623491222),(1188,117661166739542),(1189,14362935393),(1190,1612345298024587311),(1191,13154623584),(1192,3416373),(1193,207261901692964),(1194,24483552063062511833915398),(1195,207266331328604),(1196,4611983291740613484550),(1197,68727664984172),(1198,208915598770235),(1199,3449141),(1200,125907571548256),(1201,138554371768539),(1202,107602146402471199420227620),(1203,3547457),(1204,169328482099220),(1205,4612217479471663898679),(1206,169328750534692),(1207,628931574152261847675558092806),(1209,563009333827641380),(1210,13909993506110521622569),(1211,59380540940324),(1212,3088705),(1213,1026915284316102803),(1214,37783285591831870389329926),(1215,124259512311955),(1216,3416445),(1217,4612122903329330618397),(1218,169328750534676),(1219,3121461),(1220,1387164214124494889),(1222,14430027926),(1223,968374537212338308),(1224,1387164214124494893),(1225,1387137825644060713),(1226,108210298332287598609088534),(1227,102816485245085),(1228,531478086706135069),(1229,1387141124380270633),(1230,1802387),(1231,933503508298729189348060012550),(1232,17114341559),(1233,208923115102267),(1234,1761478),(1235,3547445),(1236,968384433085423718),(1237,108203214782563297027088425),(1239,1761430),(1240,1441187617638162457),(1241,1711436585126076445),(1242,7896035225944951242888),(1243,3449209),(1244,103366442524819),(1245,563017031013466160),(1246,37783285591831869919698950),(1247,209461327560736),(1248,125906363785385),(1249,2089023),(1250,16980082845),(1251,138552827641980),(1252,125908175700131),(1253,108208269550735710306476067),(1254,833265447134036008),(1255,1144053406526513248),(1256,8412440461270913384512),(1257,97866870866067),(1258,833258850064269364),(1260,10536878149),(1261,139103590260893),(1262,7121271974842505527324),(1263,6936804533563641004060),(1264,68727664902247),(1265,1859780),(1266,139104060186797),(1267,139103590424749),(1268,1802459),(1269,17114341563),(1270,1031427681110368419),(1271,846777897163497635),(1272,3416421),(1273,17047453721),(1274,106114751733918),(1275,37783433323401100503883788),(1276,13909989014606193287197),(1279,6789226075724264423568),(1281,109962437861416),(1283,1396149973036736550),(1285,3080295),(1286,531481387657101348),(1287,30240126828564),(1288,1044961022799585444),(1290,208915598639163),(1291,64875548508192),(1292,1605779),(1293,55012803315556163010199704),(1294,16980222149),(1296,905332937783697448),(1297,1139536611417333862),(1298,103366241132707),(1299,139100369035427),(1300,1062977070777532518),(1301,2531446),(1302,140200686117008),(1303,9408663734191557648528),(1304,869297544769233046),(1305,833265441161150488),(1306,140200551866512),(1308,16980123805),(1309,1859804),(1310,1711436584656273453),(1312,1139536612423999645),(1313,16980074653),(1314,7121298999747529793705),(1315,1802455),(1316,16980304029),(1317,90673421260580225223573545),(1318,140200551833744),(1319,1441205211434975261),(1320,855786745685557292),(1321,851279839670779932),(1322,58337681405930114869600409),(1323,208915598639155),(1324,855787295844180131),(1325,828762947018973320),(1326,105559626350620),(1327,16979746912),(1329,8560257634633377931366),(1331,125907571744870),(1332,140203705983159),(1334,25234210844),(1335,14429905049),(1336,16980336836),(1338,1031433178601300070),(1339,14161297540),(1340,1044961022799323269),(1341,15168364722),(1342,7010591510958326489190),(1343,125908847050957),(1344,163418362088262686699541282820),(1346,1031434827868741785),(1347,95668317397088),(1348,869297544769216676),(1350,5132033995760096718173271728816274),(1353,6678482553739794333720),(1354,14021128846213328445476),(1355,562985691509088301),(1356,531460494117494829),(1357,17113669695),(1358,11437445230550093021225),(1359,109964048474176),(1360,7932928714643804045465),(1361,1031448572972048547),(1362,15385147566807594008612),(1363,8560320698774203957381),(1364,14021128846212858224676),(1366,1139511323186798761),(1367,869295893421031520),(1368,11585325460900047896602),(1369,1062975417483559014),(1370,1441187618846138397),(1372,7646924037826060350789169034108964),(1375,175926222856224),(1376,1761303),(1377,93696104699460626340290579),(1379,1603340847884836932),(1380,10920927384338698674184),(1381,17047142519),(1382,968375087236694163),(1385,1031427680909017261),(1387,3800322043400073617449),(1388,3080247),(1390,1139516820744978585),(1391,13208400242012121243718),(1392,106114751766686),(1394,10920693193859070722056),(1395,563000536325267497),(1397,169328482099236),(1398,25235013814),(1399,9408695264887715545191),(1400,208915598712924),(1402,1605811),(1403,107764489035940),(1404,17047462045),(1405,125907571802293),(1406,103366375415977),(1407,68727664902199),(1408,16980336794),(1411,102816485318820),(1413,869298094323605668),(1414,1711436585864273949),(1415,1711436584387567645),(1416,89070240825369),(1419,106115020202153),(1420,70125113957525223174881425),(1421,71333560125763489614766213),(1422,11806353092075116109849),(1423,1062975421309206692),(1424,17114292407),(1425,89070643593348),(1426,7748524312754874630276),(1428,3691421732),(1429,119860459094162),(1430,1657384043010400304),(1431,208915598639149),(1432,35738087776301),(1433,68727396466780),(1434,68725651202093),(1435,1657381293090267177),(1437,7121285486199130292377),(1439,1148518520494489624),(1440,30240126902313),(1441,1148520721599021159),(1442,1026915284315185189),(1444,8080529691580627828893),(1447,118211594100883),(1448,68727396409436),(1450,869298093987987519),(1452,14362787959),(1453,8154447273364238590130),(1457,68723033874473),(1458,106115422715932),(1459,140203706032315),(1460,1031424932129742981),(1462,815240602794885174),(1463,8412471985915394564120),(1464,905324691513933977),(1465,106115691372688),(1468,125906632220845),(1470,1603450798913003565),(1471,8449410519962276364451),(1473,6789181034780523896965),(1474,119997251088368065889599494),(1477,9408681751339047674018),(1478,125906430894244),(1479,17114259615),(1480,968380035038970009),(1483,58337681405925716353351833),(1484,108210298332287599078989865),(1485,6899906537418279641241),(1486,231453976010793),(1487,905326891342528645),(1490,115461003173990),(1492,13577258555143807836205),(1493,1657384041869320233),(1494,11806353092076055748637),(1495,108314177724548),(1496,202326179414064),(1497,1441187619047579689),(1498,15235473606),(1500,61146678544042320883858389470298701830),(1502,262472608100405034160608231430),(1504,175926223028265),(1505,1657385143259996201),(1507,9335119980317432512564),(1508,229256563998765),(1510,1387164214527172649),(1511,455617249381051359502285512745),(1512,2089071),(1513,1603346895064113193),(1514,1657464863356452912),(1517,968375087236792473),(1518,13135027634266261790756),(1521,1860053724232704050),(1522,846777897163530373),(1523,1441187618846269481),(1524,1441187618846138393),(1525,1333162799232499748),(1526,1139514621720625180),(1528,7084396500551491420312),(1530,1139514621720789020),(1531,15237830327094399754299),(1533,1333091880732508165),(1534,1441205211435089949),(1535,139101107355712),(1536,105564659392553),(1537,100067638698036),(1538,10920936388789107236872),(1540,229256563753019),(1542,1333091880732483592),(1543,1067479020399337619),(1545,8117549279966917795987),(1547,11806690918673359806489),(1548,103366375415961),(1551,54709981492775205646696476),(1553,869295345543512092),(1554,119997251088368066158075910),(1555,1441187617638129681),(1557,76770700660638330011238416),(1558,68726255165476),(1559,7971749565248537874576325514248198),(1560,139103053545536),(1561,1139514622123343916),(1562,1333126515751460900),(1563,105563317608512),(1564,950359038520238226),(1565,124259512262803),(1567,1139540463466315840),(1568,1031427681110368300),(1571,1031434828875374728),(1572,563017030543646756),(1573,233653469315120),(1574,945824648473124962),(1576,4612172457769041264672),(1581,869298094323679385),(1583,7932928709695397691545),(1586,1441205211435032607),(1587,1135009372893569078),(1588,106114550341785),(1589,869298094323474579),(1591,1802419),(1592,116010826244265),(1593,119860459159610),(1594,990912328639078547),(1598,7121289990348245041297),(1599,855786745887121574),(1600,900819443223175321),(1601,16980222140),(1603,16980336828),(1604,1387164214258737193),(1605,1657385142790258733),(1606,118211258949789),(1607,1657385142522028080),(1608,13134644787066249322537),(1609,14094508165),(1610,2072795),(1611,14765711556),(1612,6973684503757633945628),(1613,8560118005452542083217),(1614,9408979014204228296861),(1615,103366241173541),(1616,8449446546009173213228),(1617,208915598696540),(1619,1612353545167495235),(1620,125908847091913),(1621,25502392427),(1624,10920927384338698674214),(1625,7416482938120404344968),(1626,101167217803411),(1627,114861087508179586625798212),(1628,13135468948546837192740),(1630,119997251088368065554096134),(1631,3375222),(1632,1603349094557589572),(1633,1441205211434917905),(1634,1878109353757417570),(1635,1603350193599184932),(1637,139100771688544),(1639,1603372185442639973),(1640,208915598680155),(1641,1711436585126076507),(1642,169335864123445),(1643,230901804417072),(1644,99517815881786),(1646,14020552419000424833116),(1647,1441205211434975257),(1648,208915598762029),(1649,1387137825644011555),(1653,101165741318280),(1654,869297544769233062),(1656,13135149189122788597801),(1657,119989614136321549866778630),(1658,13135468944696331903012),(1659,100617462030489),(1660,9371770237246971764868),(1661,815249400431583378),(1663,106115154485405),(1665,102816686710941),(1667,1441187618577834029),(1668,175928370536465),(1669,175926222757905),(1670,529895163116881708804236935254),(1674,195728371114020),(1675,1044961018974019717),(1677,1950114167948484653),(1678,101167217917989),(1679,9408668240540568248489),(1681,562209614730481798608949528846823449624582),(1682,125358420066436),(1683,208922041360492),(1684,108312969625746),(1691,139101979648157),(1692,102816485318789),(1693,229256563884124),(1696,574464631308560197744541761668),(1697,1711436586065633372),(1699,17047437516),(1700,8043627195683594150051),(1701,169882935984220),(1702,208923115102300),(1703,15369650377),(1704,1387137825308483604),(1705,7416415369282788204646),(1709,9371936884178422071453),(1710,16980476123),(1711,125358420066469),(1712,175926223003695),(1713,9297974259800998035580),(1714,7121298996998347890838),(1715,119988322805682997972582406),(1716,5152291646260509847142032437706915),(1717,208915598680141),(1718,1711436584656314445),(1719,7010587004609315938406),(1720,1139536611954278573),(1723,1031427680909017251),(1725,100617461989529),(1726,1031424932129906845),(1727,125908846796933),(1729,1387164214527172653),(1731,139103590375597),(1733,231455587082276),(1735,76472896861219259547877522),(1736,139103053463606),(1737,103366643876021),(1738,1878069770264682516),(1741,208915598860396),(1742,92369178075176),(1745,1333094629780037670),(1746,8449590678241492107427),(1747,99517413482653),(1748,237708969987889299084955287558),(1749,139648849444883),(1754,1387164214258737197),(1755,207262304419881),(1757,208915598516253),(1758,138548666663009),(1759,824258249222234265),(1761,6899897525270080618520),(1762,7084396500551558438976),(1764,1657385139233234953),(1765,16979959965),(1766,139102986395821),(1767,139104060137645),(1768,1441187618846335024),(1769,1139540462862295213),(1770,16980353052),(1771,14832074780),(1772,9335119972063175688236),(1773,15369732297),(1774,125357748953229),(1775,121510732726300),(1776,61146678561387988617476065163821121542),(1780,1802309),(1781,66800678661077631243796642),(1783,1441187618846335017),(1784,139654957080672),(1785,9334921798841265365145),(1786,1605725),(1787,16980353120),(1789,6004246896784072951436411433779209),(1790,1441205211434950681),(1791,761925),(1792,13208364209366676987945),(1793,208915598860389),(1794,11437373174605591011353),(1796,905315892064862248),(1799,124258908332215),(1800,17047724220),(1801,119860459274312),(1802,14765596805),(1803,124258908332195),(1804,16980418765),(1805,1711493214270103659),(1806,208922041360443),(1807,1387210952025743396),(1808,15369715909),(1810,9335002863634356600860),(1811,16980336709),(1813,1148520721598955670),(1814,76471347312199069740744732),(1815,64875548622880),(1818,3456863261245388522103767670001652303042691088),(1820,120959769264280),(1823,13758963869),(1824,828750302635237509),(1825,15369732307),(1826,1876188),(1827,15369691337),(1828,9335083949869669654697),(1829,9740479889253112872969),(1830,139103590490269),(1834,125358956970084),(1835,1139531665762648237),(1836,9335047916673933164724),(1837,175926222970927),(1840,968375085223272584),(1843,1062975421308838021),(1845,17047289953),(1846,15369650309),(1847,16980418780),(1849,109963377385526),(1851,1139530565110038572),(1852,9371977417125562589330),(1855,1657385142790397997),(1856,828755250907390097),(1857,2547830),(1858,9335119980317432447020),(1859,8744788135111843749940),(1861,68727396466747),(1862,62870636617056572025176197),(1863,869294244891959449),(1864,3080245),(1865,815249400431583365),(1866,824258247879975048),(1867,102816485318825),(1869,1026936175104041097),(1870,505136966904773384462115471384),(1871,6752319077326712242228),(1872,15369732314),(1874,1441187617638162449),(1875,125907571646628),(1876,3726535061606871859208),(1877,983017480915911195768740061190),(1878,119997251088368065889640454),(1880,15369543771),(1881,851283137400242204),(1882,6973684503756694421532),(1883,539803519245128170964003504172),(1884,16980082784),(1886,58035376137028565107843224),(1890,1603336997244936233),(1891,1711563579859968036),(1894,126035128912322157058080818),(1896,14631403698),(1897,1139530564438958237),(1898,9297978736455878959163),(1900,1139511323186765981),(1901,1711436585059000412),(1902,55012323461460085367480360),(1903,9408681751889541742758),(1904,102266795630643),(1905,4612140932571649671200),(1906,208915598712883),(1907,7231902892548143808645),(1913,64875548483616),(1914,968342646609977442),(1915,35737819258912),(1916,68915856110030814821482533),(1919,8744788135112649056320),(1921,16980345029),(1922,1139541013222359258),(1923,14362771575),(1924,16980345033),(1926,8449626709787021615250),(1928,68726255165481),(1929,7748533332050703622291),(1930,6288235307460345269194200354848786),(1931,3959857172),(1933,9408807857626910466201),(1938,567044850345175619681226358848),(1941,1878069770868596777),(1945,8117414164280642871429),(1948,1657393387718156329),(1958,1441205211434917917),(1960,869298094726373546),(1963,207264720265261),(1964,7464194158208844534847280215425030),(1966,68727664984165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc083839d025d 0xe7431e898e821b 0x38ba099c0b7020e 0x68c1fc80dd0cba) (w 0x2a84133810d020a 0x2de05b839d0266 0x37623a82350069 0x2da082ca4d0d31)) (q (w 0x14c4447410d8a5e 0x13ec082889e8267 0x75404f8263052a 0xe740868ceb026a) (w 0x15a42ae800c820b 0x2c0828d290a32 0xe74086813101fe 0xd54517889e8017))) (q (q (w 0x3fc0ea800b0f0a 0x4341ce8131026a 0x347c2868e9e8017 0x16c44f8263073a) (w 0x1c6c09741058016 0x184082809f0206 0x2e086839d0016 0x2dc041c5310105)) (q (w 0xe3c2158900820b 0xe745178a4d0cae 0x59613380b70a36 0x18403380b70106) (w 0xd2c4ff812e8107 0xa261cb8103012a 0x2e61cb834b0171 0x2f3a145c4851229)))) (q (q (q (w 0x220c5ed89290cbe 0xe5c1a58375044a 0x2da467c838e8527 0x3cac13e89370492) (w 0xc4c5d983f9072e 0x1eb438489670f46 0x18443aa42d39232 0x23147528be7156a)) (q (w 0x211446888cd152a 0x8e46df83d1126e 0x27c44c082d31106 0x24643d687a312ce) (w 0xb4e0fd88ff1002 0x297c6fb8d290a31 0x24f4180c52f05e7 0xdd4494829305a6))) (q (q (w 0xd2c432837317b6 0x175c3484293872e 0x304251849b0906 0x4d474a81dd1a52) (w 0x1e9c2978049120a 0x7ec5ed817b085e 0xe5c1ba82f3035e 0xdd417985350696)) (q (w 0x306189834b072e 0x9f4382873f0251 0x3b7c5b682490056 0x10bc1bd83f304ea) (w 0xdd40fd837302f6 0xc4c15d834b072e 0x30455c8a6c8057 0xdd40fd817b0056))))) (q (q (q (q (w 0xae189834b072e 0x248a060c4810bc1 0x68c0ea852f0ef2 0x1c143c782828253) (w 0x4a40eac4330e7e 0x8a40f783f9149a 0x7ec5ed83130056 0xae1a5839706ea)) (q (w 0x1d72094cbed1085 0xb4e5b482390452 0x197c50b81a303a9 0x358a0eac8790642) (w 0xfe40ea82f387d6 0x7ec5ed83890a1a 0xdcc144802b06ea 0x2e20eac3970696))) (q (q (w 0xc0443c4307870a 0xe2c07f82f31102 0xdd40f58bdb060e 0xac1cb834b06e6) (w 0x1642015c1d50512 0x3fc05c41d58abe 0x11b46598e4085e7 0xc1e2a5858a8603)) (q (w 0x2c62193c2790a91 0xe6420b8b7313ea 0xe160ec8448866f 0x67e1c2819f0891) (w 0x162a1c2c88d1081 0xfca20bc1cb0ada 0x10bc015817b0cea 0x220c1cb834b06e6)))) (q (q (q (w 0x15d443b44218762 0x21da215c6851aba 0x1a8a216c55f0ade 0x454096443d84a2) (w 0xe8c03181c712f6 0x11be6468876822b 0x45440481190759 0x109c2098a3510da)) (q (w 0x4661e2817b1a06 0x11bc521888114ce 0x57475986fd069a 0x24ac1df43c586be) (w 0x11be28985190a0e 0xeb21e2c3c51105 0x109c2098a35022a 0x11bc28385031872))) (q (q (w 0x2bec1a68d030a26 0x140c08c411582f6 0x220443f845f0a2a 0x2bec44181150af2) (w 0x574759834d03f6 0x4561e2865d06be 0x140c08cc53110f1 0x45608a88731abe)) (q (w 0x8f43ae850703bd 0x1b8208ac1150452 0xac44141df8cde 0x90a015c8470cea) (w 0x9240f5827f1c96 0x1a9c35d88831dbe 0x21f470d8a950c22 0x27c438481fb10de)))))) (q (q (q (q (q (w 0x23143d689671d4a 0x211c33487a31302 0x11ac50c82d283d7 0x10844358eb303d6) (w 0x211c32f802b1102 0xdcc1ba8cf710f2 0xd2c08b839717b6 0x192a015c48710ce)) (q (w 0x21f4291886f0cba 0x21da0f5c503090e 0x7ac4908ca90ad2 0x220a0f5c53310f2) (w 0x7aa169c86702f6 0x202416988290a6e 0x7ae43688810056 0x57a169cedf1105))) (q (q (w 0x179c53143c58b42 0x37dc52388788843 0x2024237c5370a66 0xae436802b03d6) (w 0xd2c1ca8c3906e9 0x2f6c08c41eb8a0e 0x21cc433834b072e 0x14e4404449b8056)) (q (w 0xae01588730936 0x126e43787cf001d 0x126c43e8e470e25 0xac440853910e6) (w 0x105c1f8446f88de 0xac1af88091d72 0x105e1fe846087e3 0x202405b852f07e1)))) (q (q (q (w 0x3d721f8c84708de 0x21ac337802b00d2 0x2a1429888728937 0xfc4440849b10fa) (w 0x211c2378809016e 0x11be13382d287e3 0xd4c015806902c5 0x211c2ca839d07e2)) (q (w 0xd0c01484c882c7 0xd8c67a8cb90682 0x11bc0b188828053 0x211c1ce83f106a6) (w 0x13a43ec8c9a82c7 0xe742f482670a1a 0xe741a982d288df 0x412169c84707e2))) (q (q (w 0x9d4517875d0536 0x11bc241839d06a6 0x146c1f8816310fa 0x211c169825f016e) (w 0x2d0c53a41059106 0x57c12e85030902 0x58e2d082231c1e 0x1954281815f11d9)) (q (w 0x338a0afc847020a 0xb8406f86c70682 0x1a431386330b9e 0x21bc3ae801b14d2) (w 0x164c0b1880906f6 0x269c3d087811c1e 0x41440186690f5a 0x1a442383f11106))))) (q (q (q (q (w 0x10541fb425d8056 0x1ecc0a48e2110ee 0x2e2c00483bf078e 0xd7c0af825d04bf) (w 0x58c21183530056 0x57e42383f11106 0x8d4588850704bd 0x220c211816302be)) (q (w 0xd4c423802b06be 0x57e082880907e2 0x22020b1c2ef04ad 0x21bc3e78043001e) (w 0x14dc0af887d0056 0x14cc43c85030a72 0x1742021c1051012 0x10ca082c5cd02c6))) (q (q (w 0x137a0afc2f105d2 0x2f040c580a705da 0x30045648cb1157e 0x259c4d38709179a) (w 0xdec3e786690f5a 0x10c436802b00d2 0x8d629a805282c7 0x1aec029853510b9)) (q (w 0x8346b3812101c2 0x2f9c4b68f170bc6 0x29c5e0818b134e 0x19a43d68967157e) (w 0x21b4015804300d2 0x18fa12bc7cf10de 0x1ea436782f10922 0xdec3e7825709be)))) (q (q (q (w 0x2f0455f80a70316 0x19a43d68c0112ce 0xac021886d00d2 0x11ac4f185c284bb) (w 0x58c43e825d10e6 0x1c24176827d03f6 0x137c178863b0bf2 0x62c1bd87cf04ae)) (q (w 0x259c5e08abf014e 0x1ea43678c010f5a 0x21b403480430cd2 0x291c08c42578056) (w 0x1baa08cc1b50ada 0x38441481190a6a 0x269c3e7834306ca 0xa041768abf0316))) (q (q (w 0x2f04600870904ae 0x10c33487ad12ce 0x466436802b00d2 0x172c2e2845f0925) (w 0x3784022863f0bf2 0x128412d81b5015e 0x1a7434f86f90d8a 0x21bc3e784870232)) (q (w 0x58c43e827706f6 0x1ea436787ab0de2 0xbb46068abf0316 0x7ec4b38bc10502) (w 0x300412b8283041a 0x1a433487ad0e12 0x116015804310da 0x6d40d689611051))))))) (q (q (q (q (q (q (w 0x19a43d68967157e 0x3534287411980d2 0x376c28a88810a96 0x1234414846b1c9a) (w 0x11443981190bc6 0x58c43e886f0f9e 0x62c3d18981134e 0x2f0414082ed157e)) (q (w 0x95c14181fb12ce 0x19a43d687091802 0xac021886d00d2 0x466613875e808b) (w 0x3034176820d008a 0x62c12b82810506 0x21bc3e78abf1782 0x1c244d389671802))) (q (q (w 0x1a402186690f5a 0x1272015c02b10da 0x25b450a81fb0a96 0x1e8c4c087ad134e) (w 0xae4d0802a8087 0x23142468cab0d4d 0x58e2fc8042808b 0x19bc0348e9112b6)) (q (w 0x9766dd804484af 0x272212fc0df0e1d 0x3aac4b6427586aa 0x99c2f383368537) (w 0xae015888285a7 0x110a170c197013d 0x19844d542e985ea 0xcde184828085eb)))) (q (q (q (w 0x9fa1a0c3471585 0x1a9a1a3c01d004a 0x21da1e3c66b0cda 0x2a1c2c585690aba) (w 0x269402386910bd6 0x14e44048535090e 0xfc6441853110f2 0x18b21fbc0e10a8d)) (q (w 0x10562d689170b2a 0x385a237c4e50b21 0x27c401444838b42 0x12463d687a3134e) (w 0x4564338115132d 0x10d2249cc6f19f5 0xac43483fb11b2 0x27a4233442d885a))) (q (q (w 0x15e41f888730a32 0x21a42168bad1052 0xe8c5b8442d8056 0x10b44758880886b) (w 0x10b6437802b10d2 0x19844ad860b1079 0x126e33783fb068a 0xac43487010859)) (q (w 0x1e8c6628510885b 0x188a24eca0b0b2a 0x12e42b185051286 0x396c2018460893f) (w 0x269c4b388191a16 0x128c6198e768947 0x3a1443e8ad90f5a 0x21a443787cf093e))))) (q (q (q (q (w 0x21ac52188290056 0xfc4439449f885a 0x10ae215849f07e3 0xb7224fcdfb0501) (w 0x1c944a682550802 0x189c35242558f02 0x1f3c4be882885bb 0xac434866110de)) (q (w 0x452215c42b1102 0x21a443787cf006e 0x10ac216886b0056 0x330208ac69507f2) (w 0x181c3d1895b13e2 0x454441442b8cd2 0x282c2fc8956822b 0x11ac6ed85150a1e))) (q (q (w 0xfc404d83f10be6 0x7ec08d83628137 0xac434833d0136 0x10ac6ff86808137) (w 0x19a43d189810c0e 0x198404d887d085b 0x23e204dc02b10d2 0x33ac09889f501de)) (q (w 0x7ec5a283a500ce 0x1c944d3880906c6 0x1c8c3d087ad01c6 0x21a419e86610cd2) (w 0x28e441483f10056 0x454436809b1102 0x386453888768057 0x26c440802b08d6)))) (q (q (q (w 0x23c516402b87e2 0x26e08a886d0d2a 0x5fe1d0806302fd 0x21b40bf85371011) (w 0x26c0158867022a 0x21b434a8a2d0836 0xae1f88883022a 0xcca045c2650115)) (q (w 0x13cc320409b8656 0xcae10a85b4822b 0x2372199c2650529 0x14c446e43f18a5a) (w 0x13264e283e71492 0x1d3226dc5f91659 0xb7422344e589de 0x139e29788dc85bb))) (q (q (w 0xf9c2bc84e9948e 0x142e53888da89fb 0x117c1958d1b0efd 0xf6c45d85790a32) (w 0x17e41f383ed1112 0x3c12195c4fd054e 0xa9c19588e11242 0x235c27e83e70af2)) (q (w 0xcae26489c507ce 0x141c28281f1163d 0x27a446d44c98caa 0xb3c32d44fd8c2e) (w 0x30fc34184fc8a1b 0x22dc485884a89fb 0x216c52488268a1f 0xe8c442452d90c6)))))) (q (q (q (q (q (w 0x178a287c80d0a1e 0x233a2a3c69f01f2 0x191a2cfc3cb07ca 0x375434445c58692) (w 0x112c20e89f48b97 0x307c1bc45cf888a 0x360c01545d59372 0x172c5fa83e51056)) (q (w 0x10bc53687ad134e 0x26dc53645d7907e 0x20fc37085e18f76 0x175e2eb88430cde) (w 0x1752302c3e50055 0x11122eac27713de 0x188e1f083a103ae 0x173c634841b1489))) (q (q (w 0x1d442f145cf874a 0x18f60d78c508c63 0xe22323c425077d 0x154c31e4663949a) (w 0x18246e7802a8c7b 0x1b04379468b8bf2 0x105431d46a580ea 0x1b8e27585908d83)) (q (w 0x111c1e5c3cb0055 0x1faa378c309062e 0xc62255c4ab04ce 0x28d434c4319839e) (w 0x1bf40ef88868dfb 0x26042e686270632 0x19a43d087a30f02 0x15b465488990b2a)))) (q (q (q (w 0x19744d28479113a 0x32a4325889883bf 0x20ac32e889d1116 0x224a0efc88f03be) (w 0x226c0ef855d0ad2 0x14e44478537134a 0x77e44f8533112a 0x325c4d284950b11)) (q (w 0x223c0ef83199bee 0x14dc2998539112a 0x117c2a58cb683bf 0x2b6224ac5150a26) (w 0x2cb45dc45cd8f42 0x183418d88c90872 0x259c68387a90d9e 0xc4c48346fd8f5a))) (q (q (w 0xc6c4de47019766 0x198444587d30e1f 0x75c22447139112 0x1cae3958a7c8e9b) (w 0x20e23a8c60d0c75 0x15c22b9c91b0ae6 0xaa2b8c5730ade 0x18ac31d422f845e)) (q (w 0x181c10084e1061e 0x15ce12887990c6a 0x1d763068d4b15d5 0x5c006801508b1) (w 0x141426c8b2a8ebf 0x353c6ed86590a0e 0x89e113802a8edb 0x15c2372c60d0dc9))))) (q (q (q (q (w 0x8f43b845618ac2 0x1dfe2af8e548eef 0x1e3e0eb85031261 0x15b47998c130ee5) (w 0x1bbc0dc4799823a 0x2c44241b98d92 0x1bbe32e8ade8d93 0x209206dc0db0a2d)) (q (w 0x293c40247a78a6e 0xf123d5c31b1bfa 0x141c53b84810fb2 0x179455343c58a06) (w 0x2ed440d47cf847a 0x176434847d98cbe 0x29ec412865d0fb2 0x202c32f881b0696))) (q (q (w 0x8e401545d980d2 0x17e430685c30fb3 0x157c2b785288fd3 0x1cc418281988fd7) (w 0x1fac34a86910b16 0x2ad420b4199904a 0xb4e169872a882f 0x20140d785d91de5)) (q (w 0x664556802b1db2 0x1fae0d78ef28e57 0x20123f9cd371d39 0xc844cc882502f6) (w 0x6642ec872b100e 0xc341ff87d08e57 0x19a450b8e2f0f5a 0x6bc3e18813100e)))) (q (q (q (w 0x272c51147d18332 0xc94230881f0d36 0x9dc41287c31026 0x269c4b6830b0056) (w 0x39c070878112ce 0x1eb41fc82e707fe 0x285c71787ef0f42 0x204c0d787d10cd2)) (q (w 0xcfc0cc85d90f86 0x205a173c72b1016 0x31c753872909b6 0xc6c185881f100e) (w 0x1f0c40982151336 0x1fbc4b6802503f6 0x1924284430b867e 0x117c06780cb0b5a))) (q (q (w 0x14a41028a711502 0xfbc52085f9103e 0xc2c0158d370386 0x6a44b680251a12) (w 0x259c4d389f10d9e 0x1e843d687a30f52 0x1f0c40986690fde 0x20142bc833f0332)) (q (w 0x9d428189448617 0x202c2ec82e70616 0x2e9226dc1990e56 0x3b4c2fc8505093a) (w 0x207c0a8802b0386 0x15e4185835509b6 0x202c2ec82e7100a 0xc442f141c38e56)))))))) (q (q (q (q (q (q (q (w 0xb9e68481a90f9a 0xc6c01581f508d1 0x6642ec81af142e 0x201224ec1c3101e) (w 0x203c412849d193a 0x7dc02c449d8386 0x1a643d98279100e 0x20142948f4d0a0a)) (q (w 0x7d43f98dd31cae 0xac1ec83c114b2 0x259c4d389f116fa 0x207c33487ad0f46) (w 0x203c2118353093a 0x2094395880b0386 0x209459f85d90332 0x70e3048baa80b3))) (q (q (w 0x2b220faca2b1335 0x1ae402986c515ca 0x7de18b8c8a80a7 0xaa13cc9e70055) (w 0x7cc139449d87d6 0x130c53483850606 0x19840b08e0083e7 0x1474332881a8607)) (q (w 0x1c943c089950ba6 0x94433086690f42 0xd0409c80ea870b 0xd3c6bb4139868e) (w 0xd061a08a808987 0x260412e4347868e 0x1eb43d189a704bb 0x50c5fd874e89b7)))) (q (q (q (w 0x15e63c085cc8287 0x235a34cc3e51d71 0x14e434c88dd0632 0xc6618c89228d33) (w 0x237a35cc7810cc9 0x18c2394c9430cb2 0x50c23e80f3061e 0x174c4ca859b007e)) (q (w 0x1e040788ca705ea 0x94431a86610e4a 0x2b643d087ad0e12 0xe1429983850a72) (w 0x50e6a7804681e7 0xaa1c2c503131a 0x2faa318c3e51326 0xf7c7478a5503f6))) (q (q (w 0x110402483368e57 0x1af424f412b8256 0x18fc23e84f50ea6 0x292441f4337991e) (w 0xcda27ac923126a 0x45c56c87a90d9e 0xc7c297825101e6 0x100c01f84010d56)) (q (w 0x14d4297847d0ea6 0xcde3308e82863f 0x19a43d68709063d 0x1aec2f1431f8cc2) (w 0xc7c0b085d28d7b 0x2e620b0c2510cc2 0xcdc0b0831f8af2 0xc7e19b831e82c3))))) (q (q (q (q (w 0xe8457b81f10a29 0x15e43f788948af3 0x248c46e890508d6 0x3240638e0102c2) (w 0x11f43a986dd1e2a 0x3cc08b85350ba6 0x14bc17a86510cc2 0x9442e68781132a)) (q (w 0x36940154161866e 0x1e0433281608dbb 0x22520b0c3370b9a 0x1af424f41338266) (w 0x18fc14080ab0912 0x173601f84010642 0x199623589211e49 0x9ec4b688890472))) (q (q (w 0x1eb44d38c0109c6 0x9aa271c6610cd2 0x18fc5fd860b0156 0x1eb438484e30c76) (w 0x198433487a90d9e 0x199460040ab91ae 0x2ac13f828103f6 0x238429880f711ae)) (q (w 0x329c181816111ba 0xfc17a859b0b26 0xcdc4ca81910b9a 0x1b3c3d087810ba6) (w 0x19a43d687090f52 0x3cc08b831f0cc2 0x15e474340ab84a2 0x11ac49085c3181e)))) (q (q (q (w 0x138e1d0874c84d7 0x138c09945cd9132 0x3dc6b385cd04d6 0xfe4181816101e6) (w 0x2ac17a8593194e 0xac184827f03f6 0x64419185e3062e 0xc3c18f8337132a)) (q (w 0xfc3d687090502 0x19a43d087810ba6 0xaca055c66104a2 0x25a410e41338ada) (w 0x2ac78a80010192 0xc3c2f186db0dea 0xa0418b832310f6 0x19444d3830304fe))) (q (q (w 0x64401f82f50b36 0x1e042e98337132a 0x19a43d687090f42 0x94408b831f0cc2) (w 0xc8c6e4400181e6 0x13dc350849e8157 0x18ec31f860b0912 0x147423e42b38156)) (q (w 0xacc18786ab0ea6 0x45c0b087ad0e12 0x2ac2e9803f01e6 0x26540c887a90d9e) (w 0x198433487a10f02 0x122c18f833704a2 0x1e843c085d30002 0x612886610cd2)))))) (q (q (q (q (q (w 0x249c46e8dd913c9 0x2d5418f448b8056 0x3cc0b081d70612 0x22744a98ad889c7) (w 0x138c1f283dd0b3e 0x13de18b802b0002 0x23944708619187d 0xc5c13d802b09ee)) (q (w 0x9ee18180010642 0x13de33086b111e5 0x122424f86a10989 0x1b3c2e980ab0c7e) (w 0x2b643d087a90f02 0x45c128866104f6 0x2ae27b816101e6 0x239447083eb15f5))) (q (q (w 0x243213dc88911ae 0x138c2e683e504d6 0x3dc2f18d6704f6 0x26542c9803f0322) (w 0x1e0465382f50ba6 0xcdc07986610f42 0x9fc0fd831f07f2 0xac18783230612)) (q (w 0xc5c190848b0a62 0x13dc12880ab0502 0x19a40b080010606 0x1db42e140018cc2) (w 0x11ac1b181fb007f 0xe8415240ab81f6 0x107419a819e81e7 0x13f475c4161813a)))) (q (q (q (w 0x2b6435c87a08323 0x239a000c001066e 0x2a6c54e419f87f6 0x9ae3d083450e4a) (w 0x15cc49b8ca911e1 0x3d607a89290ada 0x32ac31a8dbb1855 0x209407a8845118a)) (q (w 0x1eb4384800104d6 0x1b3c3d1898113e2 0x9441c084050f52 0xd143928a9d080e) (w 0xdec33787a117ee 0x7fc1a040f58cc2 0x269c4c2896d041a 0x1e8439287b70f5a))) (q (q (w 0x1b2135c34506f6 0x4b424b80bd005a 0x1b62b685910a32 0x75c03689471055) (w 0x20c40e5806c817b 0x3bc13b826b017a 0xd143d087250702 0x147c3cd406d822e)) (q (w 0xc0f38f150ba2 0x2fec36c86f7043a 0x11439c86f304fa 0x32ac1c18dbb0c6e) (w 0x1b446286e10cf6 0x19bc5fb80f5022e 0x1c244d387810002 0xaac3d189810f5a))))) (q (q (q (q (w 0x1c943db82510702 0xd14330837b0f42 0x183c09d83b8808b 0xd144ba406d857e) (w 0x24f4311889e817b 0x2a741fc80bd033e 0x1141a287a10e4a 0x24f43188e1081eb)) (q (w 0x8761fc83450d2e 0x874472819111c1 0x189c07a896d041e 0xaac3d689a70002) (w 0xd143d08725153a 0x28e442240f5808a 0x67a0c8c697127a 0x227a10ec3f90d2a))) (q (q (w 0x209449e8349139e 0x3d410e81910d2e 0x269c0008627008a 0x1c9454e83f90f5a) (w 0x1e9c000c3450f42 0x11542e840f5817a 0x1cac44f419188a2 0x1c242ce826b108a)) (q (w 0x64400083f90f5a 0x45c33082510f02 0x1c9454e819f01ea 0x23f210ec3450f42) (w 0x87449e80011492 0xc5409c84d28003 0x145c13e81e90a96 0xde469481a303f6)))) (q (q (q (w 0x19641a7802b0256 0x2b741f0873518d6 0x1edc202889f0742 0xe0407783f906f6) (w 0x67c08b87810322 0x9443928345153a 0xac15a89368257 0x4ac4b68207041e)) (q (w 0x87449e8001108a 0x1c2437489a7033e 0xd143928a9d0f5a 0x2f407a86610f42) (w 0x2894635879c8003 0x2f61d083dd17ca 0x27b42bc847508ad 0x202a07ac3a118d6))) (q (q (w 0x3ec01f412b83be 0x3ee11c803f88d6 0x4e633080010cd1 0x2e3408082291a51) (w 0x14540eb83a1128e 0x4cc01541918a06 0x228c05b884e8267 0x4fe09f802a833f)) (q (w 0xaa0f4c4570a29 0x14d4489421d85aa 0x324211cc52f115e 0x22ca135c7a313e2) (w 0x22a4505826b1a9e 0x14bc45785030a6a 0x364445b426b8472 0x22bc281851304d6))))))) (q (q (q (q (q (q (w 0x3644523426b8a5e 0x19a213dc52f115e 0x387a13fc06905f2 0x20b471f85651d6e) (w 0x94c45287d704fe 0x19a43d689a7116e 0xa9603480811166 0xafe71f85651d6d)) (q (w 0xe1c6ca88c507ed 0x86445082bf105a 0xa9476d8a15040a 0x94c45287d70a96) (w 0x19a43d18981116e 0x1a442580811166 0x81410c83f6854b 0x3b6c6ca8681118a))) (q (q (w 0x2604129855304fe 0x9fe03486690f46 0x348c45080b31d6d 0x9fc4168e3f18de) (w 0x1e8c4d38981054a 0x19a401587a10f5a 0x22dc04088b304a6 0x1a4135884b04f6)) (q (w 0x14d44548537101a 0x324c11c88a50fae 0x14d445788a90a06 0x1b5c07440b38a5e) (w 0xa5c03380988473 0x26c6f94099852a 0x9ae157802a8137 0xe9404e81c118bd)))) (q (q (q (w 0x8cc1a68374813b 0x9fe455866884f7 0xbea152c42314f9 0xf2417442af881a) (w 0xafe2068ced1462 0xaa16ac3dd0055 0xf5c01542f587d2 0xc0e1f1802a85f7)) (q (w 0xaa187c3310055 0xcbc015422b8456 0x8ee11d802a862b 0xaa11bc2370055) (w 0x87c0154225844a 0x8b6116802a843f 0xaa18fc3d10055 0x1864015432f87b2))) (q (q (w 0xcde15d83f48663 0xaa1a0c2bb07e5 0xb5c01542df85be 0xd2630e802a85af) (w 0xaa1c3c61b0055 0x1fc015407b80f6 0x90e15d824280ff 0xaa196c32d0055)) (q (w 0xac401543d187de 0x1f603e802a8563 0x1892168c2d10055 0xca401543d78576) (w 0xab6156802a8653 0xaa03bc0770055 0x289c015407980f2 0xf76373802a87b3))))) (q (q (q (q (w 0xaa1f1cb070055 0x2e6c01543e59676 0xfae570802a87d3 0xaa1f7cb970055) (w 0xaec60042cd859a 0xfd63ad802a87e7 0xaa1fbcb830055 0x356c015440794b2)) (q (w 0x11566d3802a88a3 0xaa244cad30055 0x2c5c015448b96f2 0x47608e802a892f) (w 0xaa24fcdcb0055 0x24cc01544d393b6 0x13de410802a89c7 0xaa27ece250055))) (q (q (w 0x288c015451d9ae2 0x15ce6e9802a8a3f 0xaa2c7c58f0055 0x11a401545919b0e) (w 0x166e15d8c1688d3 0xaa2cfcb1b0055 0x3b9c01545cd9afa 0x183e75e802a8ba7)) (q (w 0xaa23bc2bb08ed 0x35a40154619944a 0x1876607802a8c37 0x337215ec2bd0055) (w 0x3bfc01546238576 0x18c615d897a8c4b 0xaa31ace490055 0x1f9401546659b9a)))) (q (q (q (w 0x1a863ff802a8d2f 0x8fa1c6c38d0055 0xbfc015423f8576 0xbf617e802a85ff) (w 0xaa151c2a30055 0x34e401546ab9a92 0x135e26b802a8d73 0xaa35ecbe50055)) (q (w 0x332c01540418082 0x1b6e50d802a8daf 0xaa19ac2bb0669 0x304c01541098212) (w 0x17e02f802a8dcf 0xaa37bce670055 0x1cd401542b5856a 0x1cd64ef802a8e57))) (q (q (w 0xaa3a6ce570055 0x3a5c01540338066 0x2d605a802a8e9f 0xaa3a3c2bb0e8d) (w 0x1e64015475b9d0e 0x1a6634c802a8f33 0x582079c0f30055 0x2f401541618576)) (q (w 0xae07d802a817b 0x3ae207dc6311969 0x8dc53b42bb893a 0x1f462b48e548c63) (w 0x39523f2c3211dc5 0x1fce41f85650aee 0x2c8a3ffca770cb5 0xdda404c015001a)))))) (q (q (q (q (q (w 0x29da318c6190c62 0x208618f86b90d56 0x20a611b822514ed 0x384241ac237173d) (w 0x18c428b4841893a 0x181c65b48478f8a 0x26e435e877290bb 0xcc42e148618c32)) (q (w 0x116c0f448678fb2 0x25940fd819488b7 0xcac24f486983d6 0x202600b88088657) (w 0xf1a435c0b7115d 0x15c23e4c7c91ada 0xd4424445718abe 0x1bdc32b848890db))) (q (q (w 0x1b7611386dc90df 0x21ce10586131549 0x145243bc49d06e5 0xd4c20448799052) (w 0x181c3be43e587ca 0x1ecc16783c08813 0x175c5b2882e8efb 0x21ee1a389688baf)) (q (w 0x1b1243ec30d1809 0x100c3aa487f97ce 0x15c633a85709103 0x28bc04183150529) (w 0x2112041c267073a 0x16c09a42a5854a 0x3ce0eb80f2862b 0xf5a152c34d0549)))) (q (q (q (w 0x170451484d589aa 0x8cc2f48883890a 0x126c133882c911b 0xc7c168882f0be2) (w 0x20cc3e38675111a 0x17a451485d51062 0x25e453642d18466 0x20bc091882d1ba2)) (q (w 0x210c09487670636 0x20c42ea823305a2 0x335c3bd88688247 0x20b41a58a7d07f2) (w 0x182418d882f0a42 0x1754421812907aa 0xb46091883f1062 0xc6c15288b11059))) (q (q (w 0x20c441987c70682 0xa9616886750baa 0xc7c41785e112b9 0x20fc1688607054a) (w 0x1c02091c5d50246 0x210c152c7ad12ce 0x29b441987c707aa 0x347413e42d19b26)) (q (w 0xfe41a583890492 0x259c4a08bb3105a 0xc4c53687ad0e12 0x209c41882d1105e) (w 0x330c3aa41238246 0x132428942d199a2 0x17e42a586e1107e 0x20bc337895d0cfa))))) (q (q (q (q (w 0x48c39a8129063e 0x48e53687a31302 0x12a42fa84650829 0x1314533862d107e) (w 0xce4028804b106e 0x1d2437d878d0ec2 0x1fec3fa80910d86 0xe5c4028cdf184e)) (q (w 0x10cc5f3882d07fe 0x259c3e38abf1ba2 0x1e8c4f887ad0e12 0xc8453687a90d9e) (w 0x1e8c4f886c08123 0x20ba20ac7a90d9e 0x12a641881230122 0x1316254831f0f3d))) (q (q (w 0x331c04285a912a9 0x16a630386410402 0x31c262848b107e 0x18640fd87750506) (w 0x12a418f86b907c6 0x1eb438487c70642 0x1ea436787a313e2 0x20da254c83114da)) (q (w 0x140c2f784c58a72 0x38141bf883b01de 0x1d3c41783fb068a 0xe54402882d0cc2) (w 0x1c9425488270746 0x20c40918a6d0f42 0x20b41ca88268953 0x1eb44b389410122)))) (q (q (q (w 0x1f1c4cf409194da 0x29b43d689671066 0x7b46c745d58636 0x4c2d1834f06ee) (w 0x20bc2ea884307aa 0x20c409184a90122 0x80427285b483db 0x2a40108ba9186a)) (q (w 0x39fc3048bd30386 0x27c400d823d107e 0x9f43d486cf0f46 0x29b43d6870903f6) (w 0x29dc218401b8636 0x6e413801b0486 0x8cc53b8bdd107d 0xddc0fd801b0462))) (q (q (w 0x210c1ea81ed069a 0x12a4048882f0baa 0x29b43d189f11062 0x2e3c088401b8246) (w 0x1f82048ce2b1ade 0x20fc0fd85f30902 0x2444168db515d6 0x259c49f83f9134e)) (q (w 0x6c4158a6d0f5a 0x140c17b40919062 0x4c34b83590122 0x2012009c84504c2) (w 0xecc41680b70a72 0x1f1c28d8421106e 0x14c441b40919066 0x48e048883b0223))))))))) (q (q (q (q (q (q (q (q (w 0x20b46a985331009 0x24441d81230766 0x4c417896d03f6 0x1eb44d388330f8e) (w 0x20c400d882b14da 0x24628288388027 0xecc41683550c5e 0x266c1fa88330f8e)) (q (w 0x1eb44d38bcd107e 0x13f417b412394da 0x27c4763884283db 0x7b453687a31302) (w 0x48c4178227107e 0x209c418801b1056 0x2a020f6c1fb0026 0x7600e83430242))) (q (q (w 0x7b46a889930da2 0x20cc3e381fb0506 0x1eb438489a712ce 0x78400d882b14da) (w 0x20c400988270642 0x1b4400e82828243 0x761038d511326 0x17cc41b805110f5)) (q (w 0xa0413e882d0f82 0xac40fc824904da 0xd641908121003a 0x4c4138123105e) (w 0x20cc3e381e10b46 0x259c3d0872500d2 0x29b43d68709134e 0x4e418801b1056)))) (q (q (q (w 0x2f0455f8b2d1eb1 0x1dd437b85f90642 0x20cc3e38a81018e 0x1ea436787ad12ce) (w 0x1f0410681ff14da 0x13c19c401d84ee 0x1a740db86f9010e 0xd0c37687650316)) (q (w 0xd945c286af0c9a 0x210c5e08cab12d2 0x269c4b388330f8e 0x1e8c4c087ad0e12) (w 0x20c400d882b14da 0x744c2882f0b22 0x4c53687ad134e 0x20dc242820d03fe))) (q (q (w 0x9dc3e083210be6 0x20c40fd801b1056 0x1f042f988370a72 0x7ec00d882b04ee) (w 0x2574286882e803b 0x17e4421883914ee 0xe3428f8a7909c6 0x1e8c4c084850bd2)) (q (w 0x2442027c01314da 0x19b426385570a6a 0x1b84466842b0d02 0x260403488330c0e) (w 0x1e7a090ca6d0f46 0x484091c843065e 0x358417141b78432 0x20c18580df17d2))))) (q (q (q (q (w 0x210c091882f108a 0x1a441987c70242 0x29b43d689a712ce 0x20fc10c882703f6) (w 0x20c400d882b009e 0x7441381fb0026 0x486090883e8107 0x7441381fb009e)) (q (w 0x1eb44d38969004a 0x78600d882b14da 0x78409183b3105d 0x6c41588330f8e) (w 0x20e041882d1062 0x20ba0f0c32f0b95 0x20cc3e383b3036e 0x209c28f883f1062))) (q (q (w 0x6de00d882b003a 0x11cc0aa8b011071 0x7b66fb8511171e 0x20141ce83f702c9) (w 0x7b41738cf301be 0xd5c4178775108a 0x6dc416826706a6 0x20cc3e3851f107e)) (q (w 0x29b43d689a712ce 0x4c418801b1056 0x20c32c801d104e 0x13c012812082cb) (w 0xcec0b2884306ca 0x29b43d689a70106 0x209c0fd801b1056 0x1bdc53b401d803a)))) (q (q (q (w 0x193433d85f90cb6 0x164442183630676 0x4c3d18981090a 0x269c00e896d105e) (w 0x6c4158a6d0f5a 0x20ac00e8c2c809f 0x48c027883f0036 0x269c00e896d105e)) (q (w 0x6c4158a6d0f5a 0x19345e487a2803b 0x29b43d689a706c6 0x10c428288de809f) (w 0x13c42183630676 0x20ac53687ad134e 0x13c5be883e809f 0x1e8c4f887ad134e))) (q (q (w 0x178a027c82b14da 0x18ec0c580af05e2 0xc6c49f86af0c82 0x29e43ba80c70d3e) (w 0x2acc2f484850bf2 0x80c10a8827107e 0x13c0fd82070426 0x259c3678013003a)) (q (w 0x20ac53687ad0f52 0x20c441987c70036 0x14ec5de81d48027 0x20e4315862909d6) (w 0x17e430b863b0c82 0x20da00dc8330f8e 0x137a00ec0810a6a 0x744138ad71336)))))) (q (q (q (q (q (w 0x4c4d387c70c56 0x24fc18d86af0316 0x1eb44b38d090f56 0x1aba00ec83114da) (w 0x13e418831b0b0e 0x1b3c027801d0c7d 0x20c418d8a6d0f52 0x62c421801b054e)) (q (w 0x24fc35789bd0346 0x197441987c70636 0x1b3c3d689670026 0x6e4188a6d0f52) (w 0x763758c250bc5 0x2694027c5311075 0x2484041c837008e 0x4860098e191072))) (q (q (w 0x1f1c091c65d0e1d 0x48442180131066 0x14dc40241219062 0x8a411e87750b8e) (w 0x4c00d882b0242 0x35ec58e880482cb 0x4844e0882702ca 0x20c453687ad12ce)) (q (w 0x20ba0b2c01b1056 0x14dc09041b79282 0xf5409188428243 0x9f41a681fb06ee) (w 0xc4c1558251105e 0x1c9400988330f8e 0x29b43d687090f42 0x20b4418801b1056)))) (q (q (q (w 0x9ec0db41d582ca 0x20140ea88270746 0x259c0b2882d0242 0x6c4158a6d0f5a) (w 0x195c37b401b9062 0x1474198886d0eea 0x126c421812907b2 0x122c4e0882f105a)) (q (w 0x6c41888330f8e 0x210c6eb84688243 0xa8c03d82de82cb 0x54c0a7809f002a) (w 0xd6c1df83c104d6 0x1bdc32b8aee80f7 0x8bc009807b0eea 0x1df203dc01b080e))) (q (q (w 0x152c282851708ea 0x17e41c386811072 0x21141fc840700f6 0x260400d8165006e) (w 0xecc4178a6d0f46 0x20c4090882b1066 0x140c027407b8f8e 0x3a9c0a7c8370a26)) (q (w 0x3a20a9c01b045e 0x1bd40d8821b0006 0xf1c3aa86af0da6 0x1a04336860b0a86) (w 0x32ac0a9854b0cfa 0x2ca44218403004a 0x1ec19780370fde 0x1f1c12a83b3105e))))) (q (q (q (q (w 0x20c42d380131066 0x26043d082770036 0x20ac19e8a6d0f46 0x14ac41d40038242) (w 0x31c34d81e30e16 0x9d432d87750b26 0x20dc2d388330f8e 0x24423a8baf008e)) (q (w 0x210a03dc27708e2 0x8bc31a85c31346 0x1e8c4c0801b13c6 0x11ac03d409194da) (w 0x26144b680250122 0x484415801b0026 0x1eb44d387a10f02 0x1ee001882d14da))) (q (q (w 0x1843ba807701b9 0xd4c1f4828d145e 0x201475384c48123 0x1ec41788450122) (w 0xc416801b045e 0x1ee00d81648007 0x8341a38c2709c1 0xdc21e840103fe)) (q (w 0x19744b48aeb04a2 0x209c6db8a6c8123 0x1bca06ec8310006 0x172443884531d9a) (w 0x1ccc39b820d0c16 0x378431f8c0d0502 0x2bc053840b1186 0x1c244b380871a12)))) (q (q (q (w 0x62c4c08cab0642 0xacc2c2867c810f 0xbb4127887d0c92 0x137c59b80ad05e2) (w 0x2604384865d010e 0x259c55f818b0642 0x45c1d781f2810f 0x1e043d1883b010e)) (q (w 0x20b41af87a90d9e 0x259c4d387090122 0x29b43d087250f5a 0x20cc4188013104e) (w 0x2692043c3b10f8e 0x211404385030286 0x4c001807b01ba 0x21e083838480f7))) (q (q (w 0x7fc5f38be90231 0x442053c96d041a 0x2014043883b007e 0x20bc4b681fb014e) (w 0x1f1c048882d00f6 0x1e8439280131066 0x1eb438489a712ce 0x20c4001882714da)) (q (w 0x19f42a58a3a807f 0x29b43d189810cde 0x20b41a583770252 0x209c245882f0272) (w 0x20ac3ec80130006 0x16fa03dc01b007e 0x17e403d85c30b4a 0xd2c1bb812912ba))))))) (q (q (q (q (q (q (w 0x122c4178139105a 0x260401f882b0fb2 0xc4138a6d0f46 0x2722001c01b0026) (w 0x3b943f7401b869e 0x1e8c4c08003107e 0x784417403f94da 0x20c441987c70766)) (q (w 0xc042c6407b9086 0x2dc467581dd057a 0xe7405b847b00ce 0x31c06f8479100a) (w 0x81437d869f020a 0x25b41738827004a 0x1f1c4178bcd1e2e 0x4c2ca865d1066))) (q (q (w 0x1e843c08003107e 0x29b43d689a712ce 0x20c4415807b105a 0x20e203dc84303c2) (w 0x17e41a485ad1c4e 0x1654421807b054e 0x27c4001883f0026 0x283203dca6d0f46)) (q (w 0x14f432983611bd2 0x1974336867d0a96 0xc41f80130b2a 0xfc53687a31302) (w 0xc303883e807f 0x131c2ab408780f6 0xfc04385ad0d02 0x27c400985951066)))) (q (q (q (w 0x1e8c4c0807b119a 0xc41f882b14da 0x16546f485ac807f 0x29b43d189f10026) (w 0xa2043c003107e 0x21c33b8535096a 0x1eb44d387a10a96 0x20fc4c087c913e2)) (q (w 0x20cc53687a30006 0x1ec01f8af10f8e 0x20ac53687a31302 0x1e7a01fc003107e) (w 0x1ee01f867517da 0x25740fd83e3105d 0xc41f801312ee 0x210c53687a31302))) (q (q (w 0x20fc303803f00f6 0xfe03d88430006 0x16b203dc5051041 0x156c4f8876b0bba) (w 0x25dc09187a3042e 0x20cc3e3860914da 0x20fc00985951062 0x14bc253803f0006)) (q (w 0x196a048c83b0a62 0xcec04885031476 0x152c2ca865d0f36 0x20fc009853d0a7e) (w 0x1e8453640918006 0x182441f40918122 0x1562053c03f0006 0x24443a5876b19c2))))) (q (q (q (q (w 0x13a056c4c708ca 0x4422f80ad192e 0x1e8c4f889810b5a 0x4c2ca883314da) (w 0x152c01f8003107e 0x2bda008c091014e 0x375c04340138746 0x29b43d18981147a)) (q (w 0xc41f803f0022 0x25c0bf4003814e 0xfe28381f08023 0x21e2358a190af1) (w 0x14bc41b8e471075 0xe0c52940918a6a 0x11c429d8838814f 0x17cc0a740ad8aae))) (q (q (w 0x25b450a81fb0a96 0x1e8c4c087ad134e 0x1fa2057c82f14da 0x19ec2658cab015a) (w 0x1e8c4c088330cfa 0x20bc337848514da 0xc4f580af1056 0xcda056c8450122)) (q (w 0xc422867513d6 0x20bc0b1895c815f 0x260400180af0796 0x2be4158a6d0f46) (w 0x2b4057846b0105 0x20c05382d48107 0x1e8c4c08003085e 0x2d94001408394da)))) (q (q (q (w 0x2574057c82f014f 0x29b43d189810c1a 0x209c02280ae81bb 0x20b4056809114da) (w 0x150455882d6808b 0x19ec26585570bf2 0x20bc33783450cfa 0x114117832d014e)) (q (w 0x1cb40018833105a 0x37404180910f42 0x29b43d189811956 0x182c7588556808b) (w 0x32ac12b895d142a 0x308c41580af0107 0x26040018833008a 0x3740488a6d0f46))) (q (q (w 0x210c13c8002808b 0x1143cf4091808a 0x20dc058804e815b 0x7ec4cd88271d4e) (w 0x1eb44d3833f06c6 0x29b4053882f0122 0x10bc0568bf51056 0x13e02288430006)) (q (w 0x17e431c8bd11089 0x13c27887a90d9e 0x266c4138ea7106e 0xcfc1b181fb0122) (w 0x2fd441580a7105e 0x1144218003085e 0x29b43d689a7015a 0x1144218dd50d0a)))))) (q (q (q (q (q (w 0x2122001c0030bae 0x11621783a5139a 0x96a027cbcd00a9 0x30d430182010dfe) (w 0x1e8c38489f106de 0x246304820b0f5a 0x25dc3c9863b1232 0x82c3048317173a)) (q (w 0x2b60108864814f 0x2be07e82931172 0x117c2a58ca30b61 0x7ec41488790a26) (w 0x200424d88d107c6 0x1e8c4c089f111fe 0x3f414988b915b2 0x374420893c81bb))) (q (q (w 0x16a414140af815e 0x1ae459181fb018e 0xc4688455132e 0x260436789b112ba) (w 0x1ea44b3870913e2 0x246430387ad0f46 0xc844008841127a 0x2bc41280fd10ca)) (q (w 0x2bc01080a6815f 0x1d32057c0fd10ca 0x2bc49b40e98ade 0x23443378d42815f) (w 0x24643d189810066 0x46632580028223 0x121c47f86610222 0x331a088c54b127a)))) (q (q (q (w 0x1b6c42381fb08be 0xb543b88c6b06a2 0x24f448c87a313e2 0x10445c811101fa) (w 0x23fc22a81188243 0x11b44234119890e 0x24f416a81190242 0x10445c81111596)) (q (w 0x4660e880028223 0x48616a83a10e55 0x239c08882d51c21 0x2abc05d812e8223) (w 0x29c07e80ac8177 0x2bc08880fd10ca 0x44647a80ad926e 0x24dc0888f2b0241))) (q (q (w 0x219449e89190f46 0x3cac06e411181fa 0x3f443289190f46 0x23441a6831f0c1e) (w 0x23fc400837b0936 0x24dc08888e71e56 0x219449e89190f46 0x2b447840dd81fa)) (q (w 0xa4c06e88b8815b 0x44447380ad104a 0x6ac00140ad81fa 0x239c1f08e1081bb) (w 0x24a2056c0ad015e 0x26e473c40af9952 0x14c44874111815a 0x291c6ed810a8253))))) (q (q (q (q (w 0x2b42bd80ad1bee 0x4e62bd80ac8217 0x50e29c8943121d 0x15b40c1802f14ee) (w 0x2b41ef81d10986 0xbe41280030272 0xeb430a8def06e1 0x259c05688ff11ce)) (q (w 0x3f443289190f5a 0x2b2c45c810b127a 0xa942e6402f805e 0x20040178cff11ce) (w 0x24f448c80ad11fe 0xc07e88650216 0xa4c67f88e6805f 0x53e017800301fa))) (q (q (w 0x1b4418981fb1185 0x344468848b132e 0x1eb44b380ad11fe 0x4e4085893d1232) (w 0x22e4001802f022e 0x53e07e8865029e 0x239c1ef83a105b5 0x2b4001802f029e)) (q (w 0x1e8c4c08382805f 0x2344085893d1232 0x4841d081110792 0x27b44dc87768223) (w 0xe0c46883c91512 0x260405683930082 0x42c49e89190f46 0x3c4128824c8243)))) (q (q (q (w 0x18ec39c82090f0e 0x36ec65588c509fe 0x50a078c60d062e 0x4e41a6807b123a) (w 0x1ea43678acb01e2 0x48445c87a10e4a 0x26040178111104a 0x24643d687090f46)) (q (w 0x2194056810b127a 0x3c640088ff01fa 0x23440008a6711e9 0x44448c80ad01e2) (w 0x48445c80fd10ca 0x239c4fc89188003 0xbc085893d0002 0xa4c4d88824815b))) (q (q (w 0x447380ad1172 0x24643d68967005e 0x2462000c0fd10ca 0x227c47f880109b6) (w 0x9e449e402f8002 0x3a46a340ad805e 0xd4c234832f16b6 0x2f9c17688d11b46)) (q (w 0x2f0455f83f90942 0x123438489671e9a 0x1eb44d388ff1002 0x444f80690cd2) (w 0x2a32078c02f127a 0xe3c14885f901fe 0x2094150839b0586 0x9241e7840d1ea2)))))))) (q (q (q (q (q (q (w 0x368c46880e30676 0xc5c1038d511326 0x269c0ae80ad1336 0x19a43d687090e2e) (w 0x24f4000889f00d2 0x3c447340ad805e 0x1a2c65c40ad815a 0x2b449b820f009e)) (q (w 0x269c45c802f127a 0x19a43d189f10f5a 0xbe000889f00d2 0x2b9a056c95104b9) (w 0xc0c17f40f189e2 0xa6c3b2808281fb 0xcc49b88d10cde 0x20045b18f111956))) (q (q (w 0x269c3d1898111fe 0x444f89190f5a 0x2d8c07e40338006 0xc01988250736) (w 0xa019c001113e 0x239c019893d0656 0x25b2019c8b9005e 0x393409440839456)) (q (w 0x292449480a7126e 0x24f2053c02f0006 0x29c000889f16c6 0x3f624f8258814f) (w 0x42e0018001113e 0x42a029c69d00a5 0xd2085c0a7005e 0x1e411d805708ea)))) (q (q (q (w 0x359c0c585e28223 0x25b45f38a171782 0x200406384f711a2 0x269c4b3832111fe) (w 0x227c03486690f5a 0x224437541218002 0x2f0449e818b1956 0x15145f383d1142e)) (q (w 0x4843b8811d11a2 0x2540e380790222 0x23fc40080a1012e 0x259c19081170006) (w 0x19a43d189810f5a 0x256000889f00d2 0x25e13482ad16fd 0x92414080490259))) (q (q (w 0x25c04f81030722 0x2f041fc80950e12 0x25b40fd89670642 0x1a433487ad134e) (w 0x2a0204ac001113e 0x7fc04a8771018e 0x20044b68f17041a 0x177c4d3811711fe)) (q (w 0x227c03486690f5a 0x4743d240958002 0xfe404a88d105f6 0x1eb44b380031782) (w 0x444f80690cd2 0x8ec13b8108812b 0x17e423a8042812f 0x2604000889f12ba))))) (q (q (q (q (w 0x25404b88d10f46 0x285c0d184d3127a 0x227c21780690cd2 0x24dc00183210002) (w 0xbc45c80a70216 0x35ac04440438066 0x25444c08ead1956 0x2261908cdf0e7a)) (q (w 0x2560018af91c89 0xc04a80fd126d 0x202204ac001113e 0x16cc1ed86170482) (w 0x234403481f4812f 0x25e000889f012e 0x29e19f866f0dc9 0xb1c34084cd0aad))) (q (q (w 0x19b433587150f76 0xd8c372871f12be 0xbac00e40fd8c1a 0x1b446138a4b034e) (w 0x259c4d38717127e 0x3f4326867b0f7e 0x25c49e860d0112 0x254103810b126e)) (q (w 0xcc02188250642 0x23fc400802f0006 0x240200ec001113e 0x2a1c09a812f00c2) (w 0x33428d828e805f 0x22e409480cc8067 0x2a14021c01d10ca 0x25e2b68002812b)))) (q (q (q (w 0x219402180331171 0x72c5b84033803a 0xcc49b84a50006 0x219445c839d0086) (w 0x444f893d003a 0x23fc400800e8067 0x29da021c001113e 0x345c4a186551546)) (q (w 0x10c49b85ed0ada 0x24f40198825090e 0x1ab2066c01d10ca 0x3a9c0fd822f0636) (w 0x10c49b8001113e 0x3f60018825090e 0x11ac33d858306d1 0x1e8c32689a71302))) (q (q (w 0xb4c50587ef0f5a 0x38c07e88e70732 0x24dc2f680cd0006 0x219445c84870086) (w 0x2094000889f127a 0xcc47a801d0066 0x11fc2ca81048067 0x23d4494847d134a)) (q (w 0x1d4c37c85390a66 0x200406f86a90d3a 0x81408b806911fe 0x3a443d087810432) (w 0x24dc000889f003a 0x37dc2b988d08087 0x32e45be833f0bf2 0x3a443d189f106c6)))))) (w 0x336000889f0066 0x3f6000889f042a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2080949),(1,1277980),(2,13959954528),(3,106115154387097),(5,824257699197952052),(6,14631403653),(7,37782658429555511650361350),(8,905329640121507985),(9,882805044109672601),(10,14631403667),(11,14631403683),(12,933444572279579254040194949126),(13,125908175724707),(14,17046093865),(16,55529028558889),(20,107605761594954549972729862),(21,125907571744812),(23,6789226073525778063456),(24,1338799979950018800216235059494916),(25,139654888947766),(27,2435262985793991778310),(28,162738995732487),(31,125908242833573),(32,106115154485292),(33,11364338389058385649689),(34,869296443176157224),(35,13423403111),(39,11364032074464669016093),(41,221502722672775320883212705388742015845108930540781572),(42,837725059920863261),(44,139100503080984),(47,905316444371197996),(52,974901),(53,900803498022609028),(54,28683330126456805725017394605098031748934277316612),(55,10478746006902391676948),(59,79724056453164),(60,86321394720812),(61,950362337860534316),(62,86321126219820),(63,112710479093804),(64,1031434826929086567),(65,64875145895972),(66,68726255484964),(67,1031434828539928729),(68,309514328707733704327517380614),(69,574464933872088024874136838246),(70,1031423831812808851),(71,110513871790176),(72,113945354135285854189756457),(73,828757999216558167),(74,76775238978566362378272822),(75,14831845404),(76,564556274995850791849297125479),(77,1139516821147558041),(78,968380034099437721),(79,11678236816),(81,106115154485412),(82,14020912673430140526628),(83,562982392571469860),(84,531480287809740841),(85,1387234592800809010),(86,126035128678110234067312646),(87,1144040214199083094),(88,16980303968),(89,100062068129845),(90,55617339998826774261727276),(91,100616656592982),(92,100617461899414),(93,7121289990347641004128),(94,9298028307393767505964),(96,8781668110262699606118),(102,11364338319242215997476),(104,13909408017818669506615),(105,124824616366432827151122451),(109,120959433662611),(110,85766269313049),(111,169328347652115),(116,1139523418283835436),(120,4612122918173677035561),(121,9408708771836024586284),(122,1031430430157873305),(125,8412544059460069515309),(126,11364338319242215997485),(134,100616656592993),(135,7748533332050703696041),(137,963870386419859607),(138,1657384041399582737),(140,106113677393948),(141,2531381),(142,102815277228076),(143,138552827412505),(145,4612149925477253226502),(149,12080840756),(153,102814874075180),(157,2150123604822501335320604474130436),(158,10738204753),(159,869297544768987180),(160,30529029805961730265759748),(168,120953057484845),(175,175929310060591),(176,77076142272399762858442797),(180,6789194545579271716903),(181,85838345315541998721253396),(183,139103523274797),(186,1720389),(189,140200014946461),(195,96725650673923516201844767),(196,532372554352735994291076358247),(198,94905178111042243969409047),(200,8449577165793879335008),(201,1044956623343788168),(202,100617462030500),(204,139098422247448),(207,7084238822330750910504),(212,1441205211435065375),(220,237703832053155936910694285318),(223,88521357631584),(225,1657380193578623017),(226,106113677910112),(229,88521223381088),(231,88521223315552),(235,106113677860960),(236,106113677795424),(237,309054435489316318992996336413041296484672730868793348),(238,7084274890716363227233),(239,12080021529),(242,7646770497895939762241768792465414),(244,115459593748612),(245,116010759135401),(247,855785096552423587),(248,1031440325292630162),(250,531457195179876393),(251,1657385142790234153),(254,10920720216006859235363),(256,1603340847750127651),(270,6936768498718703976492),(271,92919806844972),(274,99516876611628),(275,125905155678252),(277,99517145063468),(278,92919806599212),(279,125905424130092),(282,9740317733277711540228),(283,99516876365868),(284,15089562766279528562692),(285,125905155432492),(287,8043699249428670226477),(289,8412471993069535789101),(290,1026919682362613907),(291,869298094726373530),(297,68726255165485),(303,419245489656310606511638422809344345161732),(304,92919941062758),(306,96218610196582),(307,100616656707686),(309,102816082649132),(310,100616522457190),(311,100617059360870),(312,70126036357782601903415398),(313,783718705347706983),(319,2535593386949162500278119565598726),(324,100617461948569),(325,1031439775671165030),(328,7121271975399778410649),(337,97318121750572),(339,16980476000),(343,58337607614451870141317223),(346,1144053408942530604),(347,828746453807595616),(348,563009333827657764),(349,139100368404524),(351,869297544769233077),(352,106114214731921),(354,1441187618577702937),(356,114856402278410032751026298),(357,1697925785773776937),(358,8744639490482664153132),(359,120409074065540),(360,4237577169921814807865656829687053356672204806),(361,69218419633351046926245990),(362,106115557138476),(363,8707709976289287110700),(364,7121289990349184696464),(366,111229993817512311543562348),(367,8707709976288884260908),(368,95668317380752),(369,16782842246766628977134978689918976006),(370,3448887),(372,7121298999747529728151),(377,100617461899411),(378,103915996815404),(380,933444572279579254039859404806),(381,103916399468588),(382,7121289990349184565292),(385,106115556941868),(387,10738204765),(391,106114751537196),(394,828755250907390085),(396,9335079432519703855190),(398,3121205),(399,103916399665196),(403,1017934476763349170),(404,106114751782956),(406,106114751733804),(407,139100906020908),(408,139104127590444),(409,55617081744409742328004710),(410,97318054649901),(411,9298010295745849294893),(412,732949363068065809792615391240),(416,9298023808194401501229),(420,139104127393836),(430,981896881436541108),(437,968384431072108646),(439,1333121018059104294),(449,208915598368813),(451,130307497500716),(473,2435262984144724336646),(474,732932442903519312971508817956),(475,1031445274437165158),(477,99517815881782),(482,69218788595245871403139174),(485,106115557187628),(488,139100905775148),(491,138554371571757),(492,139100368953388),(494,846779546565206060),(497,102816485244972),(498,7121285486197787639852),(501,106114751643692),(503,58337681405923516726059052),(504,963875879883710528),(505,105556404969513),(506,125907840032812),(514,11437512782895236112425),(515,855787295844098092),(516,563017030409404452),(519,124259243827347),(520,1657456061760413769),(522,113954762001785044764852270),(523,435612606985325750195599801331971679977478),(527,842274297670394025),(533,68727396409412),(534,8389574757),(536,125908175700070),(538,905323042246492313),(539,1441187618577834016),(550,89070240825411),(552,9371936884177549631532),(555,108312768168068),(556,109412279795844),(557,10872832132),(558,97867407704196),(560,6247232241761881723086555094056966),(561,484613267822020119514802301802496772997126),(562,1459208065542299652),(563,14631379141),(567,8117468218471287562336),(571,8412580081103282741285),(575,118210990497894),(576,14362935495),(577,125908175773859),(578,15369789542),(580,1031427680909017132),(581,125906632220716),(583,7121298999747328417888),(584,13909299934725342003206),(585,990891435166474386),(586,14021128892943713534053),(587,106115020169260),(588,563005482315522054),(589,4611983291740882132998),(590,139100905971756),(591,16979828780),(593,1072086601833347569394869575686),(594,1143983031607271453),(597,69218382699329952165331046),(598,120959232319584),(602,68629448161616872110954949991909859334),(603,112710814679172),(605,120407396073604),(606,89070240825351),(608,8620291507129364616734062768422916),(609,125906699329699),(612,129757741736117),(618,138554371514413),(619,7121289988697903636524),(621,113945870481963942320250886),(622,110511657197664),(627,117660629868608),(628,120959164751936),(634,1026888891472986140),(636,114912455172192),(637,131403519107230),(640,131406874599526),(644,309054435489309510021877967085213273018297121681571846),(645,1139522869065678912),(647,450661255990792891395746267160),(655,1139536611148349484),(656,35738087776304),(657,118211594494054),(659,1139536063003795501),(660,119860458881048),(662,756672912890855452),(675,14456693229382109350876470473903882244),(678,8560307181928007909478),(679,14430052454),(683,32040076413534073833144348),(686,14832853088),(687,139103053766752),(688,995381837633945628),(692,14832738400),(693,968384432145899622),(694,14832345184),(696,139103052759068),(702,9298154428527721807969),(703,88518605414448),(708,14765654112),(709,14765260896),(711,9334876759544912248872),(712,139103590375468),(717,11806672847648659316761),(718,563014831117393949),(719,71333560125761289786007596),(725,563006585048506404),(731,8117328589839939027081),(733,14094319715),(738,11364221272378262659097),(741,16980082716),(743,1148524020469407897),(745,7231884864955159191596),(748,100615515463704),(749,1044959371652808806),(754,128108474212454),(755,128106594902118),(756,128108473950310),(757,140203772993638),(761,125907571605606),(763,1139536613565079654),(765,195720251220004),(770,139101174472748),(775,58035376137028565107671084),(778,37783285591831869718339612),(780,103366241050668),(781,5152291646260509847138184012783660),(782,1067479020399124524),(784,1657385141381111849),(785,14020552418997270446125),(786,8744788135112648163372),(792,950362887616348204),(793,16040444007),(798,4612172460517820334109),(801,106114550341728),(803,9408686257138100986026),(805,4612217498713587204125),(817,9408668240540568174736),(818,139102986395692),(819,11437373172956055093273),(825,14499699355916580896826),(831,1396198901304172582),(839,139104060145760),(843,842266049990410284),(844,9334484894144556007449),(846,14499438098204019703812),(848,1031432078149599276),(849,1396146124611698710),(850,262470491963644308404633182212),(851,1783483732595408962),(853,8043627195683594068012),(856,3481897),(857,3514653),(858,3547417),(859,76471494881641461646311452),(860,102816484991020),(861,3252489),(862,846777897163202604),(863,3285261),(866,1765436344710070278),(867,163424407381515613989675089924),(868,810740851927334964),(869,230913481736240),(870,846776247090708633),(871,3481969),(872,1441187617906696224),(873,3252501),(875,139100771057708),(878,1031444174589943852),(879,869299193969549478),(881,120957017260113),(883,8117549279965843972140),(884,3547421),(887,1612349146651205702),(888,7121298999196162334761),(889,1837526928123854914),(891,1062975421308510252),(893,3252519),(894,62642404783323812379408514941548953606),(898,3449129),(899,68726724976695),(900,3547433),(902,4612172441275964211226),(903,4612217479471663783942),(904,3350827),(905,7084360440960562659373),(909,88521357598816),(910,1603411772693061730),(913,3691421716),(914,3383607),(915,990906280184062048),(916,1139536614571851977),(918,3383611),(919,16040583271),(920,14765138016),(924,1769972933713297474),(929,2629750),(930,13758627936),(931,130307430506541),(933,3252549),(934,1139531665762648108),(935,102816485285932),(936,1657393389731446829),(938,262470491963644309505084358662),(939,900808995714924616),(940,53171270007002193249724695823788670982),(941,8744788135111842758700),(942,4612100379833232891940),(943,14631403719),(945,129757741654118),(948,7707625161601091249870353375412230),(950,15906676937),(951,756693807639068712),(952,139648849559684),(953,1026909785281298532),(956,454899299512557600),(957,3449189),(959,9335079443521799487584),(960,3383655),(961,963859390498111574),(962,810737003167514676),(964,55531981414441),(965,864780198695960640),(967,68916704718811598559584352),(970,819744202422255670),(971,729666712316706840),(972,4624929188316122607293226648600620),(973,15237560108916392214578),(974,1134996176338190460),(979,17046896737),(983,120957151887492),(984,120958829879428),(985,986391133604241540),(987,1396215947962236935),(988,1396149973036736534),(994,14765555891),(996,14611532742962621194306),(998,980545228758551464768329465862),(999,8449626709787826757734),(1000,1026942225705893984),(1002,7121267469050499432550),(1004,125906229436460),(1006,29015916919841163728584713),(1008,1031433177661751398),(1009,102815008759955),(1010,4612140932571649613856),(1011,14765736140),(1012,8449626707039047622765),(1013,531478086706110493),(1014,69217792367483099657945190),(1015,3557179412),(1017,125359157444636),(1018,14610114065644726198278),(1019,139654956056662),(1023,124256760643716),(1025,1031439775671066726),(1028,14631403672),(1034,1026913082406707240),(1036,1072086601833347573243160272902),(1038,262470491963644302907209203716),(1050,905326891342274604),(1054,2535593377277755988402031183675398),(1059,990899682778980396),(1065,7708107968794513469805570184945670),(1067,7708107968794144530410048858595334),(1068,119860459012136),(1070,14021128846212858609732),(1072,8412562075508718469164),(1075,9335083949869669720108),(1076,13134906038730154147941),(1077,963863239258193974),(1078,1031427680908763180),(1079,8707894630471817011244),(1080,14647012061241271173124),(1081,15385147562958698946601),(1082,262470491963644311155090112518),(1083,1139511872942653484),(1084,107764287578156),(1087,970641707263649770357148221446),(1088,17614096549201299612075528565802795014),(1089,9298203974168252039213),(1094,9298190436981426405421),(1096,63140865363456567636623088149843804166),(1097,119860459110452),(1099,292182865889313420883146276888),(1107,109961364119576),(1110,119860459126838),(1114,905319193217540233),(1119,837758600931737658),(1122,208915598630941),(1124,113945870481970540329541638),(1126,208915598762085),(1130,13423018081),(1133,119860459208768),(1137,92366963015705),(1141,562986241667588151),(1142,14362935448),(1146,17047290008),(1153,990893085306331272),(1160,32039854976034099578814468),(1162,124258908299445),(1163,1603340848153272388),(1164,3080446),(1165,138553096503420),(1167,56631627259949),(1168,125908779868256),(1170,118209782390937),(1175,103366442524818),(1180,1135017615338291286),(1183,175926223028269),(1185,125908847050953),(1186,14362542177),(1188,117661166739542),(1189,14362935393),(1191,13154623584),(1192,3416373),(1196,4611983291740613484550),(1197,68727664984172),(1198,208915598770235),(1201,138554371768539),(1203,3547457),(1204,169328482099220),(1205,4612217479471663898679),(1206,169328750534692),(1207,628931574152261847675558092806),(1209,563009333827641380),(1211,59380540940324),(1214,37783285591831870389329926),(1215,124259512311955),(1216,3416445),(1217,4612122903329330618397),(1219,3121461),(1220,1387164214124494889),(1224,1387164214124494893),(1225,1387137825644060713),(1230,1802387),(1232,17114341559),(1234,1761478),(1235,3547445),(1236,968384433085423718),(1239,1761430),(1240,1441187617638162457),(1241,1711436585126076445),(1242,7896035225944951242888),(1243,3449209),(1244,103366442524819),(1245,563017031013466160),(1246,37783285591831869919698950),(1247,209461327560736),(1248,125906363785385),(1249,2089023),(1251,138552827641980),(1254,833265447134036008),(1256,8412440461270913384512),(1257,97866870866067),(1258,833258850064269364),(1260,10536878149),(1262,7121271974842505527324),(1264,68727664902247),(1265,1859780),(1268,1802459),(1269,17114341563),(1272,3416421),(1273,17047453721),(1274,106114751733918),(1275,37783433323401100503883788),(1281,109962437861416),(1283,1396149973036736550),(1285,3080295),(1287,30240126828564),(1288,1044961022799585444),(1290,208915598639163),(1291,64875548508192),(1292,1605779),(1294,16980222149),(1296,905332937783697448),(1301,2531446),(1305,833265441161150488),(1309,1859804),(1310,1711436584656273453),(1313,16980074653),(1315,1802455),(1320,855786745685557292),(1323,208915598639155),(1325,828762947018973320),(1326,105559626350620),(1327,16979746912),(1331,125907571744870),(1335,14429905049),(1336,16980336836),(1338,1031433178601300070),(1339,14161297540),(1340,1044961022799323269),(1341,15168364722),(1343,125908847050957),(1344,163418362088262686699541282820),(1347,95668317397088),(1353,6678482553739794333720),(1354,14021128846213328445476),(1355,562985691509088301),(1356,531460494117494829),(1359,109964048474176),(1364,14021128846212858224676),(1367,869295893421031520),(1369,1062975417483559014),(1375,175926222856224),(1376,1761303),(1379,1603340847884836932),(1382,968375087236694163),(1388,3080247),(1397,169328482099236),(1398,25235013814),(1402,1605811),(1406,103366375415977),(1407,68727664902199),(1408,16980336794),(1413,869298094323605668),(1414,1711436585864273949),(1415,1711436584387567645),(1416,89070240825369),(1423,1062975421309206692),(1424,17114292407),(1425,89070643593348),(1426,7748524312754874630276),(1428,3691421732),(1431,208915598639149),(1432,35738087776301),(1433,68727396466780),(1434,68725651202093),(1440,30240126902313),(1444,8080529691580627828893),(1447,118211594100883),(1448,68727396409436),(1452,14362787959),(1457,68723033874473),(1459,140203706032315),(1460,1031424932129742981),(1463,8412471985915394564120),(1464,905324691513933977),(1465,106115691372688),(1478,125906430894244),(1480,968380035038970009),(1486,231453976010793),(1490,115461003173990),(1492,13577258555143807836205),(1494,11806353092076055748637),(1495,108314177724548),(1496,202326179414064),(1497,1441187619047579689),(1505,1657385143259996201),(1507,9335119980317432512564),(1510,1387164214527172649),(1514,1657464863356452912),(1517,968375087236792473),(1521,1860053724232704050),(1523,1441187618846269481),(1528,7084396500551491420312),(1531,15237830327094399754299),(1533,1333091880732508165),(1534,1441205211435089949),(1535,139101107355712),(1537,100067638698036),(1540,229256563753019),(1548,103366375415961),(1559,7971749565248537874576325514248198),(1560,139103053545536),(1563,105563317608512),(1565,124259512262803),(1568,1031427681110368300),(1571,1031434828875374728),(1572,563017030543646756),(1573,233653469315120),(1574,945824648473124962),(1576,4612172457769041264672),(1581,869298094323679385),(1583,7932928709695397691545),(1586,1441205211435032607),(1587,1135009372893569078),(1588,106114550341785),(1591,1802419),(1592,116010826244265),(1593,119860459159610),(1594,990912328639078547),(1598,7121289990348245041297),(1599,855786745887121574),(1600,900819443223175321),(1601,16980222140),(1603,16980336828),(1604,1387164214258737193),(1609,14094508165),(1610,2072795),(1611,14765711556),(1612,6973684503757633945628),(1615,103366241173541),(1616,8449446546009173213228),(1620,125908847091913),(1621,25502392427),(1626,101167217803411),(1630,119997251088368065554096134),(1631,3375222),(1633,1441205211434917905),(1635,1603350193599184932),(1639,1603372185442639973),(1640,208915598680155),(1641,1711436585126076507),(1642,169335864123445),(1644,99517815881786),(1648,208915598762029),(1653,101165741318280),(1656,13135149189122788597801),(1657,119989614136321549866778630),(1658,13135468944696331903012),(1659,100617462030489),(1661,815249400431583378),(1668,175928370536465),(1669,175926222757905),(1670,529895163116881708804236935254),(1674,195728371114020),(1682,125358420066436),(1683,208922041360492),(1684,108312969625746),(1693,229256563884124),(1696,574464631308560197744541761668),(1699,17047437516),(1703,15369650377),(1705,7416415369282788204646),(1710,16980476123),(1711,125358420066469),(1714,7121298996998347890838),(1717,208915598680141),(1718,1711436584656314445),(1725,100617461989529),(1727,125908846796933),(1733,231455587082276),(1737,103366643876021),(1738,1878069770264682516),(1741,208915598860396),(1742,92369178075176),(1748,237708969987889299084955287558),(1749,139648849444883),(1754,1387164214258737197),(1755,207262304419881),(1757,208915598516253),(1758,138548666663009),(1761,6899897525270080618520),(1762,7084396500551558438976),(1768,1441187618846335024),(1770,16980353052),(1771,14832074780),(1773,15369732297),(1774,125357748953229),(1775,121510732726300),(1781,66800678661077631243796642),(1784,139654957080672),(1786,1605725),(1787,16980353120),(1791,761925),(1793,208915598860389),(1796,905315892064862248),(1799,124258908332215),(1800,17047724220),(1801,119860459274312),(1802,14765596805),(1806,208922041360443),(1807,1387210952025743396),(1808,15369715909),(1814,76471347312199069740744732),(1815,64875548622880),(1818,3456863261245388522103767670001652303042691088),(1820,120959769264280),(1824,828750302635237509),(1825,15369732307),(1826,1876188),(1827,15369691337),(1834,125358956970084),(1836,9335047916673933164724),(1837,175926222970927),(1840,968375085223272584),(1845,17047289953),(1846,15369650309),(1847,16980418780),(1849,109963377385526),(1855,1657385142790397997),(1856,828755250907390097),(1861,68727396466747),(1862,62870636617056572025176197),(1864,3080245),(1865,815249400431583365),(1869,1026936175104041097),(1872,15369732314),(1876,3726535061606871859208),(1881,851283137400242204),(1882,6973684503756694421532),(1884,16980082784),(1890,1603336997244936233),(1896,14631403698),(1898,9297978736455878959163),(1901,1711436585059000412),(1902,55012323461460085367480360),(1904,102266795630643),(1913,64875548483616),(1914,968342646609977442),(1915,35737819258912),(1916,68915856110030814821482533),(1921,16980345029),(1923,14362771575),(1924,16980345033),(1926,8449626709787021615250),(1928,68726255165481),(1929,7748533332050703622291),(1930,6288235307460345269194200354848786),(1931,3959857172),(1933,9408807857626910466201),(1941,1878069770868596777),(1948,1657393387718156329),(1958,1441205211434917917),(1963,207264720265261),(1966,68727664984165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37dc3a689e91a8d 0x332082c033065e 0x412021c9370086 0x186c2db40cd81fa) (w 0xbc51d8263016a 0xe740038df714be 0x334468896d03f6 0x22e407e8043104a)) (q (w 0x24dc019801d10ca 0x227c08d8001113e 0x219404a80438002 0x23d404ac8b9003a) (w 0x14cc6fb80ae819b 0x25441280430066 0x29e41e24033819a 0x17a413384851006))) (q (q (w 0x43445c404394ea 0x76019801d10ca 0x7600e87a70065 0x24a448780810ad5) (w 0x2342019c52f0a6a 0x1a0450a860d027e 0xce0198936812b 0xcc0008253113d)) (q (w 0x2a0408e8daa815f 0x126c10c820511a2 0x23fc4008b290fde 0x227c2528003067a) (w 0x243c02f801d0002 0x129400181170a6a 0x2bc000889f0066 0x7245b88e6a80bf)))) (q (q (q (w 0xc02f88e7074a 0x444f8033094a 0x24f43028e1080bf 0x2eb446840af80be) (w 0x127c7088003065e 0xcf44c880af11ce 0x24f400e8001113e 0x1eb44d3896700be)) (q (w 0x290c001405f9232 0xce02f8032815f 0x2ca202fc6851be2 0x12b447340cd83f6) (w 0x185c64a8d4681fb 0x14c43fb405f80be 0x4740014105921e 0x269c2518db50213))) (q (q (w 0x2b641d987ad11a2 0x444f88ff1002 0x38543b880fd003a 0xcc6fb8a5f020a) (w 0x25ba02fc05f126e 0x23fc40081cb03ae 0x74000889f00d2 0x3f602f893d0066)) (q (w 0x12142358a191e19 0x41648780818102 0xc37e856d08a1 0xecc464840311a2) (w 0xe9407788e706fe 0x1e843928135025a 0x23fc40081050cd2 0x45c00e833d00d2))))) (q (q (q (q (w 0x24f4000889f0066 0x4ca082c0fd00be 0x234420180030dfa 0x20041d980371192) (w 0x227c034866911fe 0x11ba085c01d0002 0x239c1d280950a96 0x19a43d189810216)) (q (w 0x3f40828067121e 0x227c019811700d2 0x25602f893d0002 0x129421589d90005) (w 0xcc0348095126e 0x444f805f127a 0x14d42b68e448067 0x23fc40080ad0006))) (q (q (w 0x269c64489370f46 0x741bd8aed0f5a 0xcc4328001113e 0x17c055890e80bf) (w 0x269c6448937067a 0x741bd8aed0f5a 0x444f803310ca 0xecc2c888d080bf)) (q (w 0x444f88ff1002 0xad44734095803a 0x2d0402f893d012a 0x219400e8001113e) (w 0x1e8c576405f8066 0x227c1bd8c8912a2 0x17c49b801d0002 0xa019c03310ca)))) (q (q (q (w 0xcc3d3405f893e 0xc2b689f2812b 0x209400e896901c6 0x444f80950066) (w 0x444f80691456 0x7618180028003 0x36ec42b840310a5 0x1cfc3dd80339cb6)) (q (w 0x3a43bf8688812b 0x72c00140ab8c0a 0x15742b4885881fb 0x27c1348662820b) (w 0x3ad40bd8edc8217 0x213c1f688631932 0x446000800307be 0x2154015864b10bd))) (q (q (w 0x19d41a088510a62 0xec4217811102ba 0x4160828a468243 0x4a623589210db9) (w 0x416090810510b5 0x212c403892510b5 0x4864c185370a5e 0x41c096c539100d)) (q (w 0x140c510852510aa 0x198442d884b134a 0x44409081050cbe 0x4140588862820b) (w 0x14c47848854820f 0x218c6fb810710b6 0x32542334107820a 0x140c28a810510c6)))))) (q (q (q (q (q (w 0x14d442a852f10b6 0x14c442d4105820e 0xd341cb8bdb020f 0x4860968105109a) (w 0x2152099c53310b5 0x157471041218242 0x2d3c42d41398a5e 0x267428385150272)) (q (w 0x39b400d84568273 0x41c28181438a2a 0x28f2083c8550272 0x27c44c085ad1bfe) (w 0x256c56c86490f46 0xc7c083885f0c26 0x41442683d510c6 0x4b4090884b0cc2))) (q (q (w 0x48c533410790aa 0x14cc704412190be 0x259c2cd412d8cd2 0x444403812d0f5a) (w 0x41c082884d063e 0x192448885ac825b 0x2aa433d8555042e 0x33844f88613147a)) (q (w 0x48409cc981118a 0x216c32f86690f46 0xc7c08887cb10a2 0x41442683d510c6) (w 0x4e43d14121890e 0x391c425885f15b2 0x4444288121124a 0x21341ea8863063e)))) (q (q (q (w 0x4b40838487020a 0x117c3098ac6820b 0x41e043851510be 0x216c40381910f1d) (w 0x48642a85310a72 0x183433789e114cd 0x218c16a83c9109a 0x4b6082884f07c2)) (q (w 0x214424386610c95 0x212c096885f0222 0x41442783e110c6 0x28c667885e8223) (w 0x4b62998807010e 0x461a580110fa9 0x4409cc533100d 0x53e281885b025a))) (q (q (w 0x4409c854f10b5 0x584047810a8023 0x6243b7410b8002 0x201c42d85370216) (w 0x324c0088107025a 0x4441c9834b029e 0x21341c187bb0ef6 0xf8443182d50792)) (q (w 0x482008c105109e 0x213c00888550a6a 0x157c42c4011820a 0x41e0348c02820b) (w 0x42e44287131139 0x2088c6930001 0x5742b041218d2a 0x4e63788bb0825b))))) (q (q (q (q (w 0x44a0a7cdf70fcd 0xb82089c197148e 0x54e1c4838b04de 0x38c0b0c097148d) (w 0x141c37b878282c7 0x250c65481290caa 0x49c00f887082cb 0x6ac0718cbd0fde)) (q (w 0x7e29b85570d4e 0x29fa093c16306c9 0x133c2c4417b8ad2 0x14dc0bfc5690a22) (w 0x62608b88ed0a06 0x23b20c8c9c30001 0x3d720cbc117148e 0x157470941a78cde))) (q (q (w 0x62629b8189032e 0x4d43ea802d15e9 0x2016c39b1c82 0x185c0a741978bd6) (w 0x159400141b1854e 0x4b60968002836f 0xa0e5c5051229 0xe8407d41d18ace)) (q (w 0x16841148a1083ab 0x1d64186875483c3 0x18e03182b683c7 0x20c1c1830005) (w 0x3cc00041ed8846 0x7ce5ea800081e7 0x2d2400141f98f22 0x14142ae8512840f)))) (q (q (q (w 0x144c63786308413 0x85e32c8630842b 0xc4c795873d0865 0xb9404a86148437) (w 0x24d433087f911ee 0x22641ea816e812b 0x232a04ac0951682 0x25633080951532)) (q (w 0x2120cb670001 0x3c6c459424d93d6 0x198444c80011246 0x1dca127c0690cbe) (w 0x94603382311cc2 0x95609887250cfd 0x232a12bc5cf0001 0x9fa12cc3cd1d16))) (q (q (w 0x183403487f911ee 0x96c12c800284b7 0x183403480071166 0x167a12cc2571132) (w 0x794334425d8546 0x19bc03487f911ee 0x1fe447b870e83cb 0x1fba137c06904d3)) (q (w 0x25b2072c33f01ca 0x79c12f411b8236 0x1cb43cd89a70772 0x39474887a10f5a) (w 0x23dc33e85410a7a 0xcfc33780690ff2 0xc7413783fd0966 0x1e62072c1e50236))))))) (q (q (q (q (q (q (w 0x68c0d5800305f6 0xc840448b63142e 0x1fe4257853b00d2 0x1dca044c0e51196) (w 0x1e6437381bf04ba 0x152c001811d05f6 0x260433e8cd1118a 0x256c3d185f90c1a)) (q (w 0x19b429d80690cd2 0x39404488cb10be 0x17e430681648113 0xc7433e867b0a96) (w 0x62429985370cda 0x1a47ae80890a72 0x113c21540898cda 0x1fc44d3812681cb))) (q (q (w 0x3d7400787ad0c9a 0x14e429980691d22 0x3e03480e50a6e 0x1a4337833f17c5) (w 0x140c0bd880881cb 0x14cc0c488ef1242 0x3c47b81170a72 0x2604701411b8a6e)) (q (w 0x4764d88a170e7a 0xb42093c6910001 0x18443008be70352 0x35b435241e592ba) (w 0x19a20f3c8c5119a 0x9763d687bf161a 0x19a212fc26b0c8d 0x26f213ac0691eae)))) (q (q (q (w 0xf4c00142798626 0x9f617d800284f7 0x80c20080e10061 0x7c6ca4031804a) (w 0xa065908000803f 0xec01e86a30fad 0xf64d080008077 0xd2c36f82e90715)) (q (w 0x38440e428d8726 0x33440f1428f81ce 0x97c00041e39ada 0x1d32149c09f04bf) (w 0x15d4342429b8aea 0x325440483490543 0x12e4490861e854b 0x19340b187ee8557))) (q (q (w 0x24d4491895b055b 0x2022158c53300d2 0x15a440442b3870e 0xacc2fc82b0856b) (w 0xaae29c81890556 0x57c36382c505c5 0x269c37785d101be 0x1e843d6878112ce)) (q (w 0xac610782050432 0x11e44bb85951416 0x249c28189a50a46 0xaac00788fb0ffa) (w 0x62429980690bf2 0xac44bb42ab8a72 0x1ff447d80691416 0x246a158c595001e))))) (q (q (q (q (w 0x1fd421c42b78aba 0xa40af863719e6 0x269c4f886ef01be 0x1eb43d1878112ce) (w 0x11e41588a0b0f42 0x249c28189a50a46 0x3e00788fb0ffa 0x1e8c4d386b5003d)) (q (w 0x17f430581630f5a 0x149407780891d22 0xab44f0401f8a06 0x248c2818523003e) (w 0x3c49a88f70ff2 0x3e29c85330312 0x3c0b289210569 0x14e40c485330556))) (q (q (w 0xacc15a8164801f 0x45c152401f9242 0x3e29b8117001e 0x23dc3fc81230a45) (w 0xc640c440898a06 0x37e29c85370a66 0x242406f80891269 0x3c29989230a72)) (q (w 0x249a007c00f04ea 0x14e40c485331c8e 0x37dc3944089801e 0x48c1db40df9242) (w 0x57e65487f110b6 0x152c2b680dd18a1 0x46c3068b6302be 0x7c18d80df0112)))) (q (q (q (w 0x14e429b85330312 0x442007c00f022e 0x15a415b401f8c4e 0x233463281e28113) (w 0x37e4a7800281bb 0x145208dc7690eb1 0x146c240415f94ee 0x21320b1c0b714ea)) (q (w 0x218c3e588510936 0x62629c818882cb 0xa420f1c2d509ad 0xd3403d42918736) (w 0xaae03b85d280f7 0x1aaa156c4850f9d 0xe4c15f42b186b2 0xad61cc82d28567))) (q (q (w 0x3c4a15bc3a30629 0x143c42542bd8a0e 0xb0e2278910857f 0x43a017c39d005d) (w 0x58c255410f98e2 0xb16299869882c7 0x1b20d4c1a90f99 0x1064000406d8bfe)) (q (w 0xb462098000858f 0x2169c4290001 0x107400042db8836 0xb8e213800085c3) (w 0xa000c4250001 0x52c00141498292 0x5c60b880028297 0xa0a2c1450005)))))) (q (q (q (q (q (w 0x5cc0014147828e 0x5360a6800282e7 0xa172c5770005 0xf7c001407f80fe) (w 0xba61f3800285cf 0xa175c3ed0005 0x72400142ed879a 0x71e0e380028393)) (q (w 0xa0e6c1cd0005 0x5dc001407d80fa 0x1e603c800282ef 0xa0dec1bd0005) (w 0x73c00141bb8376 0x6fe0df8002839f 0xa17bc3d10005 0x5f400142f585ea))) (q (q (w 0x6060c0800282fb 0x552001c1790005 0x5740ac415582ba 0x55e0ae815682b3) (w 0x15f20bcc15d066d 0x5740ee42fb82ba 0x5760ae834083bb 0x49a0edcbe303b5)) (q (w 0x1b3c17fc6390c4e 0x1cc40df809e8603 0x1cbc09041bf8b16 0x6443334303824e) (w 0x13e403c80c48617 0x4d2032c1cf00ca 0xfe4088431580ba 0x7c31c43198c4e)))) (q (q (q (w 0xcae0f68110863b 0x6dc4f443378c4e 0x83c72188e08683 0x146450e88da868f) (w 0x38821b0cc951bee 0x238405680df0682 0x23943348f110f46 0x1a446987df06c2)) (q (w 0x23940568a5c86c3 0x19a43d188d30fbe 0x30c473740ad80d2 0xfc21b8c361015a) (w 0x228c1a989e314f6 0x3224027802908be 0xdc4470820f1d8a 0x27c43d689a70fbe))) (q (q (w 0xd8403486690f46 0x14d46ed88d68053 0xd1c22f8cf511c2 0xa46ea85130a32) (w 0x1e8c4f887ad134e 0xd8405680690cd2 0xd1e04b85128053 0xc16f824502b5)) (q (w 0xe940e4844a82b7 0xbec1738376848b 0xb8416d809e86c3 0xe1600a845a86e3) (w 0x15741c6c00d002e 0x22cc04a88e0871f 0xeb6014884e812b 0x1f2c428846110bd))))) (q (q (q (q (w 0xede6ee8182875f 0xee617a80970429 0xf161a7822106ed 0x37a1e3c53110a9) (w 0x22c63443b7876e 0x17cc1438c468117 0x208a1e6c93508fe 0xf3449380810a66)) (q (w 0xf3649a8863121a 0x24342f6854d138d 0xf34040848510c6 0xf36431890d126a) (w 0x13a1e8c5351219 0x4421e9c0691456 0x2dcc6348197832e 0xd541ab879d005a))) (q (q (w 0x39043ce402d8faa 0x1b7c6b2826d01fe 0xb40e982c70696 0x1e4c0fb426d8736) (w 0x2463348b9d0122 0x13642688e8d05bd 0x2b041bf407780ee 0x77a16fc33b03ef)) (q (w 0xd643c2437f801e 0x222c24d43d586b6 0x2a5c45943db8fa6 0x23dc24d88b287bf) (w 0xfa63308e2e87cf 0x6221f3c3e71269 0x3b5446743ed9926 0xd441f68b2287e3)))) (q (q (q (w 0x19641bf8117069e 0x116432c8b2487db 0x1faa1fbc34f06a2 0xb1c088440b8cba) (w 0x104e2828892881b 0xf0220cc079013d 0x39520a2c27d028a 0x7463448c8303a2)) (q (w 0x395220dc52f1245 0x127420ec29b190e 0xb8c0a24421926a 0x108e190875885c7) (w 0x274c0ac852f0411 0x8dc112877301fe 0x35ec17a831f1246 0xe5c1448c1917b6))) (q (q (w 0x259c4d841598696 0x207c42f86690f5a 0x11fc0c4442582b2 0x10a632e8427934a) (w 0x207c212865f1246 0x207c29b83b902b2 0x119c692415982b2 0x2600483410a2a)) (q (w 0x232a212c2f5042e 0x10943b986b907ce 0x19d43fc82f50c32 0xf9a212c1590842) (w 0x2564212443d8ff2 0x23dc3fc81591166 0x10963a781598842 0xf9a228c22b0329)))))))) (q (q (q (q (q (q (q (w 0x1fe421288cb032a 0x56411584210cea 0xadc0bb8c6e82b3 0xade1d1823106f2) (w 0xd34465834b07bd 0xde4175893502b2 0xd3c1a887730462 0xf7e1f6881f0746)) (q (w 0xd2c1ef809510bd 0x7ba1efc159085e 0x4d412188b505a6 0xb4c0a94315862a) (w 0xe220a9c1c7013e 0x197c2bf438985a6 0x2f6c6bd8923062a 0xa241cb831307be))) (q (q (w 0x10bc42f8159012a 0x2f6c298892287cf 0x56404a839707be 0x217c1f38909085e) (w 0x232c13d837287cf 0xe8c1ef8159152e 0xbac1b9442587ce 0xbcc3b94453926a)) (q (w 0xe8c1ba8e930442 0x8c4110877285e7 0x109417988b28463 0xf7c1f383a308a6) (w 0x14dc04b899c85e7 0xf9e11882f3103e 0xbac4658a971269 0x22cc1f3837704f6)))) (q (q (q (w 0x9a21f3c3df02b2 0x25c52389230cbe 0xf9c1ca845302b2 0xbcc40f853707be) (w 0x24d417585ca84d3 0x248c32f827885e7 0x217c47b87f9148e 0x1fcc179815904d2)) (q (w 0xe5c5ed841a84d3 0x2541a58537103e 0x3952179c159085e 0xf7e49a85630aea) (w 0xdd4087822104a1 0x260c49188cb069a 0x43e1d182690a5e 0x57407f81ed0715))) (q (q (w 0xd2c0ca8afd0462 0xf7c33a810f1166 0x9a40ac842f0746 0x207a087c2f310be) (w 0x1f42087c10f0a6e 0x144a087c10f0aba 0x88608783a318e2 0x1c1414180490125)) (q (w 0xfe416984330e7e 0x7ec28c8d2903de 0x2541cb8d7b01f6 0x248c110885f0626) (w 0x43c0ac842f148e 0x24c299881e8127 0x24c52389228127 0x320c72a4093821e))))) (q (q (q (q (w 0x1d1c72a4095990e 0x43e34380fb9906 0xcd40acc4fb0221 0x2382110c443088a) (w 0x23841468093058e 0x76463e42318126 0x232c306870684a3 0x22cc04988e105a2)) (q (w 0x123c11042318462 0x88604988e10462 0x110c22283290c85 0x238416d86428463) (w 0xc3c1b842698126 0x8c4134844b051b 0x88604988e10442 0x6f40e683eb05b1))) (q (q (w 0x14dc110426985fa 0xb4e01e88b28443 0x278216cc03d11c1 0x109c49142f38c1a) (w 0x19bc16a82f30a66 0x238411083c91196 0x1f43b942218126 0xb9403f818285e7)) (q (w 0xbf61a6825e80ff 0x19a43d0872503ed 0xd1429989230cc2 0x4841fc82d11196) (w 0x238411083931166 0x75c05d41f78126 0x23841d08aae8177 0x8860fb881f0126)))) (q (q (q (w 0x1c2414183090895 0x7ec0eb8ad90f5a 0x95c42f83a106f2 0x7dc40f809311c2) (w 0x22ca024c2210092 0x7dc40f80491832 0x2dcc0f780a28093 0x3fc031805d0ee6)) (q (w 0x14c409781351212 0x75c1d089251246 0x24c47081f7103e 0x17438388b280bb) (w 0xb541e4860d1196 0x12604988e10092 0x24c470824f0cd1 0x125a02ec1f7103e))) (q (q (w 0x260404988e1165e 0x291c2a5805d0f46 0x18e024852f1246 0x28e16a83c90c45) (w 0xdcc430834f0485 0x324c03180a306f2 0x242452385030a96 0xe8429785351246)) (q (w 0x24c47081f7103e 0x1743d189810092 0x24d41f0810e8093 0x17604988e10092) (w 0x12602e80490841 0x1766ae82a11ca9 0x282c29a856b1211 0x27d40b48f1480c7)))))) (q (q (q (q (q (w 0x1a7474d809d0db2 0x7ec012820301c2 0x1c944d3896d12d2 0x140c03187a10f5a) (w 0x1a447b87f90a36 0x45c0248899067e 0x18e00388b3074a 0x12b2049c3710241)) (q (w 0x181420e40a38abe 0x1245a08898821f 0x43e169885f021e 0x2ae02e80fb0155) (w 0x17405586830959 0x1c9419f830a80bb 0x248a07dc5c50e32 0x12444c80fb0162))) (q (q (w 0x17440f82d31196 0x17605583cf05d2 0x181417480630835 0x43c04d88cb04ae) (w 0x14dc02e406380ba 0x74202ec063103e 0xcbc04a406385ee 0x162c38d8154812b)) (q (w 0x395428285490137 0x3ae4153832f0692 0x3c40f8df714be 0x17447080491132) (w 0x1d0c7a640ab80c6 0x1fe41d940b180d2 0x3ee024889911ee 0x217c07d810d1165)))) (q (q (q (w 0x2ac007881f0162 0x232c031805d11c2 0x18e0248899012a 0x100c3d48da91895) (w 0xdc56c8a170802 0x162a04ac00f00d2 0x3c40f857101fa 0x17447080491132)) (q (w 0x1c8c0188b288157 0x1fe40348a17006e 0x18c18d889911ee 0x2ac02e88e10092) (w 0xc414088b28063 0x1b433887548157 0x13b42798da90bfe 0x2dc431f863b1212))) (q (q (w 0x80c088839d0c4e 0xff41ff885f0426 0x24fc4c9896d07f2 0x1cb44b389a70d9e) (w 0x68c3d087ad0f52 0x23dc3fc8a170cd2 0xc6c007881f00d2 0x2ac465833f00c6)) (q (w 0xc445980491132 0x1faa018c05d11c2 0x12444c803100d2 0x176031805d11c2) (w 0x19d402e852f09e9 0x1f453b40318062 0x82428981830562 0x17607e827d012e))))) (q (q (q (q (w 0x60a031c0970b15 0x1b600e837100f2 0x1b2055c097076d 0x1b64708119012e) (w 0x1b42238329037d 0x238400e8119012e 0x60c0a482f280db 0x18a07dc27d02fa)) (q (w 0x1b4007881f01fa 0x3a42036c0491132 0xa34222410f9b6e 0x3ee3f980fa82d3) (w 0x1fc0c181b71ca9 0xdc403c88e1003a 0x24a0e8c12111c2 0x74647081d1039a))) (q (q (w 0x5c43e28d290439 0x97c1e1835b02e6 0x3ea0b8c40704d6 0x5640b840fb8212) (w 0x71c0dd809f0002 0x3c40f827d01f6 0x60e880491132 0x232c0e880310879)) (q (w 0x6d444840fb8002 0x256c50b89810bfa 0x19a4190810f0f46 0x1fe407d839d10be) (w 0x207c036806911ee 0x12444c81d1001e 0x24d400088cb0cde 0x31bc5ed40018062)))) (q (q (q (w 0x3ec000852f1246 0x3c40f806d0fe6 0x6024889903a2 0x217a031c1c900c5) (w 0xc449a8b6304b2 0x1b600080491132 0x24d4024826f1131 0x403688e10062)) (q (w 0x25c08c858a8003 0x12444c800f11c2 0x440f8537103e 0x1b626d8e908003) (w 0xc449a88f70ff2 0x217c00080491132 0x23dc3fc897c81f7 0xc449a800100d2))) (q (q (w 0xdc2087c0491132 0xe944e884490582 0x12444c80e3103e 0x1c8c47080fb0002) (w 0x43c47080fb065a 0x24d20acc0491132 0x2264000803104b6 0x56645981590092)) (q (w 0x3c40f8531016d 0x56407d80491132 0x62440f41739212 0x3ec0b988e1000e) (w 0x8b43b9417382b2 0x2d401741bb843e 0xe740338a5b0376 0x12444c800f103e))))))) (q (q (q (q (q (q (w 0x2d60b9815901f6 0x29c46581ed18fd 0x48c1338d5303f6 0x207c1ce88f70ff2) (w 0x24d40248899001e 0x56407d80b50062 0x29e0ac82d902e6 0x434470810f1165)) (q (w 0x2264470800f103e 0x2d607d80a70092 0x1a41e5859d1195 0x29c29b881f04ae) (w 0x24d444c800101f6 0x207c12c80490062 0xc449a80490a6e 0x605a80fb014e))) (q (q (w 0x18ec0c582ef0fb9 0x1e4421c836f0506 0x3cac10d873d0e06 0xc6189820b0c26) (w 0x213c024cf110001 0x3fc112878a814f 0xe5c05c86bd06f2 0xbf41718418816b)) (q (w 0x152c45d8183069a 0x260457f86810cde 0x2d44518ad90f46 0x222417a80010c0e) (w 0x70a053c0a701fa 0x362c2a587930dc6 0x11dc00080fd010a 0x60a053c84f014e)))) (q (q (q (w 0x2d6171825f0832 0x1e1205cc6e30c81 0x41a07dc1090292 0x10ac087cf0714de) (w 0x406f83b908be 0xa2418a837881bf 0x184c15c884b072e 0x412988490022)) (q (w 0x25c0558c6f193e 0x94c01888490022 0x45c00080a701be 0x4b42c540a781fa) (w 0x225a053c0a701fa 0x189c31040df8642 0x48e002812709d6 0x8520acc2f71d71))) (q (q (w 0xee4444417385ea 0x5c404f40498092 0xb1402488e482e3 0x202a024c0a71022) (w 0x60a0c5cf1102e6 0xb8c04f8079039e 0x77a0ddc27d04be 0x25c0c581731e22)) (q (w 0x37a0c5c001014e 0x37e034820f001e 0x22720e1c1991045 0x62c06f809702e6) (w 0x126000804902b2 0x12444d389f108c5 0x204c3e187ad0f46 0x83c00786690f12))))) (q (q (q (q (w 0x197c46e40df80d2 0x402480a902c2 0x1b44092828282b3 0xc4795873d0e06) (w 0x3ae2018c3130416 0x197c054412585d6 0xdfc0b08125124e 0x402480310386)) (q (w 0x218a018c159014e 0x291c09940499d72 0x29c0188807012e 0x26942b4875e8063) (w 0xe3a053c209148e 0x117c21541258ad2 0x29c46e865f0a32 0x101a053c1250002))) (q (q (w 0x3c0c28c413383da 0x29c47281599bee 0x1d043678122814f 0xfe41828433150e) (w 0x29c19081270242 0x1f5c45280188247 0x1edc0194019910a 0x1c944b38981089e)) (q (w 0x1eb43d1842b0c9a 0x2b643308aff0f42 0x2d62019c60706f6 0x2cca0b0c6451dea) (w 0x38ba0c5c5550c22 0x73e33081a50806 0x4aa0e8c3190c75 0xdfc0e141ef9e22)))) (q (q (q (w 0xc7c30741ef83de 0x15a428c41f7869a 0x80e104880908ce 0x14cc50b8429115d) (w 0xcc190880d0356 0x69c40740338002 0x6ac08e41a78bb2 0x36c3cb411d8642)) (q (w 0xc7c35c8a51080e 0x7b422f854b0152 0x17640d3842b1666 0x43038033023a) (w 0x2034475880e8067 0x14041c840db9026 0x2c4432d80d50c66 0x1ec528825f080e))) (q (q (w 0x7b4195831f0d72 0xcc0f740d58696 0xc405381230002 0x12c26087408067) (w 0x3aa421c804d00a2 0x6ac30483130416 0x24e2025c0010386 0x285c29981890cba)) (q (w 0x7bc15d83210356 0xcc0e180a70062 0xcc02580010246 0xce01880a70246) (w 0x12e3e5885112b1 0x197c42885310c95 0xa3c1a187ee809b 0x86446288cd103a)))))) (q (q (q (q (q (w 0x1e8c17c8981040a 0x216a028c6690316 0x12c4258a6f009a 0x4019884f0062) (w 0x3a408286888097 0x64440c404d8022 0x212403486690f5a 0xc40258863009a)) (q (w 0xcc42787cb10a2 0x238c7ae404b8002 0x212406a884d0cde 0x443078001001e) (w 0x201c1f6800f1092 0x124019884f0096 0x201c00788490022 0x126019884f0096))) (q (q (w 0x29bc4b3859b100d 0x197c701885b0f7e 0x21444ac870f1096 0xcc42780310f96) (w 0x5ba018c0010092 0x9d4424804b8022 0x4019803110c6 0x19840cf40318092)) (q (w 0x98c1c440338cbe 0x142024c02f18de 0x494289404d80d2 0x297c04d40d598e2) (w 0x1264444409b9bee 0xbd41bc40e98fbe 0x47611583a3020b 0x48e13e82e30525)))) (q (q (q (w 0x51409182a300c9 0x49613a810a80cb 0xe8c35e89b91a19 0x2c020a2c895093a) (w 0x10b204dc14f0136 0x2aa0a7c0010cc2 0xfe41f8806504fa 0x3f404b8c6f006e)) (q (w 0x23ec3fe837b0062 0x128c3d64065814e 0x227403280ab95b2 0x40a787fd11f6) (w 0xdec0008125014e 0xc41d180d480cb 0x3f6216800081ab 0x1261ce80970091))) (q (q (w 0x105c467841f005d 0x259c4d388191a16 0x23ec3fe86690f5a 0x3f445b8049073a) (w 0x194364810f0002 0xbe053803101aa 0x19ac19283111101 0x25401b84c70cda)) (q (w 0x10ac7ae8b5112b2 0x204c00086610c0e 0x29c01788230f86 0x202c4ac83b88093) (w 0x208c3e188130092 0x198438780a7005e 0x1f0c4098823014e 0xd4c0dd4049805e))))) (q (q (q (q (w 0x69a032c097101e 0x1f0c24c80650762 0x194228880a80cb 0x124406827500cb) (w 0x4018802f1046 0x196c2c98c4c812b 0x254405834b03d6 0x12440680650c26)) (q (w 0xc4000802f1046 0x10ac227864a805f 0x45c10181888093 0x26fc6cd402f805e) (w 0x1963098ef30636 0x221c29086c90255 0x2bc175831b04ea 0x26a04aceb905ee))) (q (q (w 0x26e15383490dae 0x1b3c05c40af854a 0x2b6477987a90346 0x1b2205cc31b0cc2) (w 0x37dc52f80b90926 0x21a445740d584ea 0x2e439e8a4713e2 0xdfc0d585330872)) (q (w 0x2bc18d80d50332 0x37dc15385f9012a 0x401880a7005e 0xc61cd8268805f) (w 0x25617383a10175 0x22da053c03d1095 0x44c2c540af807a 0x152c0df40b9935e)))) (q (q (q (w 0x19a43d182db1a76 0x7ca05dc6070cc2 0x1b3c05d84470612 0x198433486070f52) (w 0x6fa05dc01d0232 0x2ec00040d585b6 0x126442440bb805e 0xf4c44340fd8f96)) (q (w 0x1bc409e86408227 0xf2c11883ab03ae 0x1b3c4ae811305a2 0x181c3d187a91302) (w 0x41bd86610cd2 0x407e80bb005e 0x19847ae40bb8176 0x934079880f0cde))) (q (q (w 0x2ee01780010176 0xbc090812d01a9 0x1c9c03780c481ab 0x6e427c88b501ce) (w 0x3e407b890d00a6 0x3bc4d789270a62 0x101450387b90496 0x1c7c39286b30d62)) (q (w 0xfac05087190e42 0xdc416d88cf009e 0x10bc1fc82d105c2 0x75c47d87fd0cc2) (w 0x70c079889d041e 0x14e044858a809f 0x218c06a804f0241 0x13e01780010176))))))))) (q (q (q (q (q (q (q (q (w 0x402786610151 0x226129884880df 0x112c1b880c30009 0x2241d08011088a) (w 0x4037880703ae 0x14a027c04f005e 0x13c0e1802f03ae 0x1be0838f5c809f)) (q (w 0x3cc788803d1109 0x19bc00f89ba8113 0xbc0448000803f 0x181c6c586ca8113) (w 0x111a054c3090222 0x2a424c8119003a 0xb1c020880b041e 0x404487c3101a))) (q (q (w 0x3592020c04f005e 0x40c148827306aa 0xc3c1f58329005a 0x75c163839b0892) (w 0x29c02081c3116e 0x1ba016c04f005e 0x4ec3864041858e 0x165c2cc807100e6)) (q (w 0xc5c20489f70ca2 0x1f5c4528041012a 0xb4416388a118ce 0x184c027802f07f2) (w 0x106000802d0416 0x184c18b8f2b03f1 0x29c01680010082 0x203a020c04f005e)))) (q (q (q (w 0xc5c40582b3003e 0x2034163861316c6 0xbc0008041100e 0x13c057802d009e) (w 0x23c0c4401f805e 0x1062ae8c72805b 0xbc090802d06e1 0xe94740401f803e)) (q (w 0x110c0e284fa809f 0xc043de406f888a 0x142a584eb0d02 0x76400086070e62) (w 0x221a002c02f06e2 0x14090405580aa 0x14e426e890c800b 0xdc40ec804f1046))) (q (q (w 0x484017801f000a 0x28c3a2835c800b 0xbc21d8eb8803f 0x12027c121000a) (w 0x13c225830f02de 0x1c6017837103b2 0xbc038806f0221 0x7c0cc404f809e)) (q (w 0x10fc01683e1079e 0xbc02782c706e2 0x213a002c121000a 0x330c06e401f815a) (w 0xbe0e38122805b 0x27c42d8845f10f1 0x19842ce88bb07c6 0x234c3ef804d1112))))) (q (q (q (q (w 0x154c56c87a310e6 0xd3403d8ef90b76 0x1e8c44488bb10e6 0x198456c804d0b3a) (w 0x154c46987df1146 0x13e002884f0002 0xd2c1cb8bdb09cd 0x204402780e900df)) (q (w 0x140008a5d11ca 0x113406e8794809f 0x52409a8057097a 0x48c05080790006) (w 0x4244c087ad12ce 0x19a43d18f2b04fa 0x3744424003820e 0x1edc66189891116))) (q (q (w 0x259c3d087250676 0x1e8c4c087ad134e 0x38d2038c1070cd2 0x295c4c481cf0802) (w 0x3b6c0c58cc3118a 0x1c942a9801917fa 0x1eb44d389670f42 0x41c33487a31302)) (q (w 0x3cac01780028033 0x6408386690f46 0x2f34450400380e2 0xf6c4434071910a) (w 0x1eb44d380711912 0xc06f880a80e3 0xe9c334801900e2 0x154c11c4003820e)))) (q (q (q (w 0x295c013844f0de6 0xda467a8cd10686 0x269c4f889811312 0x1eb43d186010c22) (w 0x1a4107866912e6 0x1fc0a688928033 0x7b4759802f0782 0x26a4447407186a6)) (q (w 0x14bc29a889500e7 0x3c1a044c20b0b56 0x14d4334888f1352 0x8c0f3408f9416) (w 0x1d540c7816b02da 0x10e46618d6d061a 0x6bc5fe88c51db6 0x79444340958aa6))) (q (q (w 0x1ba44c0809500e2 0x23c3d687a312ce 0x6444587d30112 0x202a038c0050002) (w 0x400180710032 0x1172001c04f000a 0xc7c30c86b9069a 0x1d435f86d48033)) (q (w 0x5401184bf01d6 0x4dc3d9816b02da 0x2845fe83f914a2 0x97404f89670dd2) (w 0x243f18553035e 0x186412f8019018e 0x1435c807b063e 0x19a2004c34d06be)))))) (q (q (q (q (q (w 0x184c79587a302c2 0x1eb44b3802c8033 0x22843ed88bd15b2 0xdac22d4023942a) (w 0x2b645ac88a91926 0x26dc50585350cd2 0x5cc2a580230f76 0x6417a82170c32)) (q (w 0x1f92011c001000a 0x240118553035e 0x13c00280010032 0xb2c0fb40098006) (w 0x2440680db15b2 0x26001804f0002 0x12dc25d82fb0f5d 0x2ff41fc838b01fe))) (q (q (w 0x8dc112825d12ce 0x30641cb834b05ea 0xc5448240199af6 0x18f4297853502a6) (w 0x6418986130b56 0xe5c6bd8bdb03f6 0x13c00280010512 0x6600180090696)) (q (w 0x8e0f6814914a1 0x2c8c01181e5101d 0xbd430c8377046e 0x1ba44c08f2b012a) (w 0x19a43d687a312ce 0x6440987c30bb2 0x400180090696 0x1242001c04f000a)))) (q (q (q (w 0x1a410786690a6a 0x1ff40028001113a 0x666eb81728013 0x8e32a85030181) (w 0x445b80210031 0x7ec0ba85b08033 0x1ec016c3e30b76 0x2eb436888cf069a)) (q (w 0x259c4f88019035e 0x22dc56c87ad0f46 0x249a00cc001000a 0xd2c1cb8bdb0a5e) (w 0xc41180090032 0x2162001c04f000a 0x261a9802f00fe 0x2a0406780cb0a11))) (q (q (w 0x269c0c38d0906ca 0x1ed43df872d12ce 0x1a419f866f12ba 0x2613e80088033) (w 0x25cc10c82050031 0x259c4c0811a8033 0x19b433585510806 0x2d4401b87ad0f46)) (q (w 0x1c603486691eba 0x212442588510f96 0x9f4103800880eb 0x2572004c1ed06a6) (w 0x26044b687c9096a 0x1e843d687a3134e 0x1f2c428866f0cd2 0x94c004408980d2))))) (q (q (q (q (w 0x212403a8089109a 0x2144424806900a2 0x218c00088070f96 0x2602780050006) (w 0x5cc17281b710b1 0x19843e588510e1e 0x25640088c191096 0x240088c191096)) (q (w 0x21443e58863100e 0x12001c04f0006 0xe00180098a6e 0x13a2017c02f0169) (w 0x13e00180051baa 0x22245ff832f07a5 0xe5c43b40518002 0x324c54f40758696))) (q (q (w 0x16ec1a884570113 0x1a32047c45f0b5a 0x142c04785f91862 0x127430c82170536) (w 0x228c56c87a313e2 0x14001800100ea 0x13c408800300a2 0xa60148888809f)) (q (w 0x1bc00080211145 0x14408804f0052 0x13e00683848053 0x19747838073020d) (w 0x1460d78a170a6a 0x17c00280b10642 0x1be0018029054a 0x186414d8c87009d)))) (q (q (q (w 0x13e001806f093a 0x25dc5238f070121 0x375410586090042 0x1be000804f0006) (w 0x285c03480511015 0xc4c002806f035e 0x5ba037c029009e 0xc037804f05d6)) (q (w 0x1bc0d7877880df 0x1402780010052 0x14b2014c0050a6e 0xb32027c6750a5e) (w 0x15c34685bb0e3a 0x27c6f585050f66 0xa6c42c83c1077e 0xcbc1a983dd0266))) (q (q (w 0xebc20b8185109a 0xc944b389a713e2 0x1eb43d183f90622 0x19a47178a171096) (w 0x1f2c42880690156 0x15e00281af0002 0x2eb4426834d0059 0x1eb43d1896713e2)) (q (w 0x44425821715b2 0x13c02b88490b1e 0x1400088070006 0x1faa016c029109e) (w 0x14bc425852d0cc2 0x9d442480111832 0x14000802d100e 0xa442780030cea))))))) (q (q (q (q (q (q (w 0xbfa001c0050a6e 0x11b4155402989e2 0x125432c8a770246 0xa446b402d8212) (w 0x1ea436789f1005a 0x1e8c4c0895d1176 0x9dc40880330cd2 0xa647280e90c0e)) (q (w 0x31c41a780890f15 0x8ac4e68375196a 0x2413b88110052 0xa600080050006) (w 0xb613e8c6f005d 0x224a019c0690859 0x221c01682e5036e 0x222c3e986c90936))) (q (q (w 0x15ac454402d823a 0x197c33080b710d6 0xb42a98b510cba 0xcaa016c0330a6a) (w 0x203c36782c30822 0x19b43358551101a 0x1c400c82190f52 0x19a4215895b16a2)) (q (w 0x181c034804d12e6 0x203a00cc7c31026 0x2032019c98112ba 0x370c0ca880f0936) (w 0x2032027c7c31026 0x256402480578bb2 0x202c1158535009e 0xb43e188130032)))) (q (q (q (w 0xa400280030002 0x14bc05b80b28033 0xd4236890c805b 0x1e7403e805b0a6a) (w 0x233c5408109018e 0xecc0fd8219040a 0x47444e8b290e46 0xd641188fb0ffa)) (q (w 0x2eb444e874f119d 0x1eb44b380350156 0xd647d87fd15b2 0xd4024c10d116d) (w 0x1400080191046 0x1429b80290006 0x23746188a468033 0xa6002852f0032))) (q (q (w 0xbc0c0807d059d 0x51c0be4035829a 0xbc00687b080b7 0x17c00c402f806a) (w 0x12c43398be2806b 0x319405586c5095e 0xdec19e803b1a16 0x10dc3d087250cc2)) (q (w 0x1eb44b38bad035e 0x158c1c6406f95b2 0x291c297814480e3 0xa6c33a806f00e2) (w 0xa6c643880880df 0x64001800100de 0x1be0148005006a 0xcbc02a83fb07d1))))) (q (q (q (q (w 0xd40d7806f093a 0xa400280190002 0x29c43e28ed08053 0xb601686c8806b) (w 0xb4115849d0d99 0xc0028029054a 0xadc69240198032 0x5dc09a40299902)) (q (w 0x31c46e285131d36 0x2394129888913aa 0x2c085402d8002 0x7ec22f801280df) (w 0x4e33082b90856 0xa61d18c710051 0x144c1dd817706e5 0x4c01484351926))) (q (q (w 0x4e1d18c710002 0x122014c27b1b25 0x4c01488cf0a42 0x9d418d806f0746) (w 0x43048003005a 0x12009c0050032 0x13a016c013186e 0xae477981fb0366)) (q (w 0x6cc40640498cc2 0x2512032c39500ca 0x19bc6248267159a 0x203c40681fb1526) (w 0x1940148537009e 0x9d409586090092 0x14009802d1b7a 0x4e00080190006)))) (q (q (q (w 0xa6406800f1109 0x223c28c834108cd 0x19a43d486cf1752 0x37545238f0704ea) (w 0x1400980190002 0x30645988e2c805b 0xb417583a30d6e 0xb600980190006)) (q (w 0x644448dd502a1 0x12601680010026 0xb402482eb1b89 0x4aa016c0130006) (w 0xb4000801904ea 0x38e40c488168093 0x2b643d486cf1752 0x13c29b82be809f))) (q (q (w 0xbac6ea8afd078a 0x9dc002804906be 0x4c33a80190006 0xb461b802d0002) (w 0x17640834013800a 0xc6c779853700a2 0x1400081af04ea 0x26d2016c0130032)) (q (w 0x32544818193002a 0x102c2f38cf70ad6 0xe8c0098019000a 0x560018067005a) (w 0x30ec14e8501024d 0x26d40ee82fb017e 0x15ac67589030326 0x102c2f3843519ee)))))) (q (q (q (q (q (w 0x141d18067002a 0xb400980190006 0x16477b880c802b 0x39fc19b815c8093) (w 0x1ef440686cf15fa 0x12441189b312b2 0x14dc00a88130f86 0x640d780030c12)) (q (w 0x14000802d0026 0x198405b88a8802b 0x6bc77985350cbe 0x1400a8537114e) (w 0x4e00980190006 0x33ec00ac34f08ad 0x324c29788dd0202 0x27540988c710a2a))) (q (q (w 0x204448f888900ce 0x15ac273402d8a6e 0x140008c37005a 0x2a7c00980190006) (w 0x4d2001c0050026 0x74c0494013874a 0x4e00180670026 0x25da00cc5270005)) (q (w 0x247c424802d8416 0x12600980010c12 0x12602480130095 0x218c2978ef510b5) (w 0x182400985950092 0x182401680050002 0x14d444740138002 0x4c002891f005b)))) (q (q (q (w 0xc29380498002 0xaf474d89b48097 0x4c0238c71134a 0xc00380490742) (w 0x11e00980051406 0x14d410585ab1219 0x14009804b008e 0x247c09540138002)) (q (w 0x149c023c0010026 0x7341b840498006 0x2c2a025c4430896 0x201c51989b91526) (w 0x11c29b82e7085e 0x11e00280030026 0x11c6de855316a1 0x40248013000a))) (q (q (w 0x16ac6de40478cba 0x4c02480470416 0x24a009c0050002 0x27d404540478582) (w 0x19c2f38b7119d6 0x13e16e82408093 0x3ce2028c2750001 0x2e7404287930b02)) (q (w 0x11c42440658416 0x11e02880030256 0x189c20680211109 0x18245ce87931786) (w 0x1440008003008e 0x12200cc019008f 0xccc6344049873e 0x3a6c04e813513ea))))) (q (q (q (q (w 0x12463889491abe 0x11c1cf80050a5e 0x206a024c0030026 0x235429785370a9e) (w 0x4c002804900a3 0x27340ea892e8093 0x11c0248011085e 0x140248d9d0006)) (q (w 0x22dc1368dbc8093 0x4c00180210032 0x140248001008e 0x4002804900ca) (w 0xfac03c815a8027 0x7416882e106e2 0x91200cc0130006 0xc2010c01d065a))) (q (q (w 0x9341e94031803a 0x126643838c808f 0xc032c6050536 0x16c1f5406f8026) (w 0x1fc2238dd71236 0x6202dc01d0392 0x2a046ef802719e2 0x1e412580c90306)) (q (w 0xfe41b88a070f72 0x1e8c39289f100b6 0x22dc3348a0f0f42 0x1a447d87fd0062) (w 0x83c0e48117003a 0xc009802110c6 0x36f4000806f113a 0x233a00cc06f000a)))) (q (q (q (w 0xe94034813f0106 0x2274001801310c6 0x9543d0402180de 0x19c14a82490cd2) (w 0x22dc19683d100d2 0x208c1d281fb000e 0x208c010889d10c6 0xc009806f000a)) (q (w 0x11c44e40098012 0xc615783e48043 0x1bc00c80210011 0x122004c0030002) (w 0xc00982d51906 0x861b884448033 0x11e02581c902d1 0x6400180bd1045))) (q (q (w 0x1429b80130012 0x12c19688068013 0x13a00cc01d008e 0x257442682d1003a) (w 0x1ea44c086cf102a 0x72403486690f46 0x4c00183a5008a 0x7340b840498012)) (q (w 0x13e168801d037a 0x16e4a285030929 0x19e1e0814d0a51 0x27c44c0860700b5) (w 0x202c03486690f46 0x1400480010092 0xb4402784408093 0x12400c404f803a)))))))) (q (q (q (q (q (q (w 0x13200cc0130006 0xe9402288510f96 0x204c3e1804c808b 0xc00080451016) (w 0x2d42022c0090032 0x16e2a9804980d2 0x9242e884791349 0x165462481fb0132)) (q (w 0x223c3c088950ad6 0x2c3c29a87b50a5e 0x1c083832d0cde 0xc009805b1092) (w 0x1e0048001000a 0x8b40ab896305ad 0x9ac1ea835b0786 0xfbc63481c104be))) (q (q (w 0x1c02a82d10796 0x402d8849065a 0x19d40098003000a 0x12440540078012) (w 0x642a98045000e 0x1e00480050002 0x119200cc01d008d 0xd9c3a580270a6a)) (q (w 0x334c2a886510d4e 0x2142fd8d150b5e 0x269c1078607198e 0x1e8c4c089f10f5a) (w 0xc1cd81070cd2 0x40048007000a 0x1162a58182804f 0x260430389f11529)))) (q (q (q (w 0x34a023c6690f46 0x3b41548875031a 0x1e1c3698711082a 0x50439c86a70de6) (w 0x1cb42d689170c9e 0x1e8c4f882010f42 0x19bc1a284051bfe 0x5f409b80fb110e)) (q (w 0x152c2a8804500fa 0x334c023821116a2 0x1f4c44588850c0e 0x4c00e81c9004e) (w 0x1e8c4c087a10e4a 0xc1cd81070cd2 0x40048007000a 0x11e10780a4804f))) (q (q (w 0x65c1208c690271 0x13bc18e404985a2 0x16e01684870586 0x21442e8cd30422) (w 0x15416880470c0e 0x9c2a9859d1db6 0x269c4f889810d9e 0x19a43d687a30f52)) (q (w 0x24001839b020e 0x9e0038001000a 0x73425b80770305 0x19c0a4830f00f2) (w 0x4241a982470246 0x1eb44d3896d101e 0x1341638669003a 0x1f0c5b783ab00d2))))) (q (q (q (q (w 0xc013880b1026 0x400482770026 0xc3c0914027800e 0x152c22f804f0f8a) (w 0x644078085198e 0x269c4b687a313e2 0x83c03486690f5a 0x642a980a48033)) (q (w 0x1eb43d189a71302 0x66034820f0cd2 0x2d447838b91020d 0x66c09740478392) (w 0xdc40be844107d6 0x742a5804500f2 0x1ca022c0470392 0x278478381070a6a))) (q (q (w 0x11e303866f0b3a 0x334c76d805b10b9 0x1ea44f889810d9e 0x181c08386690f46) (w 0xc42a980850422 0x11c44382d10796 0x64405804504ee 0x140008007004e)) (q (w 0x1e00480130006 0x7417083eb0095 0x6f41f584428033 0x6600e8019088a) (w 0x1e0028537000d 0x7ec042854b02e5 0x400483a1020a 0x9e0018013000e)))) (q (q (q (w 0xfdc1b081fb0109 0x20d41a0854b05ca 0x14d40138817042a 0x40048675000a) (w 0x4c003800305aa 0xc63308056804f 0x316a022c3bb18b5 0x114330859d19b2)) (q (w 0x212022c1e305aa 0x20d41fb8553193e 0x11429a881705aa 0x40048005004e) (w 0x60018013000e 0xe1728473108d 0x600285370001 0x212a002c47f04e1))) (q (q (w 0x1e40380111832 0x60c0a4807d1645 0x3dc2a3400982fa 0x9e19181148027) (w 0x203444283a113b9 0x6dc63940459146 0x12e2d38000808f 0x1360008a670311)) (q (w 0x77a027c88d0001 0xd3453d4055809a 0x11a02bc001090a 0x130c45f8d7f0006) (w 0x4244848b10da 0x152c3f486788007 0x19bc16487af08ae 0x1f6443684890006)))))) (q (q (q (q (w 0x196a001c0010986 0x41a68377007e 0x35fc1c38040807f 0x42448cd910de) (w 0xb242a587ae8083 0x1224020866f142a 0x426187d910da 0xe17a80028083)) (q (w 0x43ec82f517e1 0x16e4418000808f 0x19e2ae8505064d 0x1be000876d0ec5) (w 0x121458f4071805a 0x89c3ff40738002 0x19c3ad86f700e6 0x285203ac001090a))) (q (q (w 0x39b41ea8887060e 0x1e8c4c080750cb2 0x41c03881d70cd2 0x9943f640758002) (w 0x4bc62f89f50202 0x41d281c9013a 0x120413087e080ef 0x29e41a3807714ee)) (q (w 0x404084850bd2 0x4040802c80f3 0x7ec31383b480fb 0x1b3c2f985e50ea2) (w 0x1eb43d4888f0e12 0x212418b86690a6a 0x4083848500fa 0x8240bd889280fb)))) (q (q (w 0x29e402d822314ee 0x16e00084850bd2 0x1ea444386cf0091 0x212430686690e0e) (w 0x221403a807d00b6 0x232402e4049820e 0x1c4334849b110e 0x41c02488890216)) (w 0x1543e9880b110a 0x93 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,228),(1,14020543409049236242460),(2,574472490470229949388606972006),(3,815243895154999320),(4,544750443698901163204963303452),(5,824257699197952052),(6,14631403653),(7,4362510361),(8,103915996905512),(9,1764733060227308270370662765346820),(10,887308644407984260),(11,14631403683),(12,106115220471836),(13,125908175724707),(14,106115556016156),(15,9298023796643555967029),(16,869298094524858512),(17,1071972723214041190),(19,1657384041399525393),(20,819754098429009974),(21,125907571744812),(22,109963243167796),(23,66498447197166222656765980),(24,10201522200),(25,15385422310575730163736),(26,139102986535108),(27,2435262985793991778310),(28,162738995732487),(29,170436516552711),(30,1581239),(31,124257431937205),(32,114854889676930531271114796),(33,125906363687014),(34,6714903102896732340248),(35,7084364968206199521308),(36,76169042061281127532347444),(37,101),(38,12147539993),(39,1135006623241912365),(40,10201383009),(41,138549203533920),(42,6845530137),(43,118210050826342),(44,139100503080984),(47,16978903068),(49,106113140523036),(50,16980123692),(51,124259512238176),(52,974901),(53,900803498022609028),(54,4611983285142604193798),(55,1646694),(57,129757003153510),(59,7932969239342190739484),(60,7121204404908397953052),(61,116011027570732),(64,125907571646617),(67,1031434828539928729),(70,1031423831812808851),(75,14831845404),(77,1139494824807071773),(79,11678236816),(88,436884901539946525),(89,100062068129845),(92,990910127736553568),(102,11073413173),(104,13909408017818669506615),(114,1860055370077528117),(120,4612122918173677035561),(122,1031430430157873305),(131,12215287927),(132,102815276302364),(135,12080849015),(143,138552827412505),(144,190),(148,1031434826525966380),(149,12080840756),(161,125908175724690),(165,120406926319644),(170,837756402512576541),(172,2072672),(175,13154664580),(177,8449509606851800801382),(178,9297996775043644186664),(188,9298010295745848385565),(190,990895282853199900),(191,14094540896),(196,1638425),(204,139098422247448),(212,119695462494940364351602694),(216,139103590629472),(219,14832853020),(222,106113677910044),(228,106113677860892),(229,124259512279221),(230,106113677795356),(232,202317387784240),(235,106113677860960),(237,37726371519691933470824748097295008070898148229124),(240,1044961021121700003),(244,115459593748612),(248,1031440325292630162),(250,531457195179876393),(254,10920720216006859235363),(260,1794144),(275,125905155678252),(279,125905424130092),(282,9740317733277711540228),(285,125905155432492),(287,8043699249428670226477),(294,1581243),(296,7121289990348244918368),(304,92919941062758),(306,96218610196582),(312,70126036357782601903415398),(316,37783285591831869718339590),(318,103916398542876),(319,2535593386949162500278119565598726),(320,1532087),(325,1031439775671165030),(333,139101979770924),(339,16980476000),(342,1031434827734229094),(346,8449514115399230496870),(359,120409074065540),(360,12953575611),(362,106115557138476),(367,11437949698034016698423),(368,12953575583),(371,106115557138460),(372,139101174472732),(374,106115557187612),(381,9298154428527721324573),(385,103),(406,106114751733804),(407,139100906020908),(408,139104127590444),(412,732949363068065809792615391240),(419,14093647900),(440,12953575568),(449,208915598368813),(451,130307497500716),(470,105564391079989),(473,2435262984144724336646),(476,99512245125148),(483,109962437779496),(485,106115557187628),(486,9297717515585212448808),(488,138551887888481),(491,138554371571757),(492,139100368953388),(502,12013019161),(504,9297996782744185086015),(505,105556404969513),(506,125907840032812),(515,855787295844098092),(519,124259243827347),(521,116012168413236),(529,53171270007002193249724695823788613638),(536,125908175700070),(555,108312768168068),(556,109412279795844),(575,118210990497894),(576,14362935495),(577,125908175773859),(578,15369789542),(581,125906632220716),(590,139100905971756),(603,112710814679172),(605,120407396073604),(612,129757741736117),(618,138554371514413),(655,1139536611148349484),(660,119860458881048),(686,14832853088),(709,14765260896),(718,563014831117393949),(748,100615515463704),(749,1044959371652808806),(754,128108474212454),(756,128108473950310),(761,125907571605606),(763,1139536613565079654),(782,1067479020399124524),(786,8744788135112648163372),(818,139102986395692),(839,139104060145760),(843,842266049990410284),(848,1031432078149599276),(861,3252489),(871,3481969),(878,1031444174589943852),(891,1062975421308510252),(893,3252519),(899,68726724976695),(900,3547433),(903,4612217479471663783942),(913,3691421716),(914,3383607),(936,1657393389731446829),(939,900808995714924616),(941,8744788135111842758700),(942,4612100379833232891940),(945,129757741654118),(951,756693807639068712),(962,810737003167514676),(1004,125906229436460),(1008,1031433177661751398),(1011,14765736140),(1015,3557179412),(1054,2535593377277755988402031183675398),(1067,7708107968794144530410048858595334),(1075,9335083949869669720108),(1078,1031427680908763180),(1087,970641707263649770357148221446),(1096,63140865363456567636623088149843804166),(1097,119860459110452),(1110,119860459126838),(1124,113945870481970540329541638),(1142,14362935448),(1165,138553096503420),(1168,125908779868256),(1189,14362935393),(1197,68727664984172),(1203,3547457),(1205,4612217479471663898679),(1206,169328750534692),(1215,124259512311955),(1216,3416445),(1217,4612122903329330618397),(1219,3121461),(1225,1387137825644060713),(1235,3547445),(1248,125906363785385),(1281,109962437861416),(1291,64875548508192),(1301,2531446),(1315,1802455),(1331,125907571744870),(1335,14429905049),(1336,16980336836),(1339,14161297540),(1340,1044961022799323269),(1341,15168364722),(1355,562985691509088301),(1369,1062975417483559014),(1375,175926222856224),(1388,3080247),(1397,169328482099236),(1408,16980336794),(1415,1711436584387567645),(1423,1062975421309206692),(1428,3691421732),(1434,68725651202093),(1440,30240126902313),(1452,14362787959),(1457,68723033874473),(1460,1031424932129742981),(1478,125906430894244),(1490,115461003173990),(1495,108314177724548),(1497,1441187619047579689),(1507,9335119980317432512564),(1517,968375087236792473),(1523,1441187618846269481),(1531,15237830327094399754299),(1533,1333091880732508165),(1540,229256563753019),(1559,7971749565248537874576325514248198),(1565,124259512262803),(1568,1031427681110368300),(1581,869298094323679385),(1588,106114550341785),(1594,990912328639078547),(1611,14765711556),(1616,8449446546009173213228),(1621,25502392427),(1631,3375222),(1640,208915598680155),(1642,169335864123445),(1644,99517815881786),(1668,175928370536465),(1683,208922041360492),(1696,574464631308560197744541761668),(1703,15369650377),(1717,208915598680141),(1725,100617461989529),(1727,125908846796933),(1768,1441187618846335024),(1786,1605725),(1787,16980353120),(1799,124258908332215),(1801,119860459274312),(1806,208922041360443),(1807,1387210952025743396),(1808,15369715909),(1825,15369732307),(1836,9335047916673933164724),(1846,15369650309),(1849,109963377385526),(1861,68727396466747),(1864,3080245),(1872,15369732314),(1884,16980082784),(1896,14631403698),(1904,102266795630643),(1931,3959857172),(1958,1441205211434917917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x16e1a6807b0cb5 0x26040018b0f0081 0x16c40786690f46 0x4018848505aa) (w 0x1c1c126880e8083 0x10640680410c1a 0x17600082d51881 0x8f4306870719b1)) (q (w 0x1141738c5b06f2 0x41d0805d085e 0xe8459a805c808b 0x3c445440718aa6) (w 0x1142a980711096 0x41d0805d010e 0x29dc1b6865a808b 0x2e3411e822901ea))) (q (q (w 0x1214020805d8742 0x106000804900aa 0x121402d896b101d 0x1c600080311022) (w 0x13c03ac279100d 0x20343e1803100e2 0x541ba40319022 0xe8c119808d0b82)) (q (w 0x424285e914f2 0x13e0b2884e802b 0xc2ce8f4d1175 0x1eb43d189671302) (w 0x39cc330804f0cd2 0x12143128b1e8007 0xe2038c0010fb2 0x19a446487ad0e12)))) (q (q (q (w 0xc1dc866100e2 0x215a038c001090a 0x6944b3898117ce 0x19a450b87ad0f46) (w 0x103c0a1407b8642 0x1ec03ecb590a06 0x228c3eb884b1142 0xc10483b900e2)) (q (w 0x54242848b0056 0x12402a80410062 0x299c00040038002 0x4401f804e8057) (w 0xe0417880128023 0x9243268bfb06fa 0x2374313802312b6 0x7f43a880270cb6))) (q (q (w 0x1c24367834d00ae 0x1eb43d488bb0e4a 0x183433487070f42 0x198424287df11ae) (w 0x9e2009c00107e6 0x2b643d687090072 0x121433080110026 0x1f413c40118002)) (q (w 0x4445187d71096 0x40158015090a 0x1b3c0e88bb28023 0xc4c3df87bd12ce) (w 0x349c75040138c1a 0x4104860d0026 0xc400880028027 0xe02a80490082))))) (q (q (q (q (w 0x444e848500b9 0x8e29889268023 0x9e015890d00ae 0x1c9449382df14f5) (w 0xfc46e8873b0a62 0x23941908027119e 0xac431890d0022 0x22744118661002a)) (q (w 0x121402a8003116e 0xe640b140038002 0x383a008c001056a 0xf400140278a0a) (w 0x1e141fa88928063 0x196c3ad85070dee 0x42428353004e 0x38747218346807f))) (q (q (w 0x260401f888700f6 0x14d408786690f46 0x21243e9806f111e 0x222444e812b0016) (w 0xfe00080030062 0x212401f810f04f1 0xc4444812b0016 0x2e00187d3113a)) (q (w 0x201fc46b0001 0x16f400040418b86 0x13e2dc80008093 0x202ac4710001) (w 0xe1c00040578c2e 0x1c6114800080bb 0x203ec2230001 0x29e4000407f8b82)))) (q (q (q (w 0x2165e380008107 0x2043cca10001 0x3884000408987ea 0x23673680008117) (w 0x2047ce430001 0x270400040918c3a 0x2560f880008127 0x204cc6dd0001)) (q (w 0x1794000409d8be6 0x28e3f080008143 0x2052c4850001 0x17a400040a79566) (w 0x2ae2fb80008153 0x76a056cb690001 0x248400040af8096 0x2de2648000816b))) (q (q (w 0x205dc7630001 0x120c00040bd8862 0x3061568000817f 0x2061c6a10001) (w 0x89c00040c59a9e 0x32637b8000818f 0x2065c51f0001 0xcc400040cf8fb2)) (q (w 0x356117800081a7 0x206dc23b0001 0x6c00040dd90ce 0x37e09480008037) (w 0x2040c0810001 0x21b400040438086 0x3a60f0800081cf 0x2075cd7f0001)))))) (q (q (q (q (q (w 0xa2c00040ed8362 0x12e02583cc8003 0x304077ca770001 0x624060c0a101d2) (w 0x11c03d880e81d3 0x1f0c408870f00b6 0x29407485d9000e 0x3ba003c09306f6)) (q (w 0x1c0568d7b00e2 0xe5c5ed8022800f 0x3040c488228047 0x1c060890d0046) (w 0xc005834b0062 0x27c13282988007 0x5f40de81cd00d6 0x20c00e81b70296))) (q (q (w 0x2a4045832d014a 0x22c03f40078186 0x29c26a807e8017 0x23a00ec0a9014a) (w 0x1462011c347012e 0x52c2a440318116 0x2440458048808f 0x354052827108b2)) (q (w 0x115a035c0db018e 0x30c00385db04c2 0xeac24080a90106 0x29404b80190172) (w 0x3640aa4007813a 0xb3c090854905c2 0x2c28280670aba 0x6605280a90106)))) (q (q (q (w 0x38c3e1806d100d 0xd7c00380190e46 0x1414023845680e3 0x30c6a0800b04c2) (w 0x27405280a90106 0x3c1d64047812e 0x42413e800880f7 0x34455f880f0346)) (q (w 0x259c03d8811100e 0x25c02386690f5a 0x14403883a900d2 0x12ea004c00306be) (w 0x1414033855d18ea 0x20c6a0800b04c2 0x11e04e80a50152 0x19a400787c31191))) (q (q (w 0xea40048047075a 0xc034835f00e2 0x2e4476400980a2 0x1f2c13f4047812e) (w 0x74023860d16c6 0x274028800300d2 0x1b442540098012 0x228c3eb80070032)) (q (w 0x212a003c35f0052 0x24003801d16c6 0x387a003c0510006 0x1a40fd8a2b049a) (w 0x1c06680291146 0x1e33a800306be 0x1c409809d0311 0x334026888a8013))))) (q (q (q (q (w 0x1c40988a50012 0x39c1ec8456800f 0x2ac3f34009893a 0x47a00ccdf7016a) (w 0x12c13b827108fe 0x29424380a1013a 0x208c0c480071046 0x2406e4007800e)) (q (w 0xba2004c0d30192 0x67406c888902aa 0x48458083ed077a 0xa9c75c808500ce) (w 0x66400c81888053 0x21a003c00700a2 0x2ebc1a9804119aa 0xd5c05e401986ae))) (q (q (w 0x3240048a770f0a 0x2e92023c0a501a6 0x2402380890826 0x7ec0204047814a) (w 0x605b8000809b 0x141453b8089002d 0x269c00c865b002f 0xf400340198f5a)) (q (w 0x1c6021800680cf 0xc0078067075a 0x1ee02183ac80cf 0x19a401380330f45) (w 0xce2fc805d0a52 0x29406480190cd1 0x2940198069000e 0x208c0018069000e)))) (q (q (q (w 0x2d8c403401980ce 0x1c403a40118022 0x1f0c00c80111022 0x1a400380671046) (w 0xf446940118006 0x1c074888b001e 0x3b42008c0111026 0xd2c0e5801980ae)) (q (w 0x1440528029054e 0xa6003801100b2 0xa4007803d00f5 0x1e003801100b2) (w 0xa007c0cf1af5 0x29dc06240119116 0xa604e80c701b6 0x23a45ed853111dd))) (q (q (w 0x4401583970696 0x32fa019c0070006 0x198445e866f17ee 0x4445288fb00b6) (w 0x682028c0a50006 0x31a425d80d901ae 0x98432d8371013e 0xa5c282806104ca)) (q (w 0x354196800b053e 0x2941d280a90106 0x14140624059800e 0x16e050809d00d6) (w 0x12ea030c0591406 0x294064807312fe 0x152c2a9802e80cf 0xbe2fc805d0d02))))))) (q (q (q (q (q (q (w 0x7ec32d833b06c5 0xbc064806714ee 0x29416883cb080e 0x14d44604067800e) (w 0x35ac057866f00e3 0x1fbc10681ff1956 0x33440338ee11c3e 0x1e8c4c087ad134e)) (q (w 0x19a43d087250076 0x186030806900b6 0x8244b681fb00e5 0x256c3d685f9134e) (w 0x1a4426866f0cd2 0x1d62ae858a80cf 0xec03680e51179 0x19c74887a10e4a))) (q (q (w 0x1640308063049a 0x25fc22b4059800e 0x35406186970016 0x18605280a90106) (w 0xb3c1b1808b0099 0x32453b865b0676 0x29413e8109005e 0x2c4501402f800e)) (q (w 0x269c4c0802f009b 0x7c33487ad0f46 0xbe02c806900c2 0x24144c181b7148d) (w 0x2cc29788d71182 0x2a406a800b0a6a 0x224441e4061814a 0x1e8c4c087a101ca)))) (q (q (q (w 0x108a031c0690cd2 0x18c42688a1117a 0x34246688cab1ad6 0x1c944b389810076) (w 0x19a43d087ad0f46 0xbc7708061003e 0x14402c80690052 0x354104800a805f)) (q (w 0x12ea005c0a50152 0x14144bf80bf011a 0x2ca40bf88ac80b3 0x10404c81fb14ee) (w 0x29402c80c90116 0x17469387e68083 0x29402c80410bf2 0x19e45e806c80c3))) (q (q (w 0xc470e8097109a 0x260401d80610412 0x19a43d087a30e4a 0x144034802f0016) (w 0x2c02d83d08017 0x16e02e891a805f 0x10605280590082 0x1ac063804f02bd)) (q (w 0x1d402d80c900e6 0x233c1d988e503ae 0x23ec45b802f0082 0x1c052800b0ffa) (w 0x54022400b80a2 0xbe00381170022 0x120405182850039 0x72417680770882))))) (q (q (q (q (w 0x10600383a50102 0x164523805505f5 0x14bc0fd890500fe 0x154c29a88a90eba) (w 0x29404080a90082 0x2d8c5014041800e 0xb44017804100de 0xa1c09a40418016)) (q (w 0x1dc24080a3003a 0x1c1d280810392 0x13e0fd801c808b 0x154c29a88a90eba) (w 0x1160038081008a 0x7ec34089871c3d 0x2ec04e8df50bf2 0xe0c4264051807e))) (q (q (w 0x1e8c4d389811326 0x3b8402286690f5a 0x2c020802f00d2 0x9dc29a804a805f) (w 0x1044c988628083 0x19a43d689a7067a 0x22dc47d80030cc2 0x23a2017c00b005e)) (q (w 0xc008802b0a6a 0x12dc1eb80488083 0x196c167835b0116 0x20c00e807d14ee) (w 0x1c3a00ec0a50152 0x7c022c7cb10a2 0x1040348b63003a 0x235c54b88c0803f)))) (q (q (q (w 0x7c02885350166 0x2d04431401f8082 0xecc4674049803a 0x22dc47280490097) (w 0x10400f87fd11f6 0x234a00fc00b005e 0x1c1c45e824d0026 0x23ec00a88510c1a)) (q (w 0x1c0018011114a 0x112001c01f0016 0x22da009c06916c6 0x9341d680130092) (w 0x56001800b003a 0xe940bc82510041 0x7600381d700f2 0x2d8c3068e8b1099))) (q (q (w 0x75c029802180d2 0x2c1af801d000e 0x7600f80150006 0x228a00fc04f15d5) (w 0x7c3eb88a50e1e 0xc00580691456 0x12c472401f803a 0x7c3fe88fb116e)) (q (w 0x7e00e80150006 0xda009c0130759 0x1ff447d88b707e2 0x7400f83ad0026) (w 0xe0058003002a 0x174006400b807a 0x9c32d80170192 0x18a009c0a506a6)))))) (q (q (q (q (q (w 0x32ac6b58071067e 0x1c244c08d090072 0x19a43d687a312ce 0x4c1d680690052) (w 0x1c00780430022 0xce200ac00b0006 0x1aec37d8025046a 0x1c245f381a912da)) (q (w 0x1eb40da8967134e 0xc843348f17142e 0x543fe8863119e 0xeb4034837b022e) (w 0x3c008800b0026 0x560018043000e 0x5e42687db00cd 0x2d404880db0edd))) (q (q (w 0xf1c05d809d01be 0x59c604401d90b6 0x19a478b8a170f46 0x1a400b801d0642) (w 0x269c617887e802f 0x3840d681a512ce 0x3c5c19f8a170f5a 0x218c46783210cd2)) (q (w 0x1a400b87fd11f6 0x29bc0118011075a 0x1c0078013002a 0x2e00580030086) (w 0xa007c0330005 0x7d446740118502 0x44034802110c6 0xc005800f0086)))) (q (q (q (w 0x384a005c0650007 0x1a3c2b1800f8a6a 0x2ec19786650536 0x2132008c00301a6) (w 0x2144425884f0766 0x4c7a683ac8027 0x1eb439289670076 0x41c01686690f42)) (q (w 0x32c02f80d30176 0x4404d80a50012 0xc02f80070016 0x1c026809a8013) (w 0x32c06980bb00be 0x24023800b00f6 0x1404e40098006 0x8fa002c0a50142))) (q (q (w 0xfc04e80ab14e2 0x12004c0090006 0x291a002c0070102 0x14d43ab400b8ac6) (w 0x4e1ac835b0023 0x4c72c808b192d 0x14281808d14f6 0x1600180a50016)) (q (w 0x14207801b03d1 0x160528503011a 0x1e00380810011 0x1600380051295) (w 0x6c004c0eb0975 0x14142b18c3b017a 0x15c039400b814a 0x145c01a8507012a))))) (q (q (w 0x3a009c00b0116 0xac00580130aea 0xc0ac8003000a 0x2f41ab8008800b) (w 0x262828563174a 0x2e00280030062 0xc2ba80091da1 0xd5c0068010801f)) (q (w 0x2c2ba800f06aa 0xc0028009000e 0xd2c00c8000800f 0x3b2000c0030012) (w 0x140048001000e 0x3030006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h63 h64 h74 h106 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,Z1558,Z2758⟩,⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z995 u28 28) u52 52),Z1813,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z523,(R Z4102 u63 63),Z523,Z523⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z3508⟩,⟨(R Z703 u74 74),(R Z1365 u28 28),(R u44 Z2446 44),Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,Z1591,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,Z1023,(R Z1869 u108 108),Z3322⟩,⟨⟨Z557,Z4140,Z557,Z557⟩,(R u56 Z1200 56),Z2196,Z3569⟩,⟨(R Z754 u111 111),Z1432,(R u121 Z2523 121),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3975,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z912,Z1653,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1097 u30 30),(R u37 Z1906 37),Z3380⟩,⟨(R Z625 u5 5),(R u57 Z1244 57),(R u37 Z2285 37),Z3617⟩,⟨Z790,(R Z1496 u125 125),(R Z2591 u122 122),Z3881⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,Z947,Z1724,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z446,Z4073,Z446,Z446⟩,Z1129,(R u37 (R u7 Z1971 7) 37),Z3439⟩,⟨Z656,Z1296,Z2359,Z3689⟩,⟨Z811,Z1539,(R Z2644 u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R Z1577 u63 63),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1000,Z1825,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,Z1182,(R u121 Z2102 121),Z3515⟩,⟨(R u7 Z710 7),(R Z1389 u123 123),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1597,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z340 7),Z4038,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u37 Z1876 37),Z3327⟩,⟨⟨Z577,(R Z4146 u63 63),Z577,Z577⟩,Z1210,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3577⟩,⟨Z768,(R Z1443 u124 124),Z2547,Z3862⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z917,(R Z1657 u128 128),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z389 1),Z4058,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1105,(R u37 Z1911 37),Z3386⟩,⟨Z631,(R u57 Z1253 57),(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨Z796,Z1527,Z2607,Z3898⟩⟩,⟨⟨⟨Z188,Z4000,Z188,Z188⟩,Z954,Z1750,(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R Z462 u42 42),Z4079,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),Z3458⟩,⟨(R Z673 u30 30),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2366 106),Z3716⟩,⟨Z833,Z1543,Z2677,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,Z1582,Z2770⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4023,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1009,(R u44 Z1836 44),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,(R u56 Z1191 56),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3525⟩,⟨(R u7 Z722 7),(R Z1393 u123 123),(R (R Z2487 u108 108) u128 128),Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3965,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,(R (R Z1627 u28 28) u30 30),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,(R u37 Z1883 37),Z3335⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4152 u63 63),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,Z1222,(R u60 (R u44 Z2231 44) 60),Z3596⟩,⟨Z775,Z1447,(R (R Z2565 u52 52) u58 58),Z3867⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,Z926,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),(R Z4064 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1117,(R u101 Z1933 101),Z3412⟩,⟨Z641,(R u121 Z1271 121),Z2343,Z3645⟩,⟨Z800,Z1531,(R Z2618 u52 52),Z3902⟩⟩,⟨⟨⟨Z264,Z4004,Z264,Z264⟩,Z964,(R u106 Z1755 106),(R u57 Z3124 57)⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,(R u7 Z1149 7),(R u56 Z2028 56),Z3477⟩,⟨Z680,(R Z1336 u122 122),Z2370,Z3763⟩,⟨(R u65 Z847 65),Z1547,(R (R Z2695 u120 120) u124 124),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3949,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,Z1586,Z2797⟩,⟨⟨(R u71 Z327 71),Z4028,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1019,(R Z1865 u108 108),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,Z1196,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3563⟩,⟨(R u71 Z739 71),Z1425,(R u57 Z2497 57),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4049 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1891 101),Z3352⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,(R Z1233 u120 120),(R u60 (R u44 Z2243 44) 60),Z3613⟩,⟨Z783,(R Z1472 u30 30),Z2583,Z3875⟩⟩,⟨⟨⟨Z179,Z3989,Z179,Z179⟩,Z940,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z430 65),Z4068,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1125,(R u101 Z1939 101),Z3424⟩,⟨(R Z649 u69 69),(R u121 Z1279 121),(R Z2354 u42 42),Z3665⟩,⟨Z804,Z1535,Z2632,Z3906⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,Z971,Z1765,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,(R u71 Z1165 71),Z2055,Z3500⟩,⟨(R Z699 u74 74),(R (R Z1340 u74 74) u122 122),(R u106 Z2374 106),Z3776⟩,⟨Z859,Z1553,Z2753,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3938 u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,Z869,Z1559,Z2760⟩,⟨⟨(R Z297 u69 69),(R Z4016 u63 63),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z996 u28 28) u52 52),Z1814,Z3204⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,(R u71 Z1174 71),(R u121 (R u106 Z2093 106) 121),Z3509⟩,⟨(R Z704 u74 74),(R Z1366 u28 28),(R u44 Z2448 44),Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3958,(R u1 Z40 1),(R u1 Z40 1)⟩,Z894,Z1592,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u7 Z336 7),Z4035,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1025,(R Z1870 u108 108),Z3323⟩,⟨⟨(R u44 Z559 44),Z4141,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u56 Z1201 56),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3570⟩,⟨Z758,Z1434,(R u121 Z2529 121),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3978,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,(R Z1654 u128 128),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z370 71),Z4054,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1098 u30 30),(R u37 Z1907 37),Z3382⟩,⟨Z626,(R u57 Z1245 57),(R u101 Z2307 101),Z3619⟩,⟨Z791,(R Z1497 u125 125),(R Z2592 u122 122),Z3895⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,Z948,Z1728,(R u57 Z3013 57)⟩,⟨⟨Z452,Z4074,Z452,Z452⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),Z3445⟩,⟨Z659,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u106 Z2361 106),Z3690⟩,⟨(R u1 Z814 1),Z1540,(R Z2645 u123 123),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R Z1579 u63 63),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1002,(R u44 Z1827 44),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z535,Z4109,Z535,Z535⟩,Z1184,(R u121 Z2106 121),Z3519⟩,⟨(R u7 Z713 7),(R Z1390 u123 123),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,Z1598,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z341 7),Z4039,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1049 u5 5),(R u37 Z1879 37),Z3328⟩,⟨⟨(R Z593 u74 74),Z4147,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1213,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z770,(R Z1444 u124 124),Z2548,Z3863⟩⟩,⟨⟨⟨Z155,Z3982,Z155,Z155⟩,Z919,(R Z1658 u128 128),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z392 1),Z4059,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1106,(R u37 Z1913 37),Z3388⟩,⟨Z632,(R u121 Z1265 121),Z2329,Z3635⟩,⟨Z797,Z1528,Z2613,Z3899⟩⟩,⟨⟨⟨Z189,Z4001,Z189,Z189⟩,Z956,(R u106 Z1752 106),(R u57 Z3110 57)⟩,⟨⟨(R Z464 u42 42),Z4080,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u7 Z1143 7),Z2011,Z3469⟩,⟨(R Z675 u30 30),Z1315,(R u106 Z2367 106),Z3745⟩,⟨(R u65 Z840 65),Z1544,Z2683,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,Z1583,Z2771⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1012,(R Z1841 u52 52),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z544,Z4118,Z544,Z544⟩,Z1193,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3530⟩,⟨(R u7 Z725 7),Z1421,Z2488,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3966,(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,(R u37 Z1885 37),Z3337⟩,⟨⟨(R Z597 u108 108),Z4153,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1225,(R u60 (R u44 Z2233 44) 60),Z3609⟩,⟨Z777,(R Z1468 u30 30),(R Z2566 u58 58),Z3868⟩⟩,⟨⟨⟨Z163,Z3986,Z163,Z163⟩,Z932,(R u37 (R u1 Z1677 1) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z410,Z4065,Z410,Z410⟩,Z1118,(R u101 Z1936 101),Z3415⟩,⟨Z644,(R u121 Z1274 121),Z2345,Z3651⟩,⟨Z801,Z1532,(R Z2619 u52 52),Z3903⟩⟩,⟨⟨⟨Z267,Z4005,Z267,Z267⟩,Z966,(R u106 Z1756 106),(R Z3129 u63 63)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R u71 Z1158 71),(R u56 Z2030 56),Z3488⟩,⟨Z682,(R (R Z1337 u74 74) u122 122),Z2371,Z3769⟩,⟨(R u65 Z849 65),Z1550,(R (R Z2698 u120 120) u124 124),Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z887,Z1588,Z2798⟩,⟨⟨(R u71 Z328 71),Z4029,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1020,(R Z1866 u108 108),Z3317⟩,⟨⟨(R u44 Z550 44),Z4129,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u56 Z1197 56),Z2170,Z3564⟩,⟨(R u71 Z742 71),Z1426,(R u57 Z2503 57),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,Z1633,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u101 Z1898 101),Z3353⟩,⟨⟨Z605,(R Z4161 u63 63),Z605,Z605⟩,Z1235,Z2276,Z3614⟩,⟨Z785,Z1473,Z2586,Z3876⟩⟩,⟨⟨⟨Z181,Z3991,Z181,Z181⟩,Z943,(R u101 (R u65 Z1703 65) 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z431 65),Z4069,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1126,(R u101 Z1941 101),Z3427⟩,⟨(R Z651 u69 69),(R u121 Z1280 121),(R Z2355 u42 42),Z3666⟩,⟨Z805,Z1536,Z2633,Z3907⟩⟩,⟨⟨⟨Z289,Z4010,Z289,Z289⟩,Z982,Z1773,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,(R u71 Z1167 71),(R Z2060 u120 120),Z3501⟩,⟨(R Z700 u74 74),Z1341,Z2375,Z3778⟩,⟨Z864,Z1554,(R u56 Z2754 56),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,Z1564,Z2762⟩,⟨⟨(R u7 Z304 7),Z4017,(R u7 Z304 7),(R u7 Z304 7)⟩,Z997,Z1817,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z526,Z4106,Z526,Z526⟩,(R u71 Z1175 71),(R u121 (R u106 Z2096 106) 121),Z3510⟩,⟨Z705,Z1384,Z2450,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3959 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1594,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u7 Z337 7),Z4036,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1028,(R u37 Z1873 37),Z3324⟩,⟨⟨(R u44 Z564 44),Z4142,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u56 Z1202 56),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3572⟩,⟨Z761,Z1437,(R Z2537 u117 117),Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3979 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z914,(R Z1655 u128 128),(R u57 Z2920 57)⟩,⟨⟨Z386,Z4055,Z386,Z386⟩,(R Z1100 u30 30),(R u37 Z1908 37),Z3384⟩,⟨Z628,(R u57 Z1248 57),(R u101 Z2311 101),Z3620⟩,⟨Z794,(R Z1498 u125 125),(R Z2593 u122 122),Z3896⟩⟩,⟨⟨⟨Z186,(R Z3998 u63 63),Z186,Z186⟩,Z950,(R Z1734 u42 42),(R u57 Z3014 57)⟩,⟨⟨Z454,Z4077,Z454,Z454⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),Z3449⟩,⟨Z663,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u106 Z2362 106),Z3691⟩,⟨(R u1 Z817 1),Z1541,(R Z2646 u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,Z1580,(R u56 Z2768 56)⟩,⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1003,(R u44 Z1829 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z538,Z4112,Z538,Z538⟩,Z1187,(R u121 Z2109 121),Z3521⟩,⟨(R u7 Z716 7),(R Z1391 u123 123),(R (R Z2485 u111 111) u128 128),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1603,(R Z2832 u63 63)⟩,⟨⟨(R u7 Z342 7),Z4040,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1050,(R u37 Z1880 37),Z3331⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4148,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,Z1219,(R u44 Z2228 44),Z3589⟩,⟨Z772,(R Z1445 u124 124),(R (R Z2562 u52 52) u58 58),Z3864⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,Z922,Z1659,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z395 1),Z4060,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1109,(R u37 Z1914 37),Z3390⟩,⟨Z635,(R u121 Z1268 121),Z2332,Z3639⟩,⟨Z798,Z1529,(R Z2615 u52 52),Z3900⟩⟩,⟨⟨⟨Z190,Z4002,Z190,Z190⟩,Z958,(R u106 Z1753 106),(R u57 Z3111 57)⟩,⟨⟨(R Z466 u42 42),Z4083,(R Z466 u42 42),(R Z466 u42 42)⟩,(R u7 Z1146 7),(R u56 Z2023 56),Z3471⟩,⟨(R Z676 u30 30),Z1319,(R u106 Z2368 106),Z3746⟩,⟨(R u65 Z843 65),Z1545,Z2689,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z882,Z1584,Z2773⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1017,Z1845,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z545,Z4120,Z545,Z545⟩,Z1194,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3531⟩,⟨(R u71 Z733 71),Z1422,(R u57 Z2490 57),Z3829⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3967,(R Z87 u74 74),(R Z87 u74 74)⟩,Z906,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z363 71),Z4045,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1072 u69 69) u117 117),(R u37 (R Z1888 u5 5) 37),Z3339⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4156,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R Z1231 u120 120),(R u60 (R u44 Z2240 44) 60),Z3610⟩,⟨Z778,(R Z1469 u30 30),(R (R Z2567 u52 52) u58 58),Z3873⟩⟩,⟨⟨⟨Z164,Z3987,Z164,Z164⟩,Z935,(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1123,(R u101 Z1937 101),Z3417⟩,⟨(R Z646 u69 69),(R u121 Z1276 121),Z2349,Z3658⟩,⟨Z802,Z1533,Z2621,Z3904⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,Z969,(R u106 Z1758 106),Z3158⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,(R u71 Z1161 71),(R u56 Z2031 56),Z3491⟩,⟨Z688,(R (R Z1338 u74 74) u122 122),(R u106 Z2372 106),Z3773⟩,⟨(R u65 Z851 65),Z1551,(R u37 Z2703 37),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,Z889,Z1589,Z2799⟩,⟨⟨(R u71 Z330 71),Z4032,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1021,Z1867,Z3319⟩,⟨⟨Z551,(R Z4130 u63 63),Z551,Z551⟩,(R u56 Z1198 56),(R u44 Z2179 44),Z3566⟩,⟨(R u71 Z745 71),Z1428,Z2511,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3973,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,Z1634,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4051,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1080,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3359⟩,⟨⟨Z609,(R Z4167 u63 63),Z609,Z609⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3615⟩,⟨Z787,Z1474,(R Z2588 u122 122),Z3877⟩⟩,⟨⟨⟨Z182,Z3992,Z182,Z182⟩,Z944,(R u101 (R u65 Z1704 65) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z436 u74 74),Z4071,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1127,Z1957,Z3430⟩,⟨Z652,Z1282,(R u106 Z2356 106),Z3668⟩,⟨Z808,Z1537,(R Z2641 u123 123),Z3908⟩⟩,⟨⟨⟨Z290,Z4011,Z290,Z290⟩,(R (R Z992 u28 28) u52 52),Z1787,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,(R u71 Z1169 71),(R Z2061 u120 120),Z3505⟩,⟨(R Z701 u74 74),(R Z1363 u28 28),Z2379,Z3780⟩,⟨Z865,Z1555,(R u56 Z2755 56),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,Z1565,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,Z999,Z1818,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1177,(R u121 (R u106 Z2100 106) 121),Z3512⟩,⟨(R u7 Z707 7),Z1388,(R u44 Z2453 44),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1595,Z2806⟩,⟨⟨(R u7 Z339 7),Z4037,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1038,(R u37 Z1875 37),Z3325⟩,⟨⟨(R Z567 u28 28),Z4145,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1209,(R (R Z2220 u108 108) u123 123),Z3574⟩,⟨Z764,(R Z1442 u124 124),Z2541,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z916,(R Z1656 u128 128),(R u57 Z2922 57)⟩,⟨⟨Z387,Z4057,Z387,Z387⟩,(R Z1102 u30 30),(R u37 Z1910 37),Z3385⟩,⟨Z629,(R u57 Z1251 57),(R u101 Z2320 101),Z3632⟩,⟨Z795,(R Z1499 u125 125),Z2594,Z3897⟩⟩,⟨⟨⟨Z187,Z3999,Z187,Z187⟩,Z952,(R u106 Z1749 106),(R u57 Z3015 57)⟩,⟨⟨Z457,(R Z4078 u63 63),Z457,Z457⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),Z3456⟩,⟨Z665,(R (R Z1312 u28 28) u58 58),Z2365,Z3696⟩,⟨(R u1 Z821 1),Z1542,Z2676,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,Z1581,(R u56 Z2769 56)⟩,⟨⟨(R u7 Z316 7),Z4022,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1008,Z1831,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z540,(R Z4113 u63 63),Z540,Z540⟩,(R u56 Z1189 56),(R u106 Z2148 106),Z3524⟩,⟨(R u7 Z719 7),(R Z1392 u123 123),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1606,Z2850⟩,⟨⟨(R u7 Z343 7),Z4042,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,(R u37 Z1882 37),Z3333⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4151,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,Z1220,(R u60 (R u44 Z2229 44) 60),Z3591⟩,⟨Z774,(R Z1446 u124 124),(R (R Z2563 u52 52) u58 58),Z3866⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,Z924,(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z396 1),Z4063,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1112,(R u101 Z1932 101),Z3401⟩,⟨Z637,(R u121 Z1270 121),Z2339,Z3644⟩,⟨Z799,Z1530,(R Z2616 u52 52),Z3901⟩⟩,⟨⟨⟨Z247,Z4003,Z247,Z247⟩,Z961,Z1754,(R u57 Z3112 57)⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u7 Z1148 7),(R u56 Z2025 56),Z3472⟩,⟨(R Z678 u30 30),Z1325,Z2369,Z3756⟩,⟨(R u65 Z845 65),Z1546,(R (R Z2694 u120 120) u124 124),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z883,Z1585,Z2796⟩,⟨⟨(R u71 Z321 71),Z4027,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1018,Z1857,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u56 Z1195 56),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3534⟩,⟨(R u71 Z736 71),Z1423,(R u57 Z2493 57),Z3830⟩⟩,⟨⟨⟨Z88,Z3968,Z88,Z88⟩,Z907,(R (R Z1631 u28 28) u64 64),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z364 71),Z4048,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1890 101),Z3351⟩,⟨⟨Z599,(R Z4157 u63 63),Z599,Z599⟩,(R Z1232 u120 120),(R u60 (R u44 Z2242 44) 60),Z3612⟩,⟨Z780,(R Z1470 u30 30),Z2577,Z3874⟩⟩,⟨⟨⟨Z178,Z3988,Z178,Z178⟩,Z938,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z427 65),Z4067,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1124,(R u101 Z1938 101),Z3420⟩,⟨(R Z647 u69 69),(R u121 Z1277 121),(R Z2351 u42 42),Z3663⟩,⟨Z803,Z1534,Z2626,Z3905⟩⟩,⟨⟨⟨Z285,Z4007,Z285,Z285⟩,Z970,Z1761,Z3166⟩,⟨⟨Z509,Z4091,Z509,Z509⟩,(R u71 Z1163 71),Z2033,Z3496⟩,⟨Z694,(R (R Z1339 u74 74) u122 122),(R u106 Z2373 106),Z3775⟩,⟨(R u65 Z856 65),Z1552,(R u37 Z2710 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,Z1590,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4033 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1022,(R Z1868 u108 108),Z3321⟩,⟨⟨(R u44 Z553 44),(R Z4131 u63 63),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1199,Z2185,Z3568⟩,⟨(R u71 Z748 71),Z1431,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,Z1635,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4052,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1083,Z1905,Z3376⟩,⟨(R Z621 u5 5),(R u57 Z1242 57),(R u37 Z2284 37),Z3616⟩,⟨Z788,(R Z1495 u125 125),(R Z2589 u122 122),Z3879⟩⟩,⟨⟨⟨Z183,Z3993,Z183,Z183⟩,Z945,Z1712,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z443,Z4072,Z443,Z443⟩,Z1128,(R u37 (R u7 Z1962 7) 37),Z3437⟩,⟨Z653,Z1288,Z2358,Z3670⟩,⟨Z809,Z1538,(R Z2642 u123 123),Z3909⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R (R Z994 u28 28) u52 52),Z1799,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z522,(R Z4101 u63 63),Z522,Z522⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z3506⟩,⟨Z702,(R Z1364 u28 28),Z2435,Z3783⟩,⟨Z866,Z1556,(R u56 Z2757 56),Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
