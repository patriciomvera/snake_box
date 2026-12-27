import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2287667 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597596) (lf 155653) (lf 155653)) (lf 11745419427) (lf 98531217821735768159698950) (lf 2105583)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 6107619411) (lf 68727664902236)) (node (node (lf 84023517546408279781031942) (lf 123159664394326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015642742935) (lf 12839366271999406669900) (lf 3326223)) (node (lf 14966579355) (lf 106115691372719) (lf 9445746397715736690848) (lf 3342703))) (node (node (node (lf 2483101701) (lf 13087637548) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 1925325) (lf 679987)) (node (node (lf 3288604689) (lf 589891) (lf 3288604689) (lf 3288604689)) (lf 1369121227842879504) (lf 16443449557) (lf 69827176546366)) (node (lf 10805780631) (lf 12953526455) (lf 139103053652125) (lf 3227943)) (node (lf 88521357631641) (lf 9371810785588483047582) (lf 61029808365639) (lf 12885426183))) (node (node (node (lf 1122439) (lf 1474632) (lf 1122439) (lf 1122439)) (lf 26941055131685) (lf 15906513101) (lf 9224480056518695862450)) (node (node (lf 369322658980085779) (lf 16913031292) (lf 369322658980085779) (lf 369322658980085779)) (lf 12953460881) (lf 119311441764505) (lf 17249067261)) (node (lf 120407060603027) (lf 855786745484361882) (lf 140202833862875) (lf 3178821)) (node (lf 8264866511433774596240) (lf 141300197744801) (lf 15906726059) (lf 819207))) (node (node (node (lf 1207006484530044932) (lf 13893025846) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 130303739125901) (lf 1958095) (lf 8523833403)) (node (node (lf 14295441541) (lf 15033172047) (lf 14295441541) (lf 14295441541)) (lf 12416622771) (lf 14832853203) (lf 3285391)) (node (lf 2214846491) (lf 35738356211759) (lf 53332622934048) (lf 3227987)) (node (lf 55528357404707) (lf 46734412161093) (lf 139104127639725) (lf 10201137176)))) (node (node (node (node (lf 1106053) (lf 14228357204) (lf 1106053) (lf 1106053)) (lf 819750800901554310) (lf 44535120437257) (lf 2105581)) (node (node (lf 1433735) (lf 139650460008506) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 14430150867) (lf 68726725247036)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925142) (lf 139103322218715) (lf 3326231)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 7181475939) (lf 10200743943))) (node (node (node (lf 1122437) (lf 116559775957036) (lf 1122437) (lf 1122437)) (lf 96218878664867) (lf 1925315) (lf 2007267)) (node (node (lf 9731940489) (lf 1695939) (lf 9731940489) (lf 9731940489)) (lf 12953460911) (lf 47834326425623) (lf 141304358756543)) (node (lf 119307817394327) (lf 12416622745) (lf 53332690034775) (lf 3178801)) (node (lf 123705863954585) (lf 35738356260913) (lf 56631426072614) (lf 1597575))) (node (node (node (lf 1122313) (lf 14362771542) (lf 1122313) (lf 1122313)) (lf 33538393350181) (lf 13758931085) (lf 138554908508340)) (node (node (lf 10403111059) (lf 1695816) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 119311374647448) (lf 17249067201)) (node (lf 981871590655615122) (lf 1126002723126591642) (lf 140202833862815) (lf 3227975)) (node (lf 3422855203) (lf 1153027620231053472) (lf 1941613) (lf 16912449543))) (node (node (node (lf 112710479126669) (lf 12214632502) (lf 112710479126669) (lf 112710479126669)) (lf 1062946280693907596) (lf 53331750363153) (lf 16980599019)) (node (node (lf 14295670941) (lf 835663) (lf 14295670941) (lf 14295670941)) (lf 1098979476296319140) (lf 16846151899) (lf 3178761)) (node (lf 2080595991) (lf 69823350956063) (lf 123710025212113) (lf 3195229)) (node (lf 12148056227) (lf 55530236715013) (lf 139104127393965) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 1278054) (lf 1204359) (lf 1204359)) (lf 1450151) (lf 43985364615176) (lf 2105553)) (node (node (lf 927837191354318982) (lf 13893107776) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 14698569875) (lf 1153060609606910172)) (node (node (lf 7895918115861830975622) (lf 139653010145376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 123709890928845) (lf 3326235)) (node (lf 53330676293663) (lf 140200551866543) (lf 128658095751330) (lf 11543085063))) (node (node (node (lf 1351813) (lf 11543560236) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 5436448837) (lf 2023651)) (node (node (lf 10805715081) (lf 14362894422) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 51682885550102) (lf 140204310388927)) (node (lf 1269787) (lf 34638710399019) (lf 53332690001951) (lf 3195197)) (node (lf 123705863938201) (lf 35737953509409) (lf 7449976939) (lf 1105999))) (node (node (node (lf 40133852274697) (lf 16912908412) (lf 40133852274697) (lf 40133852274697)) (lf 59927477723173) (lf 1695823) (lf 139654554370230)) (node (node (lf 14295441555) (lf 819272) (lf 14295441555) (lf 14295441555)) (lf 12550840499) (lf 6376104027) (lf 141304224555201)) (node (lf 121506840682651) (lf 68723839311917) (lf 140202699579551) (lf 3244363)) (node (lf 11208532131) (lf 581699) (lf 68726792429645) (lf 10470227992))) (node (node (node (lf 918820095555379332) (lf 105565599039546) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719403) (lf 123709085556881) (lf 17114816731)) (node (node (lf 17044108140563) (lf 17046683727) (lf 17044108140563) (lf 17044108140563)) (lf 34638307680279) (lf 1810525) (lf 3178765)) (node (lf 6375858207) (lf 69823216705567) (lf 123710025113761) (lf 3277151)) (node (lf 12148056197) (lf 97926090784102505085681668) (lf 69826438291503) (lf 138548666662936)))) (node (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (lf 1515685) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 5435957261) (lf 12885721152) (lf 5435957261) (lf 5435957261)) (lf 1450033) (lf 50583239802948) (lf 69827243663455)) (node (node (lf 30788473266198) (lf 16912449638) (lf 30788473266198) (lf 30788473266198)) (lf 4362543129) (lf 123709890863261) (lf 3260709)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 59380406698020) (lf 12214255623))) (node (node (node (lf 73735) (lf 12483723322) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 7315497029) (lf 2056403)) (node (node (lf 1204243) (lf 1597540) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 9076770979996205891734) (lf 9445881521099733975230)) (node (lf 1270064576834265106) (lf 4501275802401721630746) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 106113677861009) (lf 292768064398032928) (lf 7449960491) (lf 14362001415))) (node (node (node (lf 10268778629) (lf 12214362166) (lf 10268778629) (lf 10268778629)) (lf 3984766960640735870988) (lf 909391) (lf 8389615707)) (node (node (lf 10537345157) (lf 14227767375) (lf 10537345157) (lf 10537345157)) (lf 12282388643) (lf 6376087635) (lf 3219847)) (node (lf 14832378013) (lf 35738356244535) (lf 1843297) (lf 3178833)) (node (lf 11476983971) (lf 1630403) (lf 13429720636300764741676) (lf 102264782405656))) (node (node (node (lf 385041) (lf 12482895930) (lf 385041) (lf 385041)) (lf 3154468903) (lf 1728595) (lf 9372081034554964132026)) (node (node (lf 47832447000599) (lf 14227898452) (lf 47832447000599) (lf 47832447000599)) (lf 279253966913945622) (lf 53332555767885) (lf 3211535)) (node (lf 12819112095) (lf 106115691405495) (lf 9445746397716005191888) (lf 3211631)) (node (lf 56628540137507) (lf 1630279) (lf 17114718383) (lf 12215091254))))) (node (node (node (node (node (lf 286725) (lf 1278024) (lf 286725) (lf 286725)) (lf 12282290339) (lf 113263053914246) (lf 1958097)) (node (node (lf 1433745) (lf 12483067962) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 5839151123) (lf 68727664902204)) (node (node (lf 100615582834835) (lf 14362116182) (lf 100615582834835) (lf 100615582834835)) (lf 135802505322663) (lf 12839492374438441861196) (lf 3211543)) (node (lf 12819095703) (lf 106115691372703) (lf 9445746396616225063072) (lf 3252619))) (node (node (node (lf 4630585349) (lf 11543314476) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 1794255) (lf 67076786634802)) (node (node (lf 5436088337) (lf 1597512) (lf 5436088337) (lf 5436088337)) (lf 11879702701) (lf 9003002018649834406084) (lf 69827176415294)) (node (lf 10268893321) (lf 12416639129) (lf 9298167940976811344076) (lf 3309863)) (node (lf 106113677910173) (lf 9371806279240076607646) (lf 61029808136231) (lf 12886007872))) (node (node (node (lf 1237127) (lf 1474639) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 14027432077) (lf 16980549845)) (node (node (lf 1237139) (lf 17046683715) (lf 1237139) (lf 1237139)) (lf 1466419) (lf 123709622509721) (lf 141304359002337)) (node (lf 120409073885339) (lf 1126004372998078634) (lf 123710025195679) (lf 3227973)) (node (lf 8265006124671624741008) (lf 869299194036617376) (lf 16040943787) (lf 1106020))) (node (node (node (lf 95117487743109) (lf 116560447045686) (lf 95117487743109) (lf 95117487743109)) (lf 130303739076749) (lf 1712209) (lf 8255266875)) (node (node (lf 14295670937) (lf 15034081376) (lf 14295670937) (lf 14295670937)) (lf 12416622757) (lf 16846135515) (lf 3293443)) (node (lf 2214846487) (lf 35738356211743) (lf 53332622835744) (lf 3277139)) (node (lf 55528357404677) (lf 55530505183301) (lf 16980484301) (lf 10201194520)))) (node (node (node (node (lf 1204357) (lf 14362574934) (lf 1204357) (lf 1204357)) (lf 1368229) (lf 43985364631620) (lf 1941713)) (node (node (lf 1433759) (lf 12885450816) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 14698586323) (lf 9445872513900345131228)) (node (node (lf 118209782145171) (lf 15033204832) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 123709890977949) (lf 3195163)) (node (lf 1318945) (lf 105015911309487) (lf 6778806307) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 117659287601196) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 1925339) (lf 2007251)) (node (node (lf 10805715085) (lf 14227767363) (lf 10805715085) (lf 10805715085)) (lf 1450159) (lf 51682885648454) (lf 140204578824415)) (node (lf 119307280507017) (lf 12953526425) (lf 69825498701915) (lf 3260721)) (node (lf 123708011454623) (lf 35738356260897) (lf 60480052314150) (lf 589831))) (node (node (node (lf 13745036271621) (lf 15033860192) (lf 13745036271621) (lf 13745036271621)) (lf 59926672416805) (lf 15906611405) (lf 17114783959)) (node (node (lf 14161240211) (lf 14227767368) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 123159866687640) (lf 141304358772929)) (node (lf 981886983952621714) (lf 35738222026797) (lf 140202699612375) (lf 3342663)) (node (lf 2886000675) (lf 9445602264933327044768) (lf 68726792478821) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 12214648886) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 12396576851988690042896) (lf 16980599003)) (node (node (lf 14295670917) (lf 1695846) (lf 14295670917) (lf 14295670917)) (lf 1499191) (lf 14967070875) (lf 3211529)) (node (lf 6375596059) (lf 34638576148511) (lf 141302345490653) (lf 3244381)) (node (lf 99517413499043) (lf 55531042086981) (lf 1957999) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 16912711804) (lf 1335431) (lf 1335431)) (lf 1515687) (lf 745549) (lf 2105521)) (node (node (lf 1187857) (lf 116561118134336) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 8043744303020015894674) (lf 1139548161054703836)) (node (node (lf 7896026202252887867526) (lf 835684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953558553) (lf 139103322218709) (lf 3178785)) (node (lf 35736342700049) (lf 140200551866527) (lf 59930162520133) (lf 11543830572))) (node (node (node (lf 1613957) (lf 138550008840236) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 6241787981) (lf 2023635)) (node (node (lf 11879587985) (lf 15033172035) (lf 11879587985) (lf 11879587985)) (lf 1450157) (lf 9076798002144061571270) (lf 140203773386943)) (node (lf 50031738707987) (lf 67624193466427) (lf 69825498701855) (lf 3244349)) (node (lf 106113677893777) (lf 292768064666533936) (lf 7315742763) (lf 1695879))) (node (node (node (lf 9739988966106397196292) (lf 17047126142) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3984766962290204688420) (lf 663631) (lf 2056315)) (node (node (lf 12147990675) (lf 835656) (lf 12147990675) (lf 12147990675)) (lf 12148170915) (lf 6241869907) (lf 17248821441)) (node (lf 10537361549) (lf 1423172670715281452) (lf 8265145767599913156766) (lf 3260747)) (node (lf 11476967587) (lf 680003) (lf 68726792429613) (lf 94568200896536))) (node (node (node (lf 918828891648401540) (lf 12482797626) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 14027432081) (lf 17114816699)) (node (node (lf 30238247673875) (lf 17047347326) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 53332555817045) (lf 3195149)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 123709890961617) (lf 3318163)) (node (lf 99517413499013) (lf 97926681079912863791333380) (lf 13503516619794991923246) (lf 139648178307096)))) (node (node (node (node (lf 873787397950718084) (lf 102266124582956) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351817) (lf 1695949) (lf 1007667)) (node (node (lf 2214731785) (lf 12885737536) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 6174711890) (lf 69827243663423)) (node (node (lf 30788003479560) (lf 17046683750) (lf 30788003479560) (lf 30788003479560)) (lf 106115288719541) (lf 139103322218653) (lf 3309861)) (node (lf 10625612834976808763408) (lf 9371810785588751548590) (lf 55531914428452) (lf 12214919222))) (node (node (node (lf 188423) (lf 12886376512) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 7315628109) (lf 2056371)) (node (node (lf 1812127763) (lf 835651) (lf 1812127763) (lf 1812127763)) (lf 12953460881) (lf 9076798002144061472918) (lf 9445881521099197104318)) (node (lf 102815008792731) (lf 4501284809600976371738) (lf 105785658228184424664121374) (lf 3211583)) (node (lf 123705863905425) (lf 292766964886405152) (lf 4501501009324950700074) (lf 14362402902))) (node (node (node (lf 10268844169) (lf 13087719478) (lf 10268844169) (lf 10268844169)) (lf 97318390292645) (lf 1712335) (lf 8389615675)) (node (node (lf 12147990681) (lf 14228774996) (lf 12147990681) (lf 12147990681)) (lf 12282388627) (lf 8255168603) (lf 3227907)) (node (lf 14832345229) (lf 35738356244527) (lf 53332690051105) (lf 3211601)) (node (lf 15235113123) (lf 1728707) (lf 13429788191944845393964) (lf 105563317338136))) (node (node (node (lf 385055) (lf 13893058618) (lf 385055) (lf 385055)) (lf 4228243499) (lf 5839167571) (lf 2072701)) (node (node (lf 47832446984211) (lf 14227914836) (lf 47832446984211) (lf 47832446984211)) (lf 252231819058266134) (lf 68725987057749) (lf 3244303)) (node (lf 14966595743) (lf 106115691405487) (lf 8302034753247350751392) (lf 3244399)) (node (lf 56628540203047) (lf 56630687899719) (lf 1958125) (lf 12483526714))))) (node (node (node (node (node (lf 286739) (lf 1278031) (lf 286739) (lf 286739)) (lf 12282355879) (lf 44535120453701) (lf 1958065)) (node (node (lf 1695889) (lf 12483084346) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 6107586579) (lf 68727664771132)) (node (node (lf 100615985504407) (lf 14362132566) (lf 100615985504407) (lf 100615985504407)) (lf 7010591510958326464662) (lf 12839492372788973043788) (lf 3227927)) (node (lf 14966579351) (lf 140200686117047) (lf 1859683) (lf 3187075))) (node (node (node (lf 2483134469) (lf 11543371820) (lf 2483134469) (lf 2483134469)) (lf 58827831877675) (lf 1925327) (lf 2023669)) (node (node (lf 5436219409) (lf 1695811) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 1761367) (lf 69826371108926)) (node (lf 14563877015) (lf 12953526453) (lf 8265136760400524181660) (lf 3326247)) (node (lf 123705863954589) (lf 1581121) (lf 60480052543558) (lf 548871))) (node (node (node (lf 1368199) (lf 1695924) (lf 1368199) (lf 1368199)) (lf 33538124898341) (lf 14832738501) (lf 16980549813)) (node (node (lf 1269907) (lf 17047249022) (lf 1269907) (lf 1269907)) (lf 3959873587) (lf 123709622493337) (lf 141304359002305)) (node (lf 120409073901723) (lf 1126004372998078618) (lf 140202833862871) (lf 3162439)) (node (lf 1335331) (lf 1153027620231119024) (lf 15772442795) (lf 835591))) (node (node (node (lf 112709673787525) (lf 117659958689846) (lf 112709673787525) (lf 112709673787525)) (lf 792728653582860428) (lf 53331750395977) (lf 8255135803)) (node (node (lf 12147990661) (lf 819279) (lf 12147990661) (lf 12147990661)) (lf 16443187381) (lf 14832853147) (lf 3326211)) (node (lf 4228128799) (lf 69823350956087) (lf 53332488618016) (lf 3293523)) (node (lf 1315075282931302404) (lf 55531042054213) (lf 16980484269) (lf 13892780056)))) (node (node (node (node (lf 1335429) (lf 15033663584) (lf 1335429) (lf 1335429)) (lf 12416589991) (lf 40136872591368) (lf 1941681)) (node (node (lf 1695903) (lf 13087801408) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 14698602707) (lf 1153060609606975724)) (node (node (lf 118209782210711) (lf 15033221216) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 139103053766869) (lf 3244315)) (node (lf 35736342749209) (lf 105015911309471) (lf 7181492323) (lf 1277959))) (node (node (node (lf 1155205) (lf 123156845821996) (lf 1155205) (lf 1155205)) (lf 129204361732267) (lf 1053962173398220994) (lf 2007219)) (node (node (lf 11879456909) (lf 14228676692) (lf 11879456909) (lf 11879456909)) (lf 12953460911) (lf 51682885648406) (lf 140204578824383)) (node (lf 10805780617) (lf 1531963) (lf 53332690034719) (lf 3326257)) (node (lf 88521223381137) (lf 35738356228129) (lf 495452590436827174) (lf 1105992))) (node (node (node (lf 40133315338245) (lf 1474660) (lf 40133315338245) (lf 40133315338245)) (lf 59927477755949) (lf 14832738445) (lf 17114783927)) (node (node (lf 10537345171) (lf 14362001480) (lf 10537345171) (lf 10537345171)) (lf 3959840787) (lf 123159866671256) (lf 17249050849)) (node (lf 10805813403) (lf 68723839311931) (lf 122610245099679) (lf 3162443)) (node (lf 3422871587) (lf 1153027619828400288) (lf 59930565189677) (lf 17046683655))) (node (node (node (lf 112711552835717) (lf 138550679928886) (lf 112711552835717) (lf 112711552835717)) (lf 1062946280693858444) (lf 12396644407632502292496) (lf 16980598971)) (node (node (lf 954848893111255172) (lf 16912449615) (lf 954848893111255172) (lf 954848893111255172)) (lf 34638441930775) (lf 14698569883) (lf 3293449)) (node (lf 4228112407) (lf 69823216705591) (lf 141302345490649) (lf 3277149)) (node (lf 12148121765) (lf 55530505150469) (lf 69826438324327) (lf 10201366552)))) (node (node (node (node (lf 1335443) (lf 17046929534) (lf 1335443) (lf 1335443)) (lf 1368201) (lf 876623) (lf 1153052362329948336)) (node (node (lf 1140957193) (lf 117660629778496) (lf 1140957193) (lf 1140957193)) (lf 16040583343) (lf 1744981) (lf 1153060609204256988)) (node (node (lf 1253401) (lf 16912449636) (lf 1253401) (lf 1253401)) (lf 4362543159) (lf 123709890928797) (lf 3277089)) (node (lf 53328528744465) (lf 140200551833775) (lf 59930162274341) (lf 1474567))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 7315529805) (lf 2023603)) (node (node (lf 14027071633) (lf 15033983072) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 8191327264458147414166) (lf 9445881521099734106334)) (node (lf 1270064574955216914) (lf 4501284810151336230954) (lf 69825364451415) (lf 3277117)) (node (lf 123705863938193) (lf 292768064666533920) (lf 7449960547) (lf 14227767303))) (node (node (node (lf 9740205138888510980100) (lf 102266795671606) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3984712917445207425036) (lf 647239) (lf 8523849851)) (node (node (lf 14295474323) (lf 16912449608) (lf 14295474323) (lf 14295474323)) (lf 12148170899) (lf 8255152219) (lf 3187075)) (node (lf 14832345243) (lf 1423205656064114732) (lf 9371954918371161129118) (lf 3293515)) (node (lf 12013838499) (lf 811075) (lf 59930162339885) (lf 12080840728))) (node (node (node (lf 918828892453707908) (lf 13087752250) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 15101206673) (lf 16846250171)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 68725987057755) (lf 3326221)) (node (lf 10805829787) (lf 69823216672799) (lf 123709890961569) (lf 3342687)) (node (lf 1368103) (lf 112163408068740) (lf 13503584176538449985582) (lf 11544002604)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (lf 1515657) (lf 1679555) (lf 811091)) (node (node (lf 3288473609) (lf 138551351017536) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 5704925252) (lf 69826438225983)) (node (node (lf 252219172996694024) (lf 139654889193596) (lf 252219172996694024) (lf 252219172996694024)) (lf 12416639157) (lf 139103053717709) (lf 3326245)) (node (lf 10625756950164884619280) (lf 9371810785588751548574) (lf 486444291670442020) (lf 12482723847))) (node (node (node (lf 319495) (lf 1474627) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 14027432133) (lf 1859795)) (node (node (lf 3422740499) (lf 1597542) (lf 3422740499) (lf 3422740499)) (lf 1581233) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (lf 120407194837147) (lf 105015911211163) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 123708011454617) (lf 106115691389089) (lf 16040960235) (lf 15033171975))) (node (node (node (lf 684626317392527492) (lf 12214403126) (lf 684626317392527492) (lf 684626317392527492)) (lf 130304007577771) (lf 1695943) (lf 8523833451)) (node (node (lf 14295474329) (lf 14362001487) (lf 14295474329) (lf 14295474329)) (lf 12550824099) (lf 6376087579) (lf 3252619)) (node (lf 990879889489084556) (lf 35738356244511) (lf 53332555735073) (lf 3342673)) (node (lf 8338730055520019054755) (lf 1859779) (lf 16980484331) (lf 10201096216))) (node (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 6107603027) (lf 68727732019293)) (node (node (lf 47832447049751) (lf 138552693194836) (lf 47832447049751) (lf 47832447049751)) (lf 279253966913847318) (lf 68725987057741) (lf 3260687)) (node (lf 10671579287) (lf 106115691405471) (lf 9445746397716005191840) (lf 3285391)) (node (lf 10846928735012479320070) (lf 98530627489893313900199942) (lf 17248936173) (lf 12886179904))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695900) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059360931) (lf 40136939708425) (lf 17248936113)) (node (node (lf 1302663) (lf 138550948364346) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 102157552558725185994768402) (lf 563017030879117372)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651925158) (lf 123709890978005) (lf 3277079)) (node (lf 14966841503) (lf 140200686117039) (lf 6913040483) (lf 3219847))) (node (node (node (lf 4630814725) (lf 13892943916) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 1794243) (lf 2056437)) (node (node (lf 2951695242168969035784) (lf 1597519) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702701) (lf 52232641470535) (lf 141304358953151)) (node (lf 88520954929289) (lf 106115288703129) (lf 1826911) (lf 3260715)) (node (lf 106113677910169) (lf 35738356260921) (lf 60480052543526) (lf 1105987))) (node (node (node (lf 1630343) (lf 14228553812) (lf 1630343) (lf 1630343)) (lf 59926403964965) (lf 15906480325) (lf 16443416757)) (node (node (lf 1728659) (lf 647240) (lf 1728659) (lf 1728659)) (lf 3691405347) (lf 123159866687700) (lf 17249067233)) (node (lf 120409073868947) (lf 1126004372998013082) (lf 123710025162911) (lf 3211591)) (node (lf 2617548835) (lf 1153027620231119008) (lf 9224444023324234498218) (lf 1106022))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 53331750395921) (lf 17114833147)) (node (node (lf 14295474309) (lf 1695844) (lf 14295474309) (lf 14295474309)) (lf 16443154597) (lf 14967070931) (lf 3350935)) (node (lf 6375612447) (lf 69823350956079) (lf 123710025212121) (lf 3178845)) (node (lf 11611185315) (lf 46734143692805) (lf 15906480301) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 1278052) (lf 1597573) (lf 1597573)) (lf 11879637129) (lf 43985364631560) (lf 15906513073)) (node (node (lf 1695919) (lf 12885491776) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 14430134419) (lf 1153060609606975708)) (node (node (lf 6715326495144419672198) (lf 138553498501216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 139103053766813) (lf 3277083)) (node (lf 53328528793625) (lf 140200551866551) (lf 15772442787) (lf 1278087))) (node (node (node (lf 13221601413) (lf 11543543852) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 1679437) (lf 2056439)) (node (node (lf 14026940557) (lf 14362001475) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 47834259308566) (lf 140204578693311)) (node (lf 7969822190145161576584) (lf 34638710399027) (lf 69825498701911) (lf 3178813)) (node (lf 106113677893785) (lf 35738356162593) (lf 1925227) (lf 1695751))) (node (node (node (lf 40133852209157) (lf 1474662) (lf 40133852209157) (lf 40133852209157)) (lf 33538124849165) (lf 8707854109071898083468) (lf 16577650871)) (node (node (lf 12147957907) (lf 15033172040) (lf 12147957907) (lf 12147957907)) (lf 12282405043) (lf 1794139) (lf 17249050817)) (node (lf 88521223397517) (lf 68723570860077) (lf 140202699612319) (lf 3195211)) (node (lf 3615787041520735256611) (lf 565315) (lf 68726792478765) (lf 17046757502))) (node (node (node (lf 112711552966797) (lf 139650191573046) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 15101206733) (lf 17114816747)) (node (node (lf 1237015) (lf 16913129596) (lf 1237015) (lf 1237015)) (lf 34638307680295) (lf 9224371956933029675162) (lf 3326217)) (node (lf 6375596055) (lf 69823216705583) (lf 123710025179297) (lf 3211615)) (node (lf 11611185285) (lf 55531042021381) (lf 69826438324271) (lf 10201382936)))) (node (node (node (node (lf 1597587) (lf 12081004588) (lf 1597587) (lf 1597587)) (lf 1450149) (lf 876635) (lf 1007715)) (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (lf 8781505959783715651750) (lf 51132995625029) (lf 2089087)) (node (node (lf 17593863946248) (lf 17046683748) (lf 17593863946248) (lf 17593863946248)) (lf 3825655833) (lf 139103322218701) (lf 3326241)) (node (lf 53330676293657) (lf 140200551833759) (lf 59380406698052) (lf 1474695))) (node (node (node (lf 1105927) (lf 12215287862) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 6241755205) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 819267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460909) (lf 9076798002144061571222) (lf 9445881521099734106302)) (node (lf 1270064576834289691) (lf 4501284810151336230938) (lf 69825364418591) (lf 3309885)) (node (lf 123708011454621) (lf 292768064666468384) (lf 8255299691) (lf 14228185172))) (node (node (node (lf 9731907717) (lf 105565330604086) (lf 9731907717) (lf 9731907717)) (lf 3984766962290204688396) (lf 778319) (lf 8389615723)) (node (node (lf 14295670931) (lf 17046683720) (lf 14295670931) (lf 14295670931)) (lf 12550856883) (lf 6241869851) (lf 3195139)) (node (lf 10805813389) (lf 1564735) (lf 9371950412022486253726) (lf 3342667)) (node (lf 15235063971) (lf 1614019) (lf 68726792233005) (lf 100065759117336))) (node (node (node (lf 253969) (lf 12482838586) (lf 253969) (lf 253969)) (lf 7449485359) (lf 1008921229322190992) (lf 16846119099)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 279253966913945638) (lf 68725718605909) (lf 3162383)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 123709622460577) (lf 3309933)) (node (lf 30239724199971) (lf 116561454579844) (lf 17114718443) (lf 1474716)))) (node (node (node (node (lf 872488965) (lf 11543273516) (lf 872488965) (lf 872488965)) (lf 828759099600830600) (lf 1794253) (lf 811059)) (node (node (lf 5435957257) (lf 139650862661696) (lf 5435957257) (lf 5435957257)) (lf 1369129474381430828) (lf 6174711876) (lf 69827176546398)) (node (lf 30788473266184) (lf 101717107974297) (lf 139103053717661) (lf 3211559)) (node (lf 10625756967207516225552) (lf 9371810785588751483038) (lf 59380406452260) (lf 12483354682))) (node (node (node (lf 581639) (lf 1597620) (lf 581639) (lf 581639)) (lf 1417261) (lf 14832771277) (lf 1728691)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 1450129) (lf 123709622509781) (lf 9408965512754617893054)) (node (lf 102814874558611) (lf 138001528610987) (lf 123710025195735) (lf 3350935)) (node (lf 123708011454609) (lf 141300197744817) (lf 15906726115) (lf 15033491552))) (node (node (node (lf 1207006482650996740) (lf 12214460470) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 130303739125925) (lf 1827023) (lf 8523833435)) (node (node (lf 12147957893) (lf 14362992726) (lf 12147957893) (lf 12147957893)) (lf 12550824083) (lf 14967087323) (lf 3260675)) (node (lf 1302559) (lf 69823350956091) (lf 53332622934096) (lf 3195219)) (node (lf 1351717) (lf 1613893) (lf 15906726061) (lf 13087473688))) (node (node (node (lf 1187975) (lf 117660227125306) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 5704933395) (lf 68726792364093)) (node (node (lf 84023517438318590189256710) (lf 139652204838996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015642841255) (lf 68725718556749) (lf 3293455)) (node (lf 12819095707) (lf 140200686117051) (lf 9445746397716005126304) (lf 3309935)) (node (lf 10847144907794593103878) (lf 98531217785703672605851654) (lf 16040960209) (lf 1278019))))))
set_option maxRecDepth 524288 in
private def p2287667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba24cfc5c9133b13c434544478c9a0e5c1844445888e1114345499b8cce1a2a4ccc655132f174c34149958cb61a124c9c6190d0926463178344931f080c16c830a931b0e1432686b686fb0df40484983840a260c1c0898b8c6a0c324c4c20305b20c124c3c287130b05e4048498387020c124c0c2a90121247e194891e92ff07a4174497d8bca1a324bdc47b09391c2e3c3870a92f30abc0f68325043d25de15982bd103925d632282e892e70ca4195883a92e3008c24f48ad915a006a4b7c5870b3525b63db88db012124be45187ad125d25ae43a879f00351c9e387877d0e4d25a6322864711f9259e0c0814892cb0db4351496380fa106437c87870e9d255e183830b030604424a5c51f0d1d250624484b8924305f4064810e918f14bc2b0470189de05fc1cc45078a32142c21642a7891212ca130c1bb012108764a588d5043a1eb446485f90bd60a9c42e884104c20c5c18a87e1111e0af4380838912820242130c8411296235410e82a710ba17dc2fc85eb04c21ae432585068e030c9c4b183ca8a0f217446686350f5a2324451850701221c043f0832912411c0646980f912ae07d40fd88c7111e0af419283cb0e02062c024811c92bf01f402a86f70f0a1ba2463c15f118e1eac08c811b0326200c03e86f70daa1ba402a802312be0be41ac887702760d124afc621093a03a4465450790ba233415f894d111e257c4a085070fc1250615f805b06522502283c8cd1192228c08a80f90232065c467895508ea160428384c892bf0afc42e818b0162250419487e112b303e408c49578b4e187c17d494191a61c040fa85a70b0e2342130c7ad119217e41ab8261111e0e241bf809110ee0b0416282f703ea0c9438080b107991c06469821f03da208c0ef88d10c0b161c4af42618bd6234c1ab85f90f5a232430285fb11a2161c2d285a703f6098430d82c510ee0e4c048870106a2208c40181ed129d1c0634284f112b2255c46580e30fc109861ab88c711421eac17c894106a209841da83b307fa058c050874b0dcf01f4373870092830d5c3d688c9118e1eac41181ed12820d34136887710060e4c033809092830be41da81631281258e0d381b9012108260ec820892c30cd4341824307650a9e4a588d50c9a0a9c35c495f8ba616624aec26d04d2074c11e45078a0e1444216495b832e0ed24acc4f10f5a232427d88cf100624cc4aa42a7854e23424abc319076a062c0cb88cf12ab11d42bf42a7870a223c1c78877069a196c42086830d0a17242e98823054e232c07488029297252c4a9c6451081254615f894f80ce09b24a6c3250789252e4a5821c89231244320494b8bf61a324a4c3150769075e0eb85909287001c03e86d70f0e1be236ec0070db71b7436d44cb891a12f21f6c0ef05f1087610e88d50d6a234c32586330c4a0fb4265868c9277020404183988997233446488a30b9217742f188d1085a161c2cb83df1082132c465847b0d1e13c424d44cb8a1a128c07184ca87db1ad410e88d50c4a232445183ed0bba178c21689378a121a3a498c00708321b6c3c1875087db1ad43128943043b1ad410e88230c9a217435d83570c661eb446488a307da223c1c4838706fe024443b82c1058a196c1a78335066e1a0c3428221026217242788615126213bc239842c8dcb196c34143ed8f56228446386b50d760d5c32588cd0c9a2174469821d10462344130c351062a174c2c385990b2e1a0c34481e303c2186c32b8659086e0be420c80fb0eae097600386e70dc9087635a88d30c9a217432588cd0d760d5c31a86251192228c11f893707da17242ef85e70bca10b446a821d056e09744a5888e843b1aec35a83ed0bca235446888c91146177c2f3842d0c16189431a864d10ba24dc2e488d31292161c32588cd06ae18cc3d688a30b32077c10e888f06fe21dc16282f901f21f84420832b124108762e4823f06ae1eb446488c70f5624ec4a5834d04c221dc40188410726050c174809109de08740ac80b69297231c3d5893b069a21dc4018143069124ee341861b127525261c8838710ee223c4a3c65b128b0d3434143ed8d6a189431a864d10ba24dc11f88d30c96233435d8357118e1eac1f68391070e21dc44782c5128a24ee4a080fd05f10fb635a88d30c4a18d4326885d126e08fc35d83570c961eb4464893b07da02440af8393071221dc4478945118e1eac4a04945869a250e34688d492830bdc1d983b503f624fe05086d980fa0a8437b87850e510fb642e88cd06ae231c45087ab01260ae430a8475119e1a3446a893f0c2e196c32b865910ee0dfc44782f705f224940fd81f901f601f437c88d10db21b5c3a78007083217441f68596927f0be407c87e111a2161c311847b127b232c06e880292771eb446482c510ee21041c9809105721854057893983da09b249bc311108207b41744935867a09a2498c5f70b8e18c435a42a789f6233c40184f10f5a23241538395072e24cc49a42a78c9a1eb446488a3054e24cc4988549126b024423a82b900ce02dc10d826c92631b1c2bf89310d7124ce0da81a501210a9e36382a70bf21adc30a89318cde19c4237842c925f07a40f8801a925b0f9424c492b83a608e4214c429003524a607c84ae924f143c290842c924b03f42988363124712b431082f8924318d4312891f85d2033c06f81e90035) (q (ReplayFast.packedGroup 6 0x1bda3a2c7850e89121e3b284868eab1d8424346ff8ec6121a37dc75f090d10663aa841880fb1bfc03e46f78dee01f2371c6fb00f9001e37180068dbf1b7c003487590ea2a3a4d3c323134d250e01d8942939b0b5c4e6474f88b21d3a4f6c67713d905d6046817492bf00e44af4875856e21d2283c87b0a0d26b616b89ac93af0b144eb41fd807a07f20ffc03d03fd121e1e984868beb11642fa446b88a611aa1f9c3cf07e517ce22c85f28a7b115c29e453988ae14e229dc4570a750fc61e783f080ab00e402a40538072014a200c03f08010ffe01f83fe87fb00fc1fe446d88a611b2080c03b020103fe01d80fe95830e3c560428988c20a224fdc45f13f50176020805c88ef116c23b411180860442087c043021d082614582088aab117c2aa449387b6124a1fac3d707e90fde1eb83f683af0f740eb459187ba16422abc45f0aad154e22f855288070f6420141138086044a52fc28f14bd26ae33389aa825b01040964a0182aa28024f2c45f13c924860218920959b0e1436483ca9597161c2d34ac994861a12563c47b158b03e42564ac38da6203237ec6fd00f927be00389ef0e0521d636488749583193433986be8daf1b5c0034abf8a86062255ec23104cd2aee2f585a6957313ec34049878166261a55bc61f0b312ad632a86809567042c1844a8189f62a0452249b1857226c2558c22f06852abe33a83428db708c40ee439d826a001c36d870c87370e74045839a8e9f10642f9874f0f0e1de2395c72b0efa1c5253dc6bd089a29ea556c64f021a0c22555c63b0d71138e27184df0d712aa6225844d04d12a9e02180450f9e19341874aa58da60f32551c5f90c292a8608484b494c321ec5304a9f85ae2a7633a823306852a6e2fb86b6887f10fc225861495330c841e14a978cea16f42e08a970d6d29f653e86bb13520b0423a8614951f2a3c43a4a978c6a0d0a54ac06712b92a4e29b853512c52a46293855e951f19cc1bf82ad0d92260409d8341068a18d416e8a5f0d6d1c4e389807c833701f40cd87138dee1e1438943a3810602041d144bb820e151c25ac4b50c6612ea37ec77d0df90d1e17a84ae86830d1c31d8340951b138c27283449517179c30a4a8986ae29643e7837d11112a1e1ab83c890eb0dfc1e4450790ea141c3fd4a858bee177c30a4a8388f61262540c6190d01269e1848307020a269a53fc4e109be12ca1c0c3830702024253ec6cb0ad215244c0861494f700b403a4a79872a0e5c0484a7781de062253ac47b07f612ba35ec05b016d1aee35e862f0d7529ce19583cc94e3189435a4a6f870a0f12536c5d30d1129ae3428a698c321262533c47b095d299615d83cc94c719543424a618f3e024252fc5c3047129760f3822f04c9296e24085290955296632a86a28e871e0c3a14a5784e60bda52ac62f0c4a178c34549838642260a529c4b9097612342aa4a51855e0f12096c0b1005204b402e47578eae1062527c63309452936234840e930b0c2c18482911309292e077811894930f9424e4a478c4a18d41744a4589f6126a521c6190935250e07a80f3128529060fa830a944f0f945134a3f8c42126a51ec5270979255e1018956947703e417c4a3987f616a251bc2b5054a02424d5c91f11fe26ac51ac0e9102928ce47f80dd10291be637c807c9463161c2d24a2f8bd2283a516c2830475247e333891f11ad28ae23d849a94530c94174491f8cce247c48b49f382160c2a48fc3e5123d1d463a88418923f247c0ef8a1c923f194c24e861d0c42127c4f985c909e2199c4bd890913561254462866d11121f3c31d862705d21a4448f8311064a0c7444f886f06b20be4077866711e61f3c46286390c5e1b3420184cd0971289e2c38596944b18e43178a23821212e2510c55b0231287e0cb8118943b166c30e849c94370f944bd4a1987ca127a50bc109061128560848323061126ae3338852924f0f942cb46958cce231447986690c4e205449386950cce231447985e31355049e093821e94270f9446b4a1184060c1a3a9c76d0dc310643708752941f01bc1364a0d8516076411e426183520982505c1090615282601d803d05f5281e32a89a2940b166430b868294070b5c1bc83449403031427281488e9b06e415d874c93ff0b4417449fd80fa0ddc37e877d0e7927ee0bd80b3012127e60c3809093ef062c1da49f586ca0eca155c2ab0121260616089808e9b0cac1e5428981660a2404846d58daa1d3420c49f38c46125c2cb49f18b0e16624f7c7870dad27b61a284eb0d7d27ae32a868293d3027404d83b893cf16c42da859693cb0604275855493c711ec25649e1881a027c20549df8c4212724eec6610669276e30d86a293b31b3447b49d786da0be2348c6910c4e1a524eac6cd12f9274e23c84b6939b273404889d182760e341a249cd845627324e7c64f061127063a78418809b012c4e0804d0fc127361c583429383270402689cb81b6200a4e4c34b110d271e487835110592716326830893870b444ba49c1809a21024dfc391072602424dec6c31377151432586b8937313ec24f49b7862a0eea4dac22f069126ce1d0834486fb0dec1be49a38a5e1a8a0bac175068a0d240bc89a293630a8c04849af871e0c224d6c20507160c124d5c6690cd610b24d4c387071202424d3c20501212696117826693470a3404849a183d6) (ReplayFast.packedGroup 6 0xfd25efc61b0d412f76167831f06152f6e240848312612f6611b81dc97af0b1c16486d695170ae42398a8a97ab15141534a9b8cea1b1c1c7864d15352f4e1b286a297a30d4441c881b0ff62d5c0f58b58979f0adc1e44bcd8a5e1a7a54ac5f715292f2e15b83cc9793165c30e8498978f0cdc05d8bc5866a0cdc2d981350e221d5a5e1c4f70d092ede40880e5176d2f063fc80e50f6d2efe2da8622977b11ec5224b0786da2c1a5ddc34f14c52ee627d8684971b23845c64bb79022034c3c24bb588fe12725d9c2c90c452ec62938a588e4f149c2a28726975f058c0b7856082c30d740b083b4975b0b8c1364ae381ca2b8a5d5c2cd175311fc311416182c20cda5d3c2770e9d2e962c4859686d70b1407a836a974718742d44ba18bee19bc35a473f81a6039439f4b9f8ea2162c36e4b9d8f1a1ffc4b14b9b965603d408c4b5785d20b541698b5696eb2dd41e14b99858a2e525cbc36d0d412e561b6833a8bb317643bbc4190eed2e4e23e8498972317bc3504b8f8f9a230c4b14b8d8f7a22cc4b14b8b83260eea3a9c7530a0127161c289c4971305a419b4b87901a034c072801a970b114c22b855e97070b543db4b8187a60f3c24c4a0994121e625bfcb15166a258a5bec8250f22207c4b14b7b91ca22dc3e0896296f312343204b778c8a1a3a5a9c9e916a52dd64a78380963b0c6c1e68b1d078d2dce30c86630cca2ce43ab4b71831a0ed25b7c06f089d0dae1b582f881e303c408c4b6d91de0064007801710012dae29386a290b7236c42d4add8cd619a43f2800f15b92da6334866b15d12d9e2f18ae896cb11bc2bf4af191ce178c00c800f15e12d8e334866b15d52d86077830896bf2d744a186f90a66063c0b94b5d86ea0dcc37c4b5b859e0c6c1744b5981a62d5e072896a96ab05b408c4b538326047a56ec7e50cd219ac56e4b5183d6283c00c4b4f9652126c281cb390a052d3606980e50fbd2d2e13b86a096932c941628858968f13cc2b04039807600e408e4b458d821b344884b43886610c424f4b4187b60f743204b3f800e1cda59ec45308ae158a59dc439093d2ce624d84370939140e370876d0a051d9e59486f70dfa1d9c3b8853908f625ec24d84370a052cde5948538966b0f4c1e7849c966706341ae83b496631b3c360889e965f1dbc29c4b2d831a05bc08c4b2988fa134424d49ef88f611fc4f7810089bb13745944b2b82ca059c3514b2981760e72593c45908ae1a7a592c3d307aa188a1b8c6610a660dc2591c49d07de1b5a590c35f0d452c7e12089dc963b0e0c4c04b1b88d6158a58cc47d09e6126a1b8c3710d45216e007885a962f0f341e38383146d2ba64488ae895b3003c56c4b15807600e408d4b1386ce0da43714b118bc619ac5844b0f8cc20d7c4d14aeb908a2baa586c0c302212c2e0cb880c9613218400c800f002e1eda583c66113452c1616782e8960713cc27c8756960311a42328af495ff1b8c57ec74907fd2bee2c385a895f30f9450e4adb801e2b6a57bc5e50d212bd6295853312c5030623f80f301812bce41385e315bf003c56f4af1802e1df2577c47f09352bb642286910d1e17742f1866b15d7006400b800f0f252ba600c8017001e1ea2393cac710fd089e09a8727044d2b9e26e81350a721c443ba4ae580fa1dfc2f949a185a62682571c0d30f1d2b8607789d682970574069814a95bf005c00c876895bb006400b87de95b7006400b896a95b3006400b878293a7149c4e9485b8032216a56bc5270ac12b5629386b88e1b1c3409a4ad387ce127a568c7f5159f0d2c3fd4a8f80ce09924e0c4750d8e160a4c8c65514b20ed41d9868502ce134429c80a1118b1b9c3ba463185ae08bc0f3820303ba18c41858307020a0e2c048805b0562087a460c22f155e006245ec627068922e633b84ee916b100c25a48b185be0b7421348ad85ae0e3c33983429153015c05b48a78b12188a451c635132121d6295852f0eae1b8437f825d0b16188a272c4e50cee21d4446c2dd069121d633b8427028e0b7c1a44147828e109a42dc0170f1d20fe115822f0ec60242410c6c910e905d6043817480371efc00d48018f96216a3efc78b0fbd1ede3cd883e8f531e8c41047938f2e20023c7c7b711591e1e3dd87868f0b1f1c3c247838f1e1e0a3bec7c30ef91dce3e787728ed31e4c3b447658f5a1d92216c7b308591cfe3d8873e87b3011c1ec4209808a0822201c45d08051d8e3d987628803115420043ff88aa0ffa1fec45507f910061e8840087ff0f441ff43fd87a20ff2216c7a90859006600c842c801f003c2164017802e10b200dc8b50035216e460801a8fbf1f7c00d483f90b6006a410c88d0035200641f801a8f0f22c400d4785917a006a3c1c80100351df645c801a8ee7231400d47699042006a3b2c8a300351d8e454801a8e7f229c00d4427884e006a1ecc3d900350f6e1ed801a883b107400d43d787ae006a1eec3dd00351ce639f87388e5b1cfc39647258e7e1c9238ec73f0e391c5e39f87168e231cfc38847098e7e1c2237ac73f0de91bbe39f86ee890f1dcc24344198ee6106203ec77300f9001e3b980068ddb1dcc37646df8efa1b7a38cc77d0e311d563c187548e431e0c39047058f061c123a4c7830e911bee3c386fa8ec31e1c4e046d78f0e1b5a3afc7870ed11cc63c387308de71e1c37946f78f0a))) (q (q (ReplayFast.packedGroup 6 0x21840748cf510da33ec36488210476108421585c10b8629f4291423b847628b414683c899f721bc55a8cf78ba621a2641c4e510320554278883701ca034c3db82d319ea21b467b88550692189c19282d3190533de1a7899499eb143c2908ceb0cd22c22446c675111913962728cf50bca2fcc67b4cf981a607ac3db4cf78bca21b42e484f10d0133d667a82b702b609a413681d319ed139667a82b702b6139467c826889cb1e6c22585df1612139467cc22f19ef1edc069883699eb039441b4cf384560992678c67719db050c1a24aaf8b822aba005c00d00162f0441b4cb78d9e32dc2f185dd161220dc335850f16ed32de3678691196e143c584866919d933be035803104d933b641b8ceb8d9e19145bb8ce98d1a314c2878ce78bba2c22672c5d109fa1a22671c65518c227ac34285d109ea258a670cca3060e0774146839e8cf32d0421484270cf11c4e389819c99bf07ac0f9880099bb122460a4ccf8692061c667429385260c3a66dc5e70bbe2db24d9c1430a9615344d94cd9828622e2592c6950c8614343454875964a21d25a7cb35169d2f9e1e88be692af004c4ab49ef87a627ba318c0130c612f662c78bd899af19cc337867115b5335627d8a6290eb115c43a4c3f875230fa3b3c4570ecd2d3e22b8b4e98871b1c6214ca7879e329a580c457160114a622b85289527115c5494af588ae2bd25f3c45717cd31ee3238c7a99670c846594c1f801a307a4abc01512ad2f6e1e98bda93df00ec4f74b8f91e22e3a5cec805173918c6191863091830b744604985992e2612628c5e718a12f0e32c8bc281830b240604c798d9231e264ac64d192931263258c489447193c5114bd985ba2f62579c5e515e505d6040817493e7193c4f94caf8c9e32ba571c0e915c52d3606d8b4c99a71b3c57b4adf904e2b7a56dc87b15b531a633a8c68986b0b4461a4403808e100a668c62f0c6a2fac495834282a323cc0078150999f0a341d04ccd84560d0a665c58707ca166a664c2330691331e1fd88d6889f1864341425f8dce1dd429d415191e6006400b87728057018c00580350056096c12f8345016e113c0a88148980330042574cc586f20b5c1834cc38c9e31c25f3c52f0a562f9a660c2d905b61e4a65fc6530d2532ce6598bf9070132f62788a1899770e04556809099730b5c102838b060d32de2908690996b0c5c41b4cb3878a0f1c658c2a9189d32be247810b097932b623481990ac932ae2c38a38985331846144ca993321fc2653c3e307d224c2652c52f134618642554ca38616060c1834ca18caa1a7a64fc80f01ca322264ec673071e1ada64dc3cd078a0e1c627431390ce0c4c44b4c998a1613ba64bc043008a0c2a64ac205072a0c1a649c2d914213246061830897472e8c2574c71819231c22d6c5870caa258c37185cb0bda16ec39085ad039607f2647c3670be21a82646c1e903e21dca4bfc2d312fd322e52f86be99131df4069880e990f0d5c3514c858cda262a641c7f901a60ba4640c1e9178131fe2788b7698fb0d444cc4c7b8946035c1eb4c79870e17e435b4c7796ba1be429986a298eb14bc4f182ed134531ce230845f0d6931c60be811098df013c08f4c6d8a8219c435c4029805204ba56cc2d907b127ce16d89f293170b441a24807900e2b62182c98b060931ae23c861916d613ba634c66d0cee2db2148c28d052207725bcc6710c962de2633c4270f0e0f64021864b09953196216801700320f6c1ec87870a8a192c25e84b30986043a55ec5df1579318e521868094df1b245374c618cae172c3414c5f893a18742cb4c5d83b2087a5cfc589173d0c3619582bb05520e0404881050619316e084864f0982250262cc4f10d21315e1918105025d315613b82730b4d314e29085e30d25313e0d98c4e955721ec2878aaa98a30acc5074c4f83460242626c1af14e52aae2908ada85130e1432683c7078a2aac1444c4b83160462611cc230d0531262a286c70d69311e04f809b0ac5311609e84ee9887185435d84750a92024261fc36106c61b9c37b8729187e13d427e87570542310632b85cf0d0530fe37b87290d0a1a2432b865912c6175c1504c3d8812165a61dc19707752d5e5ab81e916b1264e27d8993148930e61fd84b0986f1dbc29d4c3585a60b544b54c33832e30c627d8560985f18842574a7581f229d2616c43112c530ae27a86590d0930a63428683087613d43a84c2786ae062c1e14c2587660eec5f883610332258a294c5310a52258a611c6170b2d2aae0bb817b1555305e0d981a30702305a610c36706d2258a60fc1ef00d609b413285c10479307627886849837185c3404aab95560c2260cc3510765305e51b83c4982b12e425981850186043a609c4b50972294c31f8187155930460f68974981f1bdc378805e94830b0c5204c078cba301a606c47b0955302e4ed82f6981312242514c078cbe258a602c0ef0969300e0248299043d300630e85a497ff03e451d862109592ff61fd85a497f718e43464bf9836629924abc2d3063a255a5fbc1f103d225aa5fac0ef0a4e22d25f9c8550cb621b25f8c36317df06441da4bd1869a20e215fc34d17a10a4e14882930d6d0a2e14582be97db2fac4008ab185ba2ac25f5c2df027e0d1215fc1d904710aae15f82aa97d307b44ff4be787fa2f963a4875097c705dc0874be18066) (ReplayFast.packedGroup 6 0xcc2514445894611145f048db90ae002e00587f889d313a432048c98a1622962468cd891231584219856290f7147c286851d100d218616b830a908b008c4af483f862a0d641d948278c9e0b5c50a471b862e28ea003c0070e3607923f2c05d043d1ece1fd84aa8f5f0c1c66183048ec706bc1e144618b92095222fc52f13c51176336869288b713c4697445189a21a12212c0ef0961108e081830a811f193c50b408588a223bc047808488371914582408f91d61b3421184250836201c046c51b0d21021622888ef11221d8c04288450f5e21843d9831511c623ac22e845b08be11843f2819707720a6430a86c111e6023431c862f0ca619b44d1887b11be348c4eb408d811a0e94047845b11d6118443087b3062a238c3f2819707720a6430a86c1074223cc3228423084a106c34984f10ac2201c471852f11be218422e8423011a109422f841b0a3e133425a80ef021e275c5f58ada8f67117c230835706ca23cc36086ba810b02144224613861e084c184408591de184c04288f28c2719346394085859e23bc471845d08be021443d8b0f11be32bc692831d12e9021632288e311d61ecc22e808d010a117c336868d0d26184c27888c90ac214bc46f8caf1a4a099c136802d107d1d8e448845111de238c1d288eb0846023c04684250836209c42286450ec60d2c56d88070cda0b4434686930d8213c447980db0fca065c2b0852f11be22941d0864f063a343c10582e8914b0b440468a0106891d8e44888450846109420d88a506321d8c3f248a591c6224422888ef108a2294464c1970f5e1f92452c64511d6108c047842508b6106c23083bb076a0a641ab86150d8223cc1af836515b6218433682d106860c744bf82388f5f108c212841b0ec7036c4034451908a224446488e311ce218418a845106a2209c212842308361d8c4034451914a1ebc2288d2911e619541b289f50d461a844f58a63076a16c413b843b09a22cac05089628ec722444738861062a229422880e901b6034c07288db0fca1d8c43d865b06b20d34162836b0d061a1417c843b09ee2f1a3b1c76303d623ac3d9808d010a20fc159826691cf232444888e311d6108c212841b063a239c68b88f31a2a31f4413880703da021406d80d301ca01743b18c5d04cd345e18e82cf11d6116c23086c70c2a345c10b862705d134be0c5857e9a5323ac22d845f08c21b1c30a86bb05320d5c1d94d0d83321b9a464c8e7119234346944d2d87ca29aa68ac2b311ce31f4413489191d6116c2308891057a239c46486150da61b3c4718d1511dd34a669488da9a2b224469488db1a2a2112695c1ef005a09b268ac3250c8e035c4bf8d149a5313ec50c4d27895216a2692c1eb03e61d8a613c52f1346309c2b04d2381de12f2690c64f054d347e14e89629a3b0c641d94d1b8ec20a6c14e86f898e7199c3608c729a1f191418e82cf12fe0ba418580311a1d346618e82e89a2f19346394d0f81861d8a475c8e711d617246874d1581d61d8a689c2c901e60bea687c8c9144e236c686c423084a106c42280e9100d0f0616283c0911b14842878018877b0c94322897e84c70ef4009822f04c6223452e898703ce3434135813b1a25223611782631a1e0d021dec013001a0ef411782630032343c4464d1388960572688c61f05ed2306009800d077a23046758cda918308bc13181e704d5098e009800d077a01bc13188c09a1f04ec686c01313622972684c26904ca17240ef859899ff0ee40cb87d484c708bc009800d077a0b74037806700320df44df858f111a19d40bf89cd07420a4414a82630b8d33ae2f485e1003126d6346844b0d1d0f061b682f6877b050c33b88b113690e8e28d891f0d1d08ee23c849a829f0ba41698bc080171e6c430800b189e06cc0a783c1077a0df4146883704760e8c4364be797ce16920a7c837064a053a588c22904c908ee11d869119622c446754b838c7631e20a7c14f10aa002c0db886710c21e6c0d18981189e2e0c1e2886f0d9e19844368837074603a40698863178208a44348819196f174c55c43a380161e6c43081a3130206dc4338855170621bc41b8661074620641a780e91772218a1d1c1ed02ae09920a7c00b036e21843cd81a31302313c0a788190746228c65b886f19fe0f143678d0910d933e60698bc0996f19cc63c4bad880612f21d1c14d0015053e11583410286053c1d18268801732dc15b800b19fe0f0a4fcc1531759002e0058cb7056e08ec3cd886106fa019c0ae893502860e8e2f385df1611002e41b8cb7056e1e6c43089f900160c945c183c3074605fc048815319f233ee146826493f332dc11d82b70f3621840ae802d00de019c0698a2d19f21edc55e8b09064a0f0c17486290c4e18ac14889f909dd32de67d82c110321e6c4308cb710da33fc5c183cd10de1b4c6844d0b89f6174c6314d0990ce195441b80e910c633dc55c4d07846e2232682c5f70c29340e1f28c5e99f733fc67d4d018286057267fc325106d33ee3cd886119f621541be8cfc99f721843cd8b8310de206415e83cd0d9e21b41a78cfa99fb0af41e14cfb933221a267ac2bd079132c62ee8690990717dc35d4b838d92326c658852294fb01ac1364a2d85a62e0a410c6a305021a7a3bfc07d0efd148e1e683c7058226a2272c325079908ee41b8c8309ca20640ac84f10f36)) (q (ReplayFast.packedGroup 6 0xee01d803d05f900be01783f49ba707cc3c74d7192de35c2218c431093100066568baf0df21b8c6e98705000203fa6e2c0a11b8935c61f2859f1432166c21d84f30c2e16242c58d110ea21a8413f872103fd2f962528d711ae6268c22a83ff0cba197c5f2874709f21d826ecc2d305aa18fc31a8a2d186a0f6433084bd0a4e2f4a6ebcbd705ed2b965e989db0d4a1974504845915c9374e5c08aef0dad36fe41783e5104529e6311869b0b4d234e4318cd510d913061b2835f10a9016602c8215902a036c42940599bae038c2608dd7042a033c327862500b2012446983231b5e374c4bf8784842b130410a8dd691a7243447b88cf1202242c1fd83e508190856091821517b913066eb80e30646375c06782cf098218944698dbf05d1234e53c8dd911a6244a6ecc3231ba714bc06d8dd89b7714bc1918dce94f3193c6d744c1880613041918dd7019e29e46e9890d11ee233c48083fb14ce03bc4c78dba9ba71304191840314f237546eb8dd31bba244a6e9c3231ba636bc06d88030646033c6f1810519560aac6f04de39afa2f726f0c1f5043e077c6658db29ba7374c4814dd79bae212a6efc2631b49234e46988fa9bb3364c61c4dd79bae37626eec8fb120a234e50d88d29baf193c6eb4ddb93c612c41fd88ca9bb30c8c260840314f2375e191884f108237444244dd580860114043808918ca21841cf4dd391a237462978dcf87f630e2643c527190d30e62128c3894f3042453c4dcd819e037c1ec4dcb84420772276c4ed0925372624e8dc787ca21326e2c0a50ac5370e4288d6919a9367e327863f05ae12dc41c85271b392d1e2958b4695b318fc56c8a2294671de42fa44c1898228cc2608d9f092a131a6e0c1e71302087a6cfcd9f1b73036c40a4d9f82120c8c6cf88149b2f14bc6cb4da1840a087a260c125098236846dc4dbf83d207c400d4da19b420c8c327898f1b7b033c6ddc0df003536e6260884a9b6f0ed41d980a105361c4a6dac6d70e3e07f2260c125098136ce0f481f10f1d36c60f481f10f0d36be06d880a9b4f0c8c322897f019e037c3c34d7f9b2e204a627c97f1afd13062608c4f1b43038c2634d7d83ea32aa627c2cf0646193c4c78c970612100c06d8c4f0a4e12f465780df07b5313e1ab86a30cc2369c6be87fa987312ac30c861d0d46313c2d444c1898203bc0848da1109e210461c88489b5b03743fb4da18a5e2122260c4c10fed2f1e2f287f48983368426080dd098d1306191864f0982263c5e341ad81de278a0d0c1a1035936ae06c87f69b5329644284da794b2204a697cc651a5e0c126d2c0cd1af136866d087f69b471a8464785ed15e9368624a84c702120c8c6cfc0cd01b2367c16c87929b3f193c18582030f2536763308b209afb191418f82cf05d204945ee81d11af9366e4da85dd0a1e348a6cbccd509f6365a6ccc98104d9365e52c83ab0ac136561e883d3115e14bc2554d93902236461fd88029b1f00ec01f84b09b1b050c00c4d8b8c4a18bc6b64d89853a0eea6c3c5e315d5361618781d90685360e06780df0f513606483845f11f935fe06780df0f0535f6322831f059e325c33680cf01be2d026bdc34d0cb62ee26bcc0d90f25252e321894a9aef158444884f30ec135d61b48bee9ae714bc6064aff88aa2bfa6b8c3d1194a22ba6b7c03b007e299c3dc4be58a5e268c6528a830abe197432f83ff08622f926b6c5e50d2535ae2aa84bc9ad321441a888169acf20e41a5881687cf0f9c24c4d65832215826b1cbd110a13586336868c9abf20843a7869e9abb033406c8800978f033406c878e97132e245e34d5b881a27840294d51801e00646a84d598cde19c400c4d5789e21582223c105088d35563398bea834f06e40d380909aa719c42a586b49aa3005c3ef41ad835a02426a7c00f002e00643be4b1d801e2c726a6c50b16d9352e04889bf1559261664b89bf130935261ab85eb1a8f149c35d4d4580b200a44c38031043d350e10a812e9a8316c45d348e78d1e26d4346881511ce20d269fc6670d861ad269ec559168934ee2878521161134de1588d369a73084c1874d378bd2253a69ac6c10d1d34ce28e8d229a6310dc2054d2f840a024256cc2db15b134a624684ee9a4b003c00b80190f0d348e00b800f0032006a68bc46b0abd345600b8019001e1e124d7c2d7135d343e077811c998719cc6614ceb80321d92661c2d70c812d9e2ee8b669977010c02384b8996726fc35c86b70aa2326e2fc8090931b100c259428985122632639c8eb0af9319602180450609252e34a894a98bb23dc28d8808989f07d41ab8304988719bc5b64c17832e0472446c7750a790216042888c84c702141314c13810a33aa5bac0851935148e042852296a302145ba48c1810a2302186c08506192c760428c64962f021465d4b0f810a32ca544c085182d29e60428c1294a702146214a37810a313a155c0850555285e0428b50942b021458e4a01810a2c5a007c085001d005e0428016939b021451b4631810a18c200cc08500310e060428380930f02144c349bf810a29e24d8c085137d26a604289a8934f02145444985810a269a4c0c085136125d604289849267021452948f3810a2602130c08504c123be04289cc86fb02141be4091810a0242475c0851265239e28785e102a1238e0428a8d002e003c2168b4091bf) (ReplayFast.packedGroup 6 0x382c18c8e191c4213e47058197007219141da8dfb077203c44308de50696093414d81390a4e14cc29787110d4216744938af48b3b16bc2da8e1f0b3a0fbc4af811e82731a8c3ad8617027121860cb83b91bf613c427c80390c8a38a2078ce0b032e0ee46fd83b51c32388427984f900721914715823f1bca0d2c126829b01e214cc3888861124f0f5409c48618d4214bc29985271bf6258c2d785b5124e387a388c6170272301a078cdfb09e213cc27c86450d4a1a8c32986170cba314c34985dd02721d3c0788de1110504e61e7859d116d03c616886a30cba194c3528dfb09e613e40cb86450e9e258c5818de102be1c446a780f10272050c0b98c85069203bc07b828d07420a2c481831d0c9e2182715c197077237ec1da84f909e200e4714ce250d461a8429982770db2389e4f4811e9c4b19ec3298d771ada207a710ce0b1c42065c01c8e239b5e065c2b28d65168e37ec5c08b4317213886705819700723864322856508ca15842978527195a35946fd867b076a28641dc8b811c3a0d2c14d8b010b5e387e48188830cda22946298d4e9c3b35dc5a5cb4b0db135de330865d0cbe0d5439c87568eb72cf42b186a308d619746bb875a972311ac3ad87590ec21bdc32e8b909c37008c02a4e199c3221023bbc3b5168e27c43bb824d0ac61a942d88434914b143c4524e1995f2213270bca191099382e705831100021f5470ace110fa1384e70382e89c2319144bf8b4c9c1f1484706c5e30d21382e00087d50c8a1fac705835706ca0d7c3eb87d9059e0c7464282e9018a381a705c6450f121f743f18e0b09e21fb465f87ee9c171fb4704ca190fc1381e0f481f10fbd32fe33d89f10eee172465f86a29a2f2d343e846ef8dce2bd43ae8d1684fb09f42d34055893e159408f809f1686102423580550dde1d72702c5210a1e2ba2701c66d0d1d347e6208d1e9c03311c08e495192a223ba6ffc47d08fe04d26fec68f136a37f2680c50f1a0137f654685249beb0fac24f4de78bba35426efc6d70dd601526c5cde70d41346e30c865d169d300e08f8c030771320632f852b0d4530961e983cf093a22aa605cbf11a36309210ac31517e2310468f8c248003000410a4be1853a26da000c00113a7212c06d880c8e0f0ca4383472d84fe301a000c00101c636b400046df97c23022000c0011012016606d88468003000402c86df13a50a46313862d0c5208bc5588349052205fc1d046df84ba0d9408a831500761b7c3968a3f148a13ec3108c0a967f036c3fa4a3f81b6204a4e9c7fd01b620ea396c8510fee33546ef8bd08dbf1b7c40987f50e1319541a88bb88dbf036c6e1425d8ff2036c41b4001800219ec6c140018002230207fc5ed0b7500760e381fe80030074000407786ca00ec12e401d8c8a036c36f400199020c541b280010cf6016408a8795107a2b944248077047e28fc2788d8b0fee213438482c705920b144ed88390ab603fc1da801d167e0d52384c849108620f43ca836505f203bc4e98b030e121cb46f9849d07ca2102396c07b0a661cb24e9c65d0b122f4c4e98622947f0c543ca8a3f18170d9412ecdaf1aca09725f2c3b917ca1592572c3650a5e2b946054077862a01da12ec2f704ba0be26b2c5331ac9379e1dc856504ee379a5f2c2731bcd2b961b28dfb007614bc6fa8be5124a35cc352819907f609fc572472d9bf62c0c39683f5077237141504dd989f21d3c3524daf83320ee40528564800319ec0008d83908e35c64b48bb5865225fc06780df0f1d000600088c192e620ec322870792fe360a000c4c7176a01640008645065207b4092870680031fdc420883d094a32041b283151bf62ed408a884d07ca35c4000883901b203fa000c3e506ca0c546fd803b0cc20f041b88bd30d42071c13f89e700022c04581841113d21b9a07fc67b118203fa5dacc81062a2ed42634c4f9b5e21225f2c3650a5e2f946b986a513b6168c17b4bb5990201de03b83e787ce1fda383c2e901be37621f3c6450dbd01de2528365022a0f9c06d8dfb007620f440b8841109a0f946b881e103c62ed403b43e7822a036c1b282fd05f2186c350827f13b614cc29582c70c3e37ec01d883d102e210442683e700020f942cb89e709f209441258c2487cf21041f3884c8dbf0ca4627425d9bf6126c30c8df30d421c1c13f86fc81ff03343c9407784ba1b7c36b870701fe01ec03b8baf18ee19745814dfb88b2115c3524df983de079c3db4c8180b232026fbc0d90f6d33ce1518cf2990320dc194864512fe2f9a0a7c7f9029e034c640414f8c8a1fe4069814e97eb2fd43514df1868637c41a44df58a5e0c541b28bd30c36186432e865f05ee249425586a50ac609fc2d184678be61d3c3c084670dcd176e419834d103510d621a85da9be711ec23f80fe9be305fc0a44def86860ba406780df03a61eda6f6c107096937ae2ee885a99930b7c09f8cc9002d37a6139827717be0bda6f3c0a50db126960f589a497cf033c06f87b68eef161c295896f07ca0fac5f386a11b4617b43bb8de58332378e14e83b897cf197434c8be69bc319ec4f887770b921754349875709e20fd42b043e78c36187c16382c9156e1a842cd85b1194d000601d8cad00021be417c8bd70c420f9a6eec27f05ed34ce38180fe8eef27c44b783eb0bb71ddc2ed4d0d8a1a34ca1fac1911a19)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c1b2888110ce0c745f486250203324c5c3407783261be2026c697074a0004026810100ee1f543ca841b075201dc34b83a500021f5420d81970202214402681df06ae0d7c1b28369107220dc3fb89ad102e046408f8021109a07844f78dc9108126b633682d7068a2a7c3368797028623bc69b8aea88370c643ea4077809a040420d80770632065c01c83a9832e0ed46fd89ad166a0ea24d6c19712b609241dc43a9832e0ee408f89e9135a13e46bb86a30a660ea24d6ca43155101de1d286970002106c08087f10c8a01344d687d10fba077c70882e1063a1f5c57287e900ee13c44d987d90cc21a8c2ad83b506961f4c6288add1ad926ce33686930bc617746a888a5028626cc1a2828d069101de24d862100ed26b63f883111c2909ae0ad850f010a304c118826a8e23204c069897f0e22204a20dc101009a1a5c1d28001083636041d2869700020134080841b06220d941ab82d1135a065c53e8645190a19b4062831d023e00845de84f10d261fe45e085e3155e36325dec19700a929f618e886c935b0e94000831d0fad106e1b2835f06ae077c4d68887083613024d6c8d3092a0b444e187f110da26b45f486250c4e0c241a2813918e1234e2ca89c306321f622cac3190fe1040634b83a50002195427d81010faa1e540cb88d306223384080867b009a077c1ab835f06ca20e441b8dc30b2a1fda469c3a50d2e000408087d5032e1e5427d86550cf601340ef831914c62ad46e18bd106a21fdc5de88491552098c2e4879706ae0d9441b82d70c9e0c24556810b130229f43c9459585ae2a7c6288cf115d5040627d865502020c442ca81970072338408088d306a20d946bf8d81863a13026bfc31d1a3720643fc826319f1234e1b2867b092a0c7446945958cf61a5c1d280011a36386a080c4fb0caa01346bf8595032e00e40808ce19b162aa2080c1df19c2189c312862d032e13ec34b83a506ae0d9453183511b2e0d1406281011b01365e1ab84c116c32d8408c4d8197820a4440c4ce189f633845314d7f8632165627d8655009a0e9434b80010fda2ae42ca849e99c327fc15f4cd185d2034c66f404d8d2e0e9424a804c9913203c417826319112d5e3e88351057e027e70587d2809b007c02683190002027c3f847098406338204fc7ed09f63822026c001003e2d5c026835706ca0d7c04f823f1a361c244d6c7cb10da221c167831d0272241c6c0852f01de35fc18489ad148e00c46684139863a0b3c3278101861203bc50f409f86be04e40cb80391c3e13ec32a8b271b2e065c2b2809f15de0da40804e1f86be20cc4438e1d9026385e131877781a61c4607288008273385c3e9404d8272346c0cb8d8b007222fc47683b51bca0ee45a3829b049a013448a87770e2101360cb8b471aca01342b24d1b8e121fc209cce1d032e00e409c865509f62aa63518457155104e60cb8039117e23b409c83b509f2346c35183b90a660fcc1d44e1d8fe2386e3e98d7b1c2f1f643e88e0b84c62d326f0c5cb0d0137662e886809b170d444ad4d1b8caa22fc09c84f91aed2d5e42884fb1c2e2102554cd651b1510fe554844d087e2d3e147895c803f007c70583190f7a22cc4708e190cf62d5c6ec886706ca1cb66f08193031a1cb435086a30ece09fc2f782f70c422d3a396c61b0c32346c17b8b390e5a1a926f0c86706ca0c643de88b311c219ec1dc829b053a2e1c08f8119038a03d44a1876700462f4c30c849c9bb319146d1c31d12fe2e1a281c50314852d5e00f8e0b06321ef470c867b105a2d5c4338365197f2d0c440866106d60f0435086a304fe32fc0c98766997f0c643de811f172327a43b34b57803e3864430882c96872034581c263170d25c6651875b8556087a39cc64f02321c0e18e8b6088130d7c1da43a99bf6387212cc221067503c64b8811e812b1714145404d807237ec08f849f16860f3c204401f9c160c640788e0b032e386401c804d0e0613e4278836706d20d7c1ab81970c8a2cf404a83a9053a047c00f825908c3130439c87fa84b3191433682d106861a4c11085c904b10256278823f06be0d5c0cb864507761d6c08f809508c1249e18e897e8eb7065c1dd8b3d09f213c411f836706d20d7c1ab8645023e007c230c46109822b4439cc31d16ad007e00f8c0e88c3191433682d106861a4c11084608e07382c078819700721594381809f813e047a381c197167a0da457785610a5e04061b28b130e0a040450f404d81e20d7c705819700720d9c1b4867b167a1d6c02683f3813a047a026c67b1c16065c078835f06d20d9c01c87031c3219142788b3d0eb613e41b283bb06aa389439987390e861c1459a8119023e2c0c0288c47009a14bc08080bd08fe188c24e858907e51c0e7058197007203c433d870290c30b3c18e8c108e07065c2b0852f0aca2bbc1b4835f06ca218404f80a5023a0eec08083550e621c0a430c197167a0d9c1b4835f0eb71bf439a83550db20eea2cec11f1c36127a218c2770db103c6705819706322d1c1dc8dfb00720ed40788e190c8a10c4126829b053a1ffc2ce84f1101e32fc388c7110b121662388c4f915ea37622cec7ff063237ec0cb8d650ac215947118465180e368c40844319c16065c18c8039076a386433d8861027110262048b9082730c640cb85651aca37ec1da8d8b170218642188d7681e3) (ReplayFast.packedGroup 6 0x4c412c44618c8a0d7c2304d858632046408d8c5f1a0636060c988449aff0c744e7864f05d225fc632810b00622d022e2c5c503b616426bec66d05a20d0c6428645063a35f4174897f18ca00c40628428939f0c744e74d7d90c20c74145830497bf2f7c51d44ed819613b26bbc00f00322d0268fc645109932fe0b18b2b0c360be20b4c16b02d2276c17c4a11876a0ecc0508a10970b0a6c65f402b883e00aa582c64516091d6e322875a930b19344c246ef970a1bba65fc3511a3d08561a88214805702040154b1f8caa32fa233c45908cd25c664b8970888b190c222441b863e106a582c6cd163d1d6e3668b0488a70c7c3ad443588a610d2469c31111a52e7e16c8d8487ab0f545cf4d4580123512659c64d19650c4e18f83129aa7004c6e0498586462612291c6c90a452bfe01f8afe93a30b5c4e84d358cce34d269bc66d0689330e3268cc28977130c25d4d1781b63692686c5131a19336e3258d52935f19344d744498bca336a017c449005d28b61678a2c99f32fac5588df69323010c0868090927f2f5c17c41238caa1a84091801f0ab224fc1d98277132124fe53184f709fe19540918a590d420ecc1da853704ee347c49f4ced8776064c6104ceb863a2fa43128c93193d33261a68cc91ac533863188d630fb2332606d87fa8c63027c191841b0fee205c3188da48837106c189409f8faa027c3e84cbf8cba197c281c6190a0530e64d98884941713fc6ec48b18c9e282a248c6770f2e1e4c45884909827142c66c4bf78bca35825f3ccd900de2baa03bc18d00ed2f7600b800f19d52ef63358af2969b2d345ab4ae595a22d345ab868f15ca1a325abc6690cd6201a5a6c5170bd21a425a1ca430fed2c7e336868d0d1e26d42ee85091aa12c162f289d50d22145c56e4ae58bc22aa628488069487146c7014a4184fe1d3a4d9c811136620c2512c0e50f0d28460b387128eef1ddc40949ef879e0f542cb49df91d605724eecc6919da2db24d9c263176d16ae2858519091f332433a801684c333e43fc412386320136026812304c20c5441b4261862a0b9a091c04d062a1f5a026c5ab108216ac091864f109211ec427883d0f2a013418883fb1b9e1a6464786a10bda21341f28a27093210ec4d941238b5621042d5884f0f2e048c188801f0806277c4ee88490212288c5128d9f131e18ac2478b4104c20c2a4efc5ab02460c4400f84c31092277623d83fb0d32299c07789dd10991a6630b8699187127762c38afb1482188a130c20504c200a24d9c9e1152501e603c819c8b57048c2d589ad81b620422d5c1230b56272a4a8c1e910011d6e32781090eb6263c6e645ab8b56048c188801f0d2e0e9420187090eb7130c3278109144637544c780df019e0f6a384c70908f60fec25780ef12a21d6a34cc6990b492546312864517ba35f448a475b81be033c50d897f0ef91c266d389068b57048c4e584030caa048c175804d003e37ec52c8c8f0a4e16ac6b780db0b5b203c3ff880b07ca289c1fd85350a6e17444f085ac8b57130c550429181b6203a0e9c3d107aa16920bec47b0f65048e3f787ed02461fc43ea82cf062230443e9804d0fc20c441f2896f144e077c128824711a6277c4ee41238fde1f540268311024618a431286270fda1f8434b83a507ca289c4b78c7d0b92077c3e987d11baa0b3c4a887091699048e09182cf080629642938caf1c25048e5ab87e10fd219543ee87891b9e0fec3508c8f0d0a17b427f8a9313c20f943f6404d86ca013441b804d0faa0d7c41c8357104e0c44091830501de212442788411b9e0fec34e8c0082470d5c1af8839104e212418881f5109e21046e783fb0d3a16aa026c36506ae0c44091804d09821f5c43682d10c8a19b46f7404d8246013411f835f06ae0b3c0be81d3019e2fdc18880cf18ca0b3c01880db03d2200421484270cda32141a18149011608e20e9c7d90fe219b46428031068603140e987de82fb0b3c091804d047e0d7c1ab831102fa0c4c1748645110d05f60be87d882470a44091836505cf036c3fc412385220c4409180cf01b60b9c396c97f0861048e14880db024510c60f8878282470c441ab8c6501be033c3c1820313120414091875a852301341d389990fd905f6168831105d218943138309060e0d141a180c302fa080c1458b4d08560522026c36506be0d5c1888697074a013421884c110322fa40f6829117cd10c618882cf019e106c17483130c4a037c508896a8837033c1d4c1ed03d207c43b44313819e319416782e90c4a189c06d80df06120c1c1a28343020a07642138148809b0c441ab835f06ca1f643eb87d317d218946498d16803f013434b83a510960ea420d8431121e007c32283131b462204433834b058a2c7c41f4313809a0e9434b80010fd60ea420d884b0862243c322801f03be0c4c45987bd11c2270c18e872d10cd0c4e1888b05062510c620d83a9009a1a5c1d280010fd622cc3de88e106a210c453184ff09ee30641da829b031a347a218c3190fd5106e1d4804d0d2e0e94425835f06ca2204433831d0836243c00f81df1385106e63e890a8753013434b83a5109600043f587bd105a0c641d4841b121e218465f88668837013434b83a5109620b400087eb06320ea43de88e10caa1a8420d8881069a2ccc1d983b5014210c220dc04d10962d0c41643a986ae)) (q (ReplayFast.packedGroup 6 0x1b40488145100d18f6407863d10051d6e04e86d88e27027c70b826301ca034c3be87650c7b0f942edca9d1a051246004806b03e6366204fc01f013e358c1fbcd6704bb08fc12e42918d9a2bda04fc291003e15643fb8843107a1b3428d8b43011a32c4316862b0bc6209c575835719b2149c04f4291803e12546b4864910a21fdc32a82910b92177c2f3868115d613c41738cd90a4e29645e98357106e0b5c67842e78cee050c131879709210a461318655056633bc3c982df027e16ac17380c30a4e29645e98357052220dc4518d3885cf098c3c980c719b2123c1fb8b6e806b098c3cb82b30d421a7c1ab83650a4e20dc16b8a9f19e22bac28c8b6f18a201bc01a82690f2608ac09f88eb05cd124631e863f0c661244678834900d6106e14689de85cf16ac0ae80c717cd0a4618c835706ca0eac4518b61106d067613f87668247176c1a889c8813f2c7c35140798f4a1d82019c03300b32024026c0590fcd00ce01987ed05222132019c04d05ce01e434b809f0066048c0ce8a110eb5097636687f71b4a205a0cec3a5047e0d2c36681490fee359c5a1851b0cda0234316862b1962178c4138aeb0286333c66c41498c8a0ca4067897f01b61fec21889c2809b097401982e70ab20674026803b1bf60ecc1da80a1029232fc30d8a570e25067612e8033009a0b9c2ac803b1bf60ed465f8db680f30974019812305ce067403c8813155220cc06d841b1ac52aa6409823f01b635a203cc19d0ab22aa403c84529553114c1f28a27153b19fc24f419d833a28fe40980db10a1067602685590339052605086a1165609dc0a4419d8caa00ec6fd8a590d4206741d9425d8066027c12e812288a7200c06d884080f319543508a0b14b20f944f3871500f22e0433f89ee80f31a8403c84528e2b13dc5c940799bf6013429a85370dc22e9c3a7871500f20ee2091c2e702461b343e8851b0fc71f545bb8a3f0d21048e3f887890fba1f8c6cb81228e1313c466c4453965e01ec3a743f983da314204fc2e7013e0fe4384845310991c261fc809f0e120b9a508c6cd07ca340c2e4869109e2127a3adc6cd1006369441147098d9a114c3fb851b10820f9434885c918bd114e33d8697074a0c7c06d845310221c24401472b8d1a26d434785ad8bba2aa21fcc09f00660b9c3f687d5009a2c143ad87d90fa60d2c1d987ef0fc20a86513824b1995067613b8a1082930a84395819c813f027c019814910a2210c3ca883d07f2048a0a4c09f05d616b204fc7f10fc61f743c48033013e1f641a68122813f1fb43f8814906a2027a25dc01100121f7a0a4cca9013d00ce019836506ae0b9c0a484c10d9a1fe428d808d148632c42f1862d19e22c220a4c03306be0d5c25d814910720d5c1af80330976052416b835705ce209e3fb86cd0a36023467886319962361a0a4c0db0ff6051e18f8c6501b6191464280cf12fe037c0a38d7d020a052225dc03306be0d5c17387d905ae1f44366808d19e2178c6a8851b196100ce1b2803310c60d7c43e88fd11f20d5c318403385ce00cc1b284bb10da20dc26084f106ca0d5c1688a630ff20d44285851910322a7458444bb8976209c670884c904f12ec173803309e20d7c41388870caa33846b1868499c30d942d6c31f0b5a26b2413c4bb05ce00cc27883570c6223541f28a83104e241a318cc7d0c6112ee173803306ae0d7c3ec83650fae1fc42788a630fa20d4428c8d9f0fa50b9e34b83a50002007c3f3403386ca00cc47c884d10d21fb418f85ad122500ce173803307f21f5220dc2631ab90fe66b4823f19c2358a019c2e706ca0d5c20d80330fae130440c87f919f219d433b8b09019a37e4628403386be0d5c01987e710fa232c191882711ea23ec2c38da680670b9c20d836706d20d7c1ab803319c221e4439879d10ee221c1f2865514c62f0c34184ff0b96258c50d809313c221fc1fc8109064612ec6974b2f964e1d845978d5e99c3205c3fb82631a2d00ce173841b06be0d5c3ec87d30fa2367c5b7803307ed106e63e885085cf0d9420d82e71b1a0d441af835719c136361b287f111fa21b418f85ad1231106e1b2841b05cf0b9c3eb441b9c420d7c1ab841b0fce21f441480cf062607ac6e9441b86ca0d7c1ab8d8d063e16b420d88849b1b0d7c6c64e2186ca3894710899910d938861b28e2118fa2462714c7d91c4621fa712c99911f9388e167831f011d38862d6831f1951369e1fd8da71b9d387e17b82f903f607e44a14e1b813a0a6c4af4e1389fe17625ffc52f17fd355e2938d569c230da41b386d89c1717041a44e09897a24842774d4193d6298c21d84d11a8137de2eb85cf0ead37be03789de88db1bdc3ac846c985f03e46174dd986a220626eaccf113ba11245074bf58cc22fd44eb4c7b81ae03ac4004c2f985e28ea46fc8df18f5373624084ac9b93134424084aa96df11bc2f38b6e9b870ba41698ae29b83098c5714da78d3a16926d2c5e50119367e16b8a9f19e235426c5c0d501ce1f7a51fc5e315b9272e07580d70fbd1a6621d8bc48b5b362c51f8d8b074a007c34c83a50d2e007c6478b2708a635bc4e580db101616b40be46998d2e1954229890711aa0fec34c495183e2254201fc03f007a16a26c5c7f10fda362c6cbc34d06a2363604f87d89b1719543ee87e30f121a0c09185d306ae0d7c31887d884b3) (ReplayFast.packedGroup 6 0x544131851900de05740628252892720d440a8ab117d6094e072877280bf19cc6788beb0d6e0d0c2498a5f03b61902012c25704a6009402f4079863201e2145c5c30515176e00f8363158e03e429d8a670ede0f443b043698bae1a2203cc5db07760da400f829d0e560cb45e18c410e7a1a242eb80788e7b31045e1832d09fe01e65aa80788e77194c33986830e27174c48b437791661c4c461407986ee27f403c873a8e570d5c1b18039178631043958a6b17021a2421c8b848e570a743738775003e13ec27f8b8d0a762e3c5c28ac70ce61c4e01a88ae8c7b0ddc130873c86d30c641b485db84ea0eea12ecbc318c209744b144618a4e2b1a1b4cb55065a007c1b483770e7a118401c86fc88c30fcc1dd4369936e00e4148c75b023d09865e186850d1229ac5c0865708721b8212ec4ff07d629aa100c835105a20ac04fc673006b1b1c4dd401f84c2027c18c8291076a06341d980a1006a097400f85590f92221c33086a104ee0802130c09f06320984148c03504ba18f404f835f0f3a21cc4438a6309ee13fc1488369063231045c28cec8523097401a835f110e027c53184ff09ee21cc3ce836706d218f4230819312c631844414035806a176c148403584ba027c18c8035076a176c3e4818d0766028400f85591c3a20cc14d82008bb7027c18c803504c30ed40c683b30142097431e865514c627ac35084f709fe09dc2d88b7e806b098401a829184ba214201ac26106ce0da418c825d0c7a027c53184f709fe00d462085db013e0c6453184ff09ee097431e83bb007220f45c24035813e0c644f585c914c613fc27b865504c20d9c1b4825d0c7a007c148819316fe16c440b80350fed0a4612e863d08c109861b2835704ba09844368a7d0eee07a45238c9284c3098418c825d0c7a0d9c1b4809f14c6310463e84f709fe0a442edc19316fd0a4662083bb053a2dea130c31904ba18f41b3836906ca0d5c04f82910326176c53189eb09ee13fc2e48713056626945bf8c6119d60982389cb7d18c220ba388c31d0ff118f6593865511d9176e70e883287ab0f542cd4291813e0c641dd829906ca0d5c12e829108c219545934461813e0c641dd811f013a00e4708429185a2204c436883301a62a7c66f8dd484bb027c18c801f0ab219ec12e846110720d7c3308b331bf60ecc1da86a10f2a20f4050829088c30c6458a809f0632097423083b3003e0ed4050818d0ab2176c14d867b040337ec59a82008bb737ec32285db10361e443308b4a8bb71b344ea819d16990a4613b820084bb19ec04f8319003e156424a829104ba176c6fd83b3076a02840c688170536309458a82008bb70a4400f835706ca20dc16b88268b5b02744268843109e0a844f881e312bd0976148825d003d0a4600f81458c8a0512100cb1f0ece1a8a0afc31d0f5d0516366866d0d1a1a3c4da8a430b59027e04f801f028a057c3fd834d102619143668ae482bf007c04f814502be146c3668b770d2232c433585e315e60d2c56d419d8a360a420afc145013e048c0f6819d029a06740a2812318a2057c159801f013e221c1af86610d461ddc55e8b6d027a142c29387cb02a609b41328229012218244aa419d863205140af88870cc20d7c35085eb0d461f2c091809f003e15641d281ed056606740c588eb0bb61ddc1008c028bb7221c330869714fa0c7416283c113ae0dac1cd871b03ea03cc14b822115ce0cea0cec1450246027c0f68c510566057c443866106320d7c35186a10f92007c2ac81150eee2af45b6850b02ba019c59685db10da0f0413f89c882bf0514091809f069a220c0af81ed0566054c13685c91a0621da0afc145069a048c04f801f02be004c0f582b3157a141c0ce8157162223aa0cec319013e048c0f58c5105662af400c84cf002619541a68883141621cc00f85590d2e0e9408a815d00ce176c2608855073629643508527165a17ac0ce863d01de0624048822904020a5a31ec31914b22cb432a8b2705f23614310867f0935176e006831d0837080c3f2415f869a05145ac809e828b027c00f81450cda19140af86cd0e55057e04f81450c8a007c3668a42828b05140af881306a21fd20afc145013e0c6400f8559022a057c09d813f074223b445f87c9122a1f2c41989510eee2c7c20d886d06ca2f4c59685db012209bc3b381931bc5176e5948559117e23b458f87c901261d9c0ce88d50baa340a20dc2d1063a080c38887af0c520cf40ee43a186a2176a19fc1df13e1057e04f82d10632007c2ac871311da22fc3e487cb02be1ddc58f8d070c7a0d5c3518b2d067e14640ae818b11d6047c1378b90867f1f2c6348b6d0692142c20d415f813e039404f82d1028a1c4c3e587c9117e23b418c801f0ab20e9408a877702ae056c58f81e9074210bc034815f06ae1a8c5968b29067e0d241468091071a21b40ce89c996a61d9a0cec6a10be209fc2f782fd01f22cba0afc09f03d20c6400f8559117e23b458f87cb0f920b441a08345046a189c04882e902be29f41b28bd30d42149c0c480ef02320bf40c9819c8743341c168869713ba321c1d047a58cea382a389c351028a176e4178dbf0bb6208a19fc2d10c6e189c19f82e90427084c0ee43a180e60064041808111720e84319848d12ad18f6683801319e20d0400c82350a32277a0a2c7130c7a204a036c00900c6))) (q (q (ReplayFast.packedGroup 6 0x1b4381834d0fca1aaa4efc703069a1aae363863b003e2a9c33786710ca6125408a831d192a1a1434184f10b921aac4ef846f100e27b62648c7293bf1b1c26485788d57152435582ab14a51f9631d801f154e0c641d3c6c70a8a1aec2fc83a7132211d4085810d0cde19c4329862f063a324c15589df100e30743f249df88ea0e9c077841d00ca312c45447038d8e18ec00f8aa70c5e335c4ee887f0ff61c0c4b349dd99ae27243fd479f852219bc338865300da0d5c363879f069a0d6c1ae83591612217c3cd88590f3210bc23787f917861a0c4b3872b0b9215243558819130218524eac66f0ce22c244e487f88f3f1b1c42a8cd70ff6272443f8ac70a4e1e7c4b349c98d8e15144b38043074d259e23785190fcb1aec2bf85f911d51c4e475851912a90e9e2a2862f0c722eb2148c06d003e0e9c12ec88906b60d7400f88890cb60d3446188f10f9a0c645e1868509fe1cac148819304ba245a148c01f11e21f3414883ba874f0d5c1d3871306b60d743f281018cb60d34326868509f60c7408047038a4e1c0a3f2c65b069a1934167801f154e0454363849313761ae42938d6f0d0a13c443b87e48e071c0c4f1487788aa303446e47e58126125439d81b50ffe0974407473b89922702389c3a70c9a01b41ab871311021244619463d832e1cec13a863d02e230c239dc19706320eea31ec4fb003e18f2389c3a706ae01b432686c713761ae443f8527181a22141fd88768527193435c85270a92278c04880ef0525124e36386b90d6e152464d43a789260e9c1ac8d7b10cd0e9e249806d10aa22040cb84fb0aca30cc1d3887f08f62a0c494840510ed0e9e29383570c960e9a300c19709f6159418c8c3b17861a1453580a50cae30b2249c06d06ae04543008d6f0e260d3432d835b06ba0d645e186830d0a2d2442f87f90b9213fc3958819092618d431281138ff21e6c0f682b318a20ba4069826704da27e45e08113046208a40ab806700322afc04844938d8e1ae435b8c6d0a92124a395c31918822e145c589628e27180403688550deb21fc4428a7510ed18061ab80348bb70c7418444938f3617e42fb898101222c2403385e712b9124629383a78d72180435f406d80da0d5c04f825391c2065c59e409f803e23c422a8457181a027c46e407989d6259a036c01f00f20d440368673106a20540afc26301e30394069877280db01e41a882d106ae007c1a2834300da20d440a8ab1046633c45f5813b0ee6057c0a8406d85a20d5c03c8343068a094c1a883ab01e21fd4558823304560e9c3fc864d1862149c56086b90bfa181c03680c50f0501b60f9806d04d90e9e07883a70c96202c23d80f91b2612ba1d3c2d106ae01e40788253068a0314168835706860d443fa822b04662ac41a283ab0f0607cc0368c310a4e1afc35c85fd0c0e09b20afc5e7092103c603c835701e22ac45f5825309f60d441d58c310a4e057c325827b81ca28ac3c3415f85a20d0c1158233068a04ec5f58cf10d7e1ae42fe86070752253c507842d012103c6168835700f20d141a1825306a20454078881904f607640af427b85a20d0c52f825f158103c6168835700f20d1409d8beb0262094c1a883ab074e0d841b1827b0e56207c3c884fb0026071404880930df2030407886d684f70b445f5834306a208d4395425f8a4e30ca129c07906a20d5c00f825f0ce6094c3e78911106a2054475822b029a0d0212fc07906a20d5c00f849305a20d5c03c8345022a097c13d87f9101a00d42ed427b86a209ec4168ab1170d09ee5f582d106860d141a8801f022a09ec558822b17820eb425285db98e21c4a1d6c2d1154e23ac2ed427b85a20d1410084a518e21cea12fc07904be0d5c1d3880d006a202c07c83ab0231097e1ab8079074e0eac1b0836312b20b441a2813b17d604c41a183510cf6030437a8039138e207c415864b0a8a1afc1478a5f0026071404880930dc61b7408f804f104501e61ab801f00f2062c0cb827b04a6124c1688357003e01e40c5819704f6094c1a2811504be0eb42528c710fca1c4c3fc48278c9a2b044f689668fcb094c5f5873b15621c4c5e0473b97d620643268b9f0e5703943b445db84a608045588b8704a62fac55885da84bf09ec03c8197032606341ab801f06c22f0c1d684a5158e35bc12f43ad803e062c0cb8253075a1f941298beb0deb2ac45c385db81ca00d43c343ad803e080213dc01f0e7601e41d78197032606341968357003e0eb42528d6f1786310439e85db13fa09bc13d86f48e270c744d746f58e7a31045e18193003e1bd446187128deb045425282d1068a31c41a1823f0326007c37a8b0b0ff219345cf8a9b04711bd6168834517d604542528c71068608fc37a8aa70c9a2e7c11c80e508511bd639e8c41178621643ab86f519ee00921d6c079075e064c1688357003e0d0c11083ad11862f0c620873d0e271d5c37a871300490eb61ab83ad00f20ebc0cb81930e561f96585803510151cae1688357068a04545f5872b10ca31c43268b9f14491cae16883570686088401a88b31786310439e87570dea00942e9890a875b01e41d68197032606341688357003e0bac1b08bc318821cf45c68b9d171e1d6c6788345068604ec395475b915e1ee44b1473d89fe0da2395c64b0a8a1afc2e18b1d085e2dfa129c6730cea19dc4888835102a) (ReplayFast.packedGroup 6 0x6b601588bf11da1f241ab886d06b20d841b188870df20b441a18165068a297c0d68131038a190406086d708f2176e08f8461804612720d6c1db0eed015e00f805708c206b42ed875d1096065c36088370c9a247c1ab86b90a4e278c2b080ef09e22a34347475d80ae11840d685db106e193400f891f08f60d5c3618c6d0d721adc29384ad01de1d74546c62d0c251d7636185f70eba2baa080c91f0c9a125428d8797020124de2f185211335176e02b8461035a0d6407c88390bb6189449b8a1f109524de3618b428bb7015c23080f9003e247c1ab89e30a4e1b0435c42bf803e247c36182be835b24dc326801f123e0d5c36086b90a4e06b416785da89c71adc34784e3136a2a343464a978c8a1adc5bb89b50d1a143c546c5bd0e7124de3608936939f065c4ac4937803e247c2528357126e284431a89cf06b20214541c01f123e12543fd8a638c8a37f2042c64516ee1a342f280850bba2aaa042cb770a1e19143468c8506862abc09d80850aa6297c35d49cf803e247c433819718fe15843fc8527139e1aea508c01f123e0d5c35c86b70a4e2b1c00f891f139e1fe249bca11003e0e8c322891f0ff224dc529c35906ae294c0a28ac715b6149c6414a538a2e2952523c9b519ce1a32508c01f0c8a247c1ab86b90d6e31b42938ac70bee1d745844739885a1ce24e7c64516ee1a342de8d3a874719141d1446180ae00ac23088508e7717ac565891888c300ac4098a110056118432683570e76243c0cb89cf02311cee337867116da19343e586c712ce149c0d682cf05d61cea508c4610c9a0d5c4e7849113c5273e16782eb00560d5c077873b94fa0c22235c64d0f96129424a84930d8e06d435b8c6d0bee2db428c873a88c31184015886d01f2287c487446180561b1c409802b10da0d6444382d100da03e43e583571aaa33c41a1820912a21ddc5ec801913c6149c4b342bf88c21ae20b2c0e517d9015e0b2835906ae015c15f884908d621924cec6c3074511ae167801f154e193448f846b10151d762f18517133511ae32287e4857f015c0b282bf06ae007c48f89bd1096065c1ac88370f2a210c3cb864b06ba0d6c3608cb30d721adc42780930a4e152c2fb86e715d61d7421783bb0ac6158423584f115ee205c150884c88e711f424d42bf8c8a0d5c00f891f08e6065c15f447386ae0d64239810a91c703945a047e58d82314c69a86b709c617dc39cc0171aed0afe4de864b0d820afa239c2cf0e71042e00f891f137a192c43386c1032e1ae463f8ad680af05940158851120e1f94015835910da19c43378b6d06ba0d6c1ab805680cb204c28c890e80af0b3c32587cb139e0c746498c9511c6043408588011322062c155806500ae11cc05b47e5805621440b2835b06ba0d643f28197005621b4483835711c70b3c47687c9139e0c7464a89911232024c1dd88d50db20a8448a47e58056241c1ab8035121d18f62a588a48a4b1a3454b8aea82cb0d5c01582910a4a193401583570eb6059413ac06d110e20e436086450d721adc2a585f7136a2b6a0b2c357003e0b5c553802b00da0bac31e885110861e5442586c1032e32cc04983bb04ea059231ec02b00da0d5c31e819706ae0b5c39c452586ae00ac3ad82910f3e094c292479f8f7a065c01c475b80da241c424887f0d8219141688d35136a1a3454685dd1a4914961ab802b052201b432585251102221c41c81970d82191435c86b70a4e152c2fb8adb0bc626742b0452580560d5c24a8525166a1d6a292c64b10da20dc36086450d721adc69a89b50a9617dc69d85248eb70d8c1b0875b10961e7c426475b86c60d8401583570c7a1d6c3cfc79f09f237d23cfc197003e26dc08f8b19013a1bf437b89630db21dc43ac85cd0a7a158c681846a8eb70d5c01582d10c9612543ad89150d82191435c86b71a6a152c2fb88e3010a14923adc9150d8219144da463d8c96243c3608645057f1ae435b89b50a9617dc691429180da1b1c4dd8907109219144da868d1a6a17742848d2480db199c33988868057007c03688530cf601b401586731ac6194c15f8bb9109505960b289fc805701b415f884b1af601b415f884b10861e5c14882eb0cf60d5c41c863d05ae35a445683450fee2a7c4778263028604fc57582b90f2611cc2f3802b129d1c2622b88768c0312946b7416582ca2d5215fc06d05220d5c15f87f70ce219bc575863b0f2e193436389c912ce212429389e301de184a15fc06d052219341ab86c713761ae44248527181a213c1fd8840852301b433d835705220eac5e88d690fee20dc33982631aaa1e4c15f884b1862149c300864b10921c0e4278a75108118066b486b90d7e17f43038cee857f0a44036835717a21fdc41b867b1ad2098c6aa87930ce61e5c36389bb109203e44f185270d721aec4b386350bee33c4007429180da0a4441b836106c6210c3ca883d0c02212a148c06d106e15640368357003e0d641b18bc30f2e210c41c86730d8e26ec42480f913c6149c29d87f70d721aec3b889670c6617dc130870915d5097646e875a82031b1c35b85f91376124c475873a80db007c036825d0e060d5c3cf81010e061e7c17582910c4e01b443c88810c7a0c7415f479f852201b43cf834d06b60d741ac885f10b21e6430088668f3f194c33d8cd711022ee409183f90ff51c0e3cf829106ae)) (q (ReplayFast.packedGroup 6 0x172412e832f00561b1c15c82530f3e0a3a12ec39105a200ac12e87cb1026241c199835592b6243a199c64b11d6151435a88c90b7a1ce4220844b0afd09762e4825d05721e7c0158253051f0afc45987bf13620ed41d98bc30d121a0c049818d09fe186c32b8a5712c509761c8839304ba1e6c14789b084bb1724168802b076a0ecc5e186890d06062c0c6819309e213fc30d865705ee09cc5ce825d16fe192c2a287b10d6a15fc46489b10b7a11c439c427580560e9443f82bf11020ed40c586c7189209d44dd829502fe24ec53042758c96151435a87fb0bee06b42838d2915b5097e01a802b04be09d4197c3b5032e1b1c487427580561b1c15c82751616252215cc02b057109d6015879f04a60afc45983b50766063413a42bf8056256a12fc391072600ac12f879b13620a3c15cc95b10cd0a3e432864b0ff21e6c147425f872600ac01d83b50766062c0c6829904be204c40587ff100a2c2c02b87f50523269432585450d6a0b442fb8291163a16445bc429188de15fc226893884bf00ac1da819707220e4c12f87cb120e243c4d8864b051f151409c86b484bf00ac1d983b5032e063401d825f04a622cc13ac057160620b212fc02b07660a641da818d031600ec12f88dd115e1eec4d880571056098c07280670f0e24d42d5815c84bf00ac1da818b05a2192c2a288c904031ad42fb8739035b14645b2413991d625542858713013f17dc58e4035813e00ac3fc880b129200d4585409f8056027c436886512b604e40a8c6c710cd04e632589bb0d72097c433409f97d600ac04f8ab101ca1e1c1da8197006a006a04fc02b003e0ed41d9818d0326065c01d8201003e0a6c1bb809f0522243a04fc73d178631045c6809f0e55015e39e8bc3170900ae00f802b00ae247404a8057003e214c02b801f102a059400f802b00ae247448f815102721a4a0b2c2cf063a034c64682e882a3015c00f802b123a0d5c437835911120b446788aaf0bc6054209cc057003e00ac48e835710de0d644448c8502aa2052080c34b11cd02563228852810b178c403406d8d822bda02bc319010a1fdc042835700ae0eac036801f123e0254316899d109618d40d64095810a025423d8057020220e4199832f0c4621342c3884e8203007c1ab805700da247c0808cf10686021442583ab027218940854139803e247c67886c1126e1492080c085012a01b41ab801f022a04044ce88370c4a0afa042c085059e18d403680950d822842042c06d012a0214322801f123e0d5c360868f09c6193409c8a830a12294c3fc408580da0254252801f0c8a267448f864506ae1b043478a97010a143c3268359148d025604a835700ae01b400f891f02ca18b442489bd1096192c1d581ad8d8234d46ab86b882cb02543fb809502ca20dc1ab805700da007c48f88490f2e06b41968d670c961b0465985e505721adc0418a94835b0254036835700ae0eac00f891f109226f4425864b107233c4085834282cb02543fb801f00da247c1ab8057012a0d6441c8343109226f4425864b075633c4085c6c10d721adc29385c30ac22bac2788e0c812b00ac1ab810b012a18d416882cf0272059204ac10b10160d5c0368095003e06b204ac10b012a04e61ac87f8812b0d5c015809510fe192c13a409580da007c1ab80950216125448f86c114c5042e1ab806d02720d6414782cf02162192147c645003e247c1ab83550c9a0a3a1aac645003e247c432879b0c961f92147caa70fc906b648f86451afd04e61ab802b0272192c3ad413986ae00ac09c816584ea21fa09cc01f06ae01b448f82d10d822a5a04ac91f0d8626f41d1880a80db015c015885100da04e423d84a50056214402b835702ca204c04a8625122a06b443684610c4a18b41ab8cf113a2154c1aa86be835b124456340958056204c25283ab06ae125408a828f05d60b3c04a81ad024505960158165102511864438333065e188c2c3891882cb00ac1d58357022a11ac1474095859e19341a1834502ca31c4276830f012a330a147c02b12b221b209cc02b10a2015c09c806d8c76189c339806d02460d6440981ad94fa334209cc02b102600ac483864b10a21f2c02b81ad08c218b4147813906aa048c2fe86070bf217dc4ae806705ca352a1aac02b0c5a0d5c1a1862d1c3a0b94145830682730a3c01589070c960d5c35f8545121e00ac428835702710a3e015885100ae241c23089150c5a22fc47687cb0f920eac1ab886d06b20d841b1888706860d14098813b01821544147809101261bdc37c872f06aa08fc52f81c50dae078c1f7896f12311546436862d06ae0d1409880c102760d0c48a864b0d7e149c2a2890f112215842798777117e23b43e587c9038a08bc11a88330122024c4b186f90b12173436b81e30b31118632583ab06ae1d7401588bf11da1f2c1ab886d06b20d8444382d106860d1409d87770232047c0e2823503b60244320809308f211844a141ad8056241c325885100ae0d5c4dd86b90d6e243c2938551035a18b448a85db005621b41ab873b03ea29f418345db8bd600ac45f88ed0f961f241d5835706b20d841b1888706860d14110828f0262024406088910ac2024c27986f912c61cc42c48355047e173452f85bb038a18642ed86d6835b0eac1ab802b120e192c35b86b90aa21f2c2fc8091012606b43aec2cf1afd) (ReplayFast.packedGroup 6 0x7c01a8057012a00d400f891d003e00d448b88c311e21f3409c891a80af007c01a8853003e00d402b891d057e244440a8077968a0e8a02bc035003e214c01a801f102a059401a801f102a230c47887cd005621bc03b832f111206341d9805702a3057c41a4035863200d204fc4cd131900d615f803502a2027c42588b311c21ef43228503121d052e48c8645109d027e01a814b02a2286c4a98a1b0d8e027c46a82bf08f6007c08a832f031606343848d6f178631841308c0d07a22ce450d813915fa1d420a8c913006a05441aa426197861254293853b044e1dc4278826082a300ac1d9809f1ade1c24197818d166a0e9a0a5c09f006a0544481809f115e23743dc814a88b7054422d86450e0620da22dc86d01f21b1c24a8115158e149c51584f11896089a1aacd1f122905464248645120d052e09c8904813f052c04f81508297052c04f80350c4e18942a286c718921ae414985f90306010c04888510fee23ac28d89548297027c0a5845b02a10a4e31586251759027e01a86450526027c313862500560d54249c7cb0d8e15146248493174217e423a8813036a1c4c6a6857e8527138c1494503921a04e6015813889c7027c22dc0350c5618942a28bad006a189c36389bb071e31242fc86250a8a2e844c8832f0316255427889950a0d027e01a8645057e027c149890e813f00d4313802b0c4a18ac322809e85270afc271802b116623843de890b0273161c14983b2813f0e943638545189226ec2fc81391026097c3e5809f0e2626c209cc5f90a8a1b1c2528403097a010c0c18091027211d440787f910060f944a4845b14d5138e15f890c892719344df8492899734442d34035863200d2248c6630cca140a230c3e51c3500d601a86c108c212440a8448d891a152c704449188c21fdc01a84cb0c9a146c4cd8797126e17745758541092234fa265c461006a1fdc0158837148620e4162851b13361e5c49b85dd15d615042488cdb0e362122248c5f90bfe23ac2bf446188c212440158b0b0769124623080350d82007c48f8b770a1e007c48f89b50d1a00ac4ad85dd1a4511ae2ee8af0873305e41cc4461803e00d436183a3123e203c361880307ca340c4cf849e806b00d442880350056210c3ca883d109e0ed41d9818d074f015c199829398aa0a4a199cbc30c2e161c2c686851c261a0a0d6c7710a75052e0a58151857e212a0a5c5590056007c0a58849076a0ecc5e1818d0326054441b414b8fee1b1c2528545065e062c0d6814b013f151425286c70ce623244dd8c490726027a197c02b0769097633982d10d6a1ae42fc89b111d6097213cc26304f10ae61c78306852700ac1da83b3031a064c02b86d884eb1c6c483414b8d8e15140a582750ca619c433786ad05261e6c1994293805601dc66b89f7035909d60a58545074a09d462480770bee17e43cd839911d605fc0d682b91611052e4dd89d500ee2772089c5450c9631242fc839911d605fc15c8200806b00d417582cf0226052c409425d8402142c4aa414b94fa034c4a882e8822700d415f814b1b4600ac1da818d076612946b7825d0d8e044a12ec7ff100a1182089c64d074e00ac1d98299076a06340c584a51ade0b3c12e8397071e0cbc4df81130a4e150435784750e72303443b8a8507a2015c6df897a84bb129408a86ab094a19341d382cf0526020412e414b857e368c015814b0ffe1e3440283b507660634230c0570fea1056167841482971b1c0a5441583da34621d3c2cf06ed044e20f8112851f0c74183414b822a052c147832f859e19341978377863a325a197c3950c9a26fc475895509e2142c10086530d090a3e326854512ae09e60698a2482970b3c326801f154e31b40a586bb12ce1ae42fb83a71a49052e3268c6d059e007c55384950a8a15240a589df0d6e124c2fb81b50226349212ec2cf063a2c34184414b859e193433988ad17d6017c11788e282271464034814a806b00d408987c910da03e401589e305fa0ed41d98273031a064c0cb8766822700d4252802b003e125408a8d6f076a0ecc5e1818b031a064c0cb829902a2216442f879b0ff2219c02b88190d8e346c5f986830d0a172427886d903da33bc137826d145a019c0898091030e089e264857c82a312946b780f9185e2b1c17e84550a7609cc4624035806a0a3c12e80350056256c0a880778cb600ac1628b4900760be417b836b066e0cd403b83b317861a0c079827903961054113425d806a0974147c7c911da22fc03b886c84bf097c2a2864b0f961ad414a85f7073223ac0bf81ad05722db212fc64b137631b44e48c4280ef0b1401582f905ee0dac1da83b301e609cc0c980770dce1c2c5b98337026a37fc26b849a84bb00d4015865b12b6097c43388b311c2097212fc0350cb6097c338866f065e1ab4357828f0f361fe4199cb090d0617240d6846f130e1852197c25f0cde19c419788650f361fe4584854512cd0cbe147803484bf00d419683a504be0a3c432879b0ff2192c2a286b5052a0e6447581830bee06b420184cb16110ae62468c98851f0b1432d802b06d60be417b8337066a0ecc5e1868301e609cc0e585b3044f090c113425f8cb600ac4dd88dd115e219412ec2c505f22f0c341868508762e2201ac02b006a19cc66b895b10fe1fec4408545076a062c36381ac806b00ac13a803504be))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c555405f828a1fdc04a801f00ae247c02f808d05ae0e3c1a2864d0d821ae403c80c90c25023602f82d7071e33c40a2801f00ae247c456864d0119042e2908aea811b042c0464145803e015c48f805f071e0454091c64505ae0d146bf8c711af9044e43087f480bf015c02f8113161605143fb411380be1fdc02b864500be007c48f8261006a00ac3fa83b90492093440789f11021017e02f8095803e015c0cb8095123e023204ac91f0c8a267432286c1012a2dda046c1130c560234425405f80ae017c09181310c4a1b040ce813995ee13c4290850f10962bac2b08527174104c600f8057123e044a091c05f106e00d401583b90232047c07a8817049a0a6c2d6408d8d82146c04681ef0c61044e69a86c1126e143c34685dd15d502566cd868c80bf015c322801f123e00ac04a805f0771025669a86c119d1017e00f80570c8a267448f8253023e046407a8d350d8213c4287868d093e11ac15f802308c1015e01a80570ce619c43378d630246017c5b683f91025017e01a80570ce6048c6b1834d19ae00d41fc806a80af00d402b805f102601ae1a687fa80bf015c409803506a21fdc3fa805f071e262c1c7864d05a20c7467589af060e204406481f50b0e2aec413405f80be2c2c098880c80bf00d43fc806b03160d4401587f70fea1fe43c687ff0566025417c811b0c420b2424d849d0cfe008c02f880e812b1b1c3fc80f9012a202c4dd880307260a442e48d03101d025607780f902aa202a035c03500560ee41a8811f023227a407a88050f1a204436c827704e6132a02bc057012a00d46b1806b0226243c0cb864d063a1ddc525898e8227025401a80571ac601ac32681150eee124c4ab4095806a015c6b1806b0c9a048c1a682cf063a2d64101898f194603bc6a98049023501ae01a80570246358c015806b10da025448781970772044c44382c505ee09cc3e488ed06d608fc36c4113832e00ac713409580ae00d46b183a5024601ac443886d058a00ac13a86c704bd01ae01a834d00d604e4440406b806a0d3442a8879047e00ac04a806b0c4a192c072887f1872053407c897b14ea06340c982fd023607ec422406b806a0d3442a8095074a01ac0c5822701ca044a113c8550e4e07b413c4113986a215439381ed092a0454069896b00261b1c089823304021384113406b806a0d3442a809503da00ac1dc829904f605340358cfb183d09ee01a834d10aa025439381ed074a09e631582338d8e31445d086b515b6141c2fc8700829b00d41a68c3510aa0e94069896b0026046407c887f02271b1c0894095806a0d3404a864b0de9025601a834d0e4e1b1c35c405f858e001c55b405780be053402f80351ad2015c315802b012a07be2a08c1280bf07bc131805f0eee098c119425d8c56189402384bd0f7508ce09c8b8683df017c01a89c7032e00ac1dc8057027220cc48a8249049a27c40a5405f8ab2015c316801f022a017c11f80d303de0c744d78c95071e274408884a5075907be02f805703da034c131862d05ca039464f823307220e4c0f78041008a0acc10f41ef84c6109c04881ef05622a3a119c0d304c6327c07281ed13160d0c678813b046607bc628842c83df08cc131841d163a286c3b2405f80ae189408a805f063a26bc1c789d117d6324c088854503dd017e069805e83df18943168c8b0685017e02b811500be09741c9810f03dd097602b862d00be04541a2892103df116c0aac5450525017e1d0803480af017c02b814d9096214409cc197026313ec2ce405780be00d46b4802b00ae02561318797012a1e4c03581ef19e623ac09889b111de024409c88370a9204ec16183ed031104c60f7806b0562253c4548a8f0b8211c4575405f80be04c4131814d0c960394069801b100213ec13d414d82620b44072826301a62d0400d83d91002010c0cb84fb093609ec6188479147904c601a89c70262192c326825d139e0552098c035138e065c19782d10056007c07280d305ce07144bf831d02aa1e7c12983b9143e047c58c8299013a03d4024813108f2188432082f703b609cc1a183490dce26c40a9814d0eea02dc231856301f214f20aacdd910d904c601a89c7032e00ac12983b9143e047c5228b35093a008c419829b1285017e01a805f0c9619341d182790262146428580e501a605541738d07003109e6015823f04c609e44d9873f01f22b1c17e8a750232046c596897b03f63602098c0350c9a0e8c01a864b04ba03e419782d10056125408a80e501a6180456382e70a4e071422086a711460d0c098813b046a30bc060809107a2046c4bd80930046101c6ef44418c9611041c889ec8883192c451814d044d0b9e173877680bf1b1c02f43a78592001a1d1cd1b06a221b212ec90706a220aa02fc2d1006a125408a825d0746132402f43a38a32142c39c8ba10bee15242b483a30c2a0aac159832e874716fc3d284ed0c81017e01a825d05a2125402f823f082a09e468d8ac70a4e1ad4301857880bf017c1c8832f11d627044d8432f8022002400987cb05cf0d443b4425d8a8a232412e8ba10022002400987cb085a0d441d48c510ed10afe2ee8af284c31b044be413984c61e5c5f5834319e20d143c9822b04662bac09d806b01220ac46778441029a22a204ac673027e16ac5f5848f072237ba02bc5410a160b9c66c40358632) (ReplayFast.packedGroup 6 0xb3c3e38a0306860eb4102820307ee18941848c7102060fe418943f7863627fc20a81f1018a24aa1d6c425011e2214501837906360b3c18287af02060fdc189431f828e19b4091408f884a023c48c83bd176d027e1e683c7070623ca047c65b011e07b44188913069e265a047cbb71022017c212831b059e036c174862512ad017e32784250636017c6498bb680bf109402f814b070a246c1bc88850cb60d5c5b5805f0f8e10943158413011e193c4088b0f0da6027a02fc42516b60c7c212831b0062017c3c2431f884a0c6c4bf408f884a0eb448d82cf0636023c1ab864f0212100c18f862b02962ec425e444186a2174c611442d81c600ca212c89b135a1fbc00f88fb082703a440843f983e21e1218fc31f059e0ba406783f781be07a43c240bb8cb60d341ac82c5062a0be419b81610d061a1405d84d70d310fb607480db11f6007c3f743db85d20b4c5db43d78642080c3d743a78b0e27c42cb8027074e387a158c31707f60ac21e9cc1b0b310eb61c28e2287530f341e281b906f90e8e3128a4e824304840618be2874310b400c800f002e0f5c1ed84a286f70db45fa43618cc22e5a197c6b7051a171a187c65b0c450b9e028819502390b0e2fa85a685731ff42ee8e04856303e46178c011a9212c2149c6571bc10a4632a8a590d4235041d9428b8a5e12c213dc25f0fa909e63e982631b1509d632682b884e70b1417b833503ea372a138c6270c5a0dec666425f81d21f42129c68909fa1d42121c4ad095603f457f42338406354a113c64d0d6e18ec212830e8203191c0808b5a83a33184620882e822305dc0884165869e174c372415f8cb60cd40b083b30d0609c412186d8813b07440ea830680730b3c18d8306805700d40ce802b006a00e40af86970d8e059201cc03502be00d4244864b005600e43c8881f104a1b1c41681970776256c04e8c3f01de37140d6c527175904c621b8596807300d401586c7035a097c4258039167a20f409841ad8d8e06b44ad81ef81d220320d6c6c7046631041398155044e1b1c34b803903a6191c3258359007206b4339848905a219042c281ef0b4e0bd408c41d388b21dfc2fa402b806a00ac09cc13910a100ae01a802b033b067441b402b805600d434b81d302ca057e0af8d6882cb05943c88825105620b407c8197013905961398155044e094c0b2427386c62dc2129c197167a00e409883d107a624a4457416591661ef448080f902c9089e0c98be083a700ac1138d690c96074c129882c83a709cc1ac81d30ce61e740d6427392b6212a0e9c3570d6e17ac0e9825f832e212a0e9c039136e07bc14e884b167a074c61f4227805600d4113815084a7209440f879112b630ec1ab8359187e206c6e2867315a9089e113823381d22c2a113c35100720ed41ac81ad03de0464323864b0ce6122416886410b0a0d5c35b85eb05ea169a0f7c90d117623a409841ad910221cc43c8130805700ac428802b006a04e60748812805700d401581391ad2205c41b85590d2e07bc0c68193109203e40d681550f2a05920f7c5590d2e212407c89b7053a0a6c1da803906c606b40b2c16508aa115c25841ad87a20f4c2574139806a00ac09c815f86a2054209cc13902a303a43fa409d823a26dc1da809d06c20d8c36c41398272196c0af865b058a0d644b0413982a206340c98139033b03a43fc41398ab21a5c074813882cb1bf4373877102ca1a143418df70902134425641658c32196429d84ac827304e40aac3610536306209cc78d1882055420985d7089e04e20a8c69702a21e6442f886507760a7414d83b513fa05b40b884ad0c32057e67b868282a303a46c483b506c20d8c62085590d2e05442eb815590162e7407c86590902114425641518d06186c30c8659141204e6405880501f21bf40d684ac8057192c201802a806b007c41488fd0272055443186c711ee211c0cb801f11fa0d440a8831d059e19341c789af060e03bc47d81f5119623e401a811d0b0e2bec203859682ab007c41488ab0f6a2364098814d8d8e23da09cc01f108e04e400f88fd10520d4418e814d02a321f432d80350d050536167864d0ce60e3c35b8307028b0a2c1a14139803e23f441488ab0f6a23644318131003e23f44148351105223f462088ab11b223ec47c80350b0e1a2434185970cb210dc3a9413186a2065c4db829d187e256a080c0d70751023602880a680f318ec35f407785b62aca02fc20b13e5015e6498768806b23f42e988f8805712fc5ea401f8632007c02b885300ae00d400f805f11120d3448e88150c8a059400f8057006a017c444834d123a247c3228077069620d46b684f11222065c47887cd005621bc162836b17ca0bda03bc01f00ae00d402f8889069a247448f86451a7a040202fc057003e205400f805700be24743228165003e015c0af8057003e21bc015883500ee24440cb8de507720a6c46188f10f9a03c408c811f1632071407c80f512861bf437b8023009e1dc43ac849f0a7a13e458d407780ae007c02f891d0ab201da02fc01f00ae00d41a8815080af0c6403c87f7006a017c03c8ad1003e015c48f864504c101e602f8057006a01e4046819707ee212a064c95d00ce024204ac54f1889023601a805700be01e41fb8d6702621894360813880f3007c02b80350c8a017c48f86c11a6a1a3428785dd057e)) (q (ReplayFast.packedGroup 6 0xc120bbc051149902ce1e3828502ee02cc04444e185761af200ac015045e098c6f8409f89e22ad2004c009013d04a6004812887ef00241fb43db80120f6a1d6c00907590c4e0048312834300240d0437b80120dea1d4c0090751032600480c88997002446f41a78012069a144c009051112ee0048b74896b002433c44a38012148a247c00916a10c36004830c88e7002458b447180122c3a235c0091511115e0048a3685570024155442980122852213c0091401107600489cc87bb00241ee43e18012109a1d0c00908390e0600488b486fb00241c0425d8012261a11dc009137d089e00489b0840300244d441c1801226020cfc00913f50246004837c811300240484087801223ca03fc53316561582022c04703821f7a000c79300120e9402387df0d2e000420e8427085219140228032808f007c3c784710f2501162ac84c51a1a0e82021c64f144604242618d6a8083351c11340378bf20e1c35d40138c8a1a32004c0090f2d004627b8472801301fc04480870012123c4b640098476011c021849509961eec004801f0f16130c25a854508d61f3a004c7a3001200440098783047606dc26587bb008e010c12e80370ee6151432586cb18ce12f431f8639040100de3d1825d001200440098783008a08ec26587bb008212ec18b85590112021c03f87a70f622c7c1f08a610946115c1ab87cb14b22e6c11d87ad0ab21ec43d38b1f008a1a8418b8037166e1dbc3b887750e2e13840cf86fd023e09fc0278dd689c31eb4022831700a2047c051841107ca1f0a1f0c23b0ab21ec43d38b1f008a0c5c01b82c506d6275c1e0814b06da0d8459b80f3165209fc3b787710e161bf409a87ad067601442dc811f0ec2028c1f08410894708ec004801100261e0c0db86d3064a0f1a12ec0090022004c3c1823b036e011426587bb00fe010c322825d09461f2c3e185270ada15143e787ad0296340c4d385d307920adc3b444a3808e010c25140418082010c26181bd064e04ba265c013001200443c184cb09761eb40228a750f8d135e06d87828477002400880130f0608ec265c0131a2d08ee26584cd0475132e2478796891b192c246448f80120044009878300261254571444f832a3802212c9f1004e165a11dc44f002610940048011010e011c0218797091e1eec25a852704761e0c3258ae30f9e27942aa849b09be135a11dc04505d6011c0098009008600444a0823b1829123e0098009002228ac5718782847708ec3c7444f8026109425d80090022006c247844f0f75123e0238043091e128e312862b0971123e27880130012004400d84cb0f1e007c27d87a30f96128c65d862f091d132e0238043096a149c0228089010e01fc4a08c090c960f7c3e789e5029629842658a590d461f2c30b845d0b92165c3e144d7810e01fc0448045029629843178c6b09970d5c451444f808a0c5c00980090022116c22744a3810e011c02186330c7224cc362868e88b72b1c07c8a2088a30c5c07a818f02311096009801100120dde68b8782838303743c140458f36022422d832d06ee19340438045073e1142022c79b06ee116c32687cf0cc2010c0228425060a0d5c251864f0f76268c3df82bd0381128e009800900221e0a249c62f0c4a1b3c4be448f8d9e1a3a1bbc79b00121e5c516837688e303a43c1445b8f36021c03f808914c2004c004801108b60de43d48013001200443c180130f2e036c25d801f15c511ae009800900221e3c230c01f0065116e228879a88af1b44521445198ca0c743cb444f8f061e5c0098ae2884b0c843cd423d803208f2209c64d0cce0e1436286b88137026c20743f986f20b5c1a14129834e04a44c143f7879a0f1c15a837c87af0b741bc83d714050fb6321845c87b70f1c1e682c106f90eb619583a886270c8415e86c9159a19343a681a717062612141c47b1259017e02f884e84b71b044cd405f9022017c1f6889a80bf0c9402f42398cb213d4340414b8cc2259204ec5f30f0214ac29984670e9e13f42b281950dcd017e489805f12321b3c0a5805f013a24620a5c05f12321b3c02f8919029619ac3348d150a4220420a5c05f0296246434685dd00be24640a589b51a2a143c408409d96ee1a4433586690bc6345202fc05f013a23ea0e0c1b71549017e408823900be21ac0e0828309f624340db825b092e317c2e988310da62f2a12dc4f709fe0c5c12d835711d222ec3e283130c460be42c5858901e624c41f7849c862713ec27b831304b60d5c45d87c5058e0b241628b23110a1c7c1bf891b0d4209fc0ff4313862e0d5c45d87c505fa0bdc07a80f301f20b1c1628b23110a1dbc1bf853913b6246a141c05f10d608e440881c1062e096c1ab88bb0f8e28ac24d849f120a11e4310847d07d60be417b80ef0506246c32589a917f21aa45d642838d420a4c520425b8cb61954442837f123508e640880db0fdd07060e0891283e30aa41e241c1857a33f43e381c1146e20420e0c3c5047233f4041808b03e2096c41881c102ae2c445db425b83e208e404e88fb19fa096c0db83db121a342c0a541f1847233f40f881e90f0a034c12dc08b0106070636981c0847333f40d78810813b035c323897f01d61e12047c25b050608e202fc2cf084a0c6c047888506f2017c313862f13fe0c2404e803101861e1202fc425011e22141bc805f0636) (ReplayFast.packedGroup 6 0x10fa0a3c1470bca23f20a3c4bb10c61c04267872f10fa196c0a388ff0ce20a2413bc9451125051e397887d1012051c449834d00660c641af8276828f0c6c0a344bb8e7623fc159872f10fa196c34188090dce0c9425d473b85661cbc43e880901b61f9c18b83c113d607d43738979064a04b41e6473983821852397cdc110111cae0d581bf01111c9e47e872716ee211a393c8fd0cd61a4421dc5e31bd5013618c804c84ef195444989eb0d0a10ec32a87b511560ed41d980a10d422cac2d882770bb11c5e18c895a8dab2764346868f136a177436a46e18d821b82389cc4d10111c2623a801a8e0711d430a47018bce177c42d46fd851a022237cc64b0a8a1ae237bc3f7078a1bd60df80908dcf224c1a688471012370443e45f38ef617ca371c5b10b851b862ac868e8db3142428b81888dab142442d46d3837e0b041e445e187e21d0c17242318462178413346d18622053e0a788368d9b29c4346439d8dba09ca129c39d04a516761ce859c813b0e7404e43a7873a0e9a05dc39d0175057e1ce815e86670e7419946cb873a24c2236c39d08d90f561ce83d48d8f0e7470f46c5873a3082361c39d17091afe1ce86d88d5f0e746054215873a0852356c39d1b6d1aae1ce8c0687eb0e741fa419b873a066a353c39d19c51a661ce8c288cf30e746534633873a31da318c39d181d184e1ce8b888c0f0e745ed4603873a2f12300c39d16bd17f61ce8b128bb70e745ae45d9873a258a2e1c39d0bb116fe1ce875288330e7420c45bd873a1b522c9c39d0dc115361ce876089d30e743ab44e7873a1b9a235c39d0df9116e1ce86f880fb0e7403e42f3873a1bda172c39d0ea109ce1ce86e284d70e744af423d88de15ca0edc1bf06f9062657480170032003c00041538c3e0bcc2d4414788d6109a04ac4e709d1001e04a80db0b66001c2e4814702a6034c07287a9063a215c172831104c621c416981eb12ee2af450b89f904da099c0ab80670452076c0448b790a9a227c1cd8ae10311054e2e480d301ca1ea40f5897f0c4e18ac4bb8abd142e09b4133815300ce056c11484ef0a9a02220a3c007012a036c2d980d301ca1ea4131887111161f6c44a823d12fe189444c895710ae0c5c0a3423d800e036c04a87db0b66034c07287a904c621c44458311063a215c44c8147873a0b1423d8a2b093a164c311845b028d001e06d80950b66034c07287a9047a098c438889d0cb6226402f81c511161e842c389f118be2eac0138006847b036c04a85b301a603943d481eb0c8a09ac4bb8a2f0bca2da4349409581b616cc06980e5092a007c01987df0fe607ac04a87f104d601b204ac0950b92036c00f80e501a61f7c13189470fb1025615980db003e039406987df04c61f640f5849500661fcc133826d141e08a411881db02b608f46ac80c9012a18ac34987f10cb60d344d0831105a607ac00f84150fae0d6413945b38fa6007c40e45ad8a8a130c25945ab8016160e19282bd14dd15d623a8200816b15dc05a85748b03192c2a28ba08aff11642ba85ff088a18cc35a428986360a22270c5450d69124622c868e828f196c248403d807a36d2091c1470245046e195811a837306e42704009864200222bec67b199100de36480368ab3116462e44c78ab2131a266c5590999070e2ac81c288ef156423b45558ab215522a9c5590aa5006e2c0801a8af715ec00d45798afe006a2bbc57d003515d62bc801a8ae7160c00d41bb8376006a0dfc1bf003506960d2801a835306a400d41ab8356006a29fc53f0035142e285801a8a13142400d45718aea006a0dec1bd003515be2b7801a897f12fc00d44c38986006a2b5c573003515a62bb801a88eb11d400d45678ae2006a2a7c5690035151e2a3801a8a93152400d45438a86006a2a0c541003515162a2801a8a4b15ac00d446f88de006a288c5110035146628c801a8a2f145c00d451b8d8e006a28ac515003506c60d8801a836b06d400d45138a36006a262c5670035128e369801a891f131400d44598a26006a22bc6cd00351156365801a836f06dc00d43ad8d9e0af41d6439d80be0e742c388e4873b115422c85a484a73184129408d88d202320f7c69d0ac1075e0eb8b78824f1b24251401b83de006c188880d13a61fac18b83191096219c44b81ed170e0abc23884570c12123a08dc1a7040a049c4c14049855e253200dc80d03de006c4408263170e212a00dc5250cb616ac3f581ef0a9e225c15788b30f7a212c0f6832501d203945c388f7003607144d086290c4a242c22b83c306ae16b411081d912f2012408f811b0022058c077898f10ce0b14079827306760e741f7849f0cfe317a2d6c1ef0a9e225c157832503da2e1c22b83c3134218a4072801b04ca077403381f50406080443383c11221115e22b8157162116ae06d884a8a9f153c4e987ea88470b6c21141ef83de23dc292882d1216174c68188ce861f0b1418744a389460f140dc82008b3b1954162834f06da275c4f58bc30e7a2e222c2c2810be914ee63c808880370b4c16a801a8a4b14ec4258329121e19144bf85248adb03e418c855186ca30bc5ef82fd0b46017a29dc53b112e1fac2a7c01f11ee07be0f7884a8a77243c42583bd170d14966de884a8a4727c402f4507834e04ba281c64d1939138e048834486270e1418943bf86560efc0438285820a))) (q (q (ReplayFast.packedGroup 6 0xd4c00e82548293204c07488fc819714bc121837306ea2bfc0a485a301950bb617689e2850700ec001836d050612ac23388130ff6203c25d88090c8e035c39689fe88cf03a425582830006119c34d803b06ae14bc67e82bd035e309c25687e701f2376c02f44ad958e13ec3f844ab864a0a0e00183650ffa000c1b2803b113a03a4449889909f60a0a233c00306da0d9401d83570a5e2f3465086530c322274443881305a20d1409d808708ce2b143f84467864e1d8a232c4ab00061fdc1b2835708ca119c4ac87d488cf20ec0d7846688cb00ec428883d0f2a210432a8bcd0006119427e84f506ca20ec1ab818b095a065423387d4895b1e5441e837306ea17642f6805e88cb000c1b9837506ca14bc55a856105e6157c2d8819b08ca03e46e685d88957000c1b2883b06ae0c4418b87d5057a0f0c0d787f685530aa40d3446792e633f21d6c02d02b90bce3a6856085e314142b0403b80be000c297803b062e03e412184ad09620bec30c85a31799090e31082f10959032e06582fa829314bc30e80990955032e6938a78807700ec23d80030a5e278c6b982f105ea29e404cc6170b422f3201dc00306ca0db434b82eb094a194433d8357029200ec4b4866d05a232141a185c50c82032c04c84ec829320e443e80e30fb100ee3ea83ad1075000e00182f30486000c18b831108ce19540a488d50076286c1aa414988ce1984001831706220522233c24318ea000a01dc6550cc21fc4067803a8293052470a42438a5e090c2338a5912d1119e121852f108e190c6d442438486000c179c31510760c5c3ea8b07140e20e41d688508487090c001831701ae1f9c5038d708487000c18a831706222c1c503803b013235c43f3409981c603ac3ef83bd0fb500ee4a889ff110d000e5ff852f094a00ec6ca892313461a944ed80fd0c32197c32e82f7095609fc2d184670abe0264179807d04861aac3748723086e1044029800303fd026629789a30cbe00ec2528d950d4a197449180fd13b60bdc13f86190956168c233855f0be6311c20884370e9d025e04b80990ac51d36051855e8be714bc4d186a50c32197425583ff0e9217ca39fc4a3037a0f2a397c52f1b891bd607187d08ceb191c4d0872686830c8415e834109460f1225dc655074a2ae427d85d312ee309a1a0c4a30975023e00f87fd0e5e0d043fd83db0dea023a1a0c34f03da1fd2047c345078a0d0433a808e8e5f007c56187fc8e4f035c07587828e27214c078c0f1146a23fa078c9171426235c40a8db90fe6007c44f832501e2191448e8d03093e174c27d8835036e1bf62518bca81e30c944bf80f08dcb0fec2c383e502fa299c65585a513c205bc13f89e703a515be2ea85cd0add1b562e98d028d8f19145ad45ad84fe074a2b7c1e10d9513062a68a32888f190c22c868a87530aac30a4335866a211a19bc1b501110cd6038805e84eb142428b885a82d70b3c2234071919601c4449816b057a1c4a0b5c16b11ea051420182750c4a18ac19a84cd18290cd60a282750c561894038889302d623d419282bd08060c2e1e68c15024215bc25e4289869e1b9213ac07111260c94221880883af024c3634071828a218c0b588f5080623e42c3807110520c5418587e703ae23f44b4872704ea13c414486d50d1a065c2e48c3d0ac90c2e47c814510c60c54201816b11ea01c441485870f6a22ac08a803311fe192c5da862b12d20d442e981550d06165c32c83e3042a16b2144c7e70d1a1b5421d84cd032e137c602811c84eb0e9433686950cd221f426086d90696256a0ebc8290cf631f401588fe828b0c7416788f900e220a4144889303ae0d442e98c7d0d0623fc329865b10fa0e3c281814504e9075e0b588f5059e23f44b4830b11fe1a54174868d087617740eb430b92d223f41448893059e05ac47a840311f200cc393811505d2077c4f885c90d1a19a418584cd0db10c2e3278a7f0d2e18e433484b909661b640868554851311c4404416b91f2161c1d4828911fe19340b58893070a0c2c01c416b87520a2416788f900e220a418e816a861707d451c416b91fe19341fd85870f6a32ac0fa827506160c1c43e80ef06ae08ec2d2834b1bb612bc049827f0c42186419b833502d608940e94289875223e403888290512224c63e88fd0e4e0c746e8855885130ea418d8dd10852076c14443a991f201c441488630dfa23fc3978893064a0af439f87e71ae20ea44cc834f10f91cfe1fd831701f230bc600869d1bb51cbe2b680328dfb23e4431807110521ed437e81f905621f9c397889301f635c239dc1e307d2166a07dc3fb0b0e0d442e985970d06318430c86590cf203ec257472f86521c0615e81268dfb32ac47c44bb86fa06fc00444439b86034c6d9441b864a06aa144c31b03570f141e381ab010d051e1c4808680e3051c47e896900e21724144414780e217240f68147056609b4695841b01b6202220dc809063a07b45718067083509de1ae8bee828f218c397887d1156051c05d8892828f012415b81ed00e217243738325179501c6397887d097623f432d82770886051c03846e784da099c05586e680e30adc0f6832504da2f2c01680ab02ae01c2373c1790df9110e0a382b30dce185422189388dcf108439781470dce01bc40446e7969e09a225dc1470c8a0a2634686910cd219ac42d872f0566) (ReplayFast.packedGroup 6 0x1fd40db83cc80ab06e440f85c300ae206418b82790caa106439b854d003e1e444dc8a4509f62ee41f7847f00aa1b2c0ca83530c6607dc1e04279906a06e440f85c300be015c40c81150b660af436488231b7e100c1588a491372205c4158479064a192c18541d58b9620ba02bc1d50642015a0dcc4ff1675015e411805703be06e457c882e8467128c0d5405780ae08cc0ea837d03661fd2119c1d5046600240ea81b90d9e20cc27d882f03722864411423383aa128c00481d480af075402b881705b62d6c3128c9080af015c40b40b381660f1202bc1d516b618943fa80e500ad086e3678430842f1b2401b872b0af1083e25f8c08841716942d4827f03f906e641481b9102d075640b81d5105206e618e864712fe06e20f3c51b0df10756411881d03aa007c24a803283ab16cc0668791105e1b94418419b8a56197c5a3882105e601fc0cd41b981ae03ac3b441298cd22ef2093c50d0cd6122c222412588b2111208dc0bf01f21d52082c6cf09c9040e251872b079503863d788a2816f150c2bc40798a8214242bc4063864601e408280e1016e018c09440b7820a020407081c100f206ec02d81151b5a00cc429864d109a210402f8475024a02da031c05b0646020411981c10376040c3c98063018d038603c81050376016c04080e1022a36b401988530c9a213402f82ab08ea02dc420811b024b03341918125005a32ac4c7879303ea108a08dc1bb00b602dc107815b0ae5041607081151b5a00cc429864d00f2261411d863b0d6e1ae42a485f90111038608a8dad0066214c03c851a81a3153461b4079819a01e442983230372017a03cc0cd0d2e2134068810501de1e54191884100be0aac65583fb03ea300425885eb0a4e14c403c809300b6049c10f85b1067d01e6326823b00f22612068c32301a2262408d40d181a2080c08d40d181c20c8c0ea879308461934068818683ab0334191898f00be193442981b99ba22102070c323019a351425280e1098d061e423846110a503360c380cf019a1fda0c3cc4f0212193c191898f06ee04be06f8daa805301dc62781090646130c0148ad9116208140948089030e100c550412980b606ec0974029989e130c03b864f02120c8c0148d4503760bfc4ba4077989e0424191864f00ee388c4c78dab0f25046e68b87f6818f11d405b407580ea033c42040958546368203ac841125e01d4167803b111e0c8c08a80e301be00cc3b280f1040619344b84075859e00ec447811500b6261421688d68077025401d83230252046c03a81090c9e22c44f98403018e0c144c7863f097a00c4261838507c2155203ac03b00ea07540dc80c701de017c0ef831303ce299c22f8cc683cf240c57c88cc83ab06e409483230236021c0de831304f21cfc251855709be0df423a8572837301d424a84c7068104a6105803a82370e0c14240c78646031a03ac03b041624f408d8129006200ec105821700be0c8c3c781d503ce22c447a831311fe37440de873f09460df4238847500ea06e2094c05f06460b6c08189f3138a23d447f8dd10681046e068811b0252086c1898772843700ec0f4831310a504a608d80d10806316c49e803b025236c442441298d2e03442018c5b0076085c1918129037a123c62b80dd04360f842ab8279837a1cfc251870906f9086e0de803b042e0c8c0f3873f09460df423a820f94f615ca094cdbb00bd049e5d185ad1801046e018803a818f260c2834095843600ea03ac075089a09e201dc03b00120aa408d403b812a081401d8323020a021c0d38301078500ee01d8095040a069c1918d42812b0c8c1df811b043e016c021c37d078500ee251805f0252083c19182bd0076049c367837d07060de402d821f04060c0c30886bd005a025402180cf09ad02562018c5b0619010e20184c70c9212d40638caf008610ac2c88094861b03443c387651ba21dca108c3fb14721874257420f8646083c108821f02360bfc1e142118c6a0844186420f8c6a119c107830c88cf016c1be832302360f0a0d4c1bb03520222232c01f092a00cc48f42ed8c96130c37c86b5016a0bb42bb44318c8612421ffc62507331ad435c82ed8476089c14a8398855f089c37c428b853a0a6c1394283899215da13cc41f08de15e40c3855684ab0b141b6871a8487128c67a408f8fee09543e88317011e191c404801f0ffa09e4409880f00060c9414187f513321ff407c81190316090a141c7fd064a03e44eb87fb055e2b0c37b408f84aa1f4407c83170aa2203c14187f504aa1f4407c831713ae1ff413c88130ff6000c4cc82d10fa20c944bf89ff0862035c062808f10110a0e12a87d101f20c5c4eb87fd0ff60c945f4427984aa1f4407c831713ae1fec00186450cda09e43fe86cf0d1e13c4515855884f309543e880f9062e275c3fd8003003e156422b8e0284ab1fdc07188091006286c4074243874a128c5e58243069e1fd2121c7fd07b61fea01dc32b19f900763ec82790fa1000e001852f04860bb42978243158e119401d8c0d003a204c06d87f08487119401d81490486026418b80f9003a0a2a121c0db0197038c404409984be1f9a00ec52f1942000c12184a51b2a1954232828306e60db41b280cb05e6025c39784fd09ea00742548623013216d41ff874905c9007617d85a307fe1d1c3a587310a9a1c942dc85b10d06)) (q (ReplayFast.packedGroup 6 0x17b429e405391a61f5201ec0630fa9009602983e5007a009414d8587048e029c0cb807b07d20f3c01f80bf012e09f4066813303f60bf417b80bd17ae34ca099c7d7029e0ca441b40bf80a60f9401e80250536161c12380a7032e30641408315033a218a053c3b9076e0d4404b4025807a014c1f183e5079e161c01f80250b4a169c2028407017e1c7c0f785650266064428280970eda164c2e689f103c207f40cc824d049e094c053817108b506660f789b717e20a7422d41918ba60d44502821503c207f205fc0530b0e00942d28407080a169c01e83e907c60f941e7803f038e074439187210e4a02fc31181cd0dae02f40e984e9026606440cc8272826704cc2b241d38b0e090205fc58703a6121c2a680bf048317342dd89f1048a090462082cd012e305a0e8c587007e014c1e783e507c600f401285a5080a071c2d383e903a2188c0e9854d0df617342dd800513e2091412081fd18820b340cb89b6838f1d7c0e3854d0cae197428285650abe06441fa888c83a71364269855e83a307345eb81fc838f136c26a855e804b014c1e783e3038e00f41f28587007e009420b809703a206440cc819703a614ac32f86a307560ebc16641d180a607441dc824d0769094e04b83b883a3074420b8587007e094c390825703a61a7434d83650ac2158c26984050c462bec0e6820a84af161c29681710ac2158c26a84d3080a188c0e68afa84a71dec2fe85f483a332b4234813389a2158a012c053079e0f8c0e3803d07ca161c01f8025049a025c0e8854d0b261de40f7876d0bea0ee4282813283a3014c1f2803d079e0f8c0e38025012e09341f48587007e17342f689f103c2093c0e8871f0ede07bc1dc817108b614f4178417182e20d8c2b18405041507be0c8819908b507462f683cf007e1d7c36b8505195a07441d5819107ea09cc3ba87210a7a0bbc2af41d18ac20ee40b884e71119025e188831504a5009602983cf07c6071c1f28587007e07442e68587007e014c1e783e507c6071c0e885b90bda00f41f489f103c2025c379875f0a0a32b401282f5032207bc12b856085eb32b401f83cf0dae17b427382730eea1c8429e85610abe0ec41d782ef880a082c5eb893f017e05a204bc03f0e3e1dbc177853d08b6025c14e819905e311a462380a685df06440f7820b080a158c12bc171076a0c44129c319060507be18a8bf083a315342c983010ef21db414e85f50a0a35942ec41c7847e174c63e835104720744260403d80a60f8c1e78587007e0fec65585a514b609fc01e85d3042a0d444f8825303c21c84105403d8b0e00fc02983cf07ca0f8c1fd85a514b632ac13f81ef0b9a27c40f083e9038e093401e853104ae1d7c36b8505090632b40b482c900f9095e13f871f08b607f46568199062a14141dc876b05de0c3436e403d87f61ecc25884830dae00f418a892505ea379422d41ef8a9a164c27487790eda0fd42fa850503de3292126c24d049227c20e3ccab0b0e0fec2d2827f14b6014c1f483e307ca0f3c01f8257053a0c4c0e389f10b9a164c27485290eda0fd4178431387f6169413f8a5b007e01f418a89250d5e116c36b8bd7061b120c0b4407d87f6169413f803f041600f4391848300fa0c2e257816f0f65095e655858707f6169413f8a5b00a60fa41f183e5079e00fc18085cd0b7227c412b81e1061600f42418169017a12ba185c315124a26dc0cc8630860315342c984e90ef21db41fa85f50a0a0edc099ccad0d89014e2c3803f0b36165c0f181e1049609442e985cd0baa0c04099819700a6153436b8485060a0b341fd8a5a860b13cc24c42cd85020c143eb82cd062a27d2182c30501961fda182c0dd1b05014e0cb8199032200fc375845b1ab6014c1fd84110aba091c1d98311062a0b0c181c281029d0b363f887e70fe61f44360894a829f053c43642c3893211fc23e86ca8503033413ec0990fa9091e140827c8267161c2cb85cd0ba6166c128824b03c2078c0ef83bb076e26dc18c835706060fec03b81330e3e1de4182835f06b607f416141338b0e166c2cb85d304a2092c1dd89b7076e0d5c0f181e106320c0c1fd8077060217542e6824703be00fc2a686d7060a19941668133067101de2ca807710d90c1618c83110da20c1403b87d4860b270c71443038416356c37687228603174c2e4858707a20f3c45f859b0816092c128883d0c8a0c04278855d04b611741db80f106be21ca180c83d17021ffc07488aa8373161c01f8afb0b4a09fc57a85f503a61de4296854c835b12fc1bd41a5834a0cda0c7c0ef0359054665a87d4825332f43484055902e0544414812900aa20ca094c1b9103a1b3c09440f5831e0dd407a42ff8c26275a094c7f50c8a04a4287852115be19a415f868c82531a440948b76830313ac0c0855285b715cc354857a82e7146c2c041698b6e2efa07ac0f502d214cc0b9402387e2008c08f41b98fea06e4074881683731fd41d28829037216ca154c01f1b5e2ebc13987051be6126a151c4570861013e18b800315ea0dcc29586a105ca09fc2f887491a260bdc20082c70dba19e4027840c850b0a4c34085d109d109e6390827282a3054440b41f78cae1964172405590460154681882e83ab021c54341b981b6205a02bc2c91751015602a87d3167e205a02ac1d5002204542d9801f12ee01542518817064a) (ReplayFast.packedGroup 6 0x1ad42fd8690833b149c2a285410fd235442f181550fce11ec02f87b30fc1057e28987d081430b141ac8315069a0ed441f80a102bd06661fd8a3083232a2c02a418787d629a4505417385520be2099c27b006504ae2ee85e30311042632a8c8f06ce0a4203bc6250c4e1ad402f85eb00ee2104201862b0c4a2134324858717fa212425084b280ef017c32180770c4e017c33d83550c86211c31286b90d6a17ac31582010582104c4208403106e161c34b87950dca21242d38ccb021212cc25e81f503be0c4465a821f02561f52084c403097a03bc09940779076210442380770d8205cc4248109109a0094085caf700a9042603b8dc70c96100c36086670cf6007c3ea8171107a13c424c847d109a009451381870212152c08587f68213188423c864b0d7212f41ab80ef02120be441b41878b5e2e8421a8a9082e7211c34b8795030d01de34b879500ee142428b8aeb02e6212442081878dca21320b8c31902e21f5203bc05f08ae21342c38667107a061c4238643088e17242f280bf13e2165c02a8541004e0f7c0f0857f041e123c42488410faa28e41588076830f017c22b884d0cce1a5c1d28795003e1f5442086e5109215141764171862a058e031883682ab190c28e825a829f053c27e8bba829f0d3c1b682c50cb60c5c1448c2b05fd053600c800f002e0f6207ec01f0fd9028e3f4801f11e90196051851700c9028e5b68513100d026e0de8455079500ae175823f0cf620f43ca883b062a0d4407e819101360ed40a680a3005615b4429414d82ce058c49140a386a21ab204dc795107a20ec18a80fd10820d44620815506c6017c1fd814f0d0a1a0c6e485d70bb20534051809a829f0fec30b8619068e28e20a6c351076a0eec1b186c281fb2104426883b06a2310442480fd062a20f43ca85d30d061a2430b865909e2165c1ef83e307ca1abc107884681fb20ec0a686270c4a0d440a7884901fa21342e9899905121a243418853107213c430d851b030e05c435c4187862a0d5c11383b5147611d40c587d5091e0b6a07ec849029a0d4418a883d0f2a211c0c38bc30e7a0664293817113c60d5c07e86c307650666423814d06a2061c28d873d1786212423d86270c4a0c5441e879500be1ae41ab83b3076a1b0c42081670f65053e41d884d029a189c1a8823f0cf6174c0a789990c920a243448853097e20e4278851b016a0aba0a6c351062a20f43ca884d0ba6055411c814d0d11053e18a867b029d06461a88c2b02aa085427e836882e3189c31285270a8a146c424805f0d6e17ac4208bfd0c3a1eca0a7c83d0f2a214402a8d6918fa174c0aa868910a61a0c2a28659029b13f410a414790420bcc22d4145884e0152099c35706fe0be4162883881f7007c3ea40f7856e0152078c23b0d7102fe2ee8d86817b0a1c35b407d85e620843774041865601040d3838703e101c64bf872680830f1c0a383cc807b161c39d85870b360fec4f08cab07f6161c2d2827f03c200941fd8587007e16942cb840b13ce1754303830b08d900d61fd87b30962120407b85d88053161c014873b19560eec14e803503c2092c4f7807c806b0eec14c83b500e200a401a803d195607d42c383fb0b4a00941d289f10c0a1724020851b08ae24744368a7d017901061ab85eb07f6185423780a710da29f402080f1017b1a746e740a7888e19a433581890d2901c60148035007a0fec2c385a50bd61cec6558025107a01c441b80630faa0c641dd8299053a01f40f089f10c0a172442884590c86115c345861508de2d8a038c025062a0ed405f851b005200d401e83fb0b0e16942f5873b19560094038885108b2190c333899b0b9227c42cb89ef03c20f7c03b831505620ed43ea8357091e0e8c35b407787f616942f581f5106e01f40208093047501c61fd85870b4a17ac01f85d3140a0a2441c81e10a0603ec41b403d804a00f4029c8ff029a0cd201ec025133223f422b8071108d00d62c3803f092a11843724029804a161c014849507ca007c230803f0e76332c1508a2703c20eec1db89b70b92174c2e685d506ae029c03b82c308ca2d14278868b0c8a00f441b4029804a014c1da8029006a23d405e890913320d7c483887f08ae19b421840bd86ae009411f851b017a04cc32684310056241a099c51b0b0e1ae435b85410bd617dc69285a703ea04cc2f18446826708fc483802b10920b3c14740bd8ce6199c43f8165120d00d61ab8025080608fc05e864b0a8a049401a851b0cce1be2092c4bf054d02f605f8713004a266405e886311fa115c0a28846817b100c25f80bd024a115c09940bd8c5e02f2092c489097e0494099c86d0c9e02f652589408053100c01480bd06ae04cc0a788f501c621220a7c4c30c961514259863903cd04ce05f886f133204ca05fc3650e2502f63eb87e70fd202fc1b284890fe6192c2a2898c80530d5c01487e70fd2193c3ea831d1926272a029c315063202f40298029017f1f9c25f87e8817b1f5c43180e3106d014e1888403005202f43f387e90faa193c16780eb1396080c4b8805d0106014a05ec0290fce1f5406b8e0680a70c441d280290fce1fa43ea864f091212e4153810d1396151464980f1073e31f41968052814f216401487dc80a704cc0148052812f10140dc407b8b0e00fc139872109ce1dd42ec85cd13e207840fe8cab0b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x203c03585cd0baa1ff4042881501be032c3e881970fee31f440987ff0e8216f432f852b190204645e98b2106ae03bc3fc8d7d0ff50216035880f10221ff4042802510050216042806b101e1ff401688090172204c32186670dc102e61a88a6c810b13c404280b902da13c4035880f1022161c3fe802d10121ffc3c687f70c8e16642cb842503c20f7c21b816b041e16fc280880b0ed636445fe87210dba082c2db8483176505b6035880f1022161c3fe802d0ffe00942cc859703c605ae21b83f10bc21d0c3b5850506a23102042c4d5099e13c403587fd01720214409811386a21a0a06fc0df0fed02163608084817301ac407802d101217242e988130c86096a042c02d1012190c4cd85dd010901ae3fb802d1012191c08980b9102601ac2e487f7005a20243fe87ff01761fec12b822b019d01ae3fb802d10121ff405c881301be203c40887ff0f1a251c3fd80cb0fa2033c0e2822f00d6205433988ad05de1fe41ab822701260e9a035c02d10121fdc32380b91026203c40885870b2e0f7c03586550d0213c4107880b011e044e18587f881732f1c035802d0ab2025622b869080d71ff43fb80df005a2024323881100d6204c19b80e3019e0b8c17087d1032e047c04a87f908a2044c43d80b907da1a4c3fd865316ae26ac1ac8c8f085e0d8464085ed13d22e7205cc06b0171044e118820d0429025603587f70226204a035c06b01961f42035c7f7005a2024323830b0ffa05ac035802d10121fdc067822f038a037c0cb811f066e0b8c168880f10221ffc3c687f9012a19dc177834906ae05fc4f481c1074e172413340958ffa05ac035802d10121fdc067822f066e0b8c06b82d1012a18dc109416b8fee00b4404816b0de9032e3fb802d019505ae40787fd0fee037c40885870f1a065c4ad8c3b0232091c0b683f30d7d058621b85be820737242df84331a61037e016880906321bd2068c6c1088d033e07180d701d6011c4e540c388de0cfa054c663114d00b6408802d0ffa007c3e880a907ce204a05ccbc7102502a6054802d0ffa007c3e880c306a201ac3fb85c90171030e564810309ee13fc27d802d0ffa12542308815003e1f443ff87f701860c4418a87f9019a07b40fe816b0112070402d821f03ea200c51c817d042216340b780d081871ffc199867d01861fec3fb84f709fe2eac06786210596037c24e83ef101d037e27b84ff0ffe1e3436585cb101d033e01687fd003e1f443ff81610c46180c23d835706b2202c71187f88187172401687fd003e1f443fb80b981be033c3c18257045500b63fb8325005a02a64078a27100500de18b859c805b203c05485c9068e204c2e985cb0ba20d1c40980370fee1ffc00884190b261cdc38781ed002203dc32a87f7092a099c1368221005a03b405c82d501860314174862503360c8c055897504660b343fc84fb00fe1fec16281351729066e00880f70caa0e940e983c309f6264c03f8a4506ae0d4c09a8621067502a62e48347102600dc32a87f7074a1ffc3c68115101e161c2e985cb0ba2037c07b80cf0f0607140f5822b04ce1fec11481a703a613ec4dc8bab07de066a01bc0370fa20ddc3808814806f20543fb85ab102a00dc1a3881309f602a463181038ba6203a054c3471026205401b82eb022a0ddc27d87f701ee07b4631809b8b92099c13682ff0412087c054805c806f0d1c4098377006e0dfc10083850ff606fc3fc865b03a60b141a78375101d00de3fb80370b061fe201bc377057a026c08187d1006e149c2a28ac710150dde19287f686eb161c2e985970c46125c34343478d9e0d1c3fb8b770d22178c5ab434789e2203c24f83e510050b3631688bc8337066c365410b84ca191434686690cd61a5431d810b059a062412b8346859b0c9416643698ae615e429f84c8805300a402f41f78d3233940fb41558d2e2c940aa835486cf1f8400f88ca86ab00641aa40fd81fa23e21b1c3ef14390d5600b800f008e1f7a07ec0fd1131001e00387fc812b08bc6f84055812a01521a3c43f00a90cfe39c80548673370402a43378cea0152118c23100a90ca65fb805486471b9c02a4015802a01520e0c1c100a9012602480548627124c02a430d87ee0152138c27100a9085610a80548193032402a430b882a0152130c26100a901b60368054860733bc02a430190c2015211fc23f1acd098e131805485ff34ac02a42fd8892015217ac9f900a90bc6684805485df2ac402a42ed957a015216dca5100a90b366088054856f2f3c02a42b597960152159cbe900a90abe20e80548557334c02a42a794ba0152152c23f14bd0a8654f8054852325e402a406780ce0152116c22d00a908a61148054851f0a9402a422f845e0152039c23f00e50a364ae805484d309a402a406f80de0152143c5e900a9099e133805484db09b402a42818bbe0152139c5e700a909962f2805483d707ac02a41f383e6015212bc2b300a907b60f6805484a70ad402a42418c96138211dc66d068508ae4d28054842b163c36d41fd859e32520f8c22b00a907be132805483ab128c293854703aa1a8a0e9c6fd00a907463e88add0d9e383a0e6c1330fb5071e1be83c482bf115c0af87e2833b199c22b815f033a17742fb899b0c5218942e38ba10d6e0a342a4808905561c0a0cec15f033a06e63128d34833b115c333815f033a) (ReplayFast.packedGroup 6 0x1340aa87b512d200045da844302660c740cb886311f203d41dc895b014a37a435f824d00bd000647e800110fa19b41ab83650246218a026c00110fa23f41d28033001e211c0cb89690aca158c27885270a5e117447a812b114a00b2000c167069600b4026884712d223f4180844310c6034c34b832d074a0c041cd81ed0cc2095c132826704da0c0c5e980010a4e08c411489d705ea055c53b80c882cf0d7c0b387170065059e19a89d911f904260aa803310fa0d341af88ab0f6a0ed40848193031a1afc68e4155863200ca0a0c847067200b209ec51b0e2504d62a2871280e719542518475037e1b4c0ea83570af21a8427885eb156a1724039407980f203c466a88f8824f0af42518044820b03dc0f740f18636128c21481db046503b6287802c81a319545e640b7852203dc50681ee816b07c439582b680e711d41608614808308b42e3400f805a115c00785090cd60104347862b0c4a06dc34880b7016a0aac20f836908ea183c03983c909d604f40a0837d0506043c5d640b7808206f41958041001e142422b8691079a021c30780b680e705741d68072816b003c33582a28083115c007866b086201043898457016a0cd4230883a817b172468140b588ae003c284866b16ed029e11182250d9502560f1856e801f0104389800f08ae02540c486d91c190256020871308ae10842ee8669014e02542308013107502562ac869080f3226423088f8801f003c01684570a2632c2032c5890b9a1662007c00f08ae19ec0328690808b06f4539400f80be178c0078017008a2bc42e489f103be2bac19282bd0c8a0ba4082863b036e086c0764045837a178c22b8aeb064e18341e6404188ae199c020807916ee01142a080be808b01e40228457042e15d40e0407982da14240934041808a01e422b804080f3011433380d108ae067405e80950e5602d40ce80bd08ae011404a872b00f205b409340bd8cce01140b6845708de11d4100805f03ce02f42a7850902ce104c5ee82b1161102f602284750402199c22b825b038218942a4853a816b085c2b98545099102561568aa2808b199c22b8095008a0344078851708de295411e80b5026a02f42a285eb00be06a407e819b0b0e1a5c0aa87a111261b9444a415597fa028a078c0f10cce0114068816d10b6055429385451a4a2f740be805e817b17e405e861482ab05b407880b5024f19ec03240b5808a02543338457016903c602280950cce115c2a08509016b15dc05a83ff04b5011604a816d0cce115c2f18045033e2ba42a080f0808b017c0aa85e30b9202540b681270032003c00b8bdd008a289c3c741278cce115c2a08127066a289c10e41558bc602540b6866708ae353c2a0850901e315dc05a81b9073102560b680f10a8a150404a85e304ca2d9c6928355091e2f7421d816f00bd025607884c5012903c60b6866708ae017c0aa846f08ea15ac07881b1098608740e081b90d6a17ac2ff85f904b60224315817f09de34940cc8d4e82df05bc6a741c18cce1ae435d86250bfe266a078c64d01e106c622b866702aa15ac2b481c10bd609040d841c18cce05542b5805f080611bc0b681c111322ba4447858717fa123444a41c18cce0554201856b08de05b41aa848d02aa115c333856b0ad206c6141860b01a1055622b816d0cf60704333815508ae1ae435d86250ae217ec4cd415588ae05b40d8808302aa067c0e9c1a50af105560d8845702da19ec0aa801f02be06ec0e0c57900f201920aac1b102da115c0aa848f037609d42bc415582da115c0e0815504ea1a420e0c1b10106115c0b685e306aa01e40d2c1a5005906c63338457036210c419a41b182da19ec0d8850900c906c622b81b1003e057c04285788363199c22b805f02da22640cf85790732097435886150b92069e513888e833f142428b8ae882db199c22b85f70bba05b4366419b86ce223a0b7c3e5007905b62ee85f708ae15241d485490bba199c22b854f08ea096c04486290c4a0cba0b3c5090a2e349209ac4570bc6145c30a823d14aa02f40cf410b85a20b7416f8d7881d320dc015885081bf03a401640dd858a14e43b7870b0a9a04d42dc8b9481b7036c01640cb81ba00b2047c515005902160d8802c80f706dc01640718c8a0ca4085406b90a6052c41c402d805a20243fb864700d600b4404832500e101ae3fe80df0ffa203c042881500d631f440980cb08ae05bc016880900f61a8c329843080f720440428815033617c4065816d03161ff4407806b18fa204c22b802d0ab2202440187ff0a4e059c2bb84bf091e202c3e8808f007a14d40c983e300f5066e065816d03161ff44078085102a01ac63e88131022115c01685591012200c0b785870d4a2ff4293880b097e15da0b7c7f70ffa203c042881500d631f4409835f0ff619b41b287f906ae048a0b6c7fd02da0ee41dd8085102a1ff41b287f906ae203c0358c7d10262b3c18f87f682db00b43fe880f010a20540358c7d1026032c2ac88090c86204412683b506be115c70187fa81971ff4042881500d6203c4088587004a037c06587d1032e05b4212816f049a0a6c14e8d7504d6047a0b7c02d0ffa203c0358085102a037c06587d1032e1fdc4048c7d1026190c1dc83650e2201c20b6c7fd01961f440cb806b101e204401280df005a17540b6802312de094412583ba82db)) (q (ReplayFast.packedGroup 6 0x3f444c89ff0c4e09c40ba824783660222120c8b706da0d8464081ed047e23e454089b908721b8a01bc0fd113200dc15a80fd00f62262078c3c5078e0a3c395403781fa226420d80f110d2045433d8036847f035c32382e901d60b4c3be403781fa226411d821f012200dc47c864701ae25fc075877c847706fc53240f181fa03c444c4187830e0c1a07ec3a501f908ce084819b04650386084819d01c103f606d80df01f908de0a38070846704ec1a2423190820fec518884c845f0d5c10f817d02e611d441c88370af215cc1628135091e212438d87d4845b0d5c52c85270aee15e425f848f08ea21243ea837d012220dc12a8838843713c403d8282824b12fc1d18124837b032c4234131824e20ea03fc5370a6a2a4c27385d102620a1203ec07f00f9068626181a11bd9060e2e9865b069e1a1a018c03105a60e9400f80cf00d900c60c181bd074a007c0368115001e099410d8031028d086e0de83a5003e02fc0364183830620e40de8171074a007c036823f001e065c1da835f028e02fa0c1c183037b21440de81c3107208546608836842b1e5405041c385be0b743c941bd874a007c073806c830719ec04183a5003e01b40f5862d028e380a070c1f10685031616b820501c232e2045c64712fe31ea041c18310a2060c0008083042a0992041c00f0c8605c40f580cb026600c4041895b06be117441c408388ba08fa018c1eb0c8605c410d869310722d8c1af806f03d6190c1d2821b0266065c1dc8299037a09a41368083011608a401881c307420314016422b8c8607ac34742278196073210dc64304ca11720dec6930cd20a320c1c0df00010536323897f019d006e087801b0c2a137c0de816a821f003c04f85c909e2023c113409f8436172404f4017802e053409a810d096612f426181a9030608740b9810e843717ec225822b0436023c47c813d09e206e451589028457023c225822b027a08b42fd81b9119a13c451588ca845b04ac0918bdc8457023c09e822b07ca0cd2115c5c909e22f2419a422791aa245447e83e5179106e609a810d0371089609a810d0249050e08581428447128c15e807b0799087e0c68189011108761aa8ae8843704ac0918d4e806f245445b8883006e1fb205fc64315da14742868b63017e1a3210bc0ed0d2106be19581af0799079e0f38690842b21340078841004b009402f42138cc20cec26e86a2801b0b64101800d0c8e0c74159821f060e328c02e808303a90846007889c8383019c016414382ce06c200ac22f002a050c1a44185897206140e0420f80de09b2106c0e501a61ea2105c1b503fa15e2104c281067d06660b781b082bb17ac0cc805e805b057401641b5836a00b2100c519005907f6285802c8347068c016406780ce00b20adc15b0059039e073802c81cb0394016415782ae00b20acc159005906ce0d9802c835f06bc01641eb8a3e00b206ac0d50059034e069802c80df01bc01641e78a4200b20a1c143005904ee09d802c827f04fc01641d58d2e0e7a0e0c6970aa906f634b855683731ad438941b78d721c4a0d8c6b70e2506a635d871283431524389419f88aa1c4a0cec3910e25066e1c98712831b0e243894189870e1c4a0c3c3950e2505fe1cb871282fb0dfc3894173870a1c4a0b7c5f90e2505b62fb871282d71acc3894167871e1c4a0aac6c90e25051e3608712825719c438941238cde1c4a086c64b0e25042e3268712821319cc38940359b1e00d2082c07f028d03665c082c28193161c21240b389fe061a057c3cf0bc102b623e830481531954350403b80760f5a052c1ed0209005616e80148103097419140778c8e132a035c31900d50006230800080db0004449406b862e215a034c64f021a151c25b405386360b3c01c80b3061100ce029800110a2119403b80330a4e01a42308712806701dc029885102e200cc41c8001003e1f54031883706b20b1417b82f90f2a01ac1ac806d00be13c40fd82a880ef00040b88033107208fc13b801f0faa1e5441e807709e613e44268063106e20fc16283590d5e0a2c17c80a90e0a37ca03bc23f1072007c3ea80630f2a05c441b883f058a0d6414d8172806700cc01640698d8201dc1304033814a000400f87d50216014c42880330e2601a41c880ac80d3000400f805310a21f54085806903423404052846501022bac06480af0002007c01987130bee0362064c2371a2d02be02985dd10a1020602988510a42178c000801f00661c4c02988510d821a42034c0a50002007c3ea810b00a621440578069010204ec69b8033044e1c4a057c001003e1f54085808300661c4c11380ad8476355411a879280d302240348001003e014c4288033109a1c4c0568aeb0c7a212450d8840815b000400f80330e26022405780ad00a6032442840d98692171c09f858f07b9032621586c1017e3412052c001003e03643ea40538002007c0298bd106a200b43ea82631a2d014e4c9800180be23e405280010e2622ac029802501920d442e98441140a02e4615802702d5014e0008052814b01640008713014a032647e86c106690296423802d014a0ce443e40a5866a0004389851b032e0c641a683b5069a23e418c833500021c4c28d819711561ed41ae835b18763184615804d99ca0fcc2ec4001809a000463e88f8809b00040a08108800323f40078847005a) (ReplayFast.packedGroup 6 0x16e00880150062016c3ea402982fa055401482b70c6a06cc063405b86560052018c15501ee00c201ec011007a012600a815503da03dc1928049079a05f410f8081015602c405285c1016d00f601e8850809b0d5c0eb821e808f068c044404581ee06ba01ec01500221b3c13282ab01ee00c410c80788067068c123401180be004400a8155064a00c415d8087043e068c1e34031878a0f340d9821e8023005400b8009006221440b28839057a05540be810900520f2431a88a303660d0c008813b046a0a92018c009002e005401886cf017e0cd441e87950b923164577884119960f94056809480631b3c05f8335144e2102014c155021205f407e83c9036e05ec123402583f2073a00ac015004a00c441d40258052005401286451356051c5bb89b50d1a03b42ee821c805300540148037107600a606d8025802a005c01989ab028e08aa00ac015002e0024022803d0052009446a40298052037c02d806c8057037c0364029805605c41a887d5032e00a4420403d802a011406d803c808b005400b80091076037c036889d09f6222c3d0814e807b018c0744015802e00540228147046e26ac01e86430065011600a8237107500de3228706803f0fac5e44015818600dc00f806d0272030c01b801f00da005c0cb80090632037c3ca883d00be161c00a8d63107230ec6308c2b166631540264015802a006a01bc0370fe201140718850808b00dc3f880c3002e036c01940378186005c01b80cb04f500de0368033008a17240f682571af6036c3ec826d00ce00da022ca8100d900f6346868f01da0afa018c64513562cc45bb82b90d19006e06a80e7008d005e0078017003600c40cf81aa8063006c00b819f0476087a00dc01b002e0c94428401b8036005c15e819f0061006e01e8017043e06fc0c6808702fa067c004801b08ea010c2bc820b02da13c4100818315b5006e01e8017043e06fc0c68087031205f40cf8067003611d40918579021e0a3200dc087008a06fc23a801b0af2023c264403d802e087c0cf823b002e0cac192813502d6087c0df818d010e067c23a861500361324087822e806301ec1e4401d8a2208f200bc00f002e04ac01e801d10a201d4436401d802e12540958009010a04ac01e801d0062002400b849501be20f441b80a10b9604f402f88410806089442483fb02ba040c0a18d63132a20e2050c837128e20e40848167027e0d1201ec0170272007400b812b001200f424a808586a2174c3418659017231044f78161088100f6018808f01be08540ab401d802e04ac01e801d0fae1f5403ac31d0299007601e801705d6007412f80e8803b00f43c487f10256028400e8016807b032c00bc00f025600f4004806d002e007c0af805b80b60d9a01ec01700da00f425280cd010900f6004812b00ea235448383e5007a017a03ac12b0012021402d8074810b036c074405b87ca110200bc12b00da00240518135002e016c09e80fb059e0c74085810701120d9c23a8a1909e2074a02dc0bd00d9005e004812b0146016c09e84c3026a005c05d816f0112100c0d0405b814604f40368135098602ec086857d010a016c2bb84f11a5902ee0dd870880b7048c25280cd098604d4042805b0aee043442e87ab03fa08040508ada814701b400f80bb0f12028c02f86e506cd02f600f815f0f121f5c3ea81ed0142095c3ec803700ce09b405e8366817701b405d8d6f019a017c3728074817728fc06d805b107a20dc05d8839018e04bc0e140c784660384044405b84ae0214033805b018d042e0bf8aac820f042c083412b8256060606f883a829f02cc2e98aef17920f4c149868107de078432c86ca82570024061806d111e1b54108410d826a043408481b9029e06da061c83b01be030a083c205030d030e061883a806f0b4401b40c3800e01b200bc123098604d408681b90c7204ac25b82fd002e041c0614123824605b40dc41758412064410e417384e608720afc15f0fe1055e41c80e1046602240da81c1027f039c09f41438212050a00ac109002904fe0848015027e1e4a01bc037046602220a7c2950336022207ec109033a0662004c009109903c607b8a98802b0b7400a409f850e083a03cc0f702b609b2029c14503b603c2004c009122a03f444c83bd193d006e00d85728013002406d87ec801303f444c83250011010e2bc809f0c2900de16880e0802304240d481b1021a0602004c01110d2002407e889900a600dc5ad823f0c4a189c03c8c9f00860d3c4418cc503b20fe2021c0f70c1209b40ab8067008500de01b800880a707a464f403781fa055444c4011993e07a464f81c500a600dc44182d1116e1f044ff823f0c4e23e400a84fb137200445778c630872173c3658ad311a104ee271813b0111014e07e88990946002201bc0fd11320024251800901fa226445b8155029e0902004c0fd113205d40048883012206cc1ed400980a605cc01b88b7029e05d407e889910d20df40d9800882eb03f40f9889880a705cc01b80fd1132014c434831702ea07ce1e283c70346021a0bac0fd113222dc1ab817d11060d3c32d82c5051230ac17c85d70c2505ce07e889902ea05cc10f825303660f320b9c0fd05b62262029c1730216014a0bac0fd113205d443481c7828a068c0d982af038d05d601b80fd11320904441830d02ea07cc644417585a2))) (q (q (ReplayFast.packedGroup 6 0x7c023801b909200240088587007e195441d883d108205c464783fb17fa17b40818ab50d0a174400d869d16a601fa00dc0110012161c5fe85ed0caa323c52c80350756014408f400d8022100c25f84890c9e348429385250a7e2964006803d06ae00440e6801310760a8410e806f054e006a01ec03d00210036009801103da003403b403d90720d7c41d401d806e00ec02f8011039a004c12b8655001e1254201803d003a007c02280478c8e0c741594045801200442c3803f0caa212441d883d1082323c1fd8bfd0bd617b40818ab50b92174430a8463081e014403f8034803f00240088587039a00fc009801f0083191c185401f8012161c0088655109220e4023883b107a0d340c98c8f1b3a318403f401d8022004c25f84890c9e007403484b90966149c29f869f043a17ac140820908ea153c00f89910c52189c020403d8022002420185870026095c32a800f007a01240228357071a0e2c05486a3011217ac293847501560cfc0ba810f091622e419e82f0808b012402288490012161c009884119562ff40fa85eb034a07c414b404983160044009804703da0c740228179025a01540ea4047907620e40b88d630811011618e80eb01ae04444c480cf0f5100f60098011097e122432780690966149c2b3853f0d3e17ac30a820902e500ee0938037002e1f5400b803b068232d201dc341002e20dc008884100be100c01d884901f20fec11884b10d3a30ba01dc0110946004c25f81ad107201cc04880b519ba18d43178342806f00440418211001e00ac018c00f10a100ae192808a8053009427d8009143200440128029005613ec32a8009002600c442087ab1142217426681ed16b6100c312862b1572172c2e8807d0a4e14bc25988cc8063004c07b84fb00220bac42081ed064a026c55a402b804a13ec0048a1908a500a601284fb0012286401440258022004c01588fd00da099415583130d9e13c40128403099a00dc01888f50006231c431818b06420512018ca7f006100de3158bfa80630614259402b802200040098977007600c401b803d10a200ac0f685c90eee0394136826703b2019c02e8290807b002400982650d9e04a2018c0130062009451f403b806e235400986cf00e2210201bc01312ee227441d826503da1914136809f16d2056c349403191822272015cd03001100a60088001111d00963678044803f302421e86de8033176c52c40138026006402f801f0012174c014802b0012004424a8001034d007e00980110106084400cc029002f0c9411140138052007c1928017074a006400980110012037c06980e511561ed43c7805f12fe0594313887d0076236c18b80f50099005e0148019002d007e00c802b0051006600880130caa32dc0044013805200c400981490d9e037c19a401380be004c45f80090b0e00fc58c801911aa289c524847f012900660048ccb11a9004e0148645001200442c38013007e007c018808301ca2cd458c801903be07840f186c711b60c5c07a8037186a28a200ccb19166a039406986cf0c8a161c4f8836300ca172434682170d22079c62c8d610cd20564577849b15b6006421486cb0c42029c01287b6806300a40088083113a1914009803111b6249c10640318056017c0048011003e161c18b80f50f42222c1068b19038a0b4c01881e3006e21c4336803d0cba17b435083570686173411080fe807b164c365870f026e030201bc661058a0db45d589d7014e084a018c011001201941b185930d961c3c06080570cc204da009c029006200dc3f886450d9e07445bb89b5002603b46f3403781b600a2018c011010600a444e8037039900a60148011007a00242e98031156a0a2441c8c7d107601ec12184a309e20d5c116809114b201cc293821a806300242e9801113d60d440984029807a00242e9804700921f540148311196a0a240188838805300f402380490012174c144883900b60de4190802880670314019405b801200f42e9801100921f544f58ab509fa13d432a883d0f2a20dc07a804d1082018c0f081e30492093c122805b010216242dd85ef00f20e72040c195011901e668980f303fe0b9c13c405b802200246af805b0d95018e00880090b3201942cf858b1abe19e402dc04f01e60b9a026c0090ba600444f58ab509fa13d414486551572161c30280c90b2e078412280ff0b26153405786cb0e1e344c079813703f60b9c3004049807a004400485d30caa2ae40de40478022195400485d3022620ea01ec011010620ec42886cf0012003c02f80bf108e007c3ca8e191082078c0f083e5144e17242e68c5901b1007e27c85d5003d00c61bc8029818a00cc67e401582360b92008c0110092005200bc0db0131005600b803d00b60024008801500620c4407b8155107a1e541908837005220e432d82c506d601e404085c90cfe172c2e8805f108201344b781df04da019c10f8063079205bc023404d87d201341e4818b0aca15842348096810303dc0188321005220e4188883706d60b1432d8795157208e434084f11082148c0ef80810316068c0d9805f0112161c1378623023e046402880f901e611ac37f408181ee055415b8357043e019c0e0825903dd01e65dc8c2b03ee318467287490a9a017c3bc85870c46046c17d82f903f6161422d8a31089e0b9c25383fc80c7185423b8219041d) (ReplayFast.packedGroup 5 0x1824033828c801b001400981010022005c0008009022a003402f800b10720dc400d801500322ad42e8801d0bb2065417985651602210200ec001002600442958c810ac20d5c0c580f08033004400b8001002604540058839002a006c1b88321074a13d427e85d90b7a024c0ca86f10e520df414f80f1034634bc077801900c2020442040198096045a00ac0090b0e004432a85cb18c217b407f83310151002e1908379006603c2002c01d000a00ac4284005801a0014005400d81be1e52002c0110002002400b8317074a001c00285870032000c55a800d0ba20db44eb830f1902005200cc0090b0e004432a80130b9631842f680ff13e203242d38361039607941a987190e69000e00084fd09ea00242c38011062e195400382e50a9a1d0c3a48019003e188c16382c90dba31bc004801100020c5c001800707fa008c0a9896f00420472002c3a5000a005a00fc11b023100660008011032a156c00c4005800200a427a801f09fa004400483170006195400380270b9619fc6af82e50ab61d0c3a48401000a008c0bb804e800b13a4392871d002219540048d5f062e0014016861f0b36008408f402d80220c5c01683731bba02a2016c0110002002418b80f50d4e012c08f4005802200040048655000e004c01681e5000a072443a402d8022002418b859b07aa187c2c580f31a2607fc1b982f8804f0044000831701ea000c00989eb06a61ccc39a8731004e1d242c9840102ee11ac2ed85ef0151007e18b8011000203d432a8007058a0d844eb801f0b7205a40798b9902361c32013c00700121ccc39a87430b2616245d28599004e0fc2014c0090526003400fc01100020c5c1b083c1029609fc04e401d802e0004008800710c6000c18b88f5108e0c9407280d30f1e00744bf887d0c4a18ac4eb818f0295007600380130281005e003827d0196001c02c400d80221954000801300121a1455a829306a6174439a8731001a164a007c64f059e0df42398207007100362958104800f125401480018002003403684a3066900060088007001a000441d8013001e0c4400b84a300a5005e0078007024e0542007c3410022005c32a807b0026001c004800d0002236c07b84a3079a0f2441e832b06ae1f5405980a914b217ac2938043108211d41f2800f0e2a007441c40178062001e008800d0002005c0098006803b09541b589d702960d8407980dc80370dbc2f880a8801f024415b400d819600ec01b800d001e017c00881cd092a037c00d400f81be004420184bf0caa20ec41b808f17a6149c0928381005e2484090802c801b00ec01b801304ae003c00e805f0022073424a8013001a)) (q (ReplayFast.packedGroup 4 0x440018019026600040cb8319001e2ad427a84fd001203242c385970036100c32a8c8f007e001c03680df002a007434f85630bda11a4362401d880600240088001000e01b4293852f0d3a212451884890c9e12f42038d0e802b0044099800d0caa001c03680010026268c67f8a591092149c29984890c9e12f400a86be803700240088001000e02bc01185ed0e8228c4068874507f9005e17580168033001c002806d0026010441d400f801e001400182eb000e01b400b8005001a002402f8587001e172c00886550002000c003806d0266065c01f8c8f003215842b28b0100ea210200cc0090632000400881970cfe30ec6ba83f30d4d005e0718162802b03bc1734003800e00140368011000619ec041818080070044002800700da089c02f8015001e00140068011000e01b455a80df106e1e541b280030bda02a200ac0050022001c03682270012001400685cb00be161c00886550002001c0368013022a01ac01f800f191e037c41b8365000603d467f8daf0d7d003e0028007030201b2006c01101062272002c005000e22ac005c0df10790016002867b0002004c01281eb055500160028007027223f2002c007001a001400b8115108e004c19081c7001603dc003830b059e07b4314862501ca034c3c7820312ae003c17681dd0452) (ReplayFast.packedGroup 1 0xa0004003800b00d9000600280130022000c000867b01060c0441d4001800a000c003806d0032005c02f8005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287667 : (runProg 6 (evenMask 217) (s2287667,get4 s2287667 0) p2287667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h26 h44 h56 h58 h59 h60 h64 h74 h84 h94 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2691 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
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
  have good : Claims4 f s2287667 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3967 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z944 84),Z1791,(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1384,(R Z2351 u14 14),Z3390⟩,⟨(R u71 Z746 71),Z1584,Z2486,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z342 7),(R Z4079 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1205 u20 20) u56 56),(R u74 Z2159 74),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z573 74),(R u84 Z1425 84),Z2375,Z3501⟩,⟨Z785,Z1604,Z2606,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4022 u26 26) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1077,(R u101 Z1934 101),(R u121 Z2945 121)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4100,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u120 Z1228 120),Z2253,(R u120 Z3292 120)⟩,⟨Z632,(R Z1494 u94 94),Z2411,Z3632⟩,⟨Z806,Z1642,(R u101 Z2736 101),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4040,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1112,(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R u74 Z481 74),Z4118,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u74 Z1317 74),(R u101 Z2307 101),Z3324⟩,⟨(R u7 Z707 7),Z1558,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701⟩,⟨Z871,Z1723,Z2788,(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z969 u115 115),Z1831,(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R u71 Z328 71),Z4064,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,Z1390,Z2358,Z3430⟩,⟨Z754,Z1589,(R u57 Z2493 57),Z3895⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4008,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1050,(R u101 Z1899 101),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z361 71),Z4084,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1213 84),Z2185,Z3247⟩,⟨Z579,(R u84 Z1434 84),Z2383,Z3545⟩,⟨Z791,Z1608,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨Z141,(R Z4026 u26 26),Z141,Z141⟩,Z1087,(R u101 Z1938 101),(R (R Z2998 u114 114) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z4104 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),(R (R Z2273 u100 100) u124 124),(R u120 Z3299 120)⟩,⟨(R Z647 u69 69),(R Z1498 u94 94),Z2418,Z3645⟩,⟨(R u1 Z819 1),(R Z1656 u94 94),Z2753,Z3935⟩⟩,⟨⟨⟨Z288,(R Z4044 u114 114),Z288,Z288⟩,(R Z1126 u94 94),Z2029,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z485 74),(R Z4122 u115 115),(R u74 Z485 74),(R u74 Z485 74)⟩,(R Z1336 u94 94),(R u101 Z2316 101),Z3351⟩,⟨(R u7 Z716 7),Z1563,Z2463,Z3743⟩,⟨(R u84 Z892 84),Z1728,Z2799,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3975 u14 14) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 (R u84 Z1003 84) 116),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4069,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R Z3208 u94 94)⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,Z1394,Z2366,Z3449⟩,⟨Z768,Z1594,(R (R Z2537 u114 114) u115 115),Z3901⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4012 u115 115),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1056,(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3255⟩,⟨Z599,Z1449,Z2389,Z3599⟩,⟨Z797,Z1623,(R u37 Z2703 37),Z3919⟩⟩,⟨⟨⟨Z159,(R Z4032 u26 26),Z159,Z159⟩,Z1094,Z1958,(R (R Z3050 u115 115) u124 124)⟩,⟨⟨(R u74 Z470 74),(R (R Z4108 u100 100) u114 114),(R u74 Z470 74),(R u74 Z470 74)⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3306⟩,⟨Z682,Z1515,Z2427,Z3665⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),Z2770,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4050,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1132 7),Z2052,(R u121 Z3143 121)⟩,⟨⟨Z494,Z4130,Z494,Z494⟩,Z1353,Z2329,Z3372⟩,⟨(R u7 Z725 7),Z1569,Z2470,Z3754⟩,⟨(R u84 Z904 84),Z1734,Z2824,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4000,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u116 (R u84 Z1011 84) 116),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z338 7),(R Z4073 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨⟨(R (R (R Z569 u10 10) u44 44) u140 140),(R Z4160 u115 115),(R (R (R Z569 u10 10) u44 44) u140 140),(R (R (R Z569 u10 10) u44 44) u140 140)⟩,(R u60 Z1413 60),Z2370,Z3493⟩,⟨Z778,Z1600,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4018 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨Z387,(R Z4092 u114 114),Z387,Z387⟩,(R u120 Z1224 120),Z2220,Z3260⟩,⟨(R (R Z624 u5 5) u14 14),(R Z1472 u157 157),Z2404,Z3604⟩,⟨Z801,(R (R Z1631 u64 64) u160 160),(R u37 Z2716 37),Z3923⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4036,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1101 u150 150),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57)⟩,⟨⟨(R u74 Z477 74),Z4114,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u121 Z1276 121),(R u37 Z2287 37),Z3320⟩,⟨(R u74 Z691 74),Z1554,Z2435,Z3689⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R Z2776 u56 56),Z3944⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4054,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1141 7),Z2064,Z3155⟩,⟨⟨Z503,(R Z4134 u114 114),Z503,Z503⟩,(R (R Z1364 u59 59) u155 155),Z2340,Z3384⟩,⟨(R u71 Z739 71),Z1580,Z2482,Z3820⟩,⟨Z932,Z1765,(R u120 Z2841 120),(R Z3963 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3968 u14 14) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z945 84),(R (R Z1814 u100 100) u115 115),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u71 Z321 71),(R Z4059 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z522,(R Z4141 u114 114),Z522,Z522⟩,Z1385,(R Z2353 u14 14),Z3424⟩,⟨(R u71 Z748 71),Z1585,Z2487,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4005 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z343 7),(R Z4080 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1209 84),Z2164,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z574 74),(R u84 Z1428 84),Z2376,Z3505⟩,⟨Z787,Z1605,Z2613,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,(R u101 Z1935 101),(R u121 Z2978 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4101,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1235,Z2256,Z3293⟩,⟨Z635,(R Z1495 u94 94),Z2412,Z3635⟩,⟨Z809,(R Z1653 u94 94),(R u101 Z2742 101),(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z285,Z4041,Z285,Z285⟩,Z1121,Z2011,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z482 74),Z4119,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u74 Z1328 74),(R u101 Z2310 101),Z3325⟩,⟨(R u7 Z710 7),Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨Z883,Z1724,(R u120 Z2793 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3972 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 (R u84 Z1000 84) 116),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u71 Z330 71),Z4065,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R u121 Z2096 121),Z3205⟩,⟨⟨Z535,(R Z4147 u114 114),Z535,Z535⟩,Z1391,Z2359,Z3443⟩,⟨Z758,Z1590,(R u57 Z2497 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4009,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R u101 Z1901 101),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z362 71),Z4085,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3251⟩,⟨Z581,(R u84 Z1437 84),Z2385,Z3548⟩,⟨Z794,Z1609,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z152,(R Z4027 u26 26),Z152,Z152⟩,Z1089,(R u101 Z1939 101),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z431 65),(R Z4105 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1253 57),(R (R Z2274 u100 100) u124 124),Z3300⟩,⟨(R Z651 u69 69),Z1502,Z2420,Z3651⟩,⟨(R u1 Z823 1),Z1657,Z2758,Z3936⟩⟩,⟨⟨⟨Z290,(R Z4045 u115 115),Z290,Z290⟩,(R Z1127 u94 94),(R Z2034 u56 56),(R u121 Z3137 121)⟩,⟨⟨(R u74 Z486 74),(R Z4123 u115 115),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1341,(R u101 Z2317 101),Z3352⟩,⟨(R u7 Z720 7),Z1565,Z2464,Z3745⟩,⟨Z895,Z1729,Z2806,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u37 Z1875 37),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,(R u71 Z1174 71),Z2112,(R Z3209 u94 94)⟩,⟨⟨Z543,(R (R Z4153 u114 114) u115 115),Z543,Z543⟩,Z1400,Z2367,Z3469⟩,⟨Z775,Z1595,Z2547,Z3902⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4015,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1058,(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z368 71),Z4089,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 (R u84 Z1221 84) 120),Z2217,Z3257⟩,⟨Z618,Z1451,Z2392,Z3601⟩,⟨Z798,(R (R Z1628 u64 64) u160 160),(R u37 Z2710 37),Z3920⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4033 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1098 u150 150),(R u37 (R u7 Z1962 7) 37),Z3105⟩,⟨⟨(R u74 Z472 74),(R (R Z4109 u100 100) u115 115),(R u74 Z472 74),(R u74 Z472 74)⟩,(R u121 Z1270 121),(R u37 Z2281 37),(R u120 Z3310 120)⟩,⟨(R u74 Z683 74),(R (R Z1521 u14 14) u26 26),Z2430,Z3666⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),Z2771,Z3941⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4051,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1135 7),(R u120 Z2053 120),(R u121 Z3144 121)⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,Z1355,Z2330,Z3373⟩,⟨(R Z728 u143 143),Z1571,Z2472,Z3756⟩,⟨Z907,Z1735,(R Z2829 u56 56),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z339 7),(R Z4074 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3226⟩,⟨⟨(R (R (R Z570 u10 10) u44 44) u140 140),(R Z4161 u115 115),(R (R (R Z570 u10 10) u44 44) u140 140),(R (R (R Z570 u10 10) u44 44) u140 140)⟩,Z1421,Z2371,Z3495⟩,⟨(R Z779 u14 14),Z1601,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4019 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),(R Z4093 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1225 84),Z2221,Z3261⟩,⟨Z628,(R Z1473 u157 157),Z2406,Z3608⟩,⟨Z802,(R (R Z1632 u64 64) u160 160),(R Z2722 u181 181),Z3924⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4037,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1103,(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z478 74),Z4115,(R u74 Z478 74),(R u74 Z478 74)⟩,(R u121 Z1277 121),(R u37 Z2290 37),Z3321⟩,⟨(R u74 Z696 74),Z1555,Z2439,Z3690⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),(R Z2777 u56 56),Z3945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4055,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z3158⟩,⟨⟨Z509,(R Z4135 u115 115),Z509,Z509⟩,(R (R Z1365 u59 59) u155 155),Z2341,Z3385⟩,⟨(R u71 Z740 71),Z1581,Z2483,Z3821⟩,⟨Z935,Z1773,(R u120 (R u116 Z2886 116) 120),(R Z3964 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3969 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z948 84),Z1819,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u71 Z322 71),(R Z4060 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),(R u57 Z2083 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z525,(R Z4142 u115 115),Z525,Z525⟩,Z1388,(R Z2354 u14 14),Z3425⟩,⟨(R u71 Z749 71),Z1586,Z2488,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1032,(R u101 Z1896 101),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z344 7),Z4082,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z576 74),(R u84 Z1431 84),Z2377,Z3506⟩,⟨Z788,Z1606,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1081,(R u101 Z1936 101),(R u121 Z2979 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4102,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 Z1248 57),Z2262,Z3294⟩,⟨Z641,(R Z1496 u94 94),Z2414,Z3642⟩,⟨Z811,(R Z1654 u94 94),(R u101 Z2745 101),(R Z3929 u115 115)⟩⟩,⟨⟨⟨Z286,Z4042,Z286,Z286⟩,(R Z1123 u94 94),Z2022,(R u57 Z3124 57)⟩,⟨⟨(R u74 Z483 74),(R Z4120 u114 114),(R u74 Z483 74),(R u74 Z483 74)⟩,(R u74 Z1330 74),(R u101 Z2311 101),Z3327⟩,⟨(R u7 Z713 7),Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3704⟩,⟨(R (R Z885 u20 20) u26 26),Z1726,(R u120 Z2794 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1001 84),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u71 Z331 71),Z4066,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R Z3206 u94 94)⟩,⟨⟨Z538,(R Z4148 u115 115),Z538,Z538⟩,Z1392,Z2361,Z3445⟩,⟨Z764,Z1591,(R u57 Z2499 57),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4010,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1053,(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z363 71),Z4086,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1217 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3252⟩,⟨(R u74 Z583 74),Z1447,Z2386,Z3551⟩,⟨Z795,Z1612,(R (R Z2620 u59 59) u179 179),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z154,(R (R Z4028 u26 26) u114 114),Z154,Z154⟩,Z1091,(R u101 Z1940 101),(R u121 Z3038 121)⟩,⟨⟨(R u74 Z467 74),(R Z4106 u100 100),(R u74 Z467 74),(R u74 Z467 74)⟩,(R u57 Z1254 57),(R (R Z2275 u100 100) u124 124),(R u120 Z3304 120)⟩,⟨(R u74 Z679 74),Z1504,Z2421,Z3661⟩,⟨(R u1 Z825 1),(R Z1658 u94 94),Z2760,Z3937⟩⟩,⟨⟨⟨Z292,Z4048,Z292,Z292⟩,(R Z1128 u94 94),(R Z2035 u56 56),(R u121 Z3138 121)⟩,⟨⟨(R u74 Z488 74),Z4128,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1347,(R u101 Z2320 101),Z3357⟩,⟨(R u7 Z722 7),Z1566,Z2467,Z3746⟩,⟨(R u84 Z901 84),Z1731,Z2817,(R Z3954 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3979 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 Z1880 37),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z335 7),Z4071,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1175 71),Z2117,(R Z3210 u94 94)⟩,⟨⟨Z546,(R Z4156 u114 114),Z546,Z546⟩,(R u60 Z1401 60),Z2368,Z3472⟩,⟨Z776,Z1597,Z2560,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z369 71),Z4090,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,Z2218,Z3258⟩,⟨(R (R Z621 u5 5) u14 14),(R Z1469 u157 157),Z2394,Z3602⟩,⟨Z799,(R (R Z1629 u64 64) u160 160),(R u37 Z2712 37),Z3921⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4034,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1099 u150 150),(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57)⟩,⟨⟨(R u74 Z473 74),(R Z4112 u100 100),(R u74 Z473 74),(R u74 Z473 74)⟩,(R u121 Z1271 121),(R u37 Z2284 37),Z3318⟩,⟨(R u74 Z685 74),(R (R Z1525 u14 14) u26 26),Z2432,Z3668⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1678 1) 37),Z2772,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),(R u120 Z2057 120),(R u121 Z3149 121)⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,Z1358,Z2332,Z3380⟩,⟨(R u71 Z733 71),Z1572,Z2474,Z3757⟩,⟨Z917,(R (R Z1761 u100 100) u114 114),(R Z2830 u56 56),(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,(R u116 (R u84 Z1016 84) 116),(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z340 7),Z4077,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3231⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z4167,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,(R u84 Z1422 84),Z2372,Z3496⟩,⟨(R Z780 u14 14),Z1602,(R (R Z2566 u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4020 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1075 u69 69),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z401 1),(R Z4094 u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 (R u84 Z1226 84) 120),Z2222,Z3262⟩,⟨Z629,Z1487,Z2408,Z3610⟩,⟨Z803,Z1638,(R u101 Z2729 101),Z3925⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4038 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1106,(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57)⟩,⟨⟨(R u74 Z479 74),Z4116,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u121 Z1279 121),(R u37 Z2291 37),Z3322⟩,⟨(R Z702 u94 94),Z1556,Z2450,Z3696⟩,⟨Z859,(R u101 (R u65 Z1704 65) 101),(R u120 Z2781 120),Z3946⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z3166⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R (R Z1366 u59 59) u155 155),Z2343,Z3386⟩,⟨(R u71 Z742 71),Z1582,Z2484,Z3823⟩,⟨(R Z938 u20 20),Z1787,(R u120 Z2887 120),(R Z3965 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1822,(R u120 Z2894 120)⟩,⟨⟨(R u71 Z327 71),Z4063,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),Z2086,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z526,Z4145,Z526,Z526⟩,Z1389,Z2356,Z3427⟩,⟨(R u71 Z751 71),Z1588,(R u57 Z2490 57),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),(R u101 Z1898 101),(R u121 Z2931 121)⟩,⟨⟨(R Z360 u136 136),Z4083,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u120 Z1212 120),Z2181,Z3244⟩,⟨Z577,Z1432,Z2382,Z3522⟩,⟨Z790,Z1607,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4025 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1083,(R u101 Z1937 101),(R u121 Z2982 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4103 u100 100),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u57 Z1250 57),(R (R Z2270 u100 100) u124 124),(R u120 Z3298 120)⟩,⟨Z644,(R Z1497 u94 94),Z2415,Z3644⟩,⟨(R u1 Z814 1),(R Z1655 u94 94),Z2748,(R Z3930 u115 115)⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R Z1124 u94 94),Z2026,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z484 74),(R Z4121 u114 114),(R u74 Z484 74),(R u74 Z484 74)⟩,(R u74 Z1334 74),(R u101 Z2313 101),Z3328⟩,⟨(R u7 Z714 7),Z1562,Z2462,Z3742⟩,⟨(R u84 Z891 84),Z1727,(R u120 Z2795 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u14 14) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1002 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2901 120)⟩,⟨⟨(R u71 Z332 71),(R Z4067 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R Z3207 u94 94)⟩,⟨⟨Z540,Z4151,Z540,Z540⟩,Z1393,Z2365,Z3446⟩,⟨Z765,Z1592,(R u121 Z2532 121),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,Z1905,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z364 71),Z4087,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1219 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3253⟩,⟨Z597,Z1448,Z2388,Z3598⟩,⟨Z796,Z1614,Z2700,Z3918⟩⟩,⟨⟨⟨Z156,(R (R Z4029 u26 26) u115 115),Z156,Z156⟩,Z1093,Z1957,(R u121 Z3041 121)⟩,⟨⟨(R u74 Z469 74),(R Z4107 u100 100),(R u74 Z469 74),(R u74 Z469 74)⟩,(R u121 Z1265 121),Z2276,(R u120 Z3305 120)⟩,⟨Z680,Z1509,Z2424,Z3663⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1666 1) 37),Z2762,Z3938⟩⟩,⟨⟨⟨Z293,Z4049,Z293,Z293⟩,Z1129,(R u120 Z2051 120),(R u121 Z3142 121)⟩,⟨⟨Z493,Z4129,Z493,Z493⟩,Z1352,Z2325,Z3359⟩,⟨(R u7 Z723 7),Z1568,Z2468,Z3752⟩,⟨(R u84 Z902 84),Z1732,Z2821,(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3999 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z336 7),Z4072,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1177,Z2122,Z3211⟩,⟨⟨(R (R (R Z568 u10 10) u44 44) u140 140),(R Z4157 u114 114),(R (R (R Z568 u10 10) u44 44) u140 140),(R (R (R Z568 u10 10) u44 44) u140 140)⟩,(R u60 Z1404 60),Z2369,Z3475⟩,⟨Z777,Z1598,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z88,(R Z4017 u26 26),Z88,Z88⟩,Z1067,(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨Z386,(R Z4091 u114 114),Z386,Z386⟩,(R u120 Z1223 120),Z2219,Z3259⟩,⟨(R (R Z623 u5 5) u14 14),(R Z1470 u157 157),Z2401,Z3603⟩,⟨Z800,(R (R Z1630 u64 64) u160 160),(R u37 Z2714 37),Z3922⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4035,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1100 u150 150),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R u74 Z476 74),(R Z4113 u100 100),(R u74 Z476 74),(R u74 Z476 74)⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3319⟩,⟨(R u74 Z689 74),Z1553,Z2434,Z3670⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1692 65) 101),Z2773,Z3943⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4053 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R Z2059 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z500,Z4133,Z500,Z500⟩,(R (R Z1363 u59 59) u155 155),Z2335,Z3382⟩,⟨(R u71 Z736 71),Z1579,Z2479,Z3816⟩,⟨Z928,(R (R Z1762 u100 100) u114 114),(R u120 Z2834 120),(R (R Z3962 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1017 84),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z341 7),Z4078,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1204 u20 20) u56 56),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z572 u10 10) u44 44) u140 140),Z1423,Z2374,Z3500⟩,⟨(R Z782 u14 14),Z1603,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4021 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z402 1),Z4099,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 (R u84 Z1227 84) 120),Z2250,Z3263⟩,⟨Z631,Z1488,Z2409,Z3613⟩,⟨Z804,Z1641,(R u101 Z2732 101),Z3926⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4039,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1109,(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R u74 Z480 74),Z4117,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3323⟩,⟨Z705,Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3699⟩,⟨Z864,Z1712,(R u120 Z2783 120),Z3947⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4057,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z3178⟩,⟨⟨Z515,Z4139,Z515,Z515⟩,Z1378,Z2346,Z3388⟩,⟨(R u71 Z745 71),Z1583,Z2485,Z3824⟩,⟨(R Z940 u20 20),Z1788,(R u120 Z2888 120),(R Z3966 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287667 ok2287667)
