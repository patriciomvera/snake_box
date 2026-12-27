import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2477558 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109962706092076) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 106115691389105) (lf 127558852591782)) (node (lf 918820095555379332) (lf 1035927981531652258) (lf 8560262142083443769480) (lf 132507057873125)) (node (lf 47830433718291) (lf 8707709976289488437388) (lf 50583239688212) (lf 141304224555201)) (node (lf 33537319477269) (lf 105015642742935) (lf 139103322218701) (lf 3326269))) (node (node (node (lf 2508919334607006007301) (lf 105565330604086) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11476967587) (lf 42336097181701) (lf 7047258185)) (node (lf 3288604689) (lf 128105521225897) (lf 3984911095072614285324) (lf 9298240007368016167116)) (node (lf 118209782145171) (lf 35737416622125) (lf 119311441764505) (lf 3178761)) (node (lf 8117414157133615939732) (lf 32989308665882) (lf 1576312652178309150) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 117661971955796) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565667) (lf 125908377182341) (lf 132506789159081)) (node (lf 5570207763) (lf 129204361732267) (lf 53331750395921) (lf 62129722499121)) (node (lf 88520954929289) (lf 91882494582086001678942224) (lf 1810651) (lf 3277079)) (node (lf 12819095703) (lf 68723839311901) (lf 6913040483) (lf 3228003))) (node (node (lf 110512261243017) (lf 56628540137507) (lf 44535120437257) (lf 68726792478821)) (node (lf 46731190509573) (lf 59927477723149) (lf 1008921229187940496) (lf 2072763)) (node (lf 10404368998033204142098) (lf 132503030800529) (lf 68725718556749) (lf 3309863)) (node (lf 53330676293657) (lf 106115691405495) (lf 486445941139210276) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 138550008840236) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 106115557171361) (lf 62129454243941)) (node (lf 385041) (lf 26940786663433) (lf 1794253) (lf 130307900350637)) (node (lf 30238650327059) (lf 401455) (lf 118761551593620) (lf 141304157438144)) (node (lf 51131384569877) (lf 101167352037526) (lf 121510330736797) (lf 3227973))) (node (node (node (lf 13221568645) (lf 109963645616186) (lf 13221568645) (lf 13221568645)) (lf 24741763391523) (lf 55531042086981) (lf 7584161833)) (node (lf 9731940489) (lf 8560118005452542083208) (lf 14027432077) (lf 925799)) (node (lf 1253401) (lf 35737416605737) (lf 123709622493385) (lf 3326221)) (node (lf 1302559) (lf 12819325083) (lf 6510223393) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565637) (lf 1630279) (lf 1080992018976014504)) (node (lf 3025491222364862709779) (lf 129205167022243) (lf 62128917192721) (lf 1153054011597586640)) (node (lf 119309428007061) (lf 132503030849709) (lf 53332555817045) (lf 3277083)) (node (lf 35736342749213) (lf 11658900736126696652828) (lf 6913024035) (lf 3211631))) (node (node (lf 24740957921293) (lf 10847144912193109418018) (lf 468418346611163144) (lf 62129722662989)) (node (lf 117108257235091) (lf 3984766962290204639244) (lf 5704933395) (lf 2072701)) (node (lf 102815008792731) (lf 3691405347) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 87046201075363972919820304) (lf 106115691372703) (lf 129757943210148) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 1638472) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 9445602264933595545776) (lf 7584161895)) (node (lf 1433745) (lf 468396903785332744) (lf 1679437) (lf 132507057823917)) (node (lf 10256777044239291965458) (lf 11879702695) (lf 47834259308566) (lf 3195139)) (node (lf 88521223397525) (lf 106115288719513) (lf 8265136760400524181660) (lf 3260743))) (node (node (node (lf 13221666949) (lf 131954281152576) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 11953940565911115702276) (lf 128108608659657)) (node (lf 11879456905) (lf 32438747504683) (lf 15906611405) (lf 876591)) (node (lf 18143619751945) (lf 62126769446957) (lf 1008925627905638600) (lf 3260687)) (node (lf 2080595991) (lf 35738222026797) (lf 123709622460577) (lf 3342675))) (node (node (node (lf 84122371432581) (lf 131956697071716) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 179227241136199) (lf 7315742763)) (node (lf 84672462880915) (lf 1417261) (lf 123709085556937) (lf 1153054011328954544)) (node (lf 7969822190145161576596) (lf 106114751766697) (lf 51133398294557) (lf 3277089)) (node (lf 18143888220177) (lf 103916399599773) (lf 59930162520133) (lf 3342703))) (node (node (lf 9887797121270329483268) (lf 127005338443943) (lf 128106595147913) (lf 62129722466349)) (node (lf 117108257235077) (lf 97318390243469) (lf 1744981) (lf 8389361724)) (node (lf 102815008776339) (lf 1499191) (lf 139103322218715) (lf 3260721)) (node (lf 123705863954589) (lf 1581121) (lf 1062977070777794724) (lf 116559507521576)))) (node (node (node (node (lf 1409392645) (lf 1867876) (lf 1409392645) (lf 1409392645)) (lf 6644097059) (lf 9445602263833815416992) (lf 57731273269289)) (node (lf 1140957193) (lf 92919941079177) (lf 6241755205) (lf 139104127590605)) (node (lf 100615985504407) (lf 12819226791) (lf 118761685827734) (lf 3285391)) (node (lf 121508719730837) (lf 101717040758936) (lf 794655) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 125357748158536) (lf 13745036271621) (lf 13745036271621)) (lf 88255274378863047984037892) (lf 117111478853765) (lf 128108608430249)) (node (lf 7674638256168252833928) (lf 10994736874783114616866) (lf 1712209) (lf 7584194641)) (node (lf 17593863929864) (lf 62125695639569) (lf 761947) (lf 3277077)) (node (lf 10805829783) (lf 68723570860077) (lf 1153045214430691488) (lf 3277151))) (node (node (node (lf 110512261111941) (lf 138554572243056) (lf 110512261111941) (lf 110512261111941)) (lf 30239724216359) (lf 15436792007) (lf 1941613)) (node (lf 46731190509587) (lf 59926672416805) (lf 132506252353737) (lf 679987)) (node (lf 1269787) (lf 132504104607917) (lf 53332555767837) (lf 3309861)) (node (lf 53328528777233) (lf 139101174472877) (lf 486445941139456068) (lf 1245208))) (node (node (lf 112710479126669) (lf 127005875298467) (lf 8560262142083443769540) (lf 68726792233005)) (node (lf 954848892909928580) (lf 6936768500368374268044) (lf 50583239802948) (lf 141304224653501)) (node (lf 1286173) (lf 30239925518358) (lf 139103053766813) (lf 3195197)) (node (lf 88521223381137) (lf 4362469408) (lf 468430992672604198) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 117659287601196) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 141300197744825) (lf 127558852591782)) (node (lf 918828891648401540) (lf 1384489) (lf 8560262142083443753096) (lf 139104396091627)) (node (lf 30238650343447) (lf 1433647) (lf 120960776315076) (lf 141303419248833)) (node (lf 51129505521685) (lf 855785096552431766) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (lf 11476983971) (lf 55531042054213) (lf 7047258153)) (node (lf 5436088337) (lf 6789194545579406164104) (lf 14027432133) (lf 7584178279)) (node (lf 118209782210711) (lf 35737416622121) (lf 123709622509769) (lf 3227913)) (node (lf 8117414157133615939724) (lf 32989308600346) (lf 1843297) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 125358553464916) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 954875284611965060) (lf 1080992019110461640)) (node (lf 1812127763) (lf 102815948431523) (lf 62128917192777) (lf 508966138500743216)) (node (lf 101715631349911) (lf 91882494649641645491191824) (lf 14832853147) (lf 3326231)) (node (lf 855771900802187414) (lf 68723570745373) (lf 7181475939) (lf 3309923))) (node (node (lf 900803498022609028) (lf 56628540203047) (lf 468418346611163204) (lf 59930565189677)) (node (lf 10182728842672787832836) (lf 2213825486369090469900) (lf 1080978823225868432) (lf 1925307)) (node (lf 10404369013426501156891) (lf 132504104607889) (lf 51132995575837) (lf 3326247)) (node (lf 53330676293649) (lf 106115691405487) (lf 130307766132933) (lf 1277980)))) (node (node (node (node (lf 1335429) (lf 1490998) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 141300197728433) (lf 7047274597)) (node (lf 385055) (lf 26940786647049) (lf 1925325) (lf 139104127639725)) (node (lf 47832446984211) (lf 385067) (lf 120960574849172) (lf 141303352131776)) (node (lf 3394345040695296950284) (lf 855785096552431766) (lf 139103053717661) (lf 3342661))) (node (node (node (lf 10000375941) (lf 117660227125306) (lf 10000375941) (lf 10000375941)) (lf 55528088969251) (lf 55531042021381) (lf 62129453998121)) (node (lf 10805715085) (lf 8560118009301034123400) (lf 14832738501) (lf 7584145455)) (node (lf 18143619768341) (lf 26941055115281) (lf 123709622493337) (lf 3162383)) (node (lf 2214846491) (lf 12550758555) (lf 53332555735073) (lf 3195219))) (node (node (node (lf 9740061028098951421956) (lf 131955757547606) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 774711505958748292) (lf 56630687899719) (lf 1925227)) (node (lf 10134659219) (lf 1053937981860438178) (lf 12396644407632368042000) (lf 1153054011597586608)) (node (lf 119309428072601) (lf 106114751783081) (lf 68725987057755) (lf 3326235)) (node (lf 35736342749209) (lf 106115557187757) (lf 7181459491) (lf 3244399))) (node (node (lf 24740957888517) (lf 100616656707747) (lf 468418346611146760) (lf 62129722662957)) (node (lf 117108525670547) (lf 97318390292645) (lf 6107619411) (lf 68726792364093)) (node (lf 102814874558611) (lf 3691405331) (lf 105181121531399715726917660) (lf 3309867)) (node (lf 87046201075363972919787536) (lf 105015911309487) (lf 1062977070777794724) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 1736788) (lf 1409359877) (lf 1409359877)) (lf 3422855203) (lf 9445602264933595545760) (lf 62129454243913)) (node (lf 1433759) (lf 468400752277372936) (lf 5436448837) (lf 139104396091597)) (node (lf 87421443301523) (lf 12819243183) (lf 14497276102) (lf 3227907)) (node (lf 88521223397517) (lf 101717107875993) (lf 794715) (lf 3293511))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 117111747322053) (lf 128108608659625)) (node (lf 14026940553) (lf 32438613270563) (lf 14832738445) (lf 843823)) (node (lf 17593863946260) (lf 62125695672337) (lf 977398781112287384) (lf 3293455)) (node (lf 253979) (lf 35738222026781) (lf 141302345441441) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 138553766936676) (lf 92918464454789) (lf 92918464454789)) (lf 25841275035683) (lf 127008023060679) (lf 876643)) (node (lf 1220629) (lf 59926672416811) (lf 132505178579145) (lf 9445818463007429755056)) (node (lf 7969822186296669536392) (lf 97318390276241) (lf 68725718605853) (lf 3326241)) (node (lf 35736342732825) (lf 139100906021037) (lf 59930162520101) (lf 3252619))) (node (node (lf 86321394720901) (lf 127005875314855) (lf 128107668906181) (lf 68726792429645)) (node (lf 117108525670533) (lf 130304007577765) (lf 51132995624981) (lf 68726725247036)) (node (lf 981871590655615122) (lf 30239992635415) (lf 123709890977949) (lf 3309873)) (node (lf 106113677910169) (lf 35738221944865) (lf 1892455) (lf 117659019165736)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 6644129827) (lf 1613893) (lf 7584161893)) (node (lf 2214731785) (lf 97318121824393) (lf 7315497029) (lf 139104127590573)) (node (lf 118208171548823) (lf 855780697969082534) (lf 14430027926) (lf 3293443)) (node (lf 121508719730829) (lf 105565532782744) (lf 745559) (lf 3244363))) (node (node (node (lf 22541129293829) (lf 126457259802696) (lf 22541129293829) (lf 22541129293829)) (lf 10773348923200854310916) (lf 125907571875973) (lf 132506789388489)) (node (lf 1204243) (lf 10994736881380318609451) (lf 53331750395977) (lf 7584194609)) (node (lf 88520954929301) (lf 62126769446929) (lf 6241869851) (lf 3326229)) (node (lf 12819112095) (lf 68723570860061) (lf 1153045214430625952) (lf 3318163))) (node (node (lf 92919001391241) (lf 56628003282983) (lf 1646665) (lf 62129722712165)) (node (lf 15944596496389) (lf 59927477755949) (lf 123709085524113) (lf 6577340466)) (node (lf 32437673631771) (lf 132503030833297) (lf 68725987057741) (lf 3326245)) (node (lf 53330676293661) (lf 139101174472861) (lf 486445941139456036) (lf 102264782405656))) (node (node (lf 95118293049477) (lf 127005875364007) (lf 7969930299079227113608) (lf 110016382146554406048989228)) (node (lf 1237015) (lf 8707709976289488486564) (lf 50583239802900) (lf 1153060608667254972)) (node (lf 51129505521691) (lf 3691298838) (lf 123709890928845) (lf 3244349)) (node (lf 106113677893785) (lf 35738154827808) (lf 128108608413863) (lf 138549740404776))))) (node (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (lf 106113677861009) (lf 141300197744817) (lf 15503769766)) (node (lf 918828892453707908) (lf 26940786663461) (lf 876635) (lf 132507057873069)) (node (lf 47830836387863) (lf 3288719403) (lf 990910679573102740) (lf 141304157569248)) (node (lf 51131384602653) (lf 104465954168998) (lf 139103322218653) (lf 3178821))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (lf 93469629776035) (lf 46734143692805) (lf 57731139051561)) (node (lf 5436219409) (lf 8560118009301034123428) (lf 14832771277) (lf 925803)) (node (lf 963857191877664914) (lf 62125695688745) (lf 123709622509721) (lf 3326217)) (node (lf 8117414155484147122316) (lf 270248416591036442) (lf 6510321745) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 131955623329876) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 1026932878649892996) (lf 1049465172316979368)) (node (lf 3422740499) (lf 129204227498147) (lf 53331750363153) (lf 141303419314385)) (node (lf 119307817394327) (lf 97318524526761) (lf 1794203) (lf 3195163)) (node (lf 1318945) (lf 11658630518499585654812) (lf 6778806307) (lf 3195245))) (node (node (lf 900812294115631236) (lf 10846928735012546469922) (lf 360328107062231048) (lf 68726792478765)) (node (lf 10182981046450943836164) (lf 3984766962290204688420) (lf 5839167571) (lf 1794235)) (node (lf 10404369013426501148690) (lf 8855301943827497287824) (lf 68725718556701) (lf 3162411)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 130307766132901) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 1523770) (lf 1335443) (lf 1335443)) (lf 8265006124671624741008) (lf 141300197695649) (lf 57731273498697)) (node (lf 148437157003280) (lf 57727649128457) (lf 1925339) (lf 139104396091621)) (node (lf 47832447049751) (lf 385063) (lf 1761367) (lf 3162371)) (node (lf 3394471143134332141588) (lf 104465886920854) (lf 139103053652125) (lf 3211591))) (node (node (node (lf 13221601413) (lf 131953878499386) (lf 13221601413) (lf 13221601413)) (lf 55528357404707) (lf 11953868503918762827780) (lf 7047028777)) (node (lf 14026940557) (lf 8560118009301034107016) (lf 15906480325) (lf 925743)) (node (lf 13745439023113) (lf 62125695672361) (lf 119311307448473) (lf 3211535)) (node (lf 2214846487) (lf 855787295844155546) (lf 53332488618016) (lf 3227987))) (node (node (node (lf 9740205143287027277828) (lf 138552827412566) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1026913085091496068) (lf 179226167279687) (lf 893035)) (node (lf 10403094675) (lf 1053944579064430763) (lf 12396716465226405969936) (lf 1085497268139327664)) (node (lf 119309428007049) (lf 132503030849705) (lf 53332555816989) (lf 3178785)) (node (lf 53328528793625) (lf 106115557187741) (lf 13060772241828668530722) (lf 3285391))) (node (node (lf 42334217805837) (lf 127004935774371) (lf 110514274869385) (lf 68727060930637)) (node (lf 86321931657349) (lf 97318390292621) (lf 5839151123) (lf 8389492828)) (node (lf 120407060603027) (lf 3959840803) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 88521357631641) (lf 105015911309471) (lf 127558718357668) (lf 1376296)))) (node (node (node (node (lf 2483101701) (lf 1753174) (lf 2483101701) (lf 2483101701)) (lf 6644080675) (lf 9445602264933595480224) (lf 7047274569)) (node (lf 11678236816) (lf 468400752277356552) (lf 6241787981) (lf 139104396091565)) (node (lf 100615582834835) (lf 11745452199) (lf 118761685827734) (lf 3252619)) (node (lf 121506572230805) (lf 106115288604825) (lf 6510305311) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404677) (lf 125907840344261) (lf 132506789404873)) (node (lf 11879587985) (lf 58827831877675) (lf 15906480269) (lf 1648379043383132206)) (node (lf 13745371906056) (lf 35737416572945) (lf 1008925627771322520) (lf 3326223)) (node (lf 253975) (lf 68723839311931) (lf 1153045214430691536) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 131956831289446) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 14362935495) (lf 876587)) (node (lf 15944596496403) (lf 59926403964965) (lf 132506252353741) (lf 811091)) (node (lf 7969822190145161576584) (lf 132503030833321) (lf 53332555767885) (lf 3178789)) (node (lf 53328528777241) (lf 139100906021021) (lf 55531981545509) (lf 3187075))) (node (node (lf 95117487743109) (lf 100617059360931) (lf 119310502109321) (lf 68726792429613)) (node (lf 702645114753925252) (lf 103915460010125) (lf 46734814781461) (lf 17249050845)) (node (lf 981886983952629915) (lf 3691397158) (lf 139103053766869) (lf 3326257)) (node (lf 123705863954585) (lf 4362567728) (lf 6913024071) (lf 125355600674856)))) (node (node (node (node (lf 4630683653) (lf 1966192) (lf 4630683653) (lf 4630683653)) (lf 3615787041520735256611) (lf 46734412161093) (lf 62129454227529)) (node (lf 3288473609) (lf 128104984289445) (lf 7315628109) (lf 130307497500845)) (node (lf 118209782161559) (lf 1450033) (lf 123709622509781) (lf 3326211)) (node (lf 6936696433977169445004) (lf 1531963) (lf 745503) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 131954818023496) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 125908377247941) (lf 132506789388457)) (node (lf 1543675923) (lf 96218878664867) (lf 62127843418185) (lf 7584161841)) (node (lf 84122774184073) (lf 91880723694654925561987088) (lf 745499) (lf 3211543)) (node (lf 10671579287) (lf 35738221912093) (lf 1153045214162190496) (lf 3342687))) (node (node (lf 110511187435657) (lf 56628540153895) (lf 44535120453701) (lf 68727060930667)) (node (lf 46731190542357) (lf 33538124849165) (lf 132505178546321) (lf 2072811)) (node (lf 32437539397651) (lf 106114751733905) (lf 53332555702301) (lf 3211559)) (node (lf 35736342700049) (lf 139100905906333) (lf 468429893160960036) (lf 116558433779736))) (node (node (lf 112710479093893) (lf 819750800968704162) (lf 8560226109437932765320) (lf 110016824881924623630434348)) (node (lf 17044108140563) (lf 8707709976289488486540) (lf 46734747664404) (lf 141304224686305)) (node (lf 51129237069845) (lf 30239925518358) (lf 139103322218709) (lf 3277117)) (node (lf 123705863938201) (lf 106115691421873) (lf 15571148998) (lf 1409068))))) (node (node (node (node (node (lf 141839281831940) (lf 131952938975276) (lf 141839281831940) (lf 141839281831940)) (lf 123705863905425) (lf 141300197744801) (lf 1908841)) (node (lf 253969) (lf 22542605918217) (lf 181426532859980) (lf 139104127639781)) (node (lf 47832447000599) (lf 3288719399) (lf 120960776315028) (lf 141304157569216)) (node (lf 33537050976269) (lf 104465954168982) (lf 139103053717709) (lf 3195205))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 55530236715013) (lf 7584161865)) (node (lf 2951695242168969035784) (lf 8560081976655523119240) (lf 15906513101) (lf 7584178223)) (node (lf 963870386419851410) (lf 62126769446959) (lf 119311441666201) (lf 3195149)) (node (lf 8117414157133615890572) (lf 32438948806682) (lf 6510321697) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 138552693194836) (lf 40134926016521) (lf 40134926016521)) (lf 125905424130181) (lf 1026937276964839556) (lf 1080992019110232232)) (node (lf 5570224147) (lf 129205167038635) (lf 62127843385361) (lf 141303419314353)) (node (lf 119307280507017) (lf 106114751783085) (lf 1810525) (lf 3244315)) (node (lf 18144022470681) (lf 11658900734477227884572) (lf 7181492323) (lf 3309933))) (node (node (lf 1155085) (lf 10847144907794660253730) (lf 468414498119122952) (lf 68727060930661)) (node (lf 86321931657363) (lf 3984712917445207425036) (lf 6107603027) (lf 138554170359994)) (node (lf 87421711769747) (lf 3959873587) (lf 68725718491165) (lf 3195179)) (node (lf 87046200935750735069642768) (lf 106115691372719) (lf 129757943210180) (lf 117658213859356)))) (node (node (node (node (lf 10872832132) (lf 1572928) (lf 10872832132) (lf 10872832132)) (lf 1335331) (lf 7121298999747529801888) (lf 57731273498665)) (node (lf 1302673) (lf 468400752277372964) (lf 15705260236) (lf 132507057823949)) (node (lf 10256777031044749778962) (lf 11879702699) (lf 5839052823) (lf 3187075)) (node (lf 3394471143134332092428) (lf 106115288719529) (lf 9298167940976811344076) (lf 3227975))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 24741763391493) (lf 11953940561512800755716) (lf 132506789404901)) (node (lf 10805715081) (lf 1400875) (lf 13758931085) (lf 876647)) (node (lf 18143619768329) (lf 35737416605713) (lf 123709622395033) (lf 3244303)) (node (lf 270367) (lf 1548349) (lf 141302345474257) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 126459138850916) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1026915284114751620) (lf 179227241021511) (lf 7315742819)) (node (lf 10403111059) (lf 1053944579064422562) (lf 12396716473473078755344) (lf 1153054011597390000)) (node (lf 6789122479188201341064) (lf 132504104607919) (lf 68725718605909) (lf 3211553)) (node (lf 53330676293663) (lf 139101174472891) (lf 1876069) (lf 3309935))) (node (node (lf 9887797112474236461060) (lf 100617059377319) (lf 128107668906183) (lf 68727060930605)) (node (lf 117108525703317) (lf 130303739125901) (lf 12470404365078758055954) (lf 8389492796)) (node (lf 120409073885339) (lf 3959840787) (lf 123709890978005) (lf 3178801)) (node (lf 106113677910173) (lf 864796144299262110) (lf 129757741613220) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (lf 2886000675) (lf 9445602264933327044768) (lf 7047274537)) (node (lf 1187857) (lf 97318121824421) (lf 7315529805) (lf 132507057627309)) (node (lf 118207768879251) (lf 12819226795) (lf 14497276054) (lf 3260675)) (node (lf 103914386137229) (lf 105565532897432) (lf 794711) (lf 3162443))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 10773096719422698307588) (lf 125908377215173) (lf 132506789404841)) (node (lf 14027202705) (lf 58827831861283) (lf 8707854109071898083468) (lf 1974385)) (node (lf 17593863946248) (lf 62126769446953) (lf 1794139) (lf 3195157)) (node (lf 10805829787) (lf 33539064438813) (lf 1013430876934635680) (lf 3211615))) (node (node (node (lf 110511187370117) (lf 138553901154406) (lf 110511187370117) (lf 110511187370117)) (lf 56627600613411) (lf 15436677319) (lf 15906726059)) (node (lf 46730922074131) (lf 33538393350181) (lf 132505178579089) (lf 811059)) (node (lf 7969822190145161560200) (lf 106114751766673) (lf 68725987057749) (lf 3227941)) (node (lf 35736342732817) (lf 106115557073053) (lf 59930162274341) (lf 3219847))) (node (node (lf 95118293082253) (lf 127005338427555) (lf 128107668971721) (lf 59930162339885)) (node (lf 954846693886673028) (lf 130304812884133) (lf 51132995510293) (lf 17249050813)) (node (lf 981886983952621714) (lf 3691397142) (lf 121510733455517) (lf 3178813)) (node (lf 123708011454623) (lf 4362567712) (lf 6912794663) (lf 126455112319016)))) (node (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 55530505183301) (lf 62129454227497)) (node (lf 5435957257) (lf 128105521160357) (lf 7315496973) (lf 139104127393965)) (node (lf 100615985488019) (lf 26941189365801) (lf 119311441764553) (lf 3350935)) (node (lf 8117288054694580748428) (lf 32989308665898) (lf 712735) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 138551887888456) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130211) (lf 125907840311429) (lf 128108474212521)) (node (lf 3422724115) (lf 102816082665643) (lf 62128917192781) (lf 7583965233)) (node (lf 101715094462613) (lf 91882494649641645491191848) (lf 6107586587) (lf 3227927)) (node (lf 12819095707) (lf 68723839311917) (lf 9445746396616225063072) (lf 3195235))) (node (node (lf 110512261177481) (lf 30239724199971) (lf 40136939708425) (lf 62129722712109)) (node (lf 46730922074117) (lf 59927477723173) (lf 132506252353681) (lf 2072795)) (node (lf 50031738724379) (lf 132504104607913) (lf 68725987057693) (lf 3227943)) (node (lf 53328528744465) (lf 1135012671898730668) (lf 486444291670442020) (lf 138548666662936))) (node (node (lf 112711552966797) (lf 1035923583082487970) (lf 8560262138234951729288) (lf 110016824868412175078228012)) (node (lf 30238247673875) (lf 8707709974640019669132) (lf 414377900465750036) (lf 141304224686273)) (node (lf 51131384569883) (lf 105015777091735) (lf 123709890928797) (lf 3309885)) (node (lf 106113677893777) (lf 141300197744829) (lf 15571148966) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p2477558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c243408d8e660232395c72b01191c6e397808c800f1c6c00347178e2e001a0c6c3b7031927061c989c090e7183c43949a58c8226922f5c6330bd524462968910921b182c4864a0f86ce0dda46ac63d11a922d61c788b4915f18ec4574881862a22020b9c19502e5283622985fc931f114c4c747318e620232485c00712161cf2505c4e90db528261f383e9137a01dc0d181a7019a03dc0bb800b005e1234504488f890e223c3db47118e22001a504c2cf05f1281e02982a2940b09741484a038c4618a44284a01813e0a524ffc6c30d4a0ce444849fd858a0bea4fdc5570dd927e621184629177108c2f040b5816a22ea4fbc6d70bb527d6090838686b70d6c1a4809493e705841d2471382c2001c38987468f33121c35a87990fae1f224f8c52f09b216da3b8c7710f9a1d424f7c05b136a055c259802b010927b6091838693d712c425982fc93d3149428b49e780c2055a4f2c6910be1278e1cc841893c3167c2cd889093bf272427c49d793ae02324eec0fb1271276e12a821c93b302340f289d78e561f543a649d58d2217aa4e9c70f0f091cc63e687308a1f143c2fc49d18732103a4e7c1c5082927361ca84189397139427c427d8d9a17fc1a4827c93931b5427a85dc938f045c28b45eb848a17aa4e2c11d0a2d270e2a386f093830e1c1c2811911ad26fe137838481f300bc07c48b3882610640e088b2937b0fa41f38094907720ec31686150fed20ee41d87ee93770d7445949b9823a05524dbc4e5089614424dac05b017126ce22489b189ca14424d7c4c30d8526b631d85e69247016449149ab81f6145a4d4c23d05860be24d3c2c3044926961b089a380be0aaa4d0c07703f2069a386c7d50e1a001a3c4c7d30f11267e0838134933b09cc4cdc0610555266607f81348e471f4c39148bd871e22f24cbc55f0de11e863d08486932b131423448b987120e1c18c88b8932703ec099499189ca108c27e498f80c211fa4c6c5c70b9221b24c5c10301fe21c24b1c42312c52626261846a930f095c2fc498584d622324c1c10706ed260622585f88edf0d5c1a38094867b0cf43b7808c92ff07542d6472d8e5a02324bec4a30da525ee19483fa92f302343d187d50e5525de139838492eb139427d4973895e17ba4b8c62f0bd125be06e895292db130c2d6496b889217f24b4c1210711259e1d989648f371e6c243496583a60fda4b1c5c10bb1258608e851892bf108c30e85e092bb0784099493b819e24ea4adc55912ad25662ee86d509f9255e211850092ab04741c3495383aa25460248138929f04744a6c393070d252e31985e88283050415149498c821b4a4a3c43d0bdd2516117829492870ec41fa479d8f6a1c6624387190f39250612885f8927f01fc180493d84b20dd249dc1bd02ed24e60248134926f11243024935923a091c15485e90bda12b40148442910707d444149338c56130c2344931823a0e22497c4530c62180a496c633054924ae307825d051d24a612e86190521150e48184ab11c905ce066854302e5249e102835d072a105a492c6670ddd248e12382a8924310f4281491f886e18c42f6491d848e11042f6491b8d061b2248cc1190129245e32c86ec869b0d3404a49158d02179a489c0f10a11244602b843908fd1e5e1b1834f01291c3e3878797090d243e08e88c8921b17042ed490b8fae1c42484c33b120f1324361490588b218e422a49038df6238e341869311c5240604e809b07f123fe143821104c923f632688fb8ca6176247cc467013e118a476c35111d923de18c82aa91eb114c28d48f382d60342478c799090d23be370870491db08f415148eb8aae1402469c0ef0b16141a45fc3e3117d06ee0dd88d291d30d1404a48e784de0fac1c148e58dba238e36f848e91c316140fe84d90a5e16fa46fc89f10312376155821f0559236e2ab85ac91b30f841c348d784de025246ac355048a0ab2469c3170129234611f82a8919f1a6c2f448cd86aa1a5436948cb84e60aa23c8c7cd0f2123262298518918f19d437748c5886e17b2461c26b0711230613582a2917f0f9404a48bd84de22da45dc313117306ec04a48b787ce0e0a45ac34b04de0aaa459c34b012922c633586c2888f120423f84a3088d22be348835909b21c0c36948ad88a6180a455c73d0e8b1f5c3a2483191560d441aa883091571ffc1af88069153091431f82a6914f14b40748152914b156428047678fae1d9a451c395101d228626c8480913f170430585dc913b10dc2f3489b81d2003a44cc4e509f9225e1af86ca912b206431d881c91270d7c3684891811a121c396888f8fae1e62446c38507120704092488b8c6617fa444c1d307f5221e0748506910b15943784883840e025241dc61710751c86046804f0e561f5439047358f2a1c7e046871f0e692206111828090ff09741ba487d883613f243dc30105fa0884167487983c20fda43bc4df0b7521d60ed83f690e717040c7c2310bb506360c7818d00d605740ad8871800e023438887d70e591c5600387138e2a1c4a2bac5750b0e123a437c581091d21b600384870e261f4c3cd471d800e1c7c38e486b876a1bba434c0a110cf02341a0876f8e561f543b74865840207c404a486387ae080c20a48618442003a42fc6d706e9217625f855d0b59216e21b8502909f216c427861110a1216e30d860b10a9) (q (ReplayFast.packedGroup 6 0x2aba56bc0fb070d2b560f083fa95a728f43fe47ff865a0cdc3ff47018e022032568c5990e592b3e11585da959b010c0ee81388e031c043ec4acb83b216b2544c6c3151213243964ac9876621d23daca9b09f61ed42b54ac7851e005414946a78e221c5439686a70f352b16024829095870db451b85c90bf12b0626685ac957f072c55c4abd892a124c2804abb842e0a3a55cc33707f11dfe003877e956f1e84387871d0f0a0db43df842e956b126c2804ab3864a01241868292956300f400f8294955f1ed43d84a2d800a00041b78a2c8f6b13ec24c84fc8ad71c643da856a8f672a6c39587310f661ee42d084e5113213ec24c856a8bab010c09c80a3014204d45268089153a18a43618293052a193435482110baa1b641b3836f09fa09a400f8aad8e221d722eac211155a2a143d785d50e22007c1178501093a19fa542c75d0f6e2a141344aad842213a407f84fd0db609a42eb87ab0eb92aae33187b0955321fc51b4aa7830a13ea542c98315072a6c2d04a81827200f44a8872b0f0a1cb43148a8514562a0c4ba8a8111312a963188a0c9527169c27d4a8d863a0a3a545c1cb07ed298e19183f4945b18a453c872d0e362a4c388878f009224e4261846b08d213a4080841d08a22a3436d470194c628b406980dd01be202c3f18a0f14562a84095880f0e021bfc1ed8817103a069c0338a8a945b28b40218a4d027207744078a998e02205a528c7b70b4128b654e8a2d12ce2a644a18367141e21fc1ba8a9b01fe096412a8a510e5a1a943a28161146d2a760d78a9c945b202c4078367141e28ac38086ff06ea03fc0018817103a2a6c3528259145a18a4528865f0e59298e1b88a6307e2259c1cd89430fc61ff41ee8aa11532034c06b80df034e068403b807f00f62a943888aa7039616641fc8817066e1bf440e4aa78e5a0c0c04a81bf037a0e1a552c20f001e05b4551c6dd091d2a665508a9f15312a8619a81dd07f12a7e0e58a9d836a04ca54cca9b1532205c37e881d0d5a1a9439687310f621ee42d089750932226254dc4e70a7213ea54cc3f10b4607842cb895d0e16254409c83f90d6e00f419187310e820444002836f09d2030c54986db0b8228da54bca8501ae037c3388710950b29e45424a63901e1c0437f8817103a16643568a9701a603743f183db034e019c531872d03be2a2a531c8170b26298a54bc6ad102e166453c8a4d0e5a298e36e86df091e12445314a958b2e2052485c90b02212a3e29e8a8e95271cac39687850e2213a427d84fd093210ba548c9d703d12a3e0618712951b171c3d84a8b80860ce426480a68ce30db43384a83826604e453c8a4d007a1cb43988787150a1d0454181108ce308ac2e289c90db5197e1968a890cbe19c43d84a898d8612fc5314a85950a1b641b6836f09fa10ac3884a858baa29ec54289588bab08ac119871109d21b6c2ea84fc950f29ec2f08a8588521ec2541c4e909f613f4540c555085d29fe334879a94fb0f645394a7b8cb6170c2ed4a7989ce152427d44038712100c1c649ad886a26b253bc4350c62179a53ac2510bfd29ce20c841307d21dba538c4cd0e1e1e8a343c6990d0e123a537c32d0cd626ba536c4230bb929ae38e8a698a9215543d04a67897216ea532c4c50976293a531c6a50f61298636186590bce17f420d8a5f8892118a52ec25d0c1e296e2e085f894b31894211895894af12e43614a5587b2294e34a86fa94a30234398876b0e920ae40b083a6949f164c2cc8890949b010c525c1df02712926024862b0529291e15985c90439291601e829085d313a407f80c880d30cac03482e89487201c520c693091d28b60ea8a2c947f13a427d4a3d8d3e1a2c2474a3b83aa07340ef83c90ef21cb251cc66b12bd28de1d3830b0caa02343e786b4946b03ec5074a33897e224228ac4490a2928c632a8a2f800e1dac15c48ab81860584455810e92870ca44a14a2b86ce28ac5074a2d81ba04e4099803d008628ae5128374926701244994a2981c201ac2128041045e0082512c25914491d1e3a38160944f0ac44384a2584aa262a511c4250a01288612a822905211cd639a8450943f17b42f484ad088528761188294943706f4067812694330c9c32e8890942f0fdc1fa86f1035e14e42d080a10e3e1ef2474c35311d1285602d809494270f841e58391081e1dbc08c838694230d441ca840e91e30d6438184148faf1b8c24747d580ba137405c47d38fa627ac17e84af0a151f4e25884ad0a151f3613c800e8f8b05a41f683ac80a7014c05c47bb87960d1c1ab87ba8f87170c36d47c18b26165c3d087190e661c743dfc5c50db51eee45f809502d20eb211cc70d0e2a1d543cd867304711e0e342848e8f031e0c3c047758f061dd23b6c7830ed91d8e3c187628eb71e0c3ad47538f061d4a3a5c7830e951d0e3c187428e771e0c39d47298f061ca2392c7830e49121e3dd8486811b1eec04640078f76001a3c9c7bb0f251c5e3e687168f5b1f4c3d644ef8fa613ba3afc7d30ebd1d5e3e987568e7f1f4c39f478f8fa61e3a3d5c7d70f551cbe3eb872e8f631f5c47847118fae1c423d7c7d70f891e1e3eb87868ef31f5c3bc47378fae1cda393c7d70e4d1cae3ea872a8ecb1f543b245cd8f8617323d6c7c10b991eae3df85cc89df1eb4277479f8f6213ba399c7af09dd1cbe3d584ee890f) (ReplayFast.packedGroup 6 0xdd443f81bf04aa068406986a515362bdc3d88a4d150908ee579874f0fc60ee43fe83af0476175432c86eb0cba199c3948415137a01dc0d381a305fa0c0406682210f7f00bc00747298d5a0fc418e876f03521ca427384f909f6007406b8b13162a0124396878715cd1ca63568aeb1122035c06f8b148bab0ebc1dc87fd0e9e1f8c11d881715e60fc4376854f0d4a17543d080d301ae037c38e81a70342083c03d8077001e26f40b3876f10c508ee57987fd0aae1bb432e86671566034c06b80df034e068403d8077137a105418e876f05da0bc40b3800f041e1c34112875504a208ec147464f90260b56584874f0de21bbc407854f0ac22bf45318a8b1122193c32889f2835706ac1fb422f86da1efa037c79b00de010c1958adc80df1ca403741e98f362bec0f480a100862b6c14a813505aa08bc54b871496430dbc5054b1f861a0c24147474f877622120f4c7b115f62c7c3a784fd03d21b640d5c1ab07412c7e3d8874f15f62c7c01e81e9035a04d258fc7b10e1e2bec3a7878503d22c642174b1d86121e6249ec36712792c6e1b3810306ed2c6649c81ad12a1175637783bb0ba92c5e36a85f8962b010c19c8b1395b62c4614a849f8e1a127a394c79b0e52035c06f8715161f0db4159839e8e531e8457d81ad035604d41d183a1007a0acc1b7871c80df1e843a987290f361c7c0f4831f15f6035c06f806f0e292bee09c813312a22bea586c79b0b8a1c524f9c7310e9227cc36d836f02c20e8a4f9c6d909d227ca585c4490a35094e129880c960f155c3784aff8d5a224257ac63515b309e42ff425384a61f62561c42b0466256255fc367074d094e5718813157e094c37786f1103a155c24e854f102e1c0c4078a6315162bf451bc64d1121094e55f83af076a0ee41dd8b09103a1f8c38188170aae166437685930c9a094c24d84970a0213e42d680d301ae037c36c81df026206840ac83430d6628da1a1c72d011a1c443b9834315b5094e33d87a104a6035c06f8b0684a71ec43c687a10e96166427d850112ea29344ab84e90856224422681610e3a094c5614abf95e62afc1f88ad9124a1bbc378866f0cba15942ab854f0ffa1f8c3d083d705832bac06980d701be069c0d0807700f601fc1604aeb8d5a1e843ad87b1153a2bd457f4ad9957e0fc457986e9075e0ee41dd87fd0fc61a9456c86670dd62bb43568aeb01a6035c06f81a7034201dc03d807f05821e543c587a109ce13e42ce859b085e012458584c708d21aa42284b0b94561cc454887411577044409b42c182b2196438e820f001e05b40b3848f0ede025416082fb044e0db41d386bb15752bae27d8501153a2bac27384e9112202843d0804315622b6c38e4aed8d6e1c162d1870495b31a941dd87e307721ff41d78abf07e22bcc376854f0f36175406980d701be13cc0d381a10e2a01dc03d807f041e0db4576800f0db6202c0b68167131a26f4247876f012a206c1608ad88bab1bb42a7855715e62bfc57785d4957f2afc4074b09876a203a583c6710e392c163b983428cf719ec3e3c4870f8d2a5e1b78a969607028409c4b0189ce13e257fc7b10f6e1e843a98a9d03d225440998139007a1684272889902022ada57ec33503ba0fea57bc36715ee22441928259052515a63ce856895f700f43d0870f0e861e1421784fd11321b642748af702222be60d883a095ef010c01e8a2495eb010c19c8adb052a0a4c11d8ab10d5213f436c8a8495d3012423445d58dda153c57985d49567293457481cd15652bce2b08af18cda1bb2577c33901461b0a559c50114f22244387832515661e145734aed84aa0dd2575c4fb13fe139c4e94ae994f2274c4ff4ae7956210ba4ffc9510272140401e842e8bab1ab44a88139153a010c2ea89fe959f17145674ae58c6217a255fc3b5066e2afc1fd81dd14c61bbc378866d0cba153c448487d81a621f2571c0690fd921de43b89bc928b00f44a24229845209541474a2586ea28941bb449f8eaa08ea172c1dd0e350b8e22685f880df08a415982e505c6127c0374ae1807a08cc14a4adf80f600d256ec71515b70a54108829295b309ec18d480986522022134c269052501a6034881e955701fc25b4a8794f62a1c33487b0952f030c1d24a8181ae03f409949798cd2196c2eb87a10e3a13a406b84fc8e031b0c18685d592f2132a034c8130fb21c0440685d500d2188c31686170cbe2064408881b14ee239251dca93150101a603480dd152e28ec3f14a9781be035c37d8659103a197c34186930d2a123c3fe8537046217844e485db0852108c2e18ab68f6b0cac14a40698f6a0ebc40e8a3b0fc6259c40783d90ffa01a440c865f11ca26b4408896f14b3205c26a85ba8f6b1bec32c881d0d2a197c3fe87b5076e01a65578a9b153a08c452c8959152e10a4215872d155601a2557c04303a204e254bc31f061a0a3a034c231121a176c03486d70daa170c55b815d146d2a4e34c848e9503290442847b5953a08c44ac85db085210ac36a85c309f61ed42a48a4d0f621e843968729063e0ac403782e68cbf207434688188bab175406980dd0fc6197c51dc3db07ba203c516c9430ff9197e37d81a7096a23922eac6ad0baa2a74396871f0f7a2abc3148a9d0d5a17543968a8115261b6453c81d50e8a2a5c516816103c2197c51d83a0955f2a6c2d086a509ca))) (q (ReplayFast.packedGroup 6 0x2e5660386e107a21b941618c150fee0be43c182271036206440e8b95103d1fde60380b50752302a3fac7f50ff61fe45ca87f6982f1fe435487f6982b090460282fe98272074608c3370fd9303e1ad8782928f090434e8946981b1f6440e881114921fb2604cc0907f1302e37283d103461b8c2c4848e980b1a246024c0983c21f62603c6e500fe1f5a602c69d091d300e40e8c018d52206a0cac503032a14225ffc6670bc12ff621985890a052656023899497f7037c5614a3f81ae28fa5fcc6b90d5a16b40ef8a4e87c70f8c1d64a01814a28025fbc6d1094e1b2a3c1c78305f92fd63108bf388462dba5f8c6830df52fbe0b4819c97db1a042f44beb817a04da5f4c1bf02ed2f9e341848e97cb04dc09c8be3817a0442431c7310e820442307c60f10c52f865b886ef0de219cc2a5889097bf01345eec7250f292f6e1c8838693af275c0f349a7847a269a50ec62514391e0e34b878297b30e5402d814e9743010c5a44b55808a2652174c0d705d1286619d8a1894df18ac53749358c5e2d52034c28300d1248e4918934804f0e3c0134b5b8776265a523c69716b5281e1b68a4685d30dac17449fd8d1227f21a9c353140d258e3068962973b18fc5d04a438c7e2e724d6c68f135928f651e8a4297af18d45064b5d8d1a2d7252ac6ff14a92f56371831893fb09044fe4a978a5e2a5a5e8c4e709d21c745e84bd3844609fa5e8c6a30f4129b62e0860d14d902be0578064979f10dc2844bcd84e62f025e5c35d17152f261f08384940f090c503446f8a3611bc28b4bc784e622b2575c5970b262baa491c63f12452f1631f85e69787199c3358bb9103d2f063198602804f22d4137834b1782009c1524bc18122018c45a49ed937a27b404a4bbf8162018c1544bbd84de0fac1c24bbb87b6163437d4bb987b21ff2304c66b0c112ede06e895a976b09b42ff4a5b8c1a296a4c2c00d13092ece090851a976313140f185ac975f0f440b581a4930318342e08980975b107c213886c83830e240e08384975703ec4d843d78fce0f5c4014ba98a12141c2558444974f07542af85ac974b0a9401382aa9747090c1564b17962e14425d0c059087611f25cfc81f07721ff20dec0cf03792e7602c8b9b848e0ab25ccc3bf118d20be417833110092e5e29e8164972b199c304c5c10c12176a5c9c66713f52e461b3837c971f0ebc3774b8d80c20ab25c5c05f05592e2634685430bdd2e1e0f08950837b06f40924b858bfe11bc3024b8384f20e225c0c151004a05525bfc5fb08ad2df62b2897496f70024006824c81630a9405882a896f3091c11f800e96ef0cdc1fa48ad8c7222b218cc6e5091d0c5e18b8319044925ce25a897296eb0edc1d04b738c362b843338a7b0bc20a543768499085a010c3c287870e1e1e942a584ca96e319843774b6f89fa1b542ec4b0d8b862c325b6c35d069626f404a838b82320e2a5b5c11d0a4214625b4c5530de12d9e0c081890b591c3638687850859232e1c988ca96cb03c40074b63872604640aa4b6182ae06e40a94b5f8ebe1c6a466c6fd11992d7631785e6859f0c0417c8685059d2d660ff8b5896a315e45a84b5b86aa24fa5acc1ef01292d5e28f851296ab1a4412285e896a7027404f86c296a316342474b4f86aa1b2a5a6c6650ddd2d2e0e284169693077c09b4b4784b209544384b458db214425a1c661045621b25a0c0d701be1c4259fc54b0de12cf619a81e307f52cee32e86ee943328643774b398d5a1a9444846578cae0b3a59bc0eb01e6003a309c047098e184c2258468966b106c2ec4b33877e0fd2598c27907192cb659685e694ff196c53f4b2f81e214240148152946713245194b2d8066110a595c1e107f12ca64718b22964f15e42c68aa2964b0cb4524486f8df61b7c36e886e96471bec36e8574962b1a342a185e696270cdc5244afd839e0fda57dc3b510192bde3c6844c869b0d841a64aeb889a2b763c7879a956726ac0994a9789b2120a542c5030a0e00c42224a2b8a1212ac2834a09807a036c09c49f3872226f41c2838704f624620f4c66303d124be27584ed10d90b26164822491e304140808870915f0da41b5871090ef097414948638cea063a3e6c5d90daa13e2394c3a1018619461cf83a10ca205843a587a083a703740e989508ca7153c378464f8cde1bba2eac7e307ae1ff21efc4c903be236a16ac6530db5094e1b3887e80df20340378ae310261f64314862d0c0e207412983af160e17543118629103a094c1d786e907be0b4437786f1093a153c160c64d0cf5094e31486170c5a188c30382d504a6206416085d58dde204440b865909b21c0c36442c187721ff440888af102d094e408881b160e20644fd874f0fc6155c1dc87fd0c9a164c33d849b092e14044e585ad01a6037c40a81df034e0684515892f08a6146c03d80cf0f9a202a11dc3b90de101be037880c83d3170c0c7406f8fb2204c57182530c9e0fc43a7823b0de21f8c2ab88170582207403787fd07ae1752037c6f10ac2153c2ab86ef0e9e19d433281e901ae037c03745d586b223c420c887707310b0637885570ac2153c3a786ef124a197433787e30ffa0f5c3d083f1058108ee571874f04a6193c1d783b90ffa1f8c11d881d06b2105420c8a09073108ee3a787e307721ff41d78af304760e64405841308320d9c49e8b1b0ede) (q (ReplayFast.packedGroup 6 0x5b40b38593091e12442c681a7096a01fc03c86fb012a1c2c18186b718ba1e6432a83a31019317640683b10ff9316e011814b001e1b7c36e848f0b1a01f40d34c598846277c4ab4c57884a13e262acaf918a72bec40f4af9960e207a011c4f10a62047401141bf96ba1a34221803312e1008e57c8389070e053c13d827918a60fbc04781bf0045314e1f6809500a202a4629800e95f3051457c4c3d81ce30f2629c16b0339314608a88f2989f09ec1f5838c96a32d440d04c4d82962be60fc88b88e532be43944c4b8242145a446c00d1119012e23388f900952cbe08e8521165e003a3ffc6590d361ffc3614c4988361b3425c8462988f011c23448b78722310c13d88b6922711044894c45888209242f74c43840a07cc04a4c41823a23625a7c637169d2b7e0768ade919f09144674a1582a2055c08d8a14987f07e404a4c3d81da003a301c2790c05234613588d0987701440ab4c3980ba025261bc39304e60e2261ac64d1639241630289050bfd30c661888510c4220f2619c49908c530c6313861b107130be3168623107110f621e848e8d3b10f434e85f0911b09e44464c2d81f604da615c4390a0930a612285ec984f106c2354c25866e0fea611c691113927ae33385da805301fc17c89eb005e069a012c243054e00a40128504924718cc4914bbf8a0600c4283492396f2248c5df4c21816602dc155440d881a101c1c34c1f8a3e216a60ec4370a09306e19d83f89833132456547598a8e1bb2003c0070eb208da60bc66d181b159c3794c0b8e2e1ce40724023833a008c0324aa783022a9a600c55f17fb0f0c3784b8596821cb25b9c1150711295e2c283d50df526a60f1871e934309741bd48ef8cea24323fbc5210a251fd607d851a8f8b0ee437744a7865e2242238c36b01fe0de2179c36706e906460e08bbd012902d62388b9507a21b941618c07182a02d4092c8190c461fb205ac0b50d6e11c45b98b9507a21b941618c07182a064440c87ed101e199c609812505fe295c17940b588e22dcc5ca83d10dca0b0c6038c1503222f5424888190fda20744078697094e1e0c17f8169063a089c1d680b5052a068c58f89010a8e160c37688170cc2293a238c3d10586301c5ea84710f8a300c253c35b0d2e0bf2239c1c507f111c65ea83d10586301c2388473094e02d43fa823d18320bfc0b488ee8feb11c43f644a7858626a417e8697182d11ce2388bd503221ba41e886e50586301c60a83ad02d2306423982fd05f21a5c3fa447386b6305a238c47118022f541e882c3180e11cc17e447198022f541e882c3180e11c417f84738d2e2072238c31d07a21b941618c07182a089c40c881b1256202a1b2c61f046610ac5ff412596e62e5460382c30dca0f4409283650fae129c179c6a7025e0644113866713420f4437282c3180e3054239854705e50d9617c822506220d92179c1910d4e199c19b8b730dd204bc10f88130e0e0fe44fd81c5102e2e142df412587a21b941618c07025e06443538667066e04943eb8491094e0bcc17c8227043e17fc30289a108e20fe40e280b885e7025c179822504a2202c409866706f60cdc3fb8b390a9e1bb23fbc1ad07f11a9e1e886e50586301c60a88188287153c353412587a20b0c3e2812506b61b946038c1504f208941138b9503221ba41688179103220743f686670c3e1fda092c2c307a22e543728c07182a1e0c092864915b1049613c8125027f114c3024125827e2ff416183d10f8a04bc603800b001a04941f583a9012a06940fc80f6824b09e40068b31070a050c0924bfd85861b941e88bfc827f0b0c1e886e5027e2ff64f587d6827f0f440058c07025e00340d181a701ee0ea413c8b31027e0e125b9cb950fda2dcc1618c0707a21b9460a812f03221eec17c822705fa19641f882d1073a05e440c88130c3e1bb4377854f0ac20f143be8a7b0e312dce1e886e505861eec603878310392686409895f102123be25881a283231b8440f412f8dc2207c1e886e50586301c0c88783103a0f4437282c3180e30544778b950fda06443c1812f044a089c17e865914061b84168817910321fde3fb8707101e1bb419b83f90a8e1b0c0e284b90b5216ee2dd88168fef0e741f886ed0dde0f143be85390d4a2ffc24c871883231fdc0c84473903a09de40c81958cce1bb2097c19111de2e5460387ed0dc20f4437282c3182a094410f827704f20be417f831d0f7602d432c8c0b037e025440f88191016203c31183f906f60a4c09786ed0fb2151c07789a0832323bc5ca8c070fda1b841e886e505861f5c1d6849102d2064410f827705f20bfc04a87bb06b6196404b881f101e20743768ab9035e14e459c41918dc2207c16188ef044a089c1e883ad0dca1f5c5ca8c070fda13c460a88190c4611cc17e87830fa6196440e80ef03221f640ca880f066e29245b986c288e705a42c483d1063a0d6c23981a701de30345c28bfc88e706442ff85070a1611cc3244b9584da269a477c2c30dca0f445ca87d7075a01fc0b488ef18321fb23fac2270fe9306647489a891df206c37287d7128e20641e88b950dca1f5c03f82c3075a05a42e0861711de0d6c4e8c6a9103923be17e82f90cb2089c2ed419585860f441d681690ede274416183d1075a05a437287d700fe1dbc20a82fd05f21e0c47784ad043e06541c6851d0379) (ReplayFast.packedGroup 6 0x130630b850f14dd0ea60748b64825f04bc407414b87820fda0a4ca330d6a1e643e884c10e3d04be54a87ed0752052c0a48023025d32264d58376825f202c644812e850b0a142d4412f825232a43f1881f1036329c0928cc500fa2bec65f812f0b32003c0df85130a2e0044408844901f626541bd837706d62d1a653c81f01de244c2838547194e1bc457d8cbf025e003a1d4c14b0292234c1d44ca98a1e32a2662cc690de1330e224899493f318744fc4cc189ca13a40874cad87ba294a653c07d0de132861ee87fc947b1a0c51e414b8296203a3b9c5990612029404686bf0ee60d020a5c14b1912052c62bc1790751052e0a587e28f8f164c44f84290d5231b435787c703c60cbc1fc4c55889217e223fc447006611fa49bc233195916a636b836906d627dc2ee864d17590eae5d88cab0e5a0ddc45786d918ad052e0a58a9485130c341ba414b8fda052c65985a9102604a42868ca902920a246178811103e0eac40c45a9825214346548813154a14340948937102218b42d449379076329a0a5c14b0fd9212639e810e8297052c1d783dd18aa0fd20a5ccb30a1a05240948ca902960a2640d81bf88a606fc07d88c8837f0dec12886048297204c65981bf185e04a42868ca710222064211884902960a241288936837f04a42868ca9037e2a96552881a94eb015c65041bf8a1a204431681bf194e163434c86fb0dc21c2c406862f0fff29d417941bf8a1a18b465381bf0ffd1f1e486889f085219f63e3867c997f039c4114cbd82fa13e20a4c149102d32ee19a81d707f12a3619483bd07e905260a4880e9353073c4d4414982922a340a483a89967008c4054149902e05340a44c9b805a11120a4c149102d25ae44f8cb2829305243f64823822e23ca1d5c5571091052640783ab0292204a144c46708c60a242d583f8829305243f9c62d102116a62e78c871022207c168855713f62ec42c985990c9a208c33d881d09761074317896b08c5052e1bd80fb161616a20a4c7f31936052c0a44c9b82f204a46438811103e0b442ab89fb1762212432c85930b32193440c8823103a19ec3178971092232ec2f3482395e62ce20a4c81100461fcc40585f302f204a40a4881910461ff44248547193625ac2d44c9b9032192434a89030d8e239449f8227104921262118c5912ae13e4115823309d209f638b873901c505263f980230ffe18bc5ae868d037e17a425186e10292090413e47ff8e16207426187ff19351fce0118cbd08b6149c2cb87f3109132f641d8023101614c42868129194d32ee1248442994f329c40d4cab976206d4396871b19561cfc000810e99730ca45994cb78852272c652c49d0bc10d4e0b7835293af028c4eb450f84ba185c4d0885f0a1d29be12e887f13420da41b581b50d66043c39e8741194a1c42411c423046229bc0f48c590bba15542a4882310bd32d653284629967108c2f08c590bba12742a485c30b8a217c3cd830d0ebe099a658c37506ee042c5a34caf84a21802656c42b0bb916a6211846308ce16a42d283f905163162655c711115e13a41bb80bd09f520962cc85930846177462c85c30aaa169c3d883f9163e0cd4396482384b21e623f9c1291046149c41287f31953185c653482390461fbc41d8ca784ba21fc4d0836b0d661664087873d0e8222bc652c731066a2b1a651cba900661422650c43b15bf092456f48a7914e2d925bcc63316f2232a64fc061086e18fc23f4c958c82325264ec115001d326e59386fa99331b8462e4c9787a61ff264ac4dd0901324e1e0888499230abc1124c8f81de1f8a632c16918c9008e011881687670ecc406460f8b82183a646c4370c7611e2645c9970fcd3226516881e990f207c03e8b068047165c40a80231389321636684b90b59320e27680bd0a21320610885f898ff08f447482a298fb0ecc3f14c7b80aa07b41a2824318f309bc1514c7787ee0fd4050832113ad31d6073800e83db015407681f9029e07b404a4c738a4220520fcc05b03f2053a61fc1ed187d31c6473809498df235c1c14c6d8d661abc5274c6b8d5e2992634c5a707ed2f4e348835b06010c5618a8bd298cf0fd41fb833513ad31960f6819c8047205c0118c63823a2a52011c023102d2d465318b5098c3026c4eb4c5f88961f92011c0231529316e359889098ab0ca43fe40238046149c22b851a989b1a6c2f749a78ffa0ef43f143538af20682011c023102d06461c98273077a0ecc3fe880d134e0e240c8811506a6003a011cc4d00453146628881c989b313454a4c518c362062626c39304e624c2011c023101d2fa60a28c4c8047008c40b4b5187ee2b260e481d70e351e4e3c987608047008c1d5c5271529008e01183ab151b207c3f18a2d8abe20261e086f08757008c1d4c6e1101a2b243f143a38e360c8c1fc40238046204c0a6c5211529008e011814b075e2be20a5c3dd07aa05263f68a2d101900a60b5800e804713c4298811d0046052407380ed1706003a011c023029605341d18c55005202d403e8b0707ea20243fd407d903e0efc3fe402995f213c46288531023a1fb437186e51022003c40f848f0c5a0efc03e87fd034e067425583a9075600d41c68029044e094454643a38046052c2788531023a1b841d18b31001a1b7436f8be916a10e8e3708023029613c4298811d0be6316c36e80d102b2)))) (q (q (ReplayFast.packedGroup 6 0x2242501c1dd18351a9e3ec8a0318a61a9a501c1d319260f5435383af0fc6319c3fe46a797a61bba172c6ad0f6504c640f881d0fda1a9c4e8813080530f44014413187e21c1c57983370c52074c55c83f5038a072c0ee86a50d5a299c33386eb0d72224417289e109ce2a6c3c4873509f204c42348ae68d4f1fb40e983371406173c64983d507ea0fe41d783b5038a1f6440687fd0fc61a9c62c4cc98f621d72501c33707e21c1c0e98a03192620643ec87e30cce07f4533c6ed0d86151c5334cc7876a2dda662c5610ce61bb265ec5d901ae037c5864cb38bb223ec2e2885f0f6232ae3ae8266994b1b9403f848e851b072c1464c898846257c23585d916de00fc392c5c501ae001a026c04d0e4a132a643c5810d3e1bea1eec58507ba1bea05cc571091d014602880b898d30ebc1e08afb0fc6319e05a81fd18b330f44ff802885cb072c172426995b609a25e9c6bb07e92ec61cf821704cd2e2e43281a2805302d40d381a100f600a2554c049052527fe2b985830fad01ae53183f7035e319a010c06b046a00fc01048a18c820d34450826f0549047e08f816701a12286320834d17160252441c4e506221a942cd842908562adc1b7815d07410c462ec8b6f0dae1b5465e83a082371904030852f05520ab4188834d1106046c0aa469b80b6055a044c08903cd14fe2b1842909f1110e32088a087ab0efc32741658a7e13a40b241d383a6205a146c1dd0e59074e1f88011051a1f640e981e115520f5406b80df0d36001c2798213042a1b6a0e9c3f100221f640f08443103e0a34113828303a61f8c4ff83f915520c7460987fd0d2a24fc47243d587aa2aa60f0887905ae0fe21eac1e10b260fe409c89010d3615541ea859912b9110e1f880110aae1f640f08aa917621a6a016c02d08852ec62ab81e10dda2cac1d585ad0c9a0c8c24b8a4e851b0fc4278828c91a7037c4694b65857e1e0a593c24917a529ae34886d2851b0a340088a6a95bf0124316829495530efc43c4a6b8fb2207c0f08557160e27ec1df8a6b05061a6a535c7d903c2164c3f685ad092e2ae41d58c0918da30d2232c46508d61854228495d8612219a412c63b0d991bd612b8b40851b205c37a81e10b260a3440e882307ab0fe419d85a8851b205c37a828d03c21adc1ea87e301ba1f1e2ac88a50272005c3d443d5902e1bd414687ed03c220943f688110c82205c37483f707aa20643e3881b0b2e283440a4825902e07841fb83f9104a0f5440c84230c4217744ac85c50b86037c06b8a6a87ab0f5464c4825863a1adc40b85ad12d612e440c865f0c7a1b32146c6f5102e07840e987e313fe257406989510272204455c881d102e1ba4595828d11ca20944d6881893ff0ebc4bd8ca083a7078406e855903a62abc2cb81330a0228fc2cc85ad10220e8c40a80fb09261e243c7873f11ea27fc226811114ba206a412c8250f8e20442cb881b17ae20524aec7e3102e1bd40f08011050625742a38aa907f20a0c374831d06521ff434a86e10dba2394571807f034a21ec0db80910419257614181e1147e2574554cc1307f1257635b81e10b2e16b425c85990b261ba41fb8b2b07560c74194832307461ff4398872d0e7e1a543a4877d02c20f1c366895d02220d9c554495d8c0e07844ae813716820124338889510211bd600887d880d31bd40344a6f8c9a1e623d4c5010b5a04e404f8abd08c2133402787258e4a1ea2253cb4d094d234e01e81388d171a2c16382fa90eb10a428048238aaa12fc2d645a98b322ce2159c499194904be09789b08473011c5a3412f8f1a113a008c011102d043e11e826d054d00d619883f48023004440740238e3a1e7a008ca950046043c159814d025e207c4058cc5103e28b43f180ef05060efc57d807d104602d4007801100aa090c03d8913006a206420d8439102218842c98c890dae0da41b585a911fa08e42ec42b3821e0acc53788d310ea1f8a469c10f0566234a537c8d30fc629a637083b285670534087c813056604bc011880f0ee62a54087880a8ee7324c40f410f990e04a440f87e30aae2c1c0878afb0db20dac65f80b509f2003c3b9841b00aa2b7c40c496b8c423162087c597021d0ace65982b30b2e25ac1b38ca892d7322440a410f875616641ba810f06ed1dce36c836909f613e4215827c8757078c1fc80a50b590ace409880f152a0acc168812f05060eac3f181db0ab21a6e1fc87730b590eae29388110a1a32cc159812f050604a41ea8819084625ac654862108460bcc2cc8211061a23f41d58a6514d211ac480871e87ab0f7434d8245164e0f52159ca951966149c09782b30a1a0a0c0948a6f0ffa204440c842312d608b411a8b6509d202f427e4a6f86ee164c36b87fd102220642d486210846176416f82d907e916a640888190c4216a2159c2b30ffa29bc3f142b38a1a04bc0948cc705662ec42a38cab075e31a2655c3d5194f1b7c3434bb1836a2ec408783750db20da41b584f909f600745b24bb183c62ec41fc832f1001043e08784fb194e3302087c0bd021e329e3a0830d0e610ace28681291022329c3fe836707620fd41cf83f706420acc2d38caa998f283c654c6e11019329e123823f101a32fc0074b658e2e1c443a0810f0116021c56843d58bd21bec31e870a86a70f541a9496b8c4225aa537c1db077a0fda097c12f102d) (q (ReplayFast.packedGroup 6 0x188c65d812b14c60fdc0e48731011a1cb43dc87cf0d6a12142e185a1126e0a2a0c8c131049e202c0c8881e8113188c21188fd098202244e58cb7093a12542ec846b050e217a0c8c5a30c4601ac2608cb9032220446628c690a5e168c3f0880503fa06fc4f888030ae6160c044864b091d0646662842311fa0c84095808903210c862a78b00811304ac2cd859f0e322c743cc875101120fe2127c1311926209c260824f050a20fc26c86231926215c142883f0c6a32ec0958a0d109a13942cf8aa707460fe43c7831d0646113c366808d136219643e7810b159e1ad438a842b11f90a1665d812b0846325c191862311fa1ad43e8871f036a16741bb828506f5093e64988270982215c65d81310b46298c1fb824f038a072441f872d0a5e13640df85b7109a151c4ba80e1051722bc658424f87ea324c41384c105150646528808b0f3102e640c87d90d4e004466586fd0b4602e43f181fd0b0a238465688110ffa1884211811b075e317437d8bf10cb21a4c247835316dd046e1fb81af18ed02e605c87ed07260644408852f09b21904030811b119a200454b884f0066093a0c8c7ed0dfa108c64b831d06420fdc1d983bd0322294c3fe881b0b0215c453683d3091d0c8609585a303ae07244c8895d009707240eb84230c420d041908ac90e6a1c8c231804b1806038455e40b98dfa188c05c87e30b0a238465688110ffa108c11889430bc2203432c8a56817302e45348a3c81732a343fe86950dfa168c4088423192e1dc414583af0766321c05c86fa85170c8c2118cbb0c4604ac1fb8b5103921e3c4c8845108c6119c601828b092e31324c8c4231322060c4e54771850617cc3228770992f0fd41fc8181030a140251ec4d90a5e1bf43eec3f7038a16f23b9ca3d0d9d1dc618e89630cb21b2a1a0c96305b229b20f3c3f507ee0c2405081af06821dc40f346a78ee61f6400885a3103e1f74095806b0d4d238637e88e081731b8c05c4a538ffa325c5294ccb825620723eecc6900f900461f8801103a61f72657c8c7103d29463d88a5099572e6440f43d3844e0f4a64dc503192b10cc2474c898fc6319e1e887fc98b310f425b81970a1530ee41a812b1079184636e86df0c2130d637786f1093a14e461a4c2b8a96306a613c6ef0de22d3424e8568983719e433287a0820b04dc1fc810506460cd46014c11933a142a601c72b0f46133a5f3c25106f52ec634785e697531b9421e4a17820e285a5a2c9ab141d2aae4ce8504942f2d144c149f98bae119a4f4c4d50d2e2aaa467c42708cd232e0838caf06f522b632088cc911718fc462484f8c820d3446e480183ea2d8a3efc0f118551afe22086be8f7b0cd455c46bf81e2141235ec62f12e2179c30184438066003a08dc52f00c2110c1c988cb023611621eec69507b9194637186e50c2310f42814239808208e2239c69317cd0cc60788c3a864f018402a8ba885cb1274328428d8ce6176209fc84d023a1f7a095c611064e1ba418881290d6e13c440681d30d52168c40d86ad1406259c3f182e50b0a11cc09f81cb02560a3438f8a0f16821ef440582731116206411784e5142d04fe27886b7062204a419386e90c22074c40689670fc61614239828305ca037c354881b07f20fdc19886bb0d7e1af462e884f10323224408813f10162004179881504a222b209fc273027e2412239cc1308e62b8a172c3111406074c2d183270dd20b92400c10713060dec1b488af0d5a32aa193c6b702610c4635b861103a60c443ec8327101a0bcc5078c0304a203ec4f48904864f1fb419381d30b460cdc30883110d5218a435683f9035e275c63086c3052a2b6c1138659101a206c1b38a0f1002206457285ef184e2042400c5d310021b6c39e8cc0864f18441d9832691070d9c5d882f286230c44405433b903622b4408432786220fd41fb81c90fb21adc0988331064e0cec0e98c1110161ff4354881b109e206435f85a30d52206c441859b102a1cd429281bf13f22042441c71f0f7a2ce42d085630852272a427c633119d0c463ec8311105f1adc3d7cc030cff09cc1c9893112090d4e06983528623184460883f90fda20344a186290d6e04c40e983110c22203460883710dd2168c35486ad035e1a944eb8c610d860a5456d82690eba1ebc400867f0dba1b7c248848e900308cc2e98b210e21184635b8c1a86231f6442786b70262306c1d983f107ea0c7419883110c0e1844313882f119e2002188c6b70766203460186bb04e6222c40c888308460c42441c811110622b440a484f8d6e306c1d9884e894f0c84253402181b60082626c62111751a2e31c868a97f3090462644a7877e129a4c7c6a517f10086213802080df0a0c037468b8a4e263a1e9c3d30d15310602f8c94921f147c4874c3187223102614c6331851308e3178c2297b308145ec499d895e326a427cc1107e920be1c98607109e26746184801863a0e4c417899d100113fe36a84fe98371b840984bd38246025255cc1d707f50b9654f82e4942f139c2d04869915e0dda098c81f02622072353c1d30b461a9c1fa8309142d1a9e378854f0ac20fd41fb859f0612129c434413182621a9c1ea8af30d4a1ab45018a6701ae037c60189e1102a2ae4128827310160dec1ba836913152ae614188ad111630c440888190846199c4af85d90b8a001a533ca9f1536) (ReplayFast.packedGroup 6 0x113c3c9826694a7243400f85d8948f28cc51ec1df0b59004603e801094770eec3774a37872a0f3c437841306ba22fa517c061023a26e445e8c42944f026c2344a2389920ce436148c1847e23020a2cc43028a22f250cc52d193d27fe0308395055926e629389b893f310642098357117d27c6209841906c622fa4f4c39510dd264626e86410da1263602a8b9a890b09ac242497f8a42141a4aec3c10f7125162a586ec925f0cb44a241498d6a1f442c9859902921e642ad85ad03be1c7a327c3b90c9d14ee08181c702650c3e1dd86f085d70c1c39a42e581ba04e409988a514f20b94230809f0206005c249842f0f0a1cac358870e832b15940ca42e58ab225fa034c6e900d10b2e175830f059506ae20c841307d226ea0bdc3b506ce0ddc1d081ab07ee1bbc37880c30a7605ec17248f386ce188c1798255141e2c6c1d380ff0caa0ae4517876b0ece2b8404687c906721ad21f1c1b506ed0f461e883e3034523863788c2b0ddd1876333861d0bb1233616d82df15bd22b60ef80430b5a029414a48a7980a17ba43ac0610a420e4c08e88c3114e054a3e5c3db0f950c9619283390e61045e08b851890df10642088205117d13b61d0839f02b6057451344eb89da13ac4978bad0519006600c80bd0e291ee660b87b890cb2cec5b48c171122286455c4857903e0eec3f1485586720a4a428c0451691213e06f8a22904f186455448258dc62ea2402c339064a2242401c6610dd920063c487a68fdf0ed43f0c3f50dde1aec61a42c18dde1bc424e82c08fbb0d9c1ba839f04a232423e7c1b307411f2e37f8b888f732da41fa83f7039228621f1c3d116b20afc1f147b38c362ffa3bfc30b073d0a1e19682868ee709ac63f43058c7a29aa05fc0bf0db50b4e377839f03560fd418282d310cd1dc622586150bf1108601f842108d51d4625e84c716711c8e24c85d885170a2c40846f3808a029a353c641048a10dc4f24601887a17ba260c43d1761121611f82a488fb15542a484f703210f7622889f887a7255c40c43c781ba2df21dec51b08de115a1d1c68714761a0c4284353931a195410e405f80be11f2194c22b0e210bc627384fa850f187c118828e8433155443a41d38ac219e437941cb84320de2082c6730de501f603e83f507ee02840e581050de21bbc2a78561061228da082c105103d00a601487fc83232c342ee410580fa074c2d1812b0dd21b84082880d15160fd41fb819101420c243d98b0f170904163708967101902261908b0d0bba2d0c2ec407d80fa0ecc37081be80fb074c09581050dc202240e981310fda01f43f18329075e02d41aa86e30dca123c2c189e9148e01fc01982fd001e0afc0b5886505e102260e9812b011204166298c5d05a20642044c6e1103e01f4044813105060ebc0e987e3016a04144088287049a00bc03d89ff005206940f8886502de0d6c5b24287850e0ca6342869706310a1e05a81d30652206c14380d3077a003c03d830106920d6c4328bee8653136431a86e30d9a0d241ad886502d20bc64ff8ca503450a1e35986af074504160448819198a0a0c09281d30b4604ac2118049064211ac47e87b10f4a1edc267808703ba04142d0408989e202240988c5300fa06fc143806b0fda09141944287811204c403e8c53075e074c14387e3016a0bc4194881106a618bc40d86b30d5e0e8c06983bd001e01ec593816903e206721dec9ff180e2eba1d1c1d30b462b3454f873114ce1ee42b0897515050d4e024862d0d22279420d846b08ce12e422486cd063a0a4c12885f70683180440d43298c76279421a8bd485e3022403e8c530fc602d40988691075e074c1138249001e05ac4ff82f1065220440248adf07e604e409b80d301f623ca194c4d910490bc6178834917150a1e044881e83cf26b45ea408983a604ac40e83af011101ae1d787ed00fa18f4348824506aa0c044f2802d895e00b2008c12b103a012c035868d00221bf41fa831d0d9e1354472411b965a17a2035c81f192601ac08d81e680d700442d1806a83cf00442d1812b1926079a08dc0110b46324c08d428580b62702044c68d0dfa21ba025c813103204ac00886a70096022405c8191903a1bf43f183dd0ff902e61688c988113012c05c80890022168c0c8812b03cd064602580110b46046a025c6a701720224095801100960ebc1de83b3103a1bf43f687fd14a6321c2a38571091e064440884d9115906463108423192e0c7427c850107a62722025c0b9011204ac0c88ccb0d4e02e404487d90022168c143804b10221904142428b9036114c40a428589b21bf414242878dfa168c02587ef0a5e13643ee428587ea0c74368404b8256108c64b83f71322012a127c2d100f9075e1aa87fc837f0f0440f419187ea0fdc0eb81c912b9022600885a3037e1f640c8880b049e1ba4095808905162072044c62300d6093c14384c10256108c04488fd05090a1e12c893d06462c7c1ba8ac7078e08ac1b5877e850b1ad43e587c90fa21e3c3bc8451078e23e450781b50e3d093e311823106520a3c1fc829504b206bc63041bf80221f640c8880b09820a14546812b0b46093c1458287037d0a2e37e88110a5e13642de85b5038a15c41fc831d0ee506fe42a8c3b109614bc0df42878c4632ec09584e50b3e2a9c1fc8323011a1cb43e786b50b8624dc45786da849f))) (q (q (ReplayFast.packedGroup 6 0x8241ec8064877b1b7c36e848f0d0e17bc21a881101ea204c2f484ab0946106c370880d0aea274437f863d0f961fb43f1825310160ef440a88990b2e03743ec85fb841216ea1dec3bd0bcb03ec08e87d901ba24e2166c3db177606940d3893b081901961c885e50232047408a800f0b7614c40ab85fb00ca089404882cc8bf709e41c086470f2e105a2f2c391071205445bf894b0a6216ea2c3c9310bf6252a2bac80f01ea1b7c36e86e103b61a342f4881300220ebc1d98c5d17121f8c363893f091d076e665881281eb1b7c36e843d1526333c3f68ca50bca23942c381db0df61b7436f843d19aa142c06980f50aea2a64308800f166e03a43f189530fb1184636e86df087a23942c38575194a17940ed86fb0dfe20742788c9f0c22089c07a845b17f2087c3fe832d14921f64290869988aa18122bac80f11ca161c36e86df087a142c66a86e1101a250c3fe8bf9001e2cdc07487e312ce1f620edc8e5194a179437083af0dee15d4407880d12862ddc1fb83f51942207418e87e30d9e076c26a45758dba1b7c21e88e50b0e142c3088cd5199e0f6c1ec86990496053461440f58dba1b7c21e8cad194e204436e86df087a17bc66a84f10c6218ec2ba8cd3001a123c2c386110a1614b423b80f5140a334266ac6df0dba00bc24785870a15334e36f86dd0aea18ec318843d0bde333c27888e50b0e184423b84b704960bd4668c6fb193e1c2a652c6dd0dbe10f46524ccf8dba1b7c21e8cb7194933360bc80f495272a4c2f74cb78c7a32c64e886328d3315f434c852b0c211a6636e86df087a15f454c850b091e30a434c85ef0df600bc1ec824a995b1b7c652c6dd1526179a64fc6df0dba123c40985870df62e6e37f89d0970b2e6c5c24c998dae0dcc2fc4c9789b611ea649c52512c111e6229852308f132461048150990f08240aa4c7f8c6222725abc45316ad31a62c086fa98b313643694c3b8f2e1b4261ac52f041216fa1a9c00506a50b4e1da82d289db0edc27642e583aa0b92502c58918b1186630c8a04898312242604141872a05025cdc391173515d62948574945f190461a469b872a1a6a08bc527022d27561c88a2e83570e3c0d548178a5230ea3efc63d13a91c2629687de8b47168c38445318b4614c229ac5a30a6908362d1820c8b23168c2c8458f8b46163a385c5a30e1513862d184e08b7b16f440b45b78b6e205a2dcc5b9102d16d62da88168b7f16fc40b4207840e205a105c20b102d07c60f8881683eb07d440b41f783ee205a2b9c573102d15c62b888168adf15bc40b42098412205a28ec51d102d16ce2d988168a4b149440b45238a46205a297c52f102d16be2d788168b6316c440b44df89be205a26dc4db102d136626c881689ab135440b457b8af6205a2c1c583102d16062c0881689a3134440b457f8afe205a0fec1fd102d080610088168b0b161440b47038e06205a295c52b102d15f62be88168dfb1bf440b42038406205a294c529102d318634c8a76989f0f3c37f835f13d131361af841498771b7436f8574986f114c1a045f3848a17ca574c62d15d130d61af87ba985712ec2ad85ac8de7131437949298de2152c2ad8afd094d21be1e5886e88bf227c494845f14b930a6006800b01e9308e2248340982f0ed41fa4c07884611aa5f8c2570f1a0b8a0a0cc4304de050445e4b8d8c822e32163c2c70d120bfa400c493085a20042654bef86ce1b6a34dc2050d352f5e31c8a0c83a70d9c1dc874f141e1bbc32981d30e51269610289f2933709cc1c789a5137a25da3ddc39513350f463dd876f05da05a41e84b9b973607cc3cb411788a6045a5e6c63706812f1e28f88c88aeb15d464d4bc186be1b3a5dac6370dfe0d7c34186ca89db2c3c2764bb1937a27025d7cc4302a92ab61798a0f04ce03fc5564ba990ea115c5b54b9b970a10441f38c42972b0f3c4f44b8b937a105a5c2c391082610641b189bc97070e54202838b13752de60838a0e96cb040409a486f93f221bc0f9876e96bb0a4416b829289db0edc276494b823a146a02fc64109ba017a40dc63704e60d022f9c94b10350ef62f983bc8fff1ffc40d48cb9196206a35ec6bd10352d665da881a8cff19fc40d497792ee206a5a8cbcd1035043e087881a969f2de440d490f921e206a5a4cc4f10352d0e5c1881a911b223440d4b31969e206a45bc8b710352cb6614881a8c07180c40d468b8d16206a580cc3710352416482881a862b17cc18a4af59846206a491c92310352b965e3881a91eb23d440d4ad9972a206a55ecbc1103524d649a881a941b283440d4ab99662206a554cbd7103525c64b8881a954f2d7440d49f393e6206a53bca7710352a7e572881a952f2bd440d4a8b95b2206a530ca61103520ee2f9883a8bd717ac40d491f923e206a496c92d10352326464881a84f709ec40d427184e2206a2fdc5fb103509b6136881a84f309e440d445388a6206a139c273103518de31b881a8c6718cc40d46398c72206a322c5f30c8918c6318881a8c6b18d440d48818be6220213fc5f304fd0a062f982808c0b181440d45ff8bfe206a2fec5fd103511662f984588c8717cc32144578be6115a317c62f1035191e2f9864694d71a043644a698a9e0bc2271c183026d12a625484e294cf1df41e24a57851e02741484a0580922812175c04915be24a417582908f27) (ReplayFast.packedGroup 6 0x211a60fc6a9108921663548858982f2984297864293d727ac40f4bf987260a8c0a0805b17152fa612384410bdd286624d849708c521d60308875143211643c34bdb80fa13c4032804a978b136c2df4b9b84da30da5c4c3a90a112dfe29484d90b7d2dde3818c4c969f18f43f549e78a5e279a403c69b117d0f463f5880707a220b2592c39516170d7c207434b8696310a571c40f06be1c1248bc547122d1fe6319862f0ff12a9e40687d90fda203c627881c95270184296815694c31c0c104841690ef0cd443b4949871e2a640d5894903ee26ec2084a57871e0d7c52b87030821295e381894894930e740374079826601e409a4a458e06225a514c38f04e62f2239bc0bd02221cf439b80e490d322bc434837501fe095438844ff81c210ac27f893693b71c54586822b06d2276a4f6c233148921560218854937f26f44df89ec8d8f1c0c3634a05961a17624fcc61b0cce2dba241c64109b2120a4bec621084617645f985e111f61b542e2801b01b213e438e85510ac61e824b9c2730bfd259627c850109ce13a407089c9045a21b208fc11501ce07e408f809492970a3c400c2510bfd00ee19c803b05291e1e5808115169d0806100809489931bc44cb854709be16ea25fca710b59008e01186da894b16e425285bc88bb08d421385dc83d70cb4118861b0cd60ec435686c3052a178426184bf0992005c216878715a102c62e080970c3619ac48685d90d86089c11a880108ba116c52d864304a202c20c6c1eb031925264de820b035511860ae815f10d90ec630d866b04620cb414a85e10d862d4c00b8461100100d61d88034928711542fe493f86aa25220ddc3bb16d102ae18082fb015606ea478c4530c91229629185b48f9f0f044b247cb86b61b3a3cec1f7041602522b6c79d0ad91d4626c84808def137c2de46c789be16c45c546bd8896311a169cc1707ee028416946878c823162308c3cb13f2104410588be8b0f15c42bac581091d150e21b846f135a245424744ed823a0e44104815500ba26f44aa44ab8e0607dc61d446f8ade216a13fc437183e245413f440d84160d8c20a431f93a610b215bc787085909fe2bd824b8ade123a07ac66f0dd901e604d8a9080cb019407a86e100d209fc03c8241049509fe034806501ea1b84124824b901e31740edc011102501e6034880f0dba1b7c247800f0dc203d4032807904fe0a0c406881303b6092c008807d135a0ebc63e87d908ae163403f8c3d034e094c0fe880b0b2e1b1a03cc81300f21fb213fc6dd0dbe123c07a86e1101a204c0ed801100fa18bc55383af07661f8c3ec84af0956150c61e86fd034e1ffc2cb880b102a2fa44e340798022091462e40698dbe1b742478ca7063e0ef4034857505060194370880d04a6202c03c8c6307220e245ed83e704fd01e6653831f077a03d403488130aea1f6403c87e30ab225bc06e81d5114a25d440881330836205407d846f0bcd01e65cd8bba80d30c7c2ba828301ea329c36f86e10dd2161c4728491077a29dc40882b70fc616345dd80790fb201a402481c5185a103203cc9f303f601e430881a6856f1b8440680f510261664653855912de164c3ec839113e6025c10284ed01b2038434382b70db20db427c871108361cb455386ad10391a1e5b383b709861ff440e86ff14f90ade3bf872d11221c4415b839e89db15644528975083613b440a4611811e07fc57181a301ce05da2c3c6df0dba123c18f8575194e1b8424883bd14ee203440588110c5a1ffc50785990b2e18bc07d88150b26207428d8cc3167113b62c385e6863f1b7436f848f063e31844d689d0863f0c7c2ba427f843e09fa18fc06505060f64408862d01ea204c1ed87e30ffa1b844068611044e28a435e831f0d0e202c129862f154e17f4276841b089223e2343c06505060f6411386e1101a03d440987fd07b61f8c408862d1452184418f86f70fb21af465383910d0e094452b84ec8def037455784ec863f019411386e1101a03d4409881114521af436b836706da0dbc40587110e7a1bdc3ec804901ba2abc56f8139026a0c7c0e388f102211bde40880f51026329c03283910d0e094410f84430bce2a9c5bf87710d8f252c40a468790220e2449880fb08aa1a1c40a46bd902218b440e8b25065a1f6414a828f008e09444e884ed06ce18144058455072224c2346c4d50b7d15d62ba87ec8d0f26dc35e461180120034125457591ca15d46538611086a2f12308c6f70c220194123823f001e0f641d784910dc220343fe881d1022189c346880b19621a1a346c38f13a21792343c81d06ce1f3c4e883a10a7a2ce43a8833314c11846653863d06be25f42f345e596a209cc4b484548aeb1fb465b8ca7077a179c20d84ab086a1bec40886ff103a189c2618463089227442fe443f937a2f6a1deca9918d10b3610589bc80cb03d436f86dd091e1a1c2f78435102217a4303843f083625cc370880d0aea0ef43178633103a1fb4032880b05e60944302844908aa118c2338b450986012430840659022204c30387ed08361b7c36e848f00ca20541668a9917761f8c2f28b0b08ce00dc02487d90722149464346118a4a1f62166c6ad0b32130c231846b008e1cd2032c8130dbe1b7424784ab08361b8444c80d300ca0b343f1406581a61b7c36e848f0956128c40986e10b2e037454c87d90df6)) (q (ReplayFast.packedGroup 6 0x2072042c02b00be0e4c1048157005e32740a0405f80a60e4c0428b7300bd02160a2805307260a144dd82ab02b613c4015867f001608f411f818d145e14c460b86c70e06295c4de89b5106e02140cd85ba831b00ac11f805307260a144dd82ab0cfe190c425852e828f137c321405f801e014c0ad867f0056089c1c98247005e090c40a8819027e1ff407d8119136e26ec40882ab0c82182440e405382b613c401582270cfe0e4c137826b052e014c08a8119023a0e04221809508b2051c02f800f048e090c40e88190c121ff20a3c02b04de014c13581150f7e216202fc05f14c1014e1378c4302b60e4c09f8155028e063402981aa80bf017c298405384d630f41f0867f101a1aa440e80530dfe215c57c418d828e26f41c9826f18860554015813f005e0a5c135815b09e219fc1ff800f0d522074029899108ae2ecc2984147805609bc6218393052e103c1d7841702b619fc0c686c514c22a640a38810831b2c1c354881f0dfe20720adc18d10260a6c015867f07262ea40cb815b005e04fc07d811913760aac1288815186e204214dc02b0726087c5b688dc850b0fa41c5415b82b6003a0cbc67f175211640ad88b518860e4c296891116c6003c4dd88dc831b063432087ae82830e4c0a0418d9026065c33f845716d620540ad83930b2e14ac0c680ef050a003a14cc20914c21c0c37b89bc850b0824015829d0cfe0e4c11e823f0c86298438189bd09be27bc2df41978cfe115c5b5802b072600bc54a818d841214ac0ab415b822a03a409f4141917a2eba09fc393117a310c0a74053937a0d7401588bd18860e4c029814f005e295c38186c7136a0bd40cb884080a700ac1c9829900b626f41c1402b805619fc029813f13aa0a1209fc15b1029014e33f802b02b60f5c33f814108b6115c28d402b872619fc09f840504d6050414d8155029e0d7c5c68457031a0e4c029813f035610141358141053605540a7815b06be105c4de83af0a4a1b1c61e89b50fce00ac41b84c9010a0f64426418d8752146c298415b831a20bc1c9813f0282165c362838707c2171c416815b1079171e0c6829b0726014c09f81ab0cfe10140a0814f02aa165c362838707fa26f412883af0d8e26d401585c7106e260404287e507b2132441f45c785360e4c029813f035605041c383fd055a18f40c688430fd1063609f8393080a050414d814f04d609bc460415b880a094433f813f02820e4c14d8981105e014c0d5838707fa0ab40ad8b4f0fd1056e33f840504a20e4c0a0813f0536014c0d5814f0b2e0e1c37c80d3137a025c1d783f102521dc436b85c90b8e0e7c1d0815f02b61dfc396872b11221d9c3a68563031a0ae2421c29b0726014c09f81ab0282053c0aa8597070e0ff415689bd075e1b1c31e84c9136a214c0158a7d1083021441bc4b314b11fae40e863d10311be6417829b0726014c09f81ab0cfe10140a081550b2e1b14295838707fa0ab41288835108a18f44c088428537101409f80530726016c14d8b8a8d8b0184297815482831014137805302811016029813f03560e4c5fc89bb07fa0e2a0a0c1190702249c04a413f86960502039c393082e2d8c4dd40538cfe01cc3f5826f10b209441c98053080a03ec08c813d13760ab4303813f08962c5a09fc7eb04de10140398859022a09ac00780f100e61fac1378859080a04f41c9811913760ab43038c43012a045433f80530a1a11641358251027e20d40078b8d0df104fe08a80fb01a604a458b859712ea2a642a385b709b6003c09f80ed1135101603987eb04de310c1c9815500c220443f5826f18860e4c03981550536016c4de840f00a619fc42c826b080a165c38181470d520ea4422405380a601cc3f5826f10b2310c135867f07261b140aa8b63022a047404a8459106e003c62086f9806211ec42584da8d8b0e4c030805b137e20da029c0730fd609bc621839300a6055402d89bf1029014e33f845b00e61fac1378859188609ac12883930252045408c811d070204f44dd8095001e30f420782ad01e200c401587e7075e210402986c50c86221409f86f90bdd216662183930d3624640a847eb87262e0c151840b80b62ec2202c597153101ce0a2867f072601cc20585250e0614ac54c8405081e26f402d82a304d60e040a780d310b20f5c61e8c1f16fa1aa43f5489b96fa317a205c1450726102c44d89bb06ba2e0c08c89bf04d60a6c0a783a90a61226e44d867f081601cc0a28393081e26f402d8705055a0194321489b881601cc33f814507260d7c59289bd00b60a8c156826b07021b140a789b50056226c22b8531129b2ecc007440b8726102c1af8b8c880b0d7420289c0918307b463a440b93aa212c33f40738cfe0e4c20583ff12aa01cc2978b8d1097165c1ebc6a9109501ce1c983ff12aa102c33f807309e214c45308a99028e0a16354883c828f0e4c4aa83af0cfe216437786f10aca051c425866f07ad051e33f839308962b5c4d8407387260ffc4aa840b075e19fc0a28129050a230408a8119028e0a8c156825104de09ac60b8643012a1bfc36289b5001e01cc09f8597191523061ff894c850b0ffc205839311820a1415648c187260ffc1c38c290c7a0e4c205867f022a051c4608c1f17d2003a09fc0fb027e20fc61bc44b0ee21b542884c298c7a0ebc32c86f918521c142954c298dde) (ReplayFast.packedGroup 6 0xf6434a80ab08211f9e26c8c348a8714a42a1424184821ff23f2c2450ff902ce2708c21012202cc140c8dd05011efe13d80948f77189c4d747af96660cbc1df8b4d18ee1c7c5b48c1b181a1e823c8c0a3144d1e1e0e285b68ee7196433a866f1032225444e47678a5e14a429844a7901e0efc37783f50de20fdc0d786790a72129a3a8c8190c422042071c97513960074071474d8c52130c024846b0bae1aee35d8ade8e53156c57845c789861ec4448878d08a223e4234809d002e026c2e388db08611be653486c7911e2a0a33fc367073d190e0df89c3103d0b8e088890b0e82172412b879105c518964f287fc8c1b29f43fe45e58bca09cc49146098092189460345e39456123a2e3c667135d152633688908a63204c28cc07d0fb113be1ac87fc89d70f2c3fe44c9966e1f8a244c78f14fd11ee553881e8863274c218446f808a11a4051813688c31474289445d8cc619dc3d841e38c4211720e7c1cf03c61cb2062c0c50a2111162a484f8881713e427484e710d9101633b86630c42108c4b243d78a3a2d12100c3b716ea2c3c23041f189ce154427c415383e20802057c151015e054a1c9c279152e1a621c5c333120d0e2636e86df192a142a1c3c23f11150e0640c88730fd90d8619688b0854709c4151435d898e1b0a1aac04506790d365708b4686970d2c51b434583aa2aca189c2710f750c463948a0e85eb07544b642a983aa282414eca5d089a21a43c6429b8d6e20c414cc6410d950a5e36a84ea851b147428342858a5211ba132c42d003a005c09c404b80fa012a123c81700ca3042121ca990df5081e3108597149e164c3cd830d0d661e3c238837508a20da438a8bad007e119a0fcc8030dda19cc3d041f78312061409941f5975a18720f6c5e30bf906de36a84e9033f0a3404440138026006c148419b86d6282a0ccc4d5091d06361b48a2482eb158455a41718f2e10520adc62d1589051e3818413028e1042029c4e50a5e024402e805310fa055a0a3c1f70f2d01ce139863900e5051638186868283126c24b846a827f17e41868264827b12742ec413b8c722e6a08fc097137903be2958c90816f031c08384ee81631c0c3ce8416810b147428c4073871e0fa44de89bb134501ae320819a80ab0d545c64053812a30e41038c9702aa11245d54011836e0342005c0110252012c008818d01f214341c9800b01e203a4077800f00a6015408c813b0ee601ac03980850162206430585c108b21ff429580b706c22074321866b166a11ea05bc9ef0b6d02c626d8146810b0044039806b00a60e4c00580f101d2003c02a81190ee61ff413584f110320634155831d06c202c440e4073801603c4074800f04d603e4286890480d7002c07880e9001e09ac07c850d120a0634008881900a60e4c00580f101d2003c02a81190ee61ff407789a7012a231c40f857d04d614ac4e083130546089c46f841b0a050156029818d0a560e4c0ad88b902a9014e00580f101d2003c1078011103203e41c98371050600dc030813d10222d0c306844b0b36296c23386b30d5e107c66482648017063429583930016016c0298095023207d40a84053801601540c68011072609bc035805302e209bc11e82bd044901ae02a80610a560e4c0fe857f02a214144ce8445033e047c244893a80a71ff40088819031a269c657852b00a5002e0c6852b002220641c9815316c2055c08a81fd0016003c3b9806a80a715f4283400b87260634295815703fa054c08a80111032002c0398443048614143fe89a700a501ce1c9818d0a562d840ab8207012a07f4008881900e601ae3fe89a70a0e014e2be8cae802306340088053102614ac4894053816e004402a818d0726014c29580f102a5014e029812b1025014e00880550012173c0c68393103a1fac46a8199023207d45c081450a56076a008c5cf0022045408c8053103a1fac0cc405381f214340948311102621d422a86a916a1004658086a9027e03e42868b0108b2173c0c68393050620743f58053001e066c008852b01d203440a88507010a07f40fa856f02e900464098011075e0504035419b80c214bc3a841418dfa2c5209fc5cf031a0e4c094805b02b614ac40980110256050440e87eb00a604fa0ccc393069a014c4c6800e816f046408a80fb01f214341c9819900c218fc3c388d108b2003c12380b711ae0aa20ccc50d08aa20444db8b50832f090c3fe418d8b2e03e20b8cb73001d05161c98c5d134e239c0f640f9902a05c42908813028a205407c81710a4200420b8c81502e207140a280f907ed05c640a811d07260554030893104e6115c4b0415b80b6081c0aa40f981f20516015880e81f30e4c08e88c3028a0e7463e8c5d01f231ec0074145901a0e4c08e88c30252253c5de838907da0254139805b175204fc0a0c179134e204c025812b11aa207209fc7e3187a07e205bca43016e2e7208fc393177903e61c9893104de047a042c0d102e231c2039c34518f1017e02a8ba280a70e4c135848503820d32015c40b00560e4c029805f023a25a409f88c30f7d017e54a805f00a60e4c14289bb055600ac33f8085047e01cc14c864280e70e4c015805f0412055c0a0811502b613c404280f9028a0e4c104815700e606ac4de8199178905160298393050a26ec1558641005608fc303867f044e2a6440c85c113d6))))) (q (q (q (ReplayFast.packedGroup 6 0x22aa32bc5a70f5516060248951026e02f4431440d8926125c2f043cb86be1c0c2c043a38ac219e4376420b8e06137c10585bb0a8e1bb432c83a285f31c0c206424d8efe24641d0423d849a0be432b8300843f08f410f83ca907314ac26ec56f0a0d136e04b86a513c112060d387e2880322fc20084dc88a726f41fe84df0da5049e04784db00ba12040aa80cb08a6049a344c68911bd2026372880c8ed725d442645798af21f8a37ec81d0d0f01a440f45778aee1f8a198c391066227ca2bfc5470afe20243f145c9871e26fa204c57b12410e7e2e48c8082bf0e7c1d082b902be1daa1d1c4df06c61b3a15ac81917e620420ccc0dd102501a636f806880430dbc1b680210e29012e025881280d31bf40348473033215f415a83a3038a0c7437d83af07f6203a1d1c6fd033215f452c88e4856b1bf423988e509aa1b3a0ccc06900ca0496409804b101d01a60348199024a0ad20ccc2b50dfa1adc03281990c2a182c1d184091071066637e835f056a181c5da8a4103321b4a15ac6dd056917ee2808819084620422c0c209139915d6211842908562ada204c35f0d0d0ef62e186630bb50ad637e8473056a15d437d840914b2123a15ac9c108e61bf424784910b0213541de8bbb0fc617ec3ec86fd00ca0f3c1d7888b1032203415a83fd0d9d0ad611886fd13aa0ad41c28251051e0c7436749d595c2282418e8b4a8bf71bf42c084d50bf5270623986fd091e13544dbcbc10fd90ad640583670cfe0ad410049b58fb2204c03e880e935f19644d4c81f134f27ec40948e798ce0afc47349a5894e207a4d1c41b044e1eca4d0c3670b421edc3a287b102c219541d34999898a081a3f4c3bf0fd126461dc8b06815f0454057497b8a3e2f3a202c40512f91dae243876a83fb07f43f14971812e22fa4b2c351177210624b0c5470abe323c282472196a61c824aac1df16a604e22b8c5710b71216e2bf87e284eb09d415e82248c570cb4337862a836f155c42d84f9046606da101c2030fc518ae31589ae92270e543f6489b8e061e741ac41ed8836297c0f642c5858a226a0a3c7031226051a4a7c8250bdd251e3598a4e892b14e42b48495186524fe3488970848b0d44122413b8276045c00747e78cba27ea33ec6750dd919c6104888480a7023c029449b8e061f9a1a9c5c1126e08bc3388acf06da095c11584e712b2126c50383530cf918361c88bb90c1a310c1f3834708210c1e262815b15be0c1c0464935934a2212498c6d117ee025c270492984a6203241fc0d516c9133e120883e8147028c267429d8c460a7412e89ec924f040406a813281630efc4bd402786be18f41c780270161248e28e856f150909fe29484d90c7610dc646828504fe245424784590d1e29da48cc1610e8a1cb2489c8bf041627c226bc6910bcd0aae26b858e85030a0415544dd89ba1b42488c0c10e65241e31e8bec91e3188c211808891db06d417148e986ce0f8a3fec4e901b213ea23eca7b0bc225642ee866908fa171420544b1915217a2256c4ad0962140a122c2450ff90d661ac87fc815702ac3fe48e7981e1ff202fc05f0ff9015602a87fc85a30b445cf47cb8f961ff2308c6110ff9238649f87fc91bf31143fe42c7858e1ff2437c86f0ff9236e47487fc91af29cc3fe45f38be61ff246acb2d0ff917ae2f587fc821f043c3fe48d195b21ff2461caf50ff9230659887fc860b0c143fe47df8fbe1ff2353c6a70ff922f659387fc916b29d43fe469d8d3a1ff2458c9350ff902d605a87fc804b00943fe48a9980a1ff23c1c7830ff9229e4fe87fc913b251c3fe489b982a1ff2167c2cf0ff9223e50887fc8edf1dbc3fe488b94aa1ff23e9c7d30ff9221650987fc86b70d6c3fe487d91da1ff243dc8d50ff921d645487fc80ef01dc3fe407580ea1ff2177c2ef0ff90af615e87fc85db0bb43fe434986921ff21a3c3470ff90b1616287fc8d131a243fe407b80f61ff2161c2c30ff90d461a887fc81070b44041486990f61ff217fc2ff0ff90bf617e87fc80ff01fc3fe469f8d3e1ff217dc2fb0ff90c0618087fc8d0b1a143fe46978d2e1ff234ac6950ff90bde17b87fc847b08f43fe424984921ff21abc3570ff9145643f89a101f6145464c485b8aae277c475485980861ed216cc04902b60a4c5ae82d90ddd215e06b899890a7285c22488ca90971bc42a387c8908b22fc20741f3872a024c0f98a14857f0afc3fe434b86962e5217cc2f90ff90f6e08b84530c7204ec488800e81430f6c3f1409b93b2026c05082929087139c66087430f41032e0aa80cb02ad210624a86ec8b0f1b742c3483f914e1ff2411c9d9104502360468b04907b0b7c16d828e8913122422848378c42108c4b2840511f520c64de8410905f01cc4bb433386660d72255c4d90c6a12aa169c367076a0b4a3f9c9c300dd1fa63f4892911c226a41fd47e98d661f823e4c52910b51eae29c85688d231a443fe454386121b0a1ecc00b1015091631f824513fd0c46188855b04750c461dc83670f8a2cfc18843cb8c0a23c42ff43738b32265438f428b8c462064314881d0fe6181c14585970a86204c14586290c46097412a825909ca0f2c1b986db05aa1ad43d587c887970a2c12e860704a2308c4d8412f820e2d04097435986b20f2c20a434189b214bc25585bc8517094412e862d0c0e0a2c1a040ab86b2) (q (ReplayFast.packedGroup 6 0x163e2cf859b13c21c7c339872303f1163610487030b79116628684590fda165c03589d08027185c12e801309c2113442f85f889c31e34457837489432ba4228859315b90e7e30b8b1f149e0cac0ec8295013e16b2189c90d0942227a175c1110e2a112c12b839f05210b2e02480ff0206041c14882eb119e2d1a036c4bb00d9091e0b7848e84430124258421f80922872106c48b0b1d053e03d80ed090102a645b839101ce053c24080a913e507060a88b810e7503361898c428173216c28e820301232aac2404035903e012c01a88e300d22a540348c570b1622ac3ec8091017221e2048c8e500fe162c30f83f10dc21f640f083f9063a138417e83010122024c15e82cb041a003c0d180cd090100d602583f1103a0ecc370880d006a1ab435486a50c3e1634591870b11ca091c46d849100fe03cc07587d9001e280c11089e1102a0f5c10f880b03820bfa2c6c6e1101a207401a84d38d3e23921fac4d3105d0ece370881d101a0ecc35686a912ce0fdc1fa8ac90fb2304c19b875f0016220c405457981f62f1a2aecc8f0a0d091e2c586fb0a0e091c2d9848089c31b74434413d91fa1c7c3d08a65196a16b439a85f50279134e4ce8480896717144c58376894319dc132447384da0b221fec16b03410fbe1c286cb0b5e1b321e9c3c103b50e1632c85470dda1a1a13ec0bd04f9092e125881286c7190426c870311250d3e31b8273054908964de83fd09be1b420bcc34f0d9502ae36f80ab02f2134c55141798c6a1bfc48d848f0d261b2206cc6ff165102ae37f80ab165201a405586ff00ca2ee405088110ea2206436f847301b21fb4118822503d205e42c9823100d21bfc35b86cf097201b458f879880db19dc2ae806d083e12820bcc31d06c62b7c4f987d881b318dc44b40ab815601a440886ff102605e4032881912b60e1432c8bf48157204c06c881102f2019437f80ab014215e448140ab80d21bfc1f8855901ba1fb440c87d906be25ac20288a3044e2ee4055841881b320440bc806500d230bc40983ef0ab20f4c07080dd01b2204c40c80690dfe108c4b584f9046208ac36c8bb90b321f643888b850e7a202c660837687df1bfc35b8579070a222c32c865f046222ea1e9c069102615641e94385814215e437d429f872a07ec20c41799022204c03288190dfe01a414f868309160c5c5da896b044e1fb4118888b177213bc18081790d9e01dc270429f80ca0a7a18bc5470ab20a8605086fa853f01a4409848f10222064239849105162ee40508559106d0a2e24886ff0df6151c259858d12d620dc11384ef060108fe18688fd0f310896034880b0d6e13c42cb88150dc220341b3893d141e0bcc2c980fb05162f1c28d851710221124290899506e61f6456887d101fe1cbc16a86b484470e3c4bb422187e204a41cd839700fa204c110880d04462064319823f104a17b2111c8d10dc232aa110c12907e209e41ce839b0fde207c4b385ff0c6e0a7c15086dd11ca20741128035057a187c34f807f10d107061108223070a070418b83ee874f2a3c1d344cb80ee068a143c2310c4621645fd866b14720cb41438361159e103426587010f4e06bc540871491eb03ec47a48e780ee1202176c1a305da0eb246dc52b191e22d642d85069157323c4bf48778896119a432c6590cde1f942f448638aee141a417cc8f10b61412218c431112200fc00e8a4a8fc705ac007405780ae03b40ab473b81ce003a1f6c3ed02d2070a2c8c583091d05e60bc8590810305e4040419d833a1f8a0d1c1a30fc506960d287e2834306843f1461f99421f8a2c2c5850fc5160e2c187e28ae715cc3f141ef83de1f8a03bc0770fc501ee03d87e281db03b43f140f381e61f8a0ffc1ff0fc507ee0fd87e28b17162c3f143cd879a1f8a073c0e70fc503ae07587e280ff01fc3f145898b121f8a2c6c58d0fc505be0b787e282d305a43f1416782ce1f8a0c9c1930fc505b60b687e282d705ac3f145e58a3e145a276c3c110c90bae31682ea88a7170452940af801202ba1ffc3ff08a5009e015802686831c0c1a040f981f21792258c62713111236120894e81571bfc05543618c3e0d82222c241096106e62738444802306e400843d189de0f42162c48d058909d6120827489830e3c417414586be0512254c52f09d90c163178a6a859700cc66a42ab83ae0c120e5c6d7039502b605684a8834f0884165419780d2207207cc0f916a2143422a40af81d202ba0a9c04710ed048e1858a3081c7054c3f140b58246145a047c48b098100a6014881317b6207a03ac80b00161fb2028c08f11b601d40cb830080531ba4409807d10c60ebc57d83c1077e1f8c3ec80b5187a0aac007807b034e319439d80e30a6e04c405a8c3d00f631944738c3f00a200a239dc557100627ec40c865d117a2072155c7d90fc632fc54a41a790c6204c662881907821f8c03e87d915f60efc05a8c3d075e01ec45a8c65102222f4615881d07e619b43dd40e390c60f043f1881300fa1f6457d83bf016a30f41d785570f421cec071800f00f622ac18182ab187e069a455c3ab0b321c7a155c86315f60efc1e087e3016a204c03e85570f421cec071800f0fb230f41d786e90606014466540e38fb21f8c05d8cbf01c62052028cc3f00f631940ce809506b605bc155805090c72c1c409484d83ae18dc02f41b18362) (ReplayFast.packedGroup 6 0x20343778b99075e203c101870305ba1a0c0b88b77063a068c1d687ed00ce0abc11882e685bb2074105c20b117d098e40c860b13361d420c5c6630fb2063c40c867513f61bb42a5855b031608c4311887303d21e6c2cb85a70b4a1e3c364845115d1062e0c78317103219d43e2880d079a20743f6826307c20e3c0c542639032063c33a86630fb21bbc376855b0a9627ec409880b0b2e166440a85f504c62d5c4088727045a08d416b82dd0da21bcc358874510e11bce0ef86f28e8b11c407f826710a22d7a368c8190da221b2393c8190bb60ef42f085c5175a1b4610380ff10a1098e40c86750dda156c2a589fb0b8223bc22985d9045a1abc3d8831f10da11c407f826310a22b422fac597102a20643058b570ea100ce40c860b0ea204ec2fa80330d15198e0c78317103219d440e89fb1026323c33182310c461bb42a385e10836165c63985048cc727ec4098c8f03f61fb43e28597101a20541e68521100e2c9218bc7e9101d063e40e8819006a207c40780a100d21bfc0558b290c16204c2aa83170fda08c40f4818f0fb221644a3418f901e1bfc03480a11652204c40c80ab0c1617040c7823114da13342c9880b08ba165c57b8a5c862f00d4407881d103e1bfc050881900d202ac3058b291026155414c8227045a08d418b88110e4e202c0d5838f03de228218bc235045a108c4b186590cc60c5c20545558aaa19dc3684727903a207c0348593103e206401a880f0156028437f8b29102617040cd86af10d90a661af881901561bfc4868a6d0cb20a6440844cd81421bfc5c2418b977a104458540c3816e1e6a038cba703aa157c1878a0912a6293409981b50dda19cc26687a50e4e1d14038818b01862e5a0dbc423036d0ade448872d056e23ea0c9c193075917d631c89fe896f01fc25b433b8baa17d214fc5d506a20a7a151c70b04a20cea0f9c52119460c9c0f9815713760a8c62140cd80c218e406681568eab207c39dc3c3118d19f607d8107178e20522d5c67d0cea0e2c4a283bd0d9216ac39487b1039a150c39645ab8dda16ac364441183de1042066cb611376033233ec5570cf91cbe6478a92880b1564202428191ee0a02391c42303721f342aa85b08e17186c21184c3037212c4231804508a21cd43c78a7f0a851b4621487cc897f188c11880dd12b210a42ac896f03aa2abc53c83bd097d1b264a286ed0bc2176c2ad85c30d7b274c13242cb83c2188c03e804912a204dc07f82cb0466302a35ac0770fa91a7e014880e87db09741f68a5c8d272b4c37d44ad895a2a12346c3c312491a1e40683bb12491a0e10183cd0829197e10185d5082918f63e2880c8c6b15ec346461f8e9e2032271c10709c6267a307c4ef13c517d61c884128bdb203c5cc881880a3014400745918ae616422dec61b0cce32f44fc41058ace04122d9c81d162620422d8c4230c422fd42f085d911f6006c2e2870f0eaa08da0cfc6d509d224dc0cf45af871e0f8427584cb177a1e722d0c6590289143e1c88a6089970d441c7840e85db05a417643f590b614ac64783f480e71aa4039434787e226f404b882316710bbe0b784cb034622fc17783ac847308e414a42a18b0a0a82166c8d7059a0d1a270c5bb122e1b3a149cb47052612be184808c82e305a410181708937034c03c44598b1201fc24040e58006001407243a786f61a942ce81d184aa21b203cc079035e04ca0b2c85506720954588412381322bcc1b381d305e62de45078b1b04aa03fc35286f901be048c1d340998e9e159406e86ed0cba19b429d8a6909f62bfc3d081d10e9604e40b280990315104e46b81ef03fe1dbc418441183fe02521a3c41108260d1c3ce43ed89c2113217cc8b10fd9087e22d8069103e1b4436583ef0cb203ac10185b10dde0f0c3488a8481d72e3c20a408384061bbc1ad83af04062ddc20a82f90fda0c743cb84ef077220340b481a103460eb40758c8f01e621843ec8083043e12bc25a85ef10310d6e2dc85bb0a3a14ac26f88150fb226f445f880b16f22032062c5650405021e30a87030fb2021c02285a108d2031425c89b6852f03143f682970d52207440f84591022185422585970d5e1acc2cf835b103217042c788f90f22106c21188130a5620bc0a5880f04121c0c1e585b9075e270a1adc1290c7a0d6c40787af0fbe075c3488c4886b729141e58659171d03160628297103d03161ad87d9018a185c354859f0a1e165c35786b30b360fb4408844b15d2012443b849313c21ec43cd80a508de1cf4558810105d50fb640e87d90b9e225426c827f102614c41e3880f04061c0c2dd83850d910d6e06285cf02520a5c40f86a9103a143c2cb880b0d5e1acc24d880f19721a442d78811112a136413f86cd07a6076c1ad81fd15f6046608c83ec8b5f185c65c859f0b361acc35785970d52112c16083c10b5e275c1fc833513c2286442045af88d2118c02389e114321264376449b8c2e08243818b85075e1bc43778547093a126c2dd89e1102212e435e42978b2e01a44e840c5903217042cb86170d522074034881f0d5e1acc2cd858f0b5e2044225898111f2095c2138bad052e031436d45af80d2207c35788190c1e170430b84d90b5e203c38184ef0d9e196448b8acf121a1764376849b0b7608cc24c87d9038a080c493886c8b5f012c3b3857f19762a842db81fd0fb1))) (q (q (ReplayFast.packedGroup 6 0x198433986b30d9a293c25c8a3c80ab20442ab88190fb22c1c376806d0b32198451f80551032155c5838597002220542c98059025e07e202ac8190aae331400885c10c16164c0fc8aeb0e961db43c085f902c20f14359826105722afa019c1250142155c40e8819002204a401580331022108c4b589fb0ba61984339880b0b32255c27c819b00361b64421800704220df2019c395002213bc40c864100c228bc02a805f11ba09442cb800f102a045c29380330b82315423f412f8f020f12050c81300961fb440e80a1101e207c093c81900222ee434a828b11c9028640e880f103e004434a86ff05362042026c095057e0eb200bc26d10f9004640c8011009a028411888c707861ecc20d8017025e049c3ec852b105d04be0f480a0824f206400880a1050e0ec200bc0a1009a004435b8c51103208c43358813172622ec00b40a18fda049c22d812f07e2013400886b718a22064335813b0c9e1bb4492815d075e0f0c40680a11452202c0b187d9031607d440a851d040107d600888190cd6013409386ed009a004440c86a5130614e436b836906d607d2100c0b901a626ac03c418b8a96156c1c585a882c7049c22d812f009a1ba440c80110cd61adc0fd83f50e0a1eec18e89e88277049c097804d00221adc62888190cd6193c376815d102620344af8bf515e60284211854f145208b411a861d11f6202c43686d70f6202f43ae826706f9049e09d812f024e1fb4408816302ba062a093c1270fd9062e1f8804d00221adc62888190a52062c1d783c307721f64101885b101a28a4405867d014201e406985050342106c219843902de05ac5ff848f001e089c2394163809a004435b8c51103219ac0c587d90dda16ac2a582d70d5a1664544412783162064008804d0276058c09783f10cd60f0c1dc87d910262034376854f0ac216f421584f702ba0284514880b024e01e411681030d4a008a0c5c18b0099058e33589a6827704bc408813b02c61fb209dc13b0fd9058e026801110321a34063c395018d04ee409812f10320044335804d134e08241ca83f10dda1594408815d0a5e018436280570c7200c407d844713662052097c5ed009902863568010809b004440c804d025e02843f6823114720ec2050c035009a203c40f812f002204ec409857d02c6202c015838f1292028410086a904e62412100c0110a3a1aa41468273177e25a46664163809a207c01a880f025e04ec40986e1101a058c3ec81eb87ae2de440a4163825e04ec409857d15320556104852b0b7104ee54c845b00221adc62888190cd6108c3e6854716de25f406980a10406120405685ba825f004435b8c510986206433586a50a860e2c35485970b321cd4231841f149d013e2c98890809b04ec026801780220cb440c82310d6e314433581eb050e0d8414a85e1081a005a026c811027601344098817103d01363f68035101e204440f813b00221adc62888190cd60134405838f005625243ec80a101ba08040398a9b16de10a43cd878f02ba2b94139844f102a2eac1c1404d8fda00d4408881f0276004435b8c51103219ac02687d902ba18e4093822d046a283440a8107025e26c44cf844f16a62f74027412782ba004440c87ed10221adc628866b13ee2f5c4c18814809b0dc43f6880f1532204448980610a5e08241a58155101a03ec0ae86390062049c40a88b309ca0ebc0b1401796a6005c02642998b2e0a465ab881483d32064118801103d207aa100c6a5002104ee4088597002204ec40988150d522d5a09dc0110d6e314440c866b0aaa0e2c066c5930b5100c6451868b0a4e04ec01880cc83d32064008866b0d6e31442c9838b0aaa29ec5438aff01162b420f1c035101d062e00889251031058e5c8867f161e1444158879282bb1aa400840c783f61cba036c0dd03aa1f1a02cc8f5141d008e38c886d0e92058c1744021927a164c3cc40119032062c008881d00d21d52008c18b10321cec40c8035101e207440f80ab0c16062c0ae87d903aa164c011880b00221fb41c08231097e07a4504867708ba227c3cd831f0e7a01244a98137017a06d41754011903200d4407881f015607542c986e1101a0044202806d0b2e1abc2e0879b0e32008436d87331222031c0994011806a203c1c7835f103e1bfc40882910c82089c15682a51796228401b805904d626f409c800f082e034c008402382ba1f6440c8035101e207440f80ab0316165c01187ed046218641544023903200d4407881d103e02ac305818b02ba1f640ea85930b820a0c011890d077a0a4433b81e30dc220341b382008047165c40c8035101e207440f80ab031605743ec85930b821bfc11682350532204c59483cf101a283c1b380ff00450a660ea855901ba1ea2148c819006a203c40f80ab0c1624341de8299062619dc4e9415d903200d4407881d103e02ac305818b02ba202c01587ed046221cc0f4889f0cee0a4422d84050b2e115c4098b6b10290a462cc8b1f073e15342ac831f1122005c3da415d8252206401a880f103a207c055860b0b2e05743f6823104ba2974495889f08be0a44226832b002e2f7a0aec129103200d4407881d103e02ac305818b050611ec1db83670cfe1dfc179859307422c3c32a82510bee05745178811175a32d20c7c6ef0f8a0ebc0a3880c8317062c0c788190cea207437687c50a8e) (ReplayFast.packedGroup 6 0x21c2948011103a1f64277870309b203f40498161101a28ec32c86ce82c31b8c26e85e28127005c40c87030022034c5578093101a0eec0dd8a9d020a2dc44e1889116fe0c0c3ce40938a5213ac1f086e31136024c15f83ad02e6009207ec8190fb20a0c40e8703002213bc1cc880b0c2220341dd81bb16f22c6c0828b7114a103ae00885d510b6080c40e84ef0e060d6c20a4087817208d407e87d9002e206440e8811010e034c06a80db01d620341dd81bb061e04145b8886d02fa08ac1b683a5042e056a075c703002213bc4088017050613ac1f0889b02c20afc32287d3043d021e00b804912a224e455781c5035a03ac1f0808707762032075c703002213bc00b88190c460d64075880d0cb2198433981bb0d9e224425c8b1f0bae11aa07ec0fd0fb106161dd87dc822b20643118011095e2b84024893901fe0a4a07ec01701720a0c008881d0732202c27787030c2207ac40640b9846a005c1f88011017203f42ea885b04061f6408a880b0d5a1aa40c280fb00f2034c0d08b5703790616101885b0baa14a40c284c90342120403d80770535061613c8ab908062f144de41358dc6009208ac85b0a521aa4356867d00f2034c28340fd88b6206433384f10dde1bb42b385530fb220643118acf031206140fb8a09155e1ab4352886d01fa0ada05cc2351032199c35b80170c460a0c0088649022a175442d82030fb22044354820f026a034c05c81a1090211540de807b00ee180c14dc00f137a059e1c681670f7d04d6145804907e204d44a881ad0d5a2a42145c33906b9083e00b81150fb20a0c35480110baa1adc32483f11016083c06980b9022d083e00b86ad1022012403c899f01f6205428e8516822b08d400b88190cce1bbc376818503121f644a8881081df004428184ad133a0bfa00bc0170fd902b6074811501dd00963728c9a802f009440c80ad041e005c145866705360a1c377429b9032199c008880f0dde1bb44ae86a9075e151c64781fd11a20802145c1e3002f08241ca89e700c200441d486a9002d083e056820f00490a1e584880c841f1aa431c8973021f283411640ad804a02b408781e3101e1aa410787e0821f00940568819021e14ac11a86670412004437783af0776223c354880d117e23441d4869a84c32a644b240ad804a13c40088819015a00d43ec86670dde1bb41d783c1076a151c40686a910222344264826110160804071828d03d109ee03d800e84c3206401a86670c361bbc1e086ed14061a9429c86ad0ad212f420f84210c3a1b5c25940ad815a203c11ac01103eb207c5dc8a990afa1b7c34941e9857e2d241f581bd075902b601288190cce1bb42a38925075e00443ec880f10221aa4056851d03ea20342d788d1101607a410184c9040312040d0807b0fc507d640a87d9075e00441dd8b790406202c1c784cb130a26f426488e6815b00943548811101e206433386ed0a8e24941d78011015a20342d788d1101607a410184c9012107a640c86670dda24940c281890ace154c09c853b008a2ce2056c811101e206433386ed0a8e24941dd82030b6e206449283bb0d5a199c30d86ed0a8e0ebc35b8011097202b4361848101a62a7419e80451605058613d8160804b00943f6410f802217540f4406b8de2222424a405f90320ed443589670de219cc32b83f6804b00940fa881d0a56018424184390022075c32088190dfa017c03584490836203c100810f001e03a421983d905a6203437184dd091d08062e0860b113e089c4a082a683eb009437e81f5041e08043f08231852e2052100c20f04021f82107c3af078207a2100c4570fed07a60fe83f4804b1bf4008881d03ae009422d84d90c8207a41078201045b1f6440a8853101508062788200841f190426c845b0022075c2788b570403206430585c10d5e1b3432c86ed0bb2114c29c8499063d07a640e802500be07a437e41f580be203a0f4c6410a52136400881d700d2203c2bf81f503d206fc37786590d9907d63c3815c83d300442db80e304de0582012c05f0dfa207401281f503d21f64278810083eb04ec31b851d1016145c07d8be70bfd07a631b84550fb22054465880a804b017c37e881d03d2058c008863703ae14741398011101e1fbc40688d1004907a63ec84f10276040640a88190c16170440788110d66112c35787cf092a1bb4339859b0b1e1c640ee890108de23e439c8139020203945d6416388aa206a0b0c3eb02c100962bf80251896003a0b0c2bf063505764078c5307ed017e40e86fd00be1c0c10483cb075e14ac37880c18a8e16e2043c7030de2151c1ad405f903a0d8c37e881d0fb22064008881100be295c1c780c1075e175408286ef16d22dc432c87b10f6e04ec40a844b13020c3404389e08277115c230405f9016204402f845708c22054097c44b142d017e31b805f022f205422a88ca80bf14741eb805f101a248c3eb40c194ae075c31b8223069e0bdc1ff406d91ce22fa02fc7030af613542da4055902600ce3f6881d0022049427780a10aae2064025803300aa116c211896b0de214d44fd8227075e196418082fb0b32255c27c81b913960abc060801b03f21d2c3ad87810fb2205411b8bb7041e05841e2807b0a2e2afc00781211015015602580a1024a00cc40e80551022004427786410fb2017c4cd880a80bf155c40c89fb0cb2)) (q (ReplayFast.packedGroup 6 0x3314406881d09de1c0c19d880b05e6094c27084d91022108c190823e8177017c064881900e63314043820300220a0c00b806f0a8e20741c286ed100613bc381865f07de1b3c25c84d909be19144de880b017624f43cc84e7064217445f740bb8fb61824414405f819220640398cc5010e080c00b804b0cce249437685470a9e038c524881900e6188c06486670dda151c35483650d6e3314043820300221754141805f00a6192440882b5151623c406980bb04f61202029c391040612a440a805313e5017e00b804b010e01cc40c8623019233143338925159e1bb42a780e30d520d94405805f141e042c05e881500b20ad2071c011016a299a064c0870022175440f858509a6090a039c091010e00442ea80c900e6207452b87ec80e7032407788190cce1bb42a785610fda20640778667010e080c00885d5099601cc2d88810819303bc04382030022175440c80c9103a202c277870308321fb448987d9198a0d8c270881109be108c01d832101c62032064c7ed0202206407786670dda15842a78925010e080c00b804b00221f6440580c90b620e541e28811146a1b12080c81901de199c37685610a9e20644928087002e012c008880b0192038c1e240ef8dfa1fb404380110baa03bc4a4881e81df004400b804b01de1f640808011010e207c2c282030baa207c12182ef15a5040640c861b010e2034356881f15320a8432c86a90d4a04943e684290856202c1798aad042e0402092c0871032004429c856b08520acc5b785d901be1c92080c0e30a7a2afa071cb791636283c07f89a081931df405ac6a50e31021e00b8813103204d431180870aca040404880e3016a0494376845b0cc219cc27f87d9103a1ff406e84ab0b82032209ac0910202021c071881d0aca02d437685a10fd902d62b28160810f1bf440c81010fb2052c31180dd010e1404211842905e228fc4ba8bfb0122004440f8811102a2ee454c8523026a202c16680b50d521dbc46480fb06fe273c0994135955e2064311805f0a762bfc32d8ace810f1bf42a385630aa204043ec80dd1032052c3118aaf17f6024409a8acf010e2ce20a5c1010fb203740488011029605cc0be881d00d21c0c26c87fb11c20e14452876a82fb0044048881f177205fc40c817302021f6406e85010856186c048814b103e25d422d853b102a148c2c38a9900222ee440c8243026a2b4c0be857082e71bf40a581010fb20244008881f177202440b9817f901625243f6417381ba14ec354817310a618e43f6417d838a1e7409c83030e4105ce06e85630aa21a94363414b829604040b0c7d901ba17ea0a5c5470dfa04043ec80dd012220644088bf5026b196440f8bc3048504060488209020204962b280910022038c37686590e9e2074406870302130d6401d83e5020b137c3e541019032040431180910022041427f881f1532065c306880b0d521ab40848811024a139429f87fd026a1da40a585c504560da412a8a7b043a2fbc15d414b8b36017a09ac4e510321c542e283690db5049654c80110c1a202c40a80591951042640c862309fe108c4be87fd03e219a40c8822b00bd041640c8091041200442a3881f17722a6437d865912fa204429785b88203040404880111226038c40e870310de187a080c091002e012c00880ef84121fb440f88a304c103ae0708ac281c7065440c40c992ea29a443687b117e1024600b8124810f071c540805f8d4a21b200bc0eb10b6032400b40258a56141a00bc017010e20643118105050603ac01284f100221f6402f851d0a520e6c40a8101102201240a580911016041c4c18aa10b3e0dec09b836b07e60d32048c88d02c1017e40c80eb010e041427887d9002202441d78c8916e2017c4064091821200940758011103a005c04381050fb2216c0a58287026a204407785050122267407181a506920afc0b7878281df004406984c912a20b0c1f980ef044e2b7a09ac85b0269052e40c80eb010e13c437786f116e219cc3d54105804a203a075c087002e009440c80eb101e1bbc082866114c61ef45b488910392052a0aacaaf153a2242084c087002e2064012828300221adc08481550a3a14ac29489250c921154354822d0c0605861d7885b16121324406820103d2038a0aac10910b6009404386e90d6e1c1c40c8667002e188c40783370d8612e42da4109810e206433380250dde03ae1e0880e810f078c012c02511b6021a064c52b0ab900ee45f8358804b08d401280870a560824278881d0e0618d401d854704960c3c05cc6e3101900ee3818155010d009640c82350cce03f400880c9102e08d4043852b002e19c440c86670eb22064333845b0d6e188c278870910161bb42b385530076089c11980250752003c28280bb08362812012c025017100ee40c86230d5a199c3d98a7b0bb61ec418f86d700760f8c39640258916009205cc011058613ac05c82ff01d60bea064c0c91032004434381f481fb28ec40640c9903200440fa86670eb200440438671103207d433380170c4614ac408880b0dde1bb40bf85670aa606243568acf051603f4282841b0f66187447d82330dae1b54448886d0212032207ec011010e07d429584eb07520b0c40c8503134603ba075c357010102e637186a08127080c2ea885b0902068403b8169073222fc3b7840e810f005c11a80b901d6) (ReplayFast.packedGroup 6 0x1e3c38c845116aa1ac439840c7802e16640038367141e031c32a82d501fe2afc05b8746803f001c40c877b0efa1e2438c85c311f6176c00f842c81c720644018091018f005c179830d029102ee00b88190b32165c003861b0cce09dc2c987290d5a1aa43528cb30b4e171c35e40339016002440c80170c460fc42cb803304a6097414e89ed08e2056c35780910456152c2ad886c80670fc400480bb002e16642cb80c70066034c5268815022a03365ab8810818f206400b85990c4600441798a0f127a164c12a80ff029223cc33085c30e2608cc2ed4033901a0fc4004812901760a0c00880330a8e038a019c5d507a200cc0f781ff001a025445f881d0d2e1a1415f8247075900ce1cc80328043001c40c8b0d0e1a1762006c5d503de07fc3b788bf012a0afc0c982fc8013031c3ec80cd0022175400b833b03f60e4401588850042323c38284ef081e0f9c4de83e900ee12040ce857702ee0024006823c8043004406681fb06760e4401085d507e2001c00b88470e0a13bc20789bd012e01dc3ea88350d6616644ec86af1856293a066c7d90096005c0668597191e07ec3f68913102a14841938156819b012c0108819002e202c2cb8a5d089201b63fb88148043001c01087d900da204a010c02100961f6400885d5002e0cec0fd83910056323c49a870509de103c1f389bd07d201dc240819d0aee24ec0bb8b4316f60b3a010c021018f012c3ec806d8b1600442ea81fb191e12046088c8f0b160e2202ac0170986206423484b108a2107c56e40218fb2008400b859700aa323c3f68913102a031c0f94055800e005c00887f100aa2bb414f402180421f62019c5d500da103a010c81f0066202c02583f10176323c00b81fb0022175406680e30a8e156c0d08159101a2afc32a802081c702ec40c80170dda200c04886730041033664783f1073a02442a38c730a0d024600b801110321bc43768803078a19cc04840bb9032005c31186670e52251451185a88097001c40940338b2e005a003c4f10096203c40c801709e200cc00380a10c460044066837101c615643fe80eb103a02ec5dc80ab0dfe2e143ec812703aa03742cb81330b320b8a071c0cd06e2206400b84f10066001c05086230176038c5fd881d195202ac09385990b820d4c590871d0e221e542cb890b089a2e842fc825b0e59038e07184cd0fb1038e003881c819b02ec00884f1000e20742778819002e00cc050828301561a5437f880b14ba165c22488150d9e1b2c28984770c8902fe0778714800f13c4025880f024a005c2c980070ab2075460c885d0b51001e40c80170c36038c0b08ca90b32164c1b88125000e08640a580cd03be25540998a7f0ba6165c39f80be819b033400b414b9032005c30d82190b321ab42c980e306e2049453d8a8712b2224439e81df12aa04cc2e88597017f2c84088400782961fb440c80170022038c0b08ca90b32049406f80d7017e001c11786a909ca1c2c40a8ae5102102fe09280d701be005c40c861b0b2602fa0b0c0110baa038c0a586b70066005c38287fb071e104a071c0e31032005c2cc814b024a202c3f6859705e6205435482a28297038c40c80170c360494354859317f61ab42cc814b00862a1c0b0822b12f213a406b836f14461f0c10c889080871d743968043067209a20a5c819002e186c2cc8593024a2fec1798a0f01fe095400b8819168e1c5453f8a22824b1f64278804b101e04940a5802b0fd904960928819002e186c2cc86ad01d6156460c87fd0b261cb40b0c329150d057e10288b882971f64278804b101e058400b85970296005c2c984c30d52057a0b0c0171032186c092855901d630643fe880b01de16643568870824b13c4025880f0fb2005c0088125072207ec2cc86ad0baa164c1a3840f06ae1aa44f9412589e2012c4078125002e1ab42cc86a90d4a164c3ec80170b2e052c519815f9032005c30d801108461c8c24484628297005c2cb84f100961aa4018c7ed102a00c440841358172123a092c80b01c6005c356803309e2012c008859706ce0bcc50782550d4a164c0d88abf07420ae41e487650eed03be12a836906e9038e65480ba817f29ec4e4857508f902ee019881e80e7025c59c403381761f6401980170aae206431186ed0ce6198403988ad163e293a05dc03309e2012c05d880e806713c400b8819172600ca05dc129002e155c40c8b930de20ebc05f80bb103a2e1400b855710321ff431184ff0b321bb433986610de22e4c40581b700e6032407140bb80220cec05d40bf9032005c2ab86f1075e1bb433986610cb21ba4008870509de02fc2cb80ef0776040640a8c31101903be1c880170aae166440c8b93025213c4025801103f6103c4de8593012e01dc0fc870f06021d4c3d1822703ca25ac56040bf8176202c00b85571032188c27f8597002e206405f81b707d9038e53c84fb0db2210c0e883788193005c5b38593140229c205fc017103220540db8aa9102102ee00b88190aae1bc437686730cc22e4c278804b0022202c05d83c504a6008205dc01701231df42c9871881131754176876e810f21b401181b305d1017e12a815e802f005c02f881280e7188c11985d30bae067c04480bf09f9017e048807300be032440e80870406004427787030076137c27040738022021c101805f0176032440c80730c46)))) (q (q (ReplayFast.packedGroup 6 0x4dc05e8c0a80eb0024000803d0122005c00186ed0a96156c40c860b08a617042ec801508b6115c35486b30fb2005c0088597181220542cc851b0142219a00ac0070d5e0c7a004c009000e204c0618014801300540488371000e204c00487d9002e078401f859718122a8419185990b0100260018001007a005404887ef000e204c3f68273101a002401f80170fb200f4376855b0a963024184859900ea20744848b3880eb005c00886b7179a219c2248b54807f005c019c5970065002662880110dc6005c00085a300121a5c18c4003800200f40488003007e206405b86eb0d6619cc33080170756293a01fc091002a0dc403a8001007a2064333881d000602443308659002e168c00a837100221f640f086b3007e16b425c8a650fda2384408403f9032005c0f086730cc2152c375879b15aa2bf45f0873f013a165c5f240038122000401e801506e2001c409803f00061f64061c0170b2e205405dc5211389000e00b80b70dd6165c2c9800306462caa05bc819002e298c59e8afd17c1028607d8850802b000400a801f8dd2078a00ac0a11032007c30585c1000200f400b8007102600543ec82310a421bb459a8960802b007c0508001007a1bb440586af00290286000803d103219cc330801f002e02442c986b3149e1ec40e783f70dd60eaa048c001101d007e000803d002e20640038813003e188c40780910dda2b3c4a280a10fb2165c40a85990b4e148401983f912c20c8c19a841b0279028640c8017000e204c405859715420b2c01940918002007c01e880b103219cc3308667002e188c2c98b1d0f321e6c144825906160dac56389da803f00fc00f87d9000200f400b8819000e204c3f6880f1016165c40a852107b61d44376854b0ab6258420d85a719660c241fc401f807e000401e80170b4604a4376854b0ab6007c3f6859918120c240488a031671024609480071026005c008881d03ae18dc1168b571262219a00fc001003e208201fc001007a206432c8667103a000400b85a3002223043f6403d806a20ca004c011118100060038813000200442c5888b13a20044000858b111631440048017007e166401e881d0d5a288c38f87950b2e005c22888151266033201ec011007a00042c5888b18a2002401f8371103a206432d8669002e1ab42cc80430b261ec2039cb5300a9012e00b89bd0b2601ca01ec04b0012024440c8017016e166431180a100021ba400883f1007a1ab4511872d0ef20f2440580170b320d9c507859301fe093201ec001002200f205bc80d0dc20002050c0010022162c445800901221b8436e86df014202dc40c865b0cd2005c37480070b2615b44c740b7802e0244405848f04a624f4248859314dd028640c8017105a1d34354859710522d5c4154091800e204c01fc0911032002400b8001007e028435685990cd2196c2c98a471121024604880a18002002401f83f11032186c00b80110b321ab435286a90b2e164c0198a8906aa0152048c0011032005c01f86e9000e127432d85930ad900fe3748011014200f640e858b111500664c988d88003000440f40039032005c37686730b32200c0fc88910e862e845f18a4c8003001c40980030032002440c83f1007a00fc37688030ce61acc1b880170b26293c0ef8000807f002400b83f1007a152c2ad86af06e2005c2d38001802e16642cb80070e321c3c24387410f0a1d84000803f0092254439b8136807f005c2cb881510321704311800715d6204421685f90bca227c12d88ff185900f640c8017007a09dc37688030b3219cc40c80170c4600442cb859300661e6c02484a10f1e0f74183403d9032188c01e86610b862b3c2ed82330073005c2cb85a7007200cc3c6804912a22fac388403d802e156c2a5879b0f1e00e600b85970b4a11445748033819a2052000c001007a2aea00cc0030022005c40c85d50fda0e3c209870504c600642cc86b30d5e00e437686730066164c00b4039802e1fb413186af0d6616642a5855b006720642e08009002e0e3c1b880110baa001c4488719090e025c0ef87390ec226f426581ef18de03ec099885101ca2bac09f4019802217541c7841306a209cc4bb863715162e944de84070992003c03b819d019e100a001c04b103e202c00b881900120fc400380030b821abc00a86ed012219cc5078bef0b26030a00ac0170ab6152c40c85c10b2e001c38c879b0f121e3c07580390db60da41b58715002a109c01f8019113d005640c860b002e165c003844d04ca326444f8015026d000e1f88009006602ec00b88190022038c2a3854b018e000c310801f0cb2169c05b80d3026619f440840b7901a1754371800d08b2091c0d04039816e2444099401f9032000c31080bb002e038c2a580c70ab6165c00380110dde0f143bd877d0f021e243ab87190b86007c07582650072177a075c5a7002d007e40c8007002210b42ef8237000a084c3cf86da800702ec00b80e30a96031c2ad88190b2e001c00f86610dd61e6c2d285a70f121e3c228800304ca2d5410340038f421dd43b1875b0f36206407580030dae177401cc0150033006c09c40038512000c00b88190b3200445f08267067e00e41bc80a7003204e2075c0171032001c00880eb046e001410987c081d720642ee81910dae03fc1bb401f802e16642cb80110dde0f143bd877d003e) (q (ReplayFast.packedGroup 6 0x2402a881d0fda18a4021832d0c9e03d440685470072204416c862b04a200fc34c40438fb2002402a881d0fda18a41f8837100e2005c408804900e6203435680750086024406984c912a224e454e8279152203ec08f838c80871ab41878a3b0376159c32e81550f62060c02181b5026d024614685d50406068424081bd00f601dc4de8ab902ce003a03ac547061e216a039c001002e20443ec80090fda1b8c03984550c0a09440ad82270dca22a4300407380021b9428e8409091d01c600187d90012015440e87ed09e2164c394805f102208842cc86ad0d4a10c202fc04515290156004804f800218bc3ec87ed009e0154408862d10020b6202ac0010c5e023c21b8c7f122a196424787c51011013e000862f0fb2230c348893f1022179c11380490c5a106c0ad846704a2308a004c00109820e3c07c4007903e001c3ec880b00122694000880f009e14ac0bd857f0ca22032004c00900aa14ac10488db07861bbc337881d0de21c0c06040559802165c40a8521191e22ac43185470b12123c11d80b88013202c02788db0012000429582410752137420485070a8e014618781348013000440580090096236c40e852b00a213742b783a90a060614412880c80a3000440587ed0d5a22a42f7843d0c961b8c40680fd06ce0eec179866d00bd013e0008597102a14845a2880d0dca20942678b88808b2a940004009800218cc48e87e50be60d441ca88a9125a0ab4138826d00b6310c04a83a9001e044c0a8814d1071001e40f8007000204a4407880b02f6269440680330fda1f841e08aa10012216c00b804f102220541168049020e260c4cf859f0c5e0dec1b585b300362d1a004cc090012304a019c0010be61b9445440078066001a01cc001123e18c4113894a8067202c01c8045103a00cc0288811009201c402a881480e3041c271899f026e06043784055800214741eb804f081220342b787d680a3000400b83c3109500ce2af82f500650116000880b008a09fc408804900960f0c378854709c6013c40a404b80021c0c317869109de1b2a022c0010c5e023c5ad8010807300e440e804510b6202c314812905060fc4356804b10220124027881516f2041c4cf880d026e034c0d78093152219bc577404f87ae00fc406404b8002216c294867d09363072022c6290b261ab42cb85990e5220545ab88111266171c39a865d051500e64058009800218bc04787ff0021001e0038009008a000440587ed007218cc43285470dde28ec40681f7020e00fc40a40458abe00e600087ed0c6621943764009800e202c00480390cde1f14000885b007a1fb44068633022e00fe000851d0ca100f63e480008073080c42d8039000217543f688150be62de445482ef101900e642d828d07ae13243f688d11019005e0008285115231fa004c597001219bc376881516ae2044313818a80130a4400087ed102217cc46a8627098607b2003c0070002207400483c30ff230043778659148a1fb2003c80b000220743fc8007002e1c0c42d87ed1022020c01ac6591489008642d851d0b71005e000881d00121fe4047831100232f54406400985f20002003c001103a0a6413f40038b9e00060018017000228b401a4003800e204c407800900060044010881f1772036440e86a9002e00c600f8a948043005c54a8017000214345ad8100803f00ac1c88521121e04740578b43165d002640780030012005c4058597102a14845a28ca88013000c40f8001002e157c40c80090dda200c2cc86731016007c52e86b3004200c40ec804e80432bac00b401f9032000400b855f0c46202c2cb88150a42145c07d8b571022164c28981f908920dcc12c837a8013000c0008017103e00242af82771032000400b855f0dda19cc4898b5b101a16644018597102a1fb440e801f004200c40ec859318b500c640c8001002e157c40185ad0d662992010c8190b82005c4088a2f15d6250200fc5210022213446889c7001d002640c86210c16005c2cb80308007001c409880f00121f640018017103200040ea8a090c46164c0088bb901b2207442e86a9003e2b3c010803912d9008600b800103aa204401080d5124e04cc2bc8814803f206400b86a90e9a00ca001c0170022000c3ec800103aa00245dc87ed01b2207442e859900961aa411140098fb2000c40f801f1032005c000855f174e1bb440184970011007e00b80010022207c3f6855f132e2d6c1c786ed0b2e0ebc4068bc90cb220541f0826b0b9227d40284003800e204c40787d9002e00440018bb90b32007c06c89d0803f005c2cb8815000207542c980ab16ae314440e881110ba007c59c86a500e5007e00b85971032196c02a804515fd000e40f80071026000400b855f1032000c37686610ce6007c40587d91032182c00b80010abe09dc0ea85ad0b2626640fc875b0f361e2400b800103aa20642e0800700222bac53882650bf2027c2ee82110272036c11b401f80121f6200ac04108cd002640c80170002265c311855f04ee00440ea8071141216b42c9859901aa21b411583070191000e00080170abe20643ec81d5007e16b437684bb0cc2266440540018002007c0018001007a005c003881300121bb42a3814d0ab9002640c80090c1617040488003000200f400b80070fb2078448686ed0a96156c22985d9002a01d40248b870456) (ReplayFast.packedGroup 6 0x2bcc35686ef1676194c3cd87a10f1e114400a86b908d2011c38f81b506ee0dac1d34087800e031a02bc36906d61c5a00ac4250029000e011881f0fda00ec408862d000e204c405815507321f6402480030326074c1d18a21079a051c40e80f5125e1a942a780868007202c3f6862d0fb2001c409804910ae080c1f885d500ae20743568089020e267c09b859f01be000c54840898246012442b8089078a1dec3c7845102ca2ba421284c7031a1c52044caf30dde2cec329879b0f1e114435c8ae880af1c0c307403b82aa00ec0038813101e1d9c02b813100ce07f426c86e30b2216da01dc03b02aa080c011881f0fda022c2978089103a19bc314832d0dda151c36184b90b6d022608083408077008c0aa803b011501661ab88bf011100ee08080a50252001c409880b103e1fb401d880d103a0bcc02c8255141e1a9440a8af3021a210c2cd8196814b1c0c26c84ef003e1b4a01dc007102614bc10183f1073a011440a803b103a2bcc05283c50f02166c35287a0814b001c4098af30202116c3778653167619643cd878f089e26c407d8117007e052c221816b01ce034201dc703031200ea045c101021d01e6022881480af146440740238046269402b406798a6076a02bc007102603e4098880e8047008c08d880b0ffe2032011c15500ae008c1e683cb103a069410180071026207c408866f0c4e1bb42a3854f0ac20ccc033845500f2039c076800f04da045203cc395079a06840b48a1b13762f644224067872a046c2928b39035226ec08f89c70359008e0aa8057034a0f341ce82030236001c409880b103e20443ec81b1103a214c313866f06661bb42a783a304060fc40d980231672022c08180788047151c06980df09ee13cc0db84810db6086c2e581cb00ce08543d88103025a0b9c3c68023014a11920d9c6d906d206dc27e8425036506de06f81b38d4a021a0d8c20b16ed06961e681a50059032e3c2805480af055402b80071026046c40789a50262007c26c81d70d99015e4058155008a205408d820310a61f641ca852f00c2015c06581ad96b2003a0d2c0eb079a15cc02640c78296031a0aac06502a9067e003881282ab05540b7c0070d3d055654a819f02a9025e1e6855713f6164c3378c1b103a1d4c04b415582de06940aa881f0a1a001c409880b0aae2c1c4fd8c01075e0b6c33286790cde0b7c40e859301fa2aa460d879b10221d4c3c78451012e1fb4316828f04b20dca04bc59903f604a41f88b2506be22fc04b81e5190906960b78155103e0e740038c011026155c1d18b0713f6166416d86650cde0b843ec880b103a2aa440886f3109e06762c980239122008c1b4825f06e905560ce80eb152a05540b7419797de02b43cd41558a1a011440f84eb073a00b41f880071026202c40887ed0aae27ec2cc81550ffa065c40e85930cba1ab460c8548832f18b41f880070d6e03f42778191044e17f42248995095e08e4147416f8b2605ba0aac593032d00b6003815b06a200b40aa419f800e26ba0ceca950a6e1b940b74197800e204c40f88110fda2c1c31689a9078a1dec3bc87810f1e11444ca8a1915a21ac43d0416f901a207c003880b0a1a0bcc4d487ff00b223a430380fd10220c34326881d0e52171a026c16f05de07fc0f788bf0099065637281939026207c40581d310190646050802d805a0c020c5c8130fb220444b787ec800f019400341898e061bda079c04301e6142a0c2c4c30dda19b432e84a082cb18b40248466811f1c0c2dc400380060592000c08f0001060e344800082ff09fc000417d891a00020bdc907000105de26b800082e725ec0004027804e00020b3c2c50001058e13a800082c30924000415b8fca00020acc245000105562f5800082a31a74000414d888a00020a5c241000105265e78000827f000c24f413d870e000209cc285000104d61828000824f000c3f54125858e000208fc98d0001046e3198000822f2a7c0004115957a0002089c00305c90406318800081ff121400040fd8c5e000207cc8b1000103ae454800081cb000c16040e38556000206dc7df00010366353800081ab046c00040cf83ce0002066c6bf0001032645e8000818f287c00040c3887a0002060c8a7000102f644e800081772314000406580ca000205cc9ad000102de0018ae6815f000c33d40ad80061eb2055c0030b9902863128000813f2474000409d90f60002049c87500010246001889480eb1a0400040738c760002038c43b00010156001842e809f1a3c00040438882000201fc5e7000100e62f48000806717bc00040318be2000200fc6910001005e21a8000802310dc000400b8c7e0002003c81f002e001c000880f07aa2074317808f0fde0042003c007002e207c000880f003e002c3f68031103a304c663880d0dca22a463f88df102200cc295857f110e003c1208279113a0b2424740338e521eec32e85930d5a1ec40e7896d0dd63092018c0bb0085007e000801f101e1fbc3f483d5101a15fc40e803f009e09fc0b1401f8002203c3ec87ef101a00cc37287ed009e22a463f85b3044e253a00bc81f000e00e400b801f072200c42958209015a0cc40078279179220341c9864f1039005e00f8043126a20341c8881f00aa14ac1048017015a0cc422a800f04f2181202ac70516b60cea021c0010c5e230c4a140398fb2))) (q (q (ReplayFast.packedGroup 6 0x155c011880b007f0974018c0030c2e1bc441e86ec8047155c0118031079a00fa018c1fb00621fb2022c01b008e011440f404780360cec38283910baa07ec277840f0d6a26f2022c00308b600ac0ac89d10006155c3f686b710161abc2cb86ed0027164c0098175015d01061c881fb07c2103c08c87968063000c039839500c22c941af82808057204c2968c8f0291006e40f801b006200ac40682d1160d00c6018801b103e000c2ab804508b60fc43ec87ed0c2e27ec32c8047103a010411388ad0d661664025808d0e3e23ac0ba8ab10f160152025c0030aae185c45686b30b32023439686f5051d011e00183df15e6011c0dc8a790b2a037c02a87850d561caa023c0030c2e1f9c38787b10f0a1e340238055016e234c0e68804808f000c30b855711d6272c27c80df089a1b544c38bd08083000c02285d509de01cc05082fb0602010420d831500ee272c4de8815071a04845e982bd001d01162ea800b06a2056c1c782a5179609bc4de8411099500c6015801b006200fc40f40318056006c00485d5103e0d44001855702b6002c4fd865905f600c4440841b0126272c23a846d0a26205201dc3e1079a0e3c5de841115c606aa015c02b000500be1e6800d01d61504026401b9026207c00d8016805b1aa4001401b8006006c3b9863d00571b94371848f0172274200dc003029602ec3548090802f13240b98a948013000c40589290fd9001e008850a8007019400180070012005640f83d3101d00260048003000e204c40f880f02de076c0988067005a07f41d780fd0dc616440a78015010e003c07383fc802b1d9c26c85b6800700540048003000e204c40f856517fa001c40989350c3d005600a800903f6000c1c8802b000e204c40f87ed102218b400d802f103a2bcc01d8815002e19bc19986a50d5a278200bc39103f600ec40a800710262bcc2ea86ad002e103c26d89bc807704742928b43038100be1c880fd0e062e1419d83af031e1bc432c854702f200ec4a1401b802a20440038813103e0024001802b0fda155c4fd86f10cb2006c40e87050c560cea00dc3af103e001c0fd839101fa165c5458815023a30c440683b909de006c2078161137a0f9c007807701ce03440b680a9041a21a2011c0f51039005e1ab89f2802b002400180071026017c0294009800e14c44078017002a000c011881f00120dc40038813000e159437883c30fb220443f68199109e18b4024893916320f1c3fe890b0222012c56d8741064a2072011c017103e001c40987d9078e01e200bc0070a62203c00a8003002e008c10180071026207c3ec880d102200243f6862d009201bc2a385730b061bb411d8a3f109e123c0a0804b0c962074356802f0d76012409f8213042a2b6c36d833909ce13d458c8890805f0504235840b0d822b6a011c0071452204c1f0881f0fb21fb4408862d0092008c16c83a304a20e3407d8939026e035c06f81af100203f440e866f065a03d41998adb0285008e37283cd040603ac371848f0b0601fc02c848103460c04017816b01ed005e00a80030406130400b819f0202116c003881f0fb21fb4406806f0a8e15cc2c18a3f0476123c052864b103a01e457984e50b3625d44e5801d156d005e0cf881f0dca0f34260810108b6080c3ec87ed008a0e8c01186590dc61bb424785470a9e005c268804f096a11e440e8481102a18a435280d3125e1c3c065889880470f343728045074613043f6810108b601e42cf8117044e008c40e86290cde0cb442c8701051d011637180eb091e160c00b84d1096d0056003800302de017c00a8009031500560b7805f002a05bc02f80031452067c40f83cd073a001c2ab859913f62c1c29887d90fda20442cb88cd0c5a01240c283c5103a1dec00d878f044e11441838468802b067c40f803f0baa001c2ab8599007e005429887d90fda20442cb862d030a207400d822715be2c7c456808c808301c40b08030807f155c11d880c80771e74292808e80070194001402d877e076a011c1470e061364200813502e21a0c0d383ac8037001c07e84ef000b007c0c840038006001c409881f0aca202c1e9880f000a1fb400d88110de21bb41e187fd00462074356865d0cda159401680e10302061c05f879b0b3a1c6c0238339098e029a016ca690a021e6c21280be80470554025401b8202001c40985650dda196402288151396106c01f40058006207c00388130aca2ff408d800707a6203c409856502aa001400ac6ed0de219641d7802c800b202c0ac80a50fb2026440e4003804600ec00180071026203c40588110fda01f4098862d01fa001400a850d128500562ff825106ea0dec1b588af036a2122002c0fd002a11242fe40038076008c00381551026202c40f88110fda18b40018129000a0e8c00d881d0cde0cb407a828b0d4a08a42a78aff090e1e6c055878f0336167c05f84510029006e00d845501fa17f200dc70301fa080c00385250b7212941c280d4800b001c40983f1009620745798005141e0bcc35281b5108609545f780ab090e0c84534842504f90016002801b078a1df4077804100ae1c5c085837680832bcc21283210169006e57986ef1676194c24387a1003603bc38e80ab0335006e316842500822264235801b0d820a52002c62d01120f143bd878f08a2005405f800503361a9405640898c5a) (ReplayFast.packedGroup 6 0x1ba400287d90032004c0f08a2d02ba005c54a86e3005602f418c4017803e01cc017801680331fa40094005800226d401080030fb200140bf88110c2a006c01180191029008e001851d101614543f6401b80021ba44d2800d8d6e002e093801f02b600e2002c0010dd20e5c2d18009000a004c006800b1529004e000880e801b000c3ec88111076078440587ed1856054c636400b8012007c00d807302e600bc26440098002129a002c0030d6e049c06c80e301b6075c25180b280030004002802d0df900160068005000200b4004881d0006004c11880030016115c64940138006002c408880b04ba004c40a887f0dae1dc2009c0031016097438182090a4a16e42a380308013082440e84ef0012004c2874009803e1c0c141810900110036006802180ca207a006c00500160034010859b0b3e000c40887d90896184c57486a30d561cb425e87b08043000c005800d000a185c00088110fb22074225804915d2059425c849300420b6401982570a72008c1e1883f169a21b43d88a090f4a028a011c0030016003428680051022112c3ec800115d212e401080330a72151c38182030b7e14cc2788083119a309a010c703003e13bc367400d805a0032009c01f0e060fa408289bc801b000c00286170002002c40888150fb22074381800d05b200cc00185470016204422b85f715d2118425c8813018a16ea006c001103a1c0c3ec8005050613bc006800309de007c381800b1022012430b84570d5e1b3c23084b909be204c23589bd083a197c0cc8b190025003600083990c220022002c005001a0a5c001400d805a001440e87ed0002049c0068003001620443ec8019825e202a006c7030016009c1128a56800b000440a802d0fda20740938069103e001400683c3006a1bba006c703040600844098069103e0d7c005800d101606ac1c78027031e19641ff400d80d2207c38181d3101a082c34140058fda2074093801f14890006032802d001a0004001881f103a155c37886ed0cb200144c883c3101a00f44058019007e1fb200cc127012d0016001881f0aae002c40886ed0cb21bc41d784f1103a04a422b83f109de001400c8391152a2ecc618880d0e9e07ec20789bd07ce0fa403b80c9001e059c434401980061fb42ab86150b321bb4405825d0d661abc00c87fd00461314565402380061acc12e84af0e362b1c05f40198b32164c04d8c2b015d0036016800d0002002c40f88110fb2155c37886ed00320f0c4c888cd101a00ec3f640198006000400588110fb2207c2ab86150032213c51f85990de20ebc27883f1000a1fb402486b3068500662628a3c801b00b40064005801620741af8004801b0004278800b103e207440588110fb226a42ab8b07008a166442783af001a0d7c00283a305a20b6c33282e10de60672006c00109e2011400c400180ca204c01680010046003201ec3cd0081008e001800b08ae2dac54a400d80460034000403781a62772006c0030016207c40887d90fda207441d8049001a0b640198547006e106c01e80d30a1500f62d38950806f000c2fb816480671bb446686f0801b1f6401984ef003e0032019c0030016115c0ea8a950fea04da006ca95001a1754005802b029603040b183010dce104403b8545137a02545e981c28057000c22b802b0b1215dc2478183129900be0a580388057000c22b80f3129900362ea86e30dca05f4006848f09921162011c02d102600040018127071e20741af80ff0016115c2cb88151766027c007400180ca0004001800b08ae204c3fb8a9480030004011800b0006207c40887d9174e1acc6354023805a00661cc8003001620ec1f8881f0fda202c40887d9103a002412e8599079a1acc16c882709de00bc0468971081d00060008812800b056c40e812700090006001881f0d522a5440e812706be00041ca811f0032157c4cb86ed075e0f0c32c815b02a20c0404e805b010100660018521072a002c4088615191e07ec45588630a12055c50a8589091e106c01b83030c9629942354001903a0d7c09387d900022e9c60084b9003e1b32000c80b103a049c00c8311101a00045ea401980060d7c00585d5003e036c0ad830100860bec03b888100c60a9a005c0650016207a009c0dd078e1be2005c02d0032004c005881d17fa008a00cc019001615944094019802604e4005803d0a8e15ec028401180220062009ca950026207a00cc07302ed004e00c800b0056002c02380330a1a116c3f680030abe1bc4376880b10260f0c35486af0025011e0058c0102b100ce1c88047023a057a015c1730022157c37886ed07520f0c32c814b0065006654a881f0a1a002c22d804b06e200ac00c80030abe1f6440987ed01ba075430b8a09026628fc47640198056012c0058813071e1f640ea80dd16b60064406404b801600ac022c7d91026044c405401b82e6034c28f801a805705cc069851f0016006e1a287d88017006c005802b0a5e13642c6400b903e006c0058045040600b440e817f019e203416887f2808b008c015c02d1039008e03980a48017000c00d82030fda008c4e8838f0016295c381835f044a105a011c00300361fb401189d10056051403a804f032a123a015c85b000e04f4264402380061fb400580a513a1006e00d802b008a207c0fd8023152a011e1c8811d1372017421f40238006)) (q (ReplayFast.packedGroup 4 0xb0c1d786e50dc60bfc03f848e801b1a7c03440098012058400740098002000c00280090026019c0ed8015001e0ebc0fe807b029e04942c840098002000c34f40079026000e0028011000a000c003800d0026002419b8c8f037e207c1fd81c90d6613b2004c005000e323c0098009103a01a40df800d0dfa2a340028c8f16d20392006c00d000a00460038c8f0026002403483b2801b00140038c8f002600340df87b9103d0036002800701d203c440e87ed0016049c007801f005d001e032800700260024321885a800f004c00680110d6e0a0c00383d5103d00460088009002615fc37e4011800a0024012400d80ca0032003c0050006002441c852b000e221c0668647029a003a006c013001a0014004852b103e257445a400d8fda0014004881d1072049c005817702b605ec06140098042000c3548009001a000465c880e801b165c40e8003000a004422b806c801700044d240098012207400587ec800b000c4e88001136a008400186b70fb200140bf84571022185400680130afe1acc3f68049002e2054225887715d2167c2498c03159a0cd40ee8c83003a0a5456d80b1027d005e04280370519003600187d9000a05fc40886150dd213c40068013049e1acc5a686ef0cf2005c40a844b00d60cbc4f04017800605fc09d40058002) (ReplayFast.packedGroup 2 0x380130256000c000881d001a004c00780030012004c0148001000600140338015191205ac37181fd01ce16440d040098006000440e800d00160022007c003049e076a004c0030002207400680130012207400f80010006052c03381db002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477558 : (runProg 6 (evenMask 217) (s2477558,get4 s2477558 0) p2477558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h28 h31 h44 h58 h60 h63 h64 h90 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2477558 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1637,(R (R Z2643 u113 113) u119 119)⟩,⟨(R Z295 u69 69),(R Z969 u67 67),Z1869,Z2780⟩,⟨Z497,Z1128,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3306⟩,⟨Z664,Z1384,Z2369,Z3604⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4035,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z843 65),Z1725,(R u60 Z2661 60)⟩,⟨(R u7 Z342 7),Z1014,(R Z1931 u166 166),Z2800⟩,⟨Z535,Z1184,Z2253,Z3351⟩,⟨Z701,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u47 (R Z2404 u39 39) 47),Z3670⟩⟩,⟨⟨⟨Z157,Z4132,Z157,Z157⟩,Z897,Z1758,Z2692⟩,⟨(R u1 Z396 1),Z1053,Z2026,Z2875⟩,⟨Z577,Z1205,(R u125 (R u101 Z2310 101) 125),Z3427⟩,⟨(R u71 Z748 71),Z1516,(R u57 Z2490 57),Z3769⟩⟩,⟨⟨Z187,Z932,Z1831,Z2758⟩,⟨Z458,Z1096,(R Z2059 u103 103),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R Z621 u5 5),Z1227,Z2346,Z3505⟩,⟨Z777,Z1580,(R (R Z2567 u58 58) u178 178),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z803,Z1644,Z2648⟩,⟨(R u7 Z305 7),Z976,(R u101 Z1891 101),Z2786⟩,⟨Z505,(R u55 (R u7 Z1139 7) 55),(R (R Z2167 u105 105) u122 122),(R (R Z3313 u124 124) u127 127)⟩,⟨Z671,(R (R Z1391 u89 89) u123 123),Z2373,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,Z865,Z1729,(R u60 Z2665 60)⟩,⟨(R u71 Z361 71),Z1020,(R u101 Z1935 101),(R u63 (R u55 Z2811 55) 63)⟩,⟨Z546,Z1193,Z2260,Z3380⟩,⟨Z705,(R u125 Z1489 125),(R u47 Z2444 47),Z3696⟩⟩,⟨⟨⟨Z161,Z4142,Z161,Z161⟩,Z909,Z1765,(R Z2699 u124 124)⟩,⟨(R Z410 u137 137),Z1067,Z2031,(R Z2906 u119 119)⟩,⟨Z588,Z1212,Z2330,Z3446⟩,⟨Z761,(R Z1526 u26 26),(R u57 Z2503 57),Z3820⟩⟩,⟨⟨Z261,(R Z943 u3 3),(R (R Z1843 u44 44) u164 164),Z2765⟩,⟨Z470,(R Z1102 u150 150),(R u57 Z2074 57),Z3158⟩,⟨Z628,(R u57 Z1250 57),Z2351,Z3521⟩,⟨Z782,Z1585,(R (R Z2589 u113 113) u122 122),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4022 u26 26) u90 90),Z35,Z35⟩,(R u1 Z814 1),Z1654,(R u60 Z2652 60)⟩,⟨(R u71 Z321 71),(R (R Z994 u28 28) u148 148),Z1905,Z2792⟩,⟨(R Z519 u3 3),(R u71 Z1161 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨Z679,Z1426,Z2377,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4075,(R u65 Z70 65),(R u65 Z70 65)⟩,Z877,(R Z1737 u33 33),Z2676⟩,⟨(R u71 Z366 71),Z1025,(R u101 Z1939 101),(R u63 (R u55 Z2821 55) 63)⟩,⟨Z557,Z1197,(R Z2270 u124 124),Z3386⟩,⟨(R u7 Z716 7),Z1502,Z2479,Z3706⟩⟩,⟨⟨⟨Z178,Z4154,Z178,Z178⟩,Z917,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2710 37)⟩,⟨(R (R Z436 u89 89) u105 105),Z1076,Z2048,(R Z2910 u119 119)⟩,⟨Z595,Z1219,Z2336,Z3472⟩,⟨Z769,Z1534,Z2547,Z3825⟩⟩,⟨⟨(R Z270 u5 5),Z950,Z1854,Z2769⟩,⟨Z481,Z1114,Z2117,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z637,Z1341,Z2358,Z3548⟩,⟨Z788,Z1606,(R Z2593 u122 122),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4028 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z827 1),Z1658,Z2657⟩,⟨(R u7 Z335 7),Z999,(R u37 Z1910 37),Z2796⟩,⟨Z525,(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3324⟩,⟨Z697,(R (R Z1444 u90 90) u124 124),(R u63 (R u47 Z2392 47) 63),Z3663⟩⟩,⟨⟨⟨Z152,Z4108,Z152,Z152⟩,Z887,Z1753,Z2683⟩,⟨Z386,(R Z1046 u5 5),Z2011,(R u55 Z2862 55)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1201,(R u47 (R u37 Z2278 37) 47),Z3417⟩,⟨(R u71 Z736 71),Z1509,(R Z2484 u111 111),Z3754⟩⟩,⟨⟨⟨Z183,Z4163,Z183,Z183⟩,Z922,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2753⟩,⟨Z447,Z1089,Z2054,(R u57 Z2928 57)⟩,⟨Z599,Z1223,Z2342,Z3495⟩,⟨Z773,Z1541,(R (R Z2562 u58 58) u178 178),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨Z288,Z958,Z1865,Z2773⟩,⟨(R Z491 u90 90),Z1123,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3199⟩,⟨Z652,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2365,Z3599⟩,⟨Z795,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4009,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,Z1639,(R (R Z2644 u113 113) u123 123)⟩,⟨(R Z296 u69 69),Z970,Z1870,Z2781⟩,⟨Z499,Z1129,(R (R Z2164 u105 105) u122 122),Z3310⟩,⟨Z665,(R Z1388 u89 89),Z2370,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z849 65),Z1726,(R u60 Z2662 60)⟩,⟨(R u7 Z343 7),Z1017,(R u101 Z1932 101),(R u55 Z2807 55)⟩,⟨Z538,Z1187,Z2254,Z3353⟩,⟨Z702,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2435,Z3689⟩⟩,⟨⟨⟨Z158,Z4134,Z158,Z158⟩,Z902,(R Z1760 u97 97),(R Z2694 u124 124)⟩,⟨(R u1 Z398 1),Z1054,Z2028,(R (R Z2885 u64 64) u184 184)⟩,⟨Z578,Z1206,(R u101 Z2311 101),Z3430⟩,⟨(R Z754 u111 111),Z1520,(R u57 Z2493 57),Z3773⟩⟩,⟨⟨(R Z189 u67 67),Z935,(R (R Z1839 u44 44) u164 164),Z2760⟩,⟨(R Z461 u26 26),(R Z1097 u150 150),(R Z2060 u103 103),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R Z623 u5 5),Z1228,Z2347,Z3506⟩,⟨Z778,Z1581,Z2579,(R (R Z3962 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4017 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,Z1647,(R u60 Z2649 60)⟩,⟨(R u7 Z314 7),Z982,(R u101 Z1892 101),Z2788⟩,⟨Z509,(R u55 (R u7 Z1145 7) 55),(R (R Z2168 u105 105) u122 122),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z674 u142 142),(R Z1392 u123 123),Z2374,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4057,(R u65 Z66 65),(R u65 Z66 65)⟩,Z868,Z1732,Z2666⟩,⟨(R u71 Z362 71),Z1021,(R u101 Z1936 101),(R u55 Z2813 55)⟩,⟨Z547,Z1194,Z2262,Z3382⟩,⟨(R u7 Z707 7),(R u125 Z1493 125),Z2450,Z3699⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4143,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z911 u90 90),Z1773,Z2700⟩,⟨(R u65 Z415 65),(R Z1072 u69 69),(R Z2033 u39 39),(R Z2907 u119 119)⟩,⟨Z591,Z1213,Z2332,Z3449⟩,⟨Z764,Z1528,(R u57 Z2506 57),Z3821⟩⟩,⟨⟨Z264,Z945,(R (R Z1844 u44 44) u164 164),Z2766⟩,⟨Z473,Z1103,(R u57 Z2076 57),Z3178⟩,⟨Z631,(R u57 Z1251 57),Z2353,Z3524⟩,⟨Z783,Z1590,(R Z2590 u113 113),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4025 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z819 1),Z1655,Z2653⟩,⟨(R u71 Z330 71),(R (R Z995 u28 28) u148 148),(R u37 Z1906 37),Z2793⟩,⟨Z520,(R u71 Z1163 71),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3321⟩,⟨Z680,Z1428,(R u63 (R u47 Z2385 47) 63),Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,Z880,Z1749,Z2677⟩,⟨(R u71 Z367 71),Z1028,(R u101 Z1940 101),(R u63 (R u55 Z2824 55) 63)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1198,(R Z2273 u124 124),Z3388⟩,⟨(R u47 (R u7 Z720 7) 47),Z1503,Z2480,Z3742⟩⟩,⟨⟨⟨Z179,Z4156,Z179,Z179⟩,Z918,Z1799,(R u55 (R u37 Z2712 37) 55)⟩,⟨Z440,Z1080,Z2049,Z2911⟩,⟨Z596,Z1220,Z2339,Z3475⟩,⟨Z770,Z1535,Z2548,Z3854⟩⟩,⟨⟨Z284,Z952,Z1858,Z2770⟩,⟨Z484,Z1115,Z2124,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),Z1355,Z2359,Z3550⟩,⟨Z790,Z1620,Z2594,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4029 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z830 1),Z1712,(R u60 Z2658 60)⟩,⟨(R u7 Z339 7),Z1002,(R u37 Z1911 37),Z2797⟩,⟨Z526,(R Z1177 u119 119),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3325⟩,⟨Z698,(R (R Z1446 u90 90) u124 124),(R u63 (R u47 Z2394 47) 63),Z3665⟩⟩,⟨⟨⟨Z153,Z4109,Z153,Z153⟩,(R Z889 u26 26),Z1754,Z2685⟩,⟨Z387,(R Z1047 u5 5),Z2022,(R u55 Z2863 55)⟩,⟨Z573,Z1202,(R u37 Z2285 37),Z3420⟩,⟨(R u71 Z739 71),Z1510,(R Z2485 u111 111),Z3756⟩⟩,⟨⟨Z184,Z924,Z1818,Z2754⟩,⟨Z451,Z1091,Z2055,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z602,Z1224,Z2343,Z3496⟩,⟨Z774,Z1542,(R (R Z2563 u58 58) u178 178),Z3944⟩⟩,⟨⟨Z290,Z961,Z1866,Z2776⟩,⟨Z493,Z1124,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨Z656,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2366,Z3601⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2630,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4012,(R u1 Z15 1),(R u1 Z15 1)⟩,Z801,Z1641,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨(R Z298 u69 69),Z971,(R u37 Z1885 37),Z2783⟩,⟨Z500,(R u7 Z1132 7),(R Z2165 u105 105),(R (R Z3311 u124 124) u127 127)⟩,⟨Z668,(R (R Z1389 u89 89) u123 123),Z2371,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z859 u89 89) u113 113),Z1727,Z2663⟩,⟨(R u7 Z344 7),Z1018,(R u101 Z1933 101),(R u63 (R u55 Z2808 55) 63)⟩,⟨(R Z541 u67 67),Z1189,Z2256,Z3359⟩,⟨Z703,(R (R Z1472 u61 61) u157 157),(R u47 Z2437 47),Z3690⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z903,(R Z1761 u97 97),(R Z2697 u124 124)⟩,⟨(R u1 Z401 1),Z1056,Z2029,Z2902⟩,⟨Z579,Z1209,(R u125 (R u101 Z2322 101) 125),Z3443⟩,⟨Z758,(R Z1521 u26 26),(R u57 Z2497 57),Z3811⟩⟩,⟨⟨(R Z190 u67 67),(R Z938 u3 3),(R (R Z1840 u44 44) u164 164),Z2762⟩,⟨(R Z465 u26 26),(R Z1098 u150 150),(R u57 Z2067 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z625 u5 5),Z1233,Z2348,Z3517⟩,⟨Z779,Z1582,Z2580,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,Z1651,Z2650⟩,⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z989,(R u101 Z1901 101),Z2790⟩,⟨Z512,(R u55 (R u7 Z1148 7) 55),Z2170,Z3317⟩,⟨(R Z675 u142 142),(R (R Z1393 u89 89) u123 123),Z2375,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4061,(R u65 Z68 65),(R u65 Z68 65)⟩,Z871,(R Z1734 u33 33),(R u60 Z2667 60)⟩,⟨(R u71 Z364 71),Z1022,(R u101 Z1937 101),(R u63 (R u55 Z2815 55) 63)⟩,⟨Z548,Z1195,Z2264,Z3384⟩,⟨(R u7 Z710 7),(R Z1494 u89 89),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3701⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4145,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z914 u90 90),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u55 (R u37 Z2703 37) 55)⟩,⟨(R u65 Z418 65),(R Z1073 u69 69),(R Z2034 u39 39),(R Z2908 u119 119)⟩,⟨Z592,Z1215,Z2333,Z3469⟩,⟨Z765,Z1529,(R Z2511 u33 33),Z3823⟩⟩,⟨⟨Z267,Z947,Z1848,Z2767⟩,⟨Z477,Z1105,(R u57 Z2080 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z632,(R u57 Z1253 57),Z2354,Z3525⟩,⟨Z785,Z1591,(R (R Z2591 u113 113) u122 122),(R (R Z3981 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4026 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z821 1),Z1656,(R u60 Z2655 60)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z996 u28 28) u148 148),(R u37 Z1907 37),Z2794⟩,⟨Z522,(R u71 Z1167 71),(R (R Z2218 u105 105) u111 111),Z3322⟩,⟨Z685,Z1437,(R u47 Z2386 47),Z3651⟩⟩,⟨⟨⟨Z87,Z4105,Z87,Z87⟩,Z883,Z1750,Z2679⟩,⟨(R u71 Z368 71),Z1032,(R u101 Z1941 101),(R u55 (R Z2829 u39 39) 55)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1199,(R Z2275 u124 124),Z3390⟩,⟨(R u47 (R u7 Z723 7) 47),Z1504,(R Z2482 u111 111),Z3746⟩⟩,⟨⟨⟨Z181,Z4158,Z181,Z181⟩,Z919,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u55 (R u37 Z2716 37) 55)⟩,⟨Z441,Z1083,Z2051,(R u57 Z2926 57)⟩,⟨Z597,Z1221,Z2340,Z3488⟩,⟨Z771,Z1536,Z2551,Z3866⟩⟩,⟨⟨Z285,Z954,Z1859,Z2771⟩,⟨(R Z487 u90 90),Z1119,Z2126,(R u125 Z3187 125)⟩,⟨(R Z649 u69 69),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2361,Z3551⟩,⟨Z791,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u55 Z2606 55),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4030 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z833 u145 145),Z1723,Z2659⟩,⟨(R u7 Z340 7),Z1009,(R u37 Z1913 37),Z2798⟩,⟨Z529,Z1182,Z2250,Z3327⟩,⟨Z699,Z1447,(R u63 (R u47 Z2398 47) 63),Z3666⟩⟩,⟨⟨⟨Z155,Z4110,Z155,Z155⟩,Z891,Z1755,Z2686⟩,⟨(R u1 Z389 1),Z1050,Z2023,(R u55 Z2866 55)⟩,⟨Z574,Z1203,(R u47 (R u37 Z2291 37) 47),Z3424⟩,⟨(R u71 Z742 71),Z1514,(R Z2486 u111 111),Z3757⟩⟩,⟨⟨Z185,Z926,Z1819,Z2755⟩,⟨Z453,Z1093,Z2056,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z605,Z1225,Z2344,Z3500⟩,⟨Z775,Z1546,(R (R Z2565 u58 58) u178 178),Z3951⟩⟩,⟨⟨Z291,(R Z964 u67 67),Z1867,Z2777⟩,⟨Z494,Z1126,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3304⟩,⟨Z659,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2367,Z3602⟩,⟨Z797,Z1634,(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R Z3999 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4013,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z802,Z1642,Z2647⟩,⟨(R u7 Z304 7),Z973,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2784⟩,⟨Z503,(R u7 Z1135 7),(R (R Z2166 u105 105) u122 122),(R (R Z3312 u124 124) u127 127)⟩,⟨Z669,(R (R Z1390 u89 89) u123 123),Z2372,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,Z864,Z1728,(R u60 Z2664 60)⟩,⟨(R Z360 u136 136),Z1019,(R u101 Z1934 101),(R u55 Z2810 55)⟩,⟨(R Z545 u67 67),Z1191,Z2258,Z3373⟩,⟨Z704,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u47 Z2439 47),Z3691⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,Z906,(R Z1763 u97 97),(R Z2698 u124 124)⟩,⟨(R u1 Z402 1),Z1058,Z2030,Z2903⟩,⟨Z581,Z1210,Z2329,Z3445⟩,⟨Z759,(R Z1525 u26 26),(R u57 Z2499 57),Z3816⟩⟩,⟨⟨Z247,(R Z940 u3 3),(R (R Z1842 u44 44) u164 164),Z2764⟩,⟨Z467,(R Z1099 u150 150),(R u57 Z2070 57),(R (R u125 Z3155 125) u127 127)⟩,⟨Z626,(R u57 Z1248 57),Z2349,Z3519⟩,⟨Z780,Z1584,(R (R Z2588 u113 113) u122 122),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4019 u26 26) u90 90),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z811,Z1653,Z2651⟩,⟨(R u71 Z320 71),(R (R Z992 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2791⟩,⟨(R Z515 u3 3),(R u71 Z1158 71),(R u47 Z2188 47),Z3318⟩,⟨(R Z678 u142 142),Z1425,Z2376,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,Z876,(R Z1735 u33 33),Z2674⟩,⟨(R u71 Z365 71),Z1023,(R u101 Z1938 101),(R u63 (R u55 Z2817 55) 63)⟩,⟨Z551,Z1196,Z2267,Z3385⟩,⟨(R u47 (R u7 Z714 7) 47),Z1500,Z2475,Z3703⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4153,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z915 u90 90),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2706 37)⟩,⟨(R u65 Z424 65),(R Z1075 u69 69),(R Z2035 u39 39),(R Z2909 u119 119)⟩,⟨Z593,Z1217,Z2335,Z3470⟩,⟨Z768,Z1530,Z2541,Z3824⟩⟩,⟨⟨(R Z269 u5 5),Z948,Z1852,Z2768⟩,⟨Z479,Z1112,(R Z2086 u33 33),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z635,(R u57 Z1254 57),Z2356,Z3545⟩,⟨Z787,(R Z1603 u127 127),(R (R Z2592 u113 113) u122 122),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4027 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z823 1),Z1657,(R u60 Z2656 60)⟩,⟨Z334,Z997,(R u37 Z1908 37),Z2795⟩,⟨Z523,(R u71 Z1169 71),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3323⟩,⟨Z695,(R (R Z1443 u90 90) u124 124),(R u63 (R u47 Z2388 47) 63),Z3661⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R Z885 u26 26),Z1752,Z2680⟩,⟨(R u71 Z370 71),Z1041,Z1957,Z2859⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1200,Z2276,Z3413⟩,⟨(R u71 Z733 71),Z1508,(R Z2483 u111 111),Z3752⟩⟩,⟨⟨⟨Z182,Z4160,Z182,Z182⟩,Z921,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2736 101)⟩,⟨Z444,Z1087,Z2053,(R u57 Z2927 57)⟩,⟨Z598,Z1222,Z2341,Z3491⟩,⟨Z772,Z1540,Z2560,Z3868⟩⟩,⟨⟨Z287,Z956,Z1861,Z2772⟩,⟨(R Z490 u90 90),Z1120,Z2135,(R u125 Z3188 125)⟩,⟨(R Z651 u69 69),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2362,Z3598⟩,⟨Z794,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u55 Z2613 55),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4032 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),Z1724,Z2660⟩,⟨(R u7 Z341 7),Z1011,(R u37 Z1915 37),Z2799⟩,⟨Z531,Z1183,Z2251,Z3328⟩,⟨Z700,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u63 (R u47 Z2401 47) 63),Z3668⟩⟩,⟨⟨⟨Z156,Z4112,Z156,Z156⟩,Z894,Z1757,Z2689⟩,⟨(R u1 Z395 1),Z1051,Z2025,(R u55 Z2869 55)⟩,⟨Z575,Z1204,(R u37 Z2294 37),Z3425⟩,⟨(R u71 Z745 71),Z1515,Z2487,Z3767⟩⟩,⟨⟨Z186,Z928,Z1822,Z2757⟩,⟨Z455,Z1094,Z2057,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z609,Z1226,Z2345,Z3501⟩,⟨Z776,(R Z1548 u90 90),(R (R Z2566 u58 58) u178 178),Z3958⟩⟩,⟨⟨Z293,(R Z966 u67 67),Z1868,Z2778⟩,⟨Z496,Z1127,(R (R Z2142 u58 58) u170 170),Z3305⟩,⟨Z662,Z1373,Z2368,Z3603⟩,⟨Z798,Z1636,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477558 ok2477558)
