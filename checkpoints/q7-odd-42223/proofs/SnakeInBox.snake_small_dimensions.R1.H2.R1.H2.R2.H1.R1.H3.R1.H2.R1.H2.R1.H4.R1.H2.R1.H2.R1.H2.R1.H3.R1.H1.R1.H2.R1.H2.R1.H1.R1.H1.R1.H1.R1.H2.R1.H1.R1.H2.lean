import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2331633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 57349) (lf 57349)) (lf 1384489) (lf 7315497029) (lf 1153054011731837136)) (node (node (lf 1140957193) (lf 12215222316) (lf 1140957193) (lf 1140957193)) (lf 12819226795) (lf 999917328870719638) (lf 3187075)) (node (node (lf 119309428007061) (lf 15033172035) (lf 119309428007061) (lf 119309428007061)) (lf 12953526455) (lf 140202699612375) (lf 3309867)) (node (lf 35736342749213) (lf 11806208975238779502624) (lf 68727060930667) (lf 3539301))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (lf 101166412513416) (lf 647239) (lf 17114816731)) (node (node (lf 1204243) (lf 12483739706) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 14698569883) (lf 3227913)) (node (node (lf 120407194837147) (lf 1884232) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272302936090) (lf 141302345441441) (lf 3440961)) (node (lf 106113677910173) (lf 565315) (lf 110016824881924623630434348) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 102265050841116) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 132505178579089) (lf 140754468946140)) (node (node (lf 46730922074117) (lf 12482797626) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607917) (lf 51132995575837) (lf 3277079)) (node (node (lf 85837127663781805736230924) (lf 14363033684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311901) (lf 15839568068) (lf 3162443)) (node (lf 8265006124671624773784) (lf 1630279) (lf 130307497500845) (lf 3416479))) (node (node (node (lf 647185) (lf 12215189544) (lf 647185) (lf 647185)) (lf 1062946280693907596) (lf 1531274456545656852) (lf 141304359002353)) (node (node (lf 118209782210711) (lf 12885549120) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 139103322218653) (lf 3359011)) (node (node (lf 2080595991) (lf 138553498501216) (lf 2080595991) (lf 2080595991)) (lf 140200686117023) (lf 62129453998121) (lf 3195229)) (node (lf 55528088969221) (lf 876611) (lf 140203773485287) (lf 12482723847)))) (node (node (node (node (lf 286727) (lf 16107044871) (lf 286727) (lf 286727)) (lf 57727112224777) (lf 14027432133) (lf 1153054011731607728)) (node (node (lf 3288604689) (lf 13087637548) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 123709622493337) (lf 3285391)) (node (node (lf 7969822186296669536392) (lf 1884355) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 1843297) (lf 3178801)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 68726792478765) (lf 3457387))) (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 1695943) (lf 2072701)) (node (node (lf 10134659219) (lf 1491016) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 53332555817045) (lf 3244301)) (node (node (lf 120409073901723) (lf 14227767375) (lf 120409073901723) (lf 120409073901723)) (lf 1126004372998078634) (lf 9445746397716005126304) (lf 3547567)) (node (lf 123708011454623) (lf 1728707) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 83572548509830) (lf 10469572636) (lf 83572548509830) (lf 83572548509830)) (lf 1053944579064422562) (lf 14430150867) (lf 141304358985919)) (node (node (lf 10537345173) (lf 13893058618) (lf 10537345173) (lf 10537345173)) (lf 132503030800529) (lf 105181121517887267174711324) (lf 3408153)) (node (node (lf 88521223348365) (lf 131955623329876) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244527) (lf 15973802182) (lf 3293515)) (node (lf 1335331) (lf 57729796874309) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 647199) (lf 13087604776) (lf 647199) (lf 647199)) (lf 4228259887) (lf 121510330671253) (lf 141304358904001)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (lf 1507506) (lf 139103053652125) (lf 3178789)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 7449976939) (lf 3277151)) (node (lf 1324083581899038726) (lf 1794253) (lf 1974385) (lf 548871)))) (node (node (node (node (lf 1335431) (lf 2080775) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 14832738501) (lf 1728691)) (node (node (lf 14026940557) (lf 116559775957036) (lf 14026940557) (lf 14026940557)) (lf 35737416622121) (lf 6241869851) (lf 3350935)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 12416524441) (lf 12986944728738600452128) (lf 3326269)) (node (lf 53328528777233) (lf 141300197695649) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 62128917192781) (lf 208915598639164)) (node (node (lf 14161240211) (lf 1753270) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 68725718605853) (lf 3244303)) (node (node (lf 981886983952621714) (lf 15301640271) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026797) (lf 59930430971973) (lf 3342661)) (node (lf 123705863938193) (lf 55531042086981) (lf 139104396091621) (lf 3449251))) (node (node (node (lf 9887797121270329483268) (lf 14362574876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416805) (lf 14430134419) (lf 140204578824383)) (node (node (lf 1237015) (lf 125356808634426) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 139103053766869) (lf 3195163)) (node (node (lf 990879889489084564) (lf 15302574180) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115691405495) (lf 7584161893) (lf 3244369)) (node (lf 1306066984232058915) (lf 12101532526851584983048) (lf 1957999) (lf 10469212167))) (node (node (node (lf 1302673) (lf 116559507521576) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 990909030104334484) (lf 141304224555201)) (node (node (lf 1261025489527685140) (lf 138551351017536) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1507476) (lf 9298154428528259072156) (lf 3227943)) (node (node (lf 14966595743) (lf 2080998) (lf 14966595743) (lf 14966595743)) (lf 7084410014100092207262) (lf 16040960235) (lf 3440993)) (node (lf 100617059377319) (lf 1925339) (lf 13577312605488510992464) (lf 1105992)))) (node (node (node (node (lf 106663500726406) (lf 94568200896536) (lf 106663500726406) (lf 106663500726406)) (lf 101716168335497) (lf 14832738445) (lf 16980599019)) (node (node (lf 11879587985) (lf 15436447788) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 16846135515) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 14227767368) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 123710025212065) (lf 3309887)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 68726792429613) (lf 3309935))) (node (node (node (lf 1122313) (lf 17046896664) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 101553901283135817486237712) (lf 141304224768221)) (node (node (lf 46730922074131) (lf 16107618416) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 68725987057741) (lf 3391763)) (node (node (lf 85835946946058649289785356) (lf 16912449615) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860077) (lf 1603338648727093284) (lf 3408201)) (node (lf 123708011454617) (lf 97926681115943859833552900) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 112160656195725) (lf 131951865233436) (lf 112160656195725) (lf 112160656195725)) (lf 90673421238059478307651596) (lf 51132995510293) (lf 1153061709118554302)) (node (node (lf 100615985504407) (lf 17047175226) (lf 100615985504407) (lf 100615985504407)) (lf 1532083) (lf 139103322218709) (lf 3522845)) (node (node (lf 1302559) (lf 2080982) (lf 1302559) (lf 1302559)) (lf 106115691372719) (lf 7047258153) (lf 3490133)) (node (lf 24741763391523) (lf 745549) (lf 132507192090855) (lf 11543085063))) (node (node (node (lf 1433759) (lf 15436415016) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 118211661586583) (lf 1157564759124213952)) (node (node (lf 88520954929301) (lf 14227767363) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552530070) (lf 1576312102422429726) (lf 3424553)) (node (lf 12819095703) (lf 35738356260913) (lf 16040943787) (lf 3391845)) (node (lf 127005875364007) (lf 6241787981) (lf 13577312604388730732592) (lf 14228185172))))) (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 5167947789) (lf 1153054011731837104)) (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 123709622509781) (lf 3195139)) (node (node (lf 119309428072601) (lf 15033983072) (lf 119309428072601) (lf 119309428072601)) (lf 12416639145) (lf 140202699579551) (lf 3391789)) (node (lf 35736342749209) (lf 1441187619047702576) (lf 62129722712109) (lf 3228009))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 828759099802173576) (lf 778319) (lf 17114816699)) (node (node (lf 1812111379) (lf 12886392896) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 16846119067) (lf 3326217)) (node (node (lf 102814874558611) (lf 16107044936) (lf 102814874558611) (lf 102814874558611)) (lf 1414164371814563866) (lf 9445746397716005191888) (lf 3473729)) (node (lf 123705863954589) (lf 581699) (lf 110016824868412175078228012) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 105563585773596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 837765199746654370) (lf 132506252353681) (lf 139105000063196)) (node (node (lf 10268876947) (lf 13087752250) (lf 10268876947) (lf 10268876947)) (lf 132503030833297) (lf 68725718556701) (lf 3293463)) (node (node (lf 88521223397525) (lf 123159530176596) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 1876164) (lf 3195211)) (node (lf 8265006124671624773776) (lf 1468216364241534982) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 253959) (lf 102265856147496) (lf 253959) (lf 253959)) (lf 129753983303820) (lf 121510330785941) (lf 141304359002337)) (node (node (lf 6715326495144419672198) (lf 13893107776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 139103053717709) (lf 3391779)) (node (node (lf 4228112411) (lf 17047486560) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 7047028777) (lf 3277149)) (node (lf 10773348923200854310916) (lf 876635) (lf 140203773452463) (lf 12483354682)))) (node (node (node (node (lf 548883) (lf 16107233392) (lf 548883) (lf 548883)) (lf 57727649128457) (lf 14832771277) (lf 1153054011597390000)) (node (node (lf 5436088337) (lf 11543314476) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 119311374647448) (lf 3293443)) (node (node (lf 7969822190145161576584) (lf 16107044931) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 53332555735073) (lf 3309873)) (node (lf 35736342732825) (lf 141300197744825) (lf 68727060930661) (lf 3178861))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 1827023) (lf 68726792364093)) (node (node (lf 10403094675) (lf 1491023) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 68725987057755) (lf 3326221)) (node (node (lf 120409073868947) (lf 14228774996) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998078618) (lf 9445746397715736690848) (lf 3178821)) (node (lf 88521223381137) (lf 1613893) (lf 139104127639781) (lf 3375481))) (node (node (node (lf 92369178402950) (lf 10469629980) (lf 92369178402950) (lf 92369178402950)) (lf 1417261) (lf 14698586323) (lf 141304358887615)) (node (node (lf 14295441557) (lf 116560715481146) (lf 14295441557) (lf 14295441557)) (lf 132504104607889) (lf 123709890978005) (lf 3424537)) (node (node (lf 121506840682645) (lf 138552693194836) (lf 121506840682645) (lf 121506840682645)) (lf 35738356244511) (lf 15973802150) (lf 3342667)) (node (lf 2617548835) (lf 44535120437257) (lf 9298240007368015970476) (lf 3383707))) (node (node (node (lf 647215) (lf 11274879016) (lf 647215) (lf 647215)) (lf 7449485359) (lf 990910679573217476) (lf 141304358772929)) (node (node (lf 18143619768341) (lf 125357211287616) (lf 18143619768341) (lf 18143619768341)) (lf 12349489300) (lf 9298167940976811344076) (lf 3227941)) (node (node (lf 10805829787) (lf 17047519332) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 7315742763) (lf 3318163)) (node (lf 1324083581831888902) (lf 1925325) (lf 62129722695729) (lf 1597447)))) (node (node (node (node (lf 1335443) (lf 2080903) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 15906480325) (lf 16778936498)) (node (node (lf 10805715081) (lf 14362705964) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 6376087579) (lf 3416479)) (node (node (lf 32437539397651) (lf 2080835) (lf 32437539397651) (lf 32437539397651)) (lf 106115288604825) (lf 1585320401457250336) (lf 3211583)) (node (lf 53330676293661) (lf 869299194036617376) (lf 68727060930605) (lf 3162479))) (node (node (node (lf 1237127) (lf 15436283928) (lf 1237127) (lf 1237127)) (lf 96218878664867) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 7748434236364146507923) (lf 15033876576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 53332555767885) (lf 3260687)) (node (node (lf 1286173) (lf 1884367) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 59930162274341) (lf 3211591)) (node (lf 123708011454621) (lf 55531042021381) (lf 132507057823949) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 59927477723173) (lf 14698569875) (lf 140204578693311)) (node (node (lf 17044108140563) (lf 15436562490) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497287824) (lf 121510733455517) (lf 3391773)) (node (node (lf 990879889489084556) (lf 1884374) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691405487) (lf 62129454227529) (lf 3391829)) (node (lf 11476983971) (lf 12101532530700077023240) (lf 62129856929839) (lf 10470088732))) (node (node (node (lf 1433745) (lf 14362673192) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 119311441748167) (lf 141303419248833)) (node (node (lf 1261021641035644936) (lf 17047224384) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015777091751) (lf 9298167940976408625308) (lf 3309863)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 9371810785588483047582) (lf 16846266603) (lf 3490145)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 1105999)))) (node (node (node (node (lf 872488965) (lf 12215058456) (lf 872488965) (lf 872488965)) (lf 828759099802173576) (lf 15906480269) (lf 16980599003)) (node (node (lf 14027071633) (lf 131952938975276) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 14832853147) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 1753160) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064422427) (lf 123710025179345) (lf 3326271)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 59930162339885) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 101553901350691461298487312) (lf 141304224653533)) (node (node (lf 46731190509587) (lf 16912924796) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 53332555702301) (lf 3162391)) (node (node (lf 85837127537679366701088780) (lf 16913129596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570860061) (lf 13134568226422339960868) (lf 3424585)) (node (lf 123708011454609) (lf 125908377247941) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 112161729937549) (lf 138548935098396) (lf 112161729937549) (lf 112161729937549)) (lf 90673421238059478307602444) (lf 186923151433796) (lf 1153061709118423230)) (node (node (lf 118209782161559) (lf 12885450816) (lf 118209782161559) (lf 118209782161559)) (lf 1466531) (lf 123709890928797) (lf 3178785)) (node (node (lf 2214846491) (lf 125359358771296) (lf 2214846491) (lf 2214846491)) (lf 106115691372703) (lf 57731139051561) (lf 3539285)) (node (lf 55528088969251) (lf 876621) (lf 140203907735787) (lf 11543830572))) (node (node (node (lf 1695903) (lf 131952670539816) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 999917878962176198) (lf 1157564758318907584)) (node (node (lf 84122774184073) (lf 14228676692) (lf 84122774184073) (lf 84122774184073)) (lf 828762948696850582) (lf 140202833862875) (lf 3457321)) (node (lf 14966579351) (lf 35738356260897) (lf 1126030764565946538) (lf 3424613)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 141303419363505) (lf 1753095))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (lf 57727112241161) (lf 7315628109) (lf 1085498367919390896)) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 119311441764505) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 15301640259) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639129) (lf 8265145767599913156766) (lf 3457325)) (node (lf 53328528793625) (lf 1441187619047702560) (lf 68726792478821) (lf 3309929))) (node (node (node (lf 4630814725) (lf 10201137176) (lf 4630814725) (lf 4630814725)) (lf 101166882300040) (lf 909391) (lf 16846250171)) (node (node (lf 1812127763) (lf 1491011) (lf 1812127763) (lf 1812127763)) (lf 62125695639569) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 120407060603027) (lf 16912449608) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 8302034753247350751392) (lf 3506497)) (node (lf 106113677910169) (lf 1614019) (lf 132507057873125) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 10469531676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 1008921229322190992) (lf 140754468831452)) (node (node (lf 10537312403) (lf 12482838586) (lf 10537312403) (lf 10537312403)) (lf 106114751733905) (lf 105180088500219139439820828) (lf 3326231)) (node (node (lf 86322065875085) (lf 125358553464916) (lf 86322065875085) (lf 86322065875085)) (lf 11658900736126696652828) (lf 15839568068) (lf 3244363)) (node (lf 8265006124671624741008) (lf 963883583311200390) (lf 9298240007368016167116) (lf 3473789))) (node (node (node (lf 385031) (lf 105564391079976) (lf 385031) (lf 385031)) (lf 129754184654988) (lf 117112149942421) (lf 141304359002305)) (node (node (lf 7895918115861830975622) (lf 116561118134336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 121510330736797) (lf 3424547)) (node (node (lf 4228112407) (lf 15436906596) (lf 4228112407) (lf 4228112407)) (lf 105015911309471) (lf 13282160193960214593576) (lf 3162463)) (node (lf 1368103) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 12885426183)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 15906513101) (lf 2056403)) (node (node (lf 5436219409) (lf 11543371820) (lf 5436219409) (lf 5436219409)) (lf 26941189365801) (lf 1794139) (lf 3318163)) (node (node (lf 7969822190145161560200) (lf 16107724912) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526441) (lf 1585320401457348688) (lf 3359035)) (node (lf 53328528777241) (lf 141300197744817) (lf 62129722662989) (lf 3195245))) (node (node (node (lf 319495) (lf 14362542104) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 1958095) (lf 208915598770268)) (node (node (lf 12013707411) (lf 1695926) (lf 12013707411) (lf 12013707411)) (lf 97318524526761) (lf 53332555816989) (lf 3162383)) (node (node (lf 837756402579759250) (lf 1753167) (lf 837756402579759250) (lf 837756402579759250)) (lf 1126004372998013082) (lf 9445746396616225063072) (lf 3195205)) (node (lf 123705863938201) (lf 55531042054213) (lf 130307900350637) (lf 3408249))) (node (node (node (lf 1155085) (lf 13892812828) (lf 1155085) (lf 1155085)) (lf 26941055131661) (lf 14295916691) (lf 141304358756543)) (node (node (lf 14295474325) (lf 14362820666) (lf 14295474325) (lf 14295474325)) (lf 7084346957107568115856) (lf 139103322218715) (lf 3490073)) (node (node (lf 121506572181645) (lf 17047388244) (lf 121506572181645) (lf 121506572181645)) (lf 1432179870104141854) (lf 130857387475110) (lf 3178833)) (node (lf 2885984291) (lf 57729259970569) (lf 9298226494919463764140) (lf 10200743943))) (node (node (node (lf 9961593105864873607174) (lf 11274936360) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 990910679573217428) (lf 141304224686305)) (node (node (lf 18143619768329) (lf 15436611648) (lf 18143619768329) (lf 18143619768329)) (lf 12349489300) (lf 8265136760400524181660) (lf 3309861)) (node (node (lf 10805829783) (lf 16108011632) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 7449960491) (lf 3342687)) (node (lf 100616656707747) (lf 1794243) (lf 62129722499121) (lf 1105987)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 13758931085) (lf 3080296)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 1558297154291458074) (lf 3449251)) (node (node (lf 50031738724379) (lf 2080963) (lf 50031738724379) (lf 50031738724379)) (lf 864792845495894168) (lf 1585320401323032608) (lf 3244351)) (node (lf 35736342700049) (lf 1153027620231119024) (lf 62129722466349) (lf 3211631))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 15302312036) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 68725987057749) (lf 3293455)) (node (node (lf 33537319477269) (lf 16107044943) (lf 33537319477269) (lf 33537319477269)) (lf 68723839311931) (lf 1603340847951945796) (lf 3227975)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 132507057823917) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 90671650296583557193433100) (lf 8043744303020015894674) (lf 140203773386943)) (node (node (lf 1252017190694215686) (lf 131953878499386) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 8855301943827363070096) (lf 139103053766813) (lf 3440925)) (node (node (lf 990878240020267148) (lf 16107880560) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691405471) (lf 62129454227497) (lf 3424597)) (node (lf 12013854883) (lf 12101532530700077006856) (lf 1648379043718479918) (lf 11274616839))) (node (node (node (lf 1302663) (lf 123156577386536) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 119311441649815) (lf 1157564759124345056)) (node (node (lf 1261025489527685128) (lf 1597512) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015642841239) (lf 1826911) (lf 3326247)) (node (node (lf 12819095707) (lf 17047617648) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 15906726059) (lf 3514795)) (node (lf 100617059360931) (lf 1679437) (lf 13577312605488510795824) (lf 1695879)))) (node (node (node (node (lf 2483101701) (lf 102264782405656) (lf 2483101701) (lf 2483101701)) (lf 101166882300070) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 14967070931) (lf 3178761)) (node (node (lf 87421711769747) (lf 15033172040) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371881812010) (lf 141302345490593) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 1153027619828400288) (lf 68726792233005) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 94568469331996) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 132506252353741) (lf 1153060609606910172)) (node (node (lf 15944596496389) (lf 2080950) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 68725987057693) (lf 3211543)) (node (node (lf 85837127663781805736280084) (lf 2080847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221912093) (lf 15839568068) (lf 3457353)) (node (lf 7084274890716363292816) (lf 116561924366530) (lf 139104127590605) (lf 3375485))) (node (node (node (lf 253969) (lf 17046929436) (lf 253969) (lf 253969)) (lf 96768634470540) (lf 186923151433748) (lf 1153061708313116862)) (node (node (lf 100615985488019) (lf 13087801408) (lf 100615985488019) (lf 100615985488019)) (lf 1466515) (lf 139103322218701) (lf 3211553)) (node (node (lf 2214846487) (lf 15436873824) (lf 2214846487) (lf 2214846487)) (lf 140200686117047) (lf 7584161865) (lf 3391835)) (node (lf 24741763391493) (lf 745551) (lf 140203907735783) (lf 1490951))) (node (node (node (lf 927837191354318982) (lf 138549740404776) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 999917878962176150) (lf 1157563658807279808)) (node (node (lf 101715631349911) (lf 1753155) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 140202833862871) (lf 3522857)) (node (lf 14966841503) (lf 35738356162593) (lf 1941613) (lf 3457381)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 132507191877809) (lf 1753223))))) (node (node (node (node (node (lf 155655) (lf 1884295) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 7315496973) (lf 9445818464107209818288)) (node (node (lf 5435957257) (lf 11543273516) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 123709622509721) (lf 3252619)) (node (node (lf 7969822190145161576596) (lf 15302418532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719529) (lf 9371950412022486253726) (lf 3522861)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 59930565189677) (lf 3359083))) (node (node (node (lf 1105927) (lf 10201194520) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 1712335) (lf 16846119099)) (node (node (lf 1234000593027235859) (lf 1597622) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446929) (lf 1810525) (lf 3195149)) (node (node (lf 120409073885339) (lf 2080840) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 9445746397716005191840) (lf 3522881)) (node (lf 123705863954585) (lf 1630403) (lf 139104396091627) (lf 3539313))) (node (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 1080978823360118928) (lf 141304358985967)) (node (node (lf 14295408787) (lf 12482895930) (lf 14295408787) (lf 14295408787)) (lf 132504104607913) (lf 105181121531399715726917660) (lf 3375385)) (node (node (lf 121506572230805) (lf 15436775508) (lf 121506572230805) (lf 121506572230805)) (lf 1564735) (lf 131407143297191) (lf 3260747)) (node (lf 8265006124671490523280) (lf 1035941177349128326) (lf 9298240007368016167084) (lf 3506557))) (node (node (node (lf 385055) (lf 11274838056) (lf 385055) (lf 385055)) (lf 1433647) (lf 119311307415701) (lf 141304358904033)) (node (node (lf 7896026205551489900678) (lf 14362869824) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824083) (lf 139103053717661) (lf 3506467)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 1925227) (lf 3211615)) (node (lf 25841275035683) (lf 1679555) (lf 9372026984762365821102) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 16912539772) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 14027432077) (lf 2056371)) (node (node (lf 10805715085) (lf 13892943916) (lf 10805715085) (lf 10805715085)) (lf 35737416622125) (lf 6376104027) (lf 3326211)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 12953526425) (lf 1585320401457348640) (lf 3178813)) (node (lf 35736342732817) (lf 141300197744801) (lf 62129722662957) (lf 3244397))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 1712209) (lf 208915598770236)) (node (node (lf 10403111059) (lf 14228570196) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 68725718605909) (lf 3211535)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126002723126591642) (lf 1876069) (lf 3227973)) (node (lf 106113677893777) (lf 46734143692805) (lf 139104127639725) (lf 3424633))) (node (node (node (lf 9887797112474236461060) (lf 116558702215196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926403964965) (lf 14698602707) (lf 140204578824415)) (node (node (lf 954848893111279762) (lf 123157785346106) (lf 954848893111279762) (lf 954848893111279762)) (lf 8855301943827497320616) (lf 123709890977949) (lf 3522841)) (node (node (lf 720662262378037388) (lf 15034138720) (lf 720662262378037388) (lf 720662262378037388)) (lf 1432179320012783646) (lf 15503769766) (lf 3211601)) (node (lf 2886000675) (lf 12101532530700077023300) (lf 9298240007367613317292) (lf 10201653272))) (node (node (node (lf 1187975) (lf 13892911144) (lf 1187975) (lf 1187975)) (lf 7449468971) (lf 972894631594852500) (lf 141304224686273)) (node (node (lf 18143619751945) (lf 131954281152576) (lf 18143619751945) (lf 18143619751945)) (lf 1458324) (lf 9298167940976811344028) (lf 3326245)) (node (node (lf 12819112095) (lf 16913318012) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 1630363545496281130) (lf 3408225)) (node (lf 127004935774371) (lf 1925315) (lf 62129454063665) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 97318121824393) (lf 15906611405) (lf 17114833147)) (node (node (lf 14026940553) (lf 125355869110316) (lf 14026940553) (lf 14026940553)) (lf 35737416605737) (lf 14967087323) (lf 3482023)) (node (node (lf 50031738707987) (lf 647240) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 123710025212113) (lf 3277119)) (node (lf 53328528744465) (lf 1153027620231119008) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 101553310987325458780586000) (lf 141304224768237)) (node (node (lf 15944596496403) (lf 1884342) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 53332555767837) (lf 3326223)) (node (node (lf 51131384569877) (lf 16107823216) (lf 51131384569877) (lf 51131384569877)) (lf 33539064438813) (lf 1603340847951945764) (lf 3342663)) (node (lf 123705863905425) (lf 97926681079912863791333380) (lf 139104396091597) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 15436316700) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651620) (lf 1744981) (lf 1153061709118554334)) (node (node (lf 1252017190627065862) (lf 138550948364346) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1499315) (lf 123709890928845) (lf 3490077)) (node (node (lf 990879889489035404) (lf 16913186940) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200686117051) (lf 7047258185) (lf 3473749)) (node (lf 97867944738979) (lf 647245) (lf 1648378493627121710) (lf 11275395112))) (node (node (node (lf 1433735) (lf 125355600674856) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 122609976631447) (lf 1157564759124345024)) (node (node (lf 1261025489527668744) (lf 1597519) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855785096552530086) (lf 53332690034719) (lf 3408169)) (node (node (lf 14966579355) (lf 17047715964) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 16846282987) (lf 3375461)) (node (lf 127005875298467) (lf 5436448837) (lf 13577312605488242360368) (lf 14227767303)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 96768366002312) (lf 663631) (lf 17114816747)) (node (node (lf 7674638256168252833928) (lf 17047060524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 14967070875) (lf 3211529)) (node (node (lf 102815008792731) (lf 15301640264) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881811994) (lf 123709890896033) (lf 3408193)) (node (lf 87046201075363972919820304) (lf 1597507) (lf 110016382146554406048989228) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 12215091228) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649251) (lf 123709085556881) (lf 140754468946156)) (node (node (lf 46731190542357) (lf 105565599039546) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 68725718556749) (lf 3227927)) (node (node (lf 85837127663781805736280076) (lf 2080975) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311917) (lf 1933541) (lf 3490121)) (node (lf 8264866511433774596240) (lf 125358017388738) (lf 139104127590573) (lf 3391869))) (node (node (node (lf 385041) (lf 94569274638376) (lf 385041) (lf 385041)) (lf 129754184655018) (lf 186922681532436) (lf 1148555359906676926)) (node (node (lf 118209782145171) (lf 12885491776) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 123709890863261) (lf 3326241)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 140200686117039) (lf 7584161833) (lf 3178845)) (node (lf 55528357437477) (lf 876623) (lf 140203907735727) (lf 1491079))) (node (node (node (lf 1187857) (lf 17047027752) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 999917878962077846) (lf 3162371)) (node (node (lf 119307280507017) (lf 1753283) (lf 119307280507017) (lf 119307280507017)) (lf 855784546461073558) (lf 140202833862815) (lf 3244331)) (node (lf 1318945) (lf 35738221944865) (lf 62129722712165) (lf 3506533)) (node (lf 8486322024707362447494) (lf 6241755205) (lf 132507057660081) (lf 15033171975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e645a85511171 0x25ee21884bb0a29 0x25f626a84e907e5 0x116a4bfc31105d1) (w 0x23444658981875a 0x7cc1114983918a 0x6c40d1807c8447 0x187c31083f2930b)) (q (w 0x1ab43dc8708930f 0x1eb2154c06d0552 0x1a3a384c7bf0f82 0x1822347c00d0d22) (w 0x1d124c4c4430592 0x341f286850f52 0x263605a82ee9317 0x263e038807306e1))) (q (q (w 0x1d4a4c8c5b10a7d 0x138c1f949938f82 0x1a6c393499589a2 0x265e22784808e4f) (w 0x1a124ccc7a30ef9 0x1aba342c00d0d0e 0x3403686830f76 0x266e3d887208d0f)) (q (w 0x267e1c2899d8f5e 0xb2411280970c15 0x268e16b86129343 0xe524d2c0470449) (w 0x32c17649a7861a 0x26ae16b83051353 0xbb24d6c4430a51 0x1f043df49af8192)))) (q (q (q (w 0x18c44d9c71f1363 0x1d624dac199070a 0x6641c247598d32 0x26e605a82ea936f) (w 0x117a4ddc5b50a7d 0x12f428749bd8756 0x1b434886b6937f 0xbc235bc7370d23)) (q (w 0x33417747378622 0x1ab43dc869c9383 0x11724e1c06d008a 0x130c31849c58986) (w 0x27263e086c8938f 0xfca4e5c44908f5 0x184a4e6c4df099e 0x7cc2a749cf8896))) (q (q (w 0x274e0c5838893a3 0x1eba4eac0cb05dd 0x187430949d78f62 0x276e16b82e893b3) (w 0x277625b81930a1d 0xbaa4efc61105d9 0x1e724f0c2dd018e 0x1f043b749e39362)) (q (w 0x143c3dfc7bf13cb 0x1dce3ba877293cf 0x26cc1c449e98e4a 0x27b630b863e93d7) (w 0x26524f7c4e70c81 0x27c631f86410b5e 0x14fa4f9c4db08d9 0x5e407249f58b5a))))) (q (q (q (q (w 0x1d0a4fbc2f705f6 0x1b41f286af0f76 0x27ee16d82e893f3 0xbba4fec177025d) (w 0x104432249ff85b6 0x1aea500c5bd0a8a 0xc4443246bb8f72 0x183c1744a03861e)) (q (w 0x281e33188e8940b 0x282646187e30031 0x623bdc7b10ef5 0xb6417448fb91f6) (w 0x28364c987ac9417 0x283e15c830d0435 0x14544f2c9e50ea5 0x284e06182ea9423))) (q (q (w 0x1f043814a1585ba 0x1b463dd86d08e07 0xe1a50bc4b708c1 0x18644ca4a19933a) (w 0x1dc250dc63f0c8a 0x1b0a34ac5150d2a 0x16e431f468d8d1a 0x28761ab832a8d87)) (q (w 0x1e7450fc7c10ef1 0x1f2510c5f90a76 0x1e8c38242b38566 0x1b6634d86d88e0b) (w 0x9ec511c16f00f9 0x7c41ac82fc944b 0x1df43d18756944f 0x28ae1aa807c9453)))) (q (q (q (w 0xbea516c35d0cb1 0x1f12517c1ed05c2 0x185c4f847c58f46 0x28c62cc862e93e3) (w 0x26a24cec99d0711 0x1a5c3d94a338622 0x28de2ee8658946b 0x1f251cc6170c79)) (q (w 0xdbc17c4a3b8bbe 0x1b4e3e086d2947b 0x1f251fc5bf0a7d 0x7c403e4a418502) (w 0xd7c1b0807c9487 0x20f433189f0948b 0x27c6429885b10ba 0x1864523c61b07e5))) (q (q (w 0x292e156807c9493 0xcac197816f1481 0x28aa0b5c16b1483 0x188c4bb435386a6) (w 0x8e41974a2b8c3a 0x293e27e865a949b 0xdac03e4a518cc6 0x1d4c22f4a5386d2)) (q (w 0xe2438f86938d26 0x258419f889494ab 0x296619888d694af 0xca236bc6990dad) (w 0x1d0c1f2436386c6 0x27b633289ec8e87 0xcaa1b1c23506c5 0x1f41b2c11f06ca)))))) (q (q (q (q (q (w 0x19b4361436386c6 0x1d563d8875494b7 0x158c30a4a5d8f86 0x18542ab896a94bf) (w 0x70403881c694c3 0x169c2db8a468383 0xca20e3c6450c82 0x15c42f382890506)) (q (w 0x291e3d887c28bcf 0x298e15384350bf1 0x1d06340874107c9 0x9f604c827d00f9) (w 0x299616582b700f9 0x152a51bc617146d 0x29a62ee8a6783e6 0x20ec42b885d107e))) (q (q (w 0x29ae30a88490ac6 0x29b630a855d1091 0x29ae5368a6b10b1 0x152215ac2b500f9) (w 0x169c3004a6d8bb2 0x13fc32e4a6f8bb6 0x17743048a6506c2 0x195c27e83c494e3)) (q (w 0x29ce2ee89870a92 0x1f253ac44b08e1 0x18ba53bc1710132 0x1e5c38b4a798e12) (w 0x29ee036834f0d66 0x1d340ce8041086d 0x1b435686810db6 0x22c106821304e2)))) (q (q (q (w 0xb14189839a833b 0x126c0974681836a 0x134453a4a7d8156 0x6644f5862e94eb) (w 0x1de63bc853694ff 0xbea540c9b30705 0x10cc1e94a8381b6 0x1b2a543c561150b)) (q (w 0x1044934a899336 0x2a363ba86cc9517 0x18540788a8f8f6a 0x185454780f29523) (w 0x5cc0984a938082 0x156429f896a952b 0x9fc0e98248952f 0x2a2e54580f69533))) (q (q (w 0x18543da86990d9a 0x15c1324699952e 0xf9434487468d9b 0x1d1e19883828d13) (w 0xbda54bc1dd0425 0x16f429f4a9b83da 0x2a7e02b8156953b 0x2a86087817f02a5)) (q (w 0x1182551c04101ed 0x6345514aa58756 0x2aa606d82f8954f 0x11824bec97d0c89) (w 0xeb422f4aab875a 0x2abe2c78536955b 0x2a52558c4b71555 0x6640784a95815e))))) (q (q (q (q (w 0xeb42a9853a9567 0x2ade50f86f6956b 0xe123a9c9c90ea5 0x1d141f249c98316) (w 0x2ae634987ac8e8b 0x26324e4c3331391 0x2ae430a4abb8c1e 0x145255cc3ad1576)) (q (w 0x266c37c4abb8866 0x2ae62ab8ab89337 0x245449f8a9d1491 0x185c55c896b153b) (w 0x2af605f8aa69573 0x151255fc99d14bd 0xc341744ac1882a 0x1be2562c60f1587))) (q (q (w 0x266c10946f98f62 0x103420586449337 0x185c55c8926958f 0x26764ce86149573) (w 0x7cc17b4ac98326 0x2b3613b82469597 0x1b43a687b90d59 0x1bea568c439159f)) (q (w 0x28d437d4ad38d2e 0x2b561068615146b 0xe6256bc05704c5 0x1c403c817d05a2) (w 0x258c24185290a0e 0x24fc0c5818d11e6 0x33442e4ad982fe 0x104c235847115b2)))) (q (q (q (w 0x286c56381c70b86 0x2654524861b0c1a 0x186448a8ab9129a 0x11aa563c617127e) (w 0x11c256cc52d0812 0x406306846b0202 0x40456dc4131435 0x26545248ac71072)) (q (w 0x186448a8ab9129a 0x2b1e1008617127e 0x11c256cc60d15b1 0x120c4ac4add95b6) (w 0x21740c588f295bf 0x40441c80cd061a 0x25344ca860d08e2 0x24fc30c89151572))) (q (q (w 0x2b6c30b8ac710fe 0x253448a893f1492 0x4c2080c6171572 0x54c0ba81570156) (w 0x23cc4be83970836 0x24540c6819910ba 0x141a4bec17f127e 0x10341cb852902fa)) (q (w 0x2b6424181010c36 0x253430c899502fe 0x245449f8a491572 0x25f44b18a1b0c2e) (w 0x2ae44a689950202 0x187448a893f1492 0x141e30b86190c36 0x62c42e80cd05d5))))))) (q (q (q (q (q (q (w 0x2534307850711e6 0x141e08086171572 0x40428389a91071 0x185c55c894d0c1e) (w 0x141e14b8abe8203 0x292430680cb15b9 0x245455c894d132a 0x25f630b893f0c32)) (q (w 0x292254ec6171539 0x253448a893f15b6 0x2b22563c6171572 0xc0417d4ad9853e) (w 0x1bec10688bd03ca 0x2a443d980d10d2e 0x77c14d860f0c2a 0x2b644798ac510fe))) (q (q (w 0x170c4ba889f066e 0x33442e8a1b038e 0x18345638471016a 0x2654524861d11b2) (w 0x186448a8ab9129a 0x25f441c8101127e 0x40630b8a9d12d6 0x25ac0808557124d)) (q (w 0x1b2080c617153a 0xa7c4ce41c78d5e 0x1a6e34d86ce8d2f 0x11aa357c7b701ee) (w 0x183450d841315be 0x2ae44a689951492 0x258c49f8619122a 0x23ca080c6170202)))) (q (q (q (w 0xc0c45e46fb8ce2 0x62c37d896292fb 0x25f443f8699154e 0x29843db87290d9e) (w 0x2a7405a8a05124e 0x33442e81010c6e 0x2ae44a680cb1072 0x1a663d886ca8c6f)) (q (w 0x1df2365c58b0c5d 0x63428a46cf8f8a 0x1df636785348df7 0x1f1615f82af00f9) (w 0xd561aa811f064d 0x11724bec1ed13ed 0x18ce319899594ba 0xeac4fbc57d0a89))) (q (q (w 0x286e21983d4940b 0x1172524c3ad0a69 0x1a543d74a61896a 0x11ba34ac4330c2a) (w 0x2672562c2ed0c22 0xcd43174ac7852e 0x2b7630882ee95b7 0xcd43184adf88de)) (q (w 0x2b8e53c861495c3 0x288a572c5510b16 0x288e17d82f9050a 0x1de2573c57d0c85) (w 0x2a241c447798f82 0xb641774ae981ea 0x1d2e3a583e495d7 0x18c2576c30d05e1))))) (q (q (q (q (w 0x106402c4aef897a 0x289e1838a2680b3 0x1a82578c5dd0a91 0x1ec43cf46a18f52) (w 0x1ea43974af38f5e 0x1ee433f800c8e5f 0x2bd611c81d68cff 0x91257bc23904b9)) (q (w 0x291c3184af98af2 0x188c4618986948f 0x2bee3f1807c930f 0x13be27983e909dd) (w 0x17e2279c5dd0a95 0x291c3d74afd8866 0xdb41b7807c8f5f 0xbdc0f985e4948f))) (q (q (w 0x196c216860f0aee 0xb1415945778cba 0x24842b188788567 0x21a44e6883a95ff) (w 0x13fc53286069603 0x29ca581c66b0a2e 0xe9c2148a71087a 0x19ac2a58af1006a)) (q (w 0xd6403e4a718bba 0x364521435986b6 0x1502521c2f905ee 0x8ec2bd4a738756) (w 0x176c2d48606960b 0x13c609984f0960f 0x230e46189cd1081 0x181a4e6c3570731)))) (q (q (q (w 0x14c0a74b098b76 0x126424d832a9617 0x2c3e2be862c961b 0xc9e196860f064d) (w 0x21ca196c7970d65 0x178432c46b38abe 0x1cc03883748f2f 0x2c462da854086eb)) (q (w 0x1b6e35687b90db5 0x1b2589c55710d5 0x177430146db8db6 0x2be432c4b158cd2) (w 0x47c193832b05ca 0xd5c15b866914ca 0x75430942b78c46 0xade15b89cc83ab))) (q (q (w 0x291416584430c0d 0x181a581cb030cba 0x18b258bc40b082e 0x8f419447098e12) (w 0x2bea58cc2df0c4a 0x26543184afb9192 0x2c7630782f69637 0x2c7e019803505fd)) (q (w 0x106620b841904c1 0x2c8624c84970cb5 0xbe2591c60f0cb5 0x8ec0eb4b2581c2) (w 0x2ca61d5845a964f 0xca2595c6250651 0xac403e4b2d8472 0x37c17c4b2f8586)))))) (q (q (q (q (q (w 0x289604c8a249663 0x197a386c7cb0e19 0x8ec12f4b3389ea 0x15642af8966966b) (w 0x2ce61d683d0966f 0x197a341c6830019 0x19a44e64b3b8c46 0xcb6196806c939b)) (q (w 0x22e259ec4fd0a4d 0x29f259fc8a90aba 0x185c31b4a7d828e 0x2be61418af88c6f) (w 0xf1a025c0310095 0xe9c1e243c7874e 0x14162158504878b 0x11521dfc3a5077d))) (q (q (w 0xd40fd44558752 0x179621685e483f7 0x7fa0fec03503f9 0xcc07341ff806a) (w 0x38e01980e281cf 0x1112072c03301c9 0x109c2234445884e 0x1260188048884f)) (q (w 0x29da1dec3a50779 0x10b413e44478856 0x29de1b38b3a84fb 0x35a06ac02b01a9) (w 0x107c21d40d78056 0x10de20f84368877 0x10a1e1c02f0785 0xa402240438052)))) (q (q (q (w 0xed61d083b4808b 0x13e21dcc3a10771 0x10942eb44f98846 0xede1d083b68baf) (w 0x7a221cc41f0871 0xb40f541e9805a 0x175621285d483d7 0x230a537c66114dd)) (q (w 0x21bc58048c39192 0x273616089cc9603 0x270a59dc2df05f1 0x1ec0b549c38052) (w 0x5ae21685e680f7 0x1a522f3c33d15b1 0x211c4f846958aba 0xd8e16f836293e3))) (q (q (w 0xada521c30b1485 0x107c0ce42b7939a 0x36345800c833b 0x1b2345c6b100d9) (w 0x1ad403646ad8d5a 0x29e35c80a680db 0x742358c6e303a1 0x1b840e846b58dca)) (q (w 0x74637381d08d73 0x12521f2c74907c9 0x1e242b744958eba 0x15be3c3856e8dc3) (w 0x15ba35cc7cb0d71 0x1e8c39e456f8f96 0x1b963d187a08dc7 0x1cfa370c7a30dc1))))) (q (q (q (q (w 0x1f0405346e78eea 0x1ac63e086b0814f 0x1cea24ac7c10929 0x1ec435a473b8f62) (w 0x1c1e39487068d6b 0x1d9237ec7290df9 0x1ee43c947298f72 0x1ab63dc86ac8e7b)) (q (w 0x1cb2353c7bb0d4d 0x1eec3b0472d8f76 0x1d263dd878c8e7f 0x1d0a341c7bb0d05) (w 0x1ea439a47438f76 0x1afe3d486be8e6b 0x1bc2375c7a90dd5 0x1ea43c146f18f52))) (q (q (w 0x363b5800c8ebb 0xf92036c76b00d9 0x1c7435143e58ed6 0x1aae38e86aa8d47) (w 0x1b7a362c71d0d89 0x1c7437746df8e3a 0x1bd638e86f48ddf 0x1c6a388c71d0e21)) (q (w 0xe9400c471b8e3a 0xf9e1f38018874b 0x621d4c3a90031 0xe7c00c43ef87de) (w 0xe9e1d38018873f 0x621f6c3ed0031 0x23dc00c471d8fd6 0x1d9647a80188ec3)))) (q (q (q (w 0x623b5c8890031 0x245400c477590d2 0x1e1e48380188f07 0x623c4c8470031) (w 0x23fc00c478d9212 0x1e8646e80188f27 0x623d1c8a70031 0x244400c47a99046)) (q (w 0x1ee648180188f63 0xfca00cc90d0031 0x5c1f94015802a 0xfce3f783f2802f) (w 0xf0e21083a30785 0xf121e3c429078d 0x1fb41cf43c58852 0xe9e01b83a6873f))) (q (q (w 0x1d82013c0270e39 0x1fd41f9471d8fe6 0x1d863f8876487e7 0x1dd23b2c7db0ed5) (w 0x204c3c1476b8fae 0x1e0e40287868eeb 0x1e323c3c7d30f11 0x1ff43c94789900e)) (q (w 0x1e4e3fc88fa8f1b 0x1e8a3d0c7e70f41 0x1f3c3d447a38fbe 0x1ec640787b08f53) (w 0x623dcc8010f71 0x1d403d40199016 0x1eee2b18a9280f7 0xada3e0c84d13e1)))))))) (q (q (q (q (q (q (q (w 0x57c0ce42b78cd2 0x1f2e00a87a0833b 0x1e4a3e9c3a508e1 0x8e411e87eb802a) (w 0x4ac1f647ed9256 0x1fbc173832e8fdf 0x11c23f7c62707da 0xb9419747f38c22)) (q (w 0x126c31387ef0feb 0x1f408f83268937 0x162c43d47ef86a6 0xafc3f7480590ee) (w 0x188c50e42af855e 0xd9c31183288fdf 0x7dc3ba482385be 0xb941f6484792e2))) (q (q (w 0x189c252486985ce 0xb0433983989113 0x8e45958016914f 0x23d62e2826491bb) (w 0x23de1cf871d0d0d 0x27e247dc5e10af5 0x14b247fc2950b02 0x11b2481c4430cce)) (q (w 0x77c10949078c1a 0xccc19e88829213 0x14fc20983bc921b 0xcc442049118a86) (w 0x2aba486c90d107a 0x724341491583be 0x27c602088a8939b 0x1ade21086b70785)))) (q (q (q (w 0x13e250ec1df0a6d 0x2a4e28a85130952 0x1faa557cab90c81 0x186c2e187eb802e) (w 0x2b6632086450c32 0x11725a0c041150d 0x543c34b43896e 0x545044b45802e)) (q (w 0xb741744b47802e 0x2d2e4fd8a091693 0x184a3a3c2970e8d 0x116428a4b4d85b6) (w 0x15842198aa307aa 0x5c3b24b4f8082 0x3140984b51802a 0x2d3a5a9c15702a6))) (q (q (w 0x2ce239dc73b0ee6 0x3141754b398ab6 0x2d5e00c8b5585ba 0xbc25acc2db0f61) (w 0x5c3e54b5b816a 0x170c2d787cb91c6 0x190430d864516bb 0x226c2db8b5096bf)) (q (w 0x24ac56c4b61911e 0x2d8e227861295b3 0x2d9602085610425 0x2d9e01e819701ed) (w 0x19025b4c5b90c89 0x4043204b6b8c36 0x2dbe217852896db 0x1d2a5b8c5d10be5))))) (q (q (q (q (w 0x28825b9c4a90966 0x288614d858f0866 0x2d0a5b8c6e516e1 0x1a6c39d4b75817e) (w 0x17dc3d3879f0f4a 0x264c5ba473b8866 0x543d147a58e3e 0x214a3d3c8ad002e)) (q (w 0x2aaa5bbc1990316 0x1ce25bcc6c91326 0x2dee1e88539143e 0x2fc25b8b791579) (w 0x10e43a0874c96f3 0xac01480f296fb 0x5400b801896ff 0x79406882fe9703))) (q (q (w 0xe5c1ad87c49707 0x174432c4b85873a 0x18642d58642970f 0x2e2e03882d29713) (w 0x74c17f4b8d80f2 0x2e4618082e8971f 0x14da5c9c4a908b9 0x10bc2894b958afe)) (q (w 0x2e6621c8512972f 0x1daa5cdc35b14c9 0xbba5cec017002a 0x27fc3b58b9f85ba) (w 0x21be4378b9c9743 0x2e5429d83b10e85 0x1b6e36d819e973b 0x117422f83ff076d)))) (q (q (q (w 0x11725d1c6ad0e56 0x59c0784ba5891e 0x6541c34ba78306 0x16fc3214ba98542) (w 0x2eb644f896b1757 0x2ebe332866f12e9 0x2ebc479866111dd 0xa441a483829763)) (q (w 0xec06b80f29767 0x1cac36083b70006 0x2ed65bf86ad065a 0x2ede0c1834b0709) (w 0x2e425dcc3a108bd 0x1eec46f4bbb85ae 0x73c155820c977b 0xfdc28a41cf8456))) (q (q (w 0x1d0c08c84b3142e 0x29406b86bd0da2 0x117a08ccb931772 0x2382155c45d07fe) (w 0x84a1ffc93d0cca 0x17ca35ec03b004a 0x17da50bc5d315ce 0x10cc1088bbf84e6)) (q (w 0x1b943db86fd0082 0x144a5e0c2930f66 0xe1a5e1c41f0846 0x2f1e1488bc58692) (w 0x1c44347822b0689 0x2f2e11783229793 0x1d443a786850e86 0x14cc1064bcd8872)))))) (q (q (q (q (q (w 0xa4c2fb85f904e6 0x83429985f2979f 0x2f46149827104ea 0xc8c18f82290689) (w 0x142c078811917a2 0x1cac5e083b7179e 0x1d2c3a081c70e22 0x1c345c98bb90e86)) (q (w 0x1ed43b986fd0f56 0x1a6c5bf87b30dca 0x4662af86150f6e 0x2942f9820701e5) (w 0xd1418e831f0ada 0x15fc0ed81df0d06 0x2a12114cb7f172a 0xd3411483b70082))) (q (q (w 0x1adc387872b0e32 0x2dfc356806d038e 0x8a41498a168453 0x1c345dc8ab90232) (w 0x287c3db869b0f56 0x1b943da86e70f5a 0x4662af86150f66 0xecc1d782931769)) (q (w 0x1bf434d81190d7a 0x2ec42af86150f6e 0xaac5ba845f08ba 0x1c461d486128233) (w 0x7dc00b850112a5 0xbfc58f87110856 0x14043d3442b85ae 0x4c2215c42b1162)))) (q (q (q (w 0x243444981530a06 0x10ac1f485c30836 0x1a0c32f85670142 0x71c0ed85d10e86) (w 0xd245da85370be6 0x1af4551857d068e 0x287c3728643070e 0xcc439386fd0d36)) (q (w 0x1eb43d9802b01a2 0x1854548899d0f6e 0x17a42af82a30cf6 0x144a215c3771572) (w 0x1da421c8a1789f2 0x2f1c356832d0e9a 0x1ed43938773150b 0x1dcc2894bc78f6e))) (q (q (w 0x1d3c39284f90872 0x1cac39683870e52 0x82c5da83b70692 0x3dc5e386150ab2) (w 0x2a12394c1991546 0x1c943da877114be 0x6643948a8d0d32 0x204433088088e53)) (q (w 0x1c943b88a84978f 0xebc07b8a8d0d32 0x10ac5e387290076 0x2ee428481190332) (w 0x466155845f1726 0x1dc4215c9d70c29 0x66449a8bc30abe 0xffe49e83ff0cc2))))) (q (q (q (q (w 0xa8c542ca190c29 0x1cbc1db4bc78abe 0x15f43a88537179f 0x82c28986430872) (w 0x2a8c07b8ba7040e 0x1a6c50f8773070e 0x1edc3d687b50e4e 0x8bc0e84bd1830a)) (q (w 0x814289867f0ee6 0x3dc5d380d30412 0x7460c280631566 0x19fc18d8167014d) (w 0x1dc411783850a26 0x2a3434c856f0e4a 0x10e40e886c70d92 0x1cf43a0874f0baa))) (q (q (w 0x190c395872d0afa 0x185452f8559076e 0x19c0318ab917a2 0x7460c2834b178e) (w 0x198444d85bf12cd 0x1d1c18dc643175a 0xecc07b8a8d0e4a 0xd2c5e381d10076)) (q (w 0x7460c283ff1572 0x15b45ca82070be5 0x15f4398874b076e 0x3dc01d86431792) (w 0x1b9418f83231546 0x584386869b143e 0x1eb43d9816501a6 0x185454887ab0f6e)))) (q (q (q (w 0x6140e88bb10abe 0x2dd4155811900c6 0x2ae45dc8b9308be 0xcc418d411987fe) (w 0x3dc10581d18712 0x15642af8bb10332 0x1c9c34d87b50c2a 0x2ae408c875b0eb2)) (q (w 0x15f421b85f88233 0xd2435686430e9a 0x1b941518aa3178e 0x1edc34d8b7f0f66) (w 0x168a18dc55f0c2a 0x17dc0ce8533049e 0x12442eb83210be6 0x1e2c3cc84c707c6))) (q (q (w 0xdec356806d0ebe 0x1a220cec2a30692 0x131c3b1832d0ba6 0x1b43cc85d687ff) (w 0x1244191826f0adf 0x15f42f983ff07c6 0xc6c0c5819d0c86 0x2ae422e845f0556)) (q (w 0x1eac38682a31772 0x2dfc3d986e50dfa 0x157c30a87b70d36 0xfe41fb8460833b) (w 0x2f1a2d1c5f90637 0x17da2eac34b0306 0x67439ec41f084a 0x18543d986e50baa))))))) (q (q (q (q (q (q (w 0x257a0cec55f0546 0x258a5d6c6630cc2 0x2f265d689750cda 0x258a503ca0711e5) (w 0x281a338c6650ce2 0x1eb43388993033a 0x4645e4855f0c2a 0x2ec415081d08233)) (q (w 0x1ed430a85590abe 0x65c5b38a8d0e4a 0x654357419d9572 0x19c42af8a070c2a) (w 0x46401e819d1792 0xbc416b83148233 0x7461bb819d85de 0xc0417546af816a))) (q (q (w 0x2e7c3ba4bd185ae 0x6743328bd393fe 0xa407a4bd5816a 0x1041074bd78056) (w 0x84c077838697b3 0x4665ea811897b7 0xcb405386c101a9 0x26741a4834b0632)) (q (w 0x264c22e850b178e 0xa8c2fc8a630f5a 0x157c30a87b30dca 0xd2c0c38bc681ab) (w 0x1f3457380d4830f 0x174c3a240d5904e 0xc663418685038e 0x6745eac0c50f51)))) (q (q (q (w 0xccc5644bdd8392 0x83400e821097bf 0x1a2c37881ea803b 0x10c418c801d04e6) (w 0x2f7453185f90be6 0x2e4c06a86430afa 0x1bf441387cd1042 0x1b943d689930f6e)) (q (w 0x20540c386150f66 0x207c151855f17be 0x2f7605a819c81ab 0x1984417883501aa) (w 0x20e455c86650cc6 0x2f86366801681ab 0x2f8e19981930709 0x15120c8c1910a29))) (q (q (w 0x46406a4be58b7e 0x2a440b28a7a81ab 0x298c2f9827517ba 0x231c3f086430afa) (w 0x6645e38ab906ee 0x18543d986e50546 0x233c46a881d0abe 0x46646c86630cc2)) (q (w 0x2f9e01e819501ed 0x2a425f4caa31189 0x28225f5c18502ca 0x76c29b4bed818a) (w 0x22fc33288d897df 0x221206ac0d50232 0x195a08cc29b0546 0x26725f8c50f09ea))))) (q (q (q (q (w 0x157c1518bf38332 0x2d7e5af888497eb 0x2fde42c85b110a9 0x170c49bc9371701) (w 0x62407b4b818b72 0x10f42944189807a 0x1f2c2db88ee97f3 0x2ff614c821297f7)) (q (w 0x2ffe30c861b0f95 0x18f2600c18b1339 0x3545b64c038b62 0x132424687ea81ab) (w 0x1cfc32f84f50a1e 0x17cc0e384310ba2 0x170c2d78a630bf2 0x1dcc37286430afa))) (q (q (w 0x1ecc44883470692 0xcc41998bc70f6a 0x2fd40cc81870c2a 0x23944a189490546) (w 0x185c33286630cc2 0x61e494892b0fee 0x1c82264c92b0fd5 0x61c4a6473f8856)) (q (w 0x1c41698be0830f 0x314098879300f2 0x24ac02b815702a6 0x61c46547eb8992) (w 0x8de11b825e830f 0x2db40c385631231 0x115206ac0d51056 0xbcc32f861309fa)))) (q (q (q (w 0xb6c0eb82e9062a 0x15d40ce80c50f62 0x5d432f418787e2 0x54c062813109fe) (w 0x17141f4841b02ae 0xccc6004187830e 0x9745c783149803 0x1e403882d305d2)) (q (w 0x31454a81310f62 0x171420d815702a6 0x183c30f86490c42 0x15f42f985d1030e) (w 0x61e2f486770cfa 0x24ec00b80150f61 0xc6c1ff845c8c93 0x131a1ffc5f30bf2))) (q (q (w 0x14cc3a084610ebe 0x2f9c1ff858d0afe 0xa8c1bb819d016a 0x2e7413981c6898f) (w 0x10dc5df475f8be6 0x16343a1874f038e 0x834109803d0ebe 0xa8c2638b9516ca)) (q (w 0x17cc2e8857a898f 0x117c3d885330476 0x1d7e0ce80b5018a 0x17e41398acf086d) (w 0x9cc2b74a958be6 0x3b408b80a68adf 0x79c1c38bdb0d0a 0x1d443a686ad0692)))))) (q (q (q (q (q (w 0xf42b785f7086e 0x2d9410682130076 0x45e1f183d90546 0x54c13b8b8b0261) (w 0x79e02b86cd15ae 0x79c00b861f0ebd 0x45c0ce80c50f62 0x20340c384c7091a)) (q (w 0x1c9c49d8939121e 0x264c3db869b0dfa 0x1ecc37287ad143e 0x19f428485d50c2a) (w 0x216c2f483770cee 0x235c4a582a31802 0x61e29780d5106e 0x1d2c34780b908bd))) (q (q (w 0x9de2c6857f0a66 0xeac2a2857d07fd 0x79a1ffc48d08be 0x26f42a241e78b82) (w 0xffc0f386490b5a 0x67405a80c517ce 0x300442d818712d2 0xa8c2ea867d0a12)) (q (w 0x24e4487880d06ee 0x264c3db869b11ae 0x18543d986e50f5a 0x17a406a88371296) (w 0xc041ae82f8830f 0x79e45d80d105ae 0x2e422e850b1522 0x17cc2fc84310632)))) (q (q (q (w 0x264c49c890f101a 0x18543d986e50f5a 0x76c13b85f9086a 0x24e4487880d03c2) (w 0x1ecc37287ad1326 0xd7417b42778c2a 0x22ec18cc2d70602 0x1bf413b820d03ca)) (q (w 0x22ea13bc6150f6e 0x29141c983ff8602 0x5643e2826500a6 0x175a263c93b101e) (w 0x2e542f98b9d0f2a 0x2e40698a908cef 0x12dc088813a8ebf 0x216c0268111817e))) (q (q (w 0x6143e284c704ca 0x142433a827702b2 0x1edc36c880f1276 0x25da263c5e90c2a) (w 0x131c3cac9610cd6 0x17a432485c5091a 0x216a522c52f11e2 0x2e4c5ba80b5153e)) (q (w 0x2d4c088885a953f 0x76c34286a900a2 0x61433b875f03c2 0x106c033805d02b2) (w 0x2a7c26382770afa 0x243c40685090cea 0x1edc36c88d71272 0x1b943d68a1f1326))))) (q (q (q (q (w 0x92c2f486150f66 0x29143ca83f507d2 0xc82033c8f111ae 0x2e40798111814a) (w 0x97c3428227098f 0x1c340f081db040e 0xa2c3db869b0f56 0x19de14982a50d16)) (q (w 0x2e545ce858d0e85 0x19dc5ba83448b1b 0x1ab40e3870f0b1a 0x18543d68a1f1326) (w 0xd1615282930496 0x19de05a8bd11175 0x79e0c281e71522 0x19242e2848d0689))) (q (q (w 0x17a449c890f101a 0x2dd411443458a5e 0x76c29a86850172 0x1d2c2c6857f03c2) (w 0x71c1a283f5153e 0x19d40f386910d16 0x24e4487880d0a12 0x1edc34d87ab0e1a)) (q (w 0x1b9c3d68a1f1326 0x18543d986e50f6a 0xa9414988f10bd2 0x23c446b80670f2a) (w 0x8a633b8b9280cf 0x264c335896104ee 0x23c44bb86150f5a 0x19ac0f3896084ef)))) (q (q (q (w 0x12cc22d41e792ee 0x1eb44c987430762 0x243c33589610452 0x18543d689931272) (w 0xa4c15281c712ee 0x2034033856704ee 0x19e47881e71272 0x117c5da86b71681)) (q (w 0x1b9c3d689930556 0x1edc34d8b670f6a 0x8a45e089248453 0x185449c880d0453) (w 0xbbc16e8b5884ef 0x25822bfc0b5068b 0x25dc478866b04ee 0x23c40f380670afe))) (q (q (w 0x35441b894b030e 0x17cc5ca85d680cf 0x61e14d858f03be 0x95c12c81dd009d) (w 0xa6c1ed8583045a 0xf6e2ca85a284ef 0x1eec2bfcb830421 0x117c0ee83b70082)) (q (w 0x1bf41ed874b022e 0x1d1c1a38bf51326 0x1e640c3872b0d22 0x287c3d986e500da) (w 0x1ab435282770f5a 0x6543938bb30baa 0xcc414d8c01133a 0x2f7430a87b70e0e))))))))) (q (q (q (q (q (q (q (q (w 0x20341bb88bb05ae 0x61e41b8939121e 0x258213bc5d30be5 0x2454478866b0452) (w 0x1eb44068939143e 0x23c433b89770c2a 0x22740c388f103ce 0x20dc4a588d700ce)) (q (w 0x19a4478406781aa 0x25dc1d981878e52 0x24e440682ab08be 0x24920f3cb9312e6) (w 0x2bc17f42298082 0x76c35887b103ca 0x7ac10843db8392 0x16560cc8bc48b07))) (q (q (w 0x117c4bb86bd030d 0x1bf449c880d0556 0x1eb44c98b9312e6 0x18543db869b16ce) (w 0x25843338976830f 0x25cc41b81870b47 0x25dc334819c830f 0x61e4b98187016a)) (q (w 0x1edc34d8b6703cd 0x79e30a87ad1326 0x23c44dd82971139 0x17164b489770cd2) (w 0x79e4b985a303ce 0x14e411783b10b41 0x291c0ed83db0a6e 0x1a2c029878b0d0a)))) (q (q (q (w 0xa84148889d0d5a 0x19a416b88f1052e 0x243c40689771176 0x287c407893b1272) (w 0x55c2e2885b12e6 0x2e4060885b02a2 0x61c0f380b5017e 0x25cc41b86150f5a)) (q (w 0xec1fc8bcc830f 0x3dc0b0850f0a26 0x2acc5d3875f1546 0x23c40c28b9317d6) (w 0x25dc333866912c2 0x1c3449c890f101a 0x264c3db869b0f56 0x18543da87730f5a))) (q (q (w 0x61c357805d12e6 0x19a44bb4187906e 0x19c4b9818711e2 0x19e06a894b11ae) (w 0x61e10981cb0421 0x19c0f3c5631249 0x2843d8406781aa 0x1b0417f80d703ee)) (q (w 0x2f1c19680d1068e 0x1c9c0cc85951566 0x1a6c5f382a30baa 0x18543db82d712de) (w 0x28640689391176 0x15a4020856f0421 0x10bc2fb85f9124a 0x2844b084fd0a52))))) (q (q (q (q (w 0x1bf449c880d12ae 0xa8c2ea87b30dca 0x18543db869b17ce 0x78410940a192ee) (w 0x2844b943db8076 0x286357883711ae 0x13f44d68a470cb9 0x2a8c0cc89610adf)) (q (w 0x22ec4b785dd124a 0x203c49d897712ae 0x2d4a2d1c7b70d36 0x13fc27d807d00a6) (w 0x954203804e8b8b 0x101e0ec822b04ae 0x19d636683bd0a89 0x28441b85a30c29))) (q (q (w 0x3d2050c0d500ce 0x65434545a38afe 0x28635780a08cef 0x22ec354c301072d) (w 0x23d2357c8bb06ba 0x14c5a983e907e2 0x13f424546b180e2 0x1aa61ae86a88e1f)) (q (w 0x1abe47886af12ed 0x2a5a394c7bb1249 0x2e6c1cb478b8076 0x1aba3cac301073a) (w 0x79c03380d50142 0xa542ca406781aa 0xf2c3b48a168143 0x35600f89c3065a)))) (q (q (q (w 0x31434f89cd0e21 0x144c2198ba1008a 0x298c06a8ba70ebe 0x20ec16b86430afa) (w 0x117c5ba8861003e 0x219c3ea886d0fae 0x1ecc37287b50ee6 0x1eb44c98b931572)) (q (w 0x28434d819901ee 0x21d430a87b70e4e 0x21ec43e887f0cc6 0x28640b837717ba) (w 0x284432866510fd 0x198443f40a190fa 0x21c443e80a101ab 0x79e0c586968143))) (q (q (w 0x28443e8aaf10e1 0xb5c5b188728143 0x190c2de886f10c2 0x154443b8ab91712) (w 0x21f406a887d10f6 0x16562ae886a81ab 0x2aba357c7a50709 0x284438887d01aa)) (q (w 0x27e2050c06710c6 0x35649889051006 0x6742a280b51379 0x1f6444389f88f33) (w 0x2ee44fc4887911a 0x1bac0f148f596fe 0x84c01681cb0d16 0x23d406080ef0422)))))) (q (q (q (q (q (w 0x16442c084af0e7a 0x2ecc31786310b26 0x1a6c4c989b10dca 0x1ecc0ca87270dfa) (w 0x17544ce87b70f5a 0xcd4151861515ca 0x75c0f2801c8397 0xfbc0e4823b03c6)) (q (w 0x45c17787eb018a 0x1d0c44882d7091a 0x16442c088af0dd6 0x1a2c0e3857d0b26) (w 0x26c43728bb30c5e 0x213c0ca87270dfa 0x26743db87ad0f66 0x185457285d51802))) (q (q (w 0xcd415183770bd2 0x24a43fc88f90fee 0x19f428481178396 0x17562f4862906ee) (w 0x1d0c06985d30d59 0x1d443a7874d0d0a 0x1bae2fc85f3086e 0x1bac3f5c2070a6d)) (q (w 0x2a4407b803b007a 0x287c3db869b1546 0x18543d986e50f5a 0x1b742e98742922b) (w 0x1a1249dc19f0db6 0x10dc4dec751014e 0x24ec0ae815b0f76 0xf6c2fc85f30116)))) (q (q (q (w 0x1b943db86fd0f5a 0x75a4e6c6150f66 0x56403e81f50466 0xa4c15286b10db6) (w 0xc5448a89cd0516 0x1e840e482db05d2 0x23842f480b5018a 0x1f9c47187e511b6)) (q (w 0x12fc0ce88eb1086 0x23ac2c5862d095e 0x18543d689b10c52 0x1ac619c88850676) (w 0x1a6c4e6caa311bd 0x151250bc6150f6e 0x29162be862b154a 0x3cc21b803b1379))) (q (q (w 0x24ec0ae815b0f76 0x1eb42fc85f30116 0x1ecc37287b70d36 0x5745de49bd8c2a) (w 0xa4c1528a978db6 0x285c25784bf137a 0x1e840e48a450c5a 0x1ac40ce80b5018a)) (q (w 0x1f9433e88430a12 0x17a431488e111b6 0x18543d689b11326 0x2ee448a46b18676) (w 0x1edc34d8bd71326 0x18543d68a1f17de 0x285e22c8534922b 0x18543d68a1f122a))))) (q (q (q (q (w 0x107c21285f0922b 0x12bc25f8915153f 0x26c42c5862d096a 0x18543d986e50f5a) (w 0x256c335896a922b 0x2ace31684b5154b 0x245430a87ad1362 0x118401d83b696b3)) (q (w 0x2f4445a4b8b81ee 0x1cac5c58b95816a 0x241648289310e82 0x2d3c4828b951725) (w 0x1dcc37387ad1326 0x18543db869b0f6a 0x18ac55285810b22 0x3ca482c91516b2))) (q (q (w 0xa9436d815d0fd6 0x2dfc5dc89bd0526 0x2fbc4c987b70d36 0x1fae30a87ad143e) (w 0x18543d68a1f142e 0x12d425784bf153e 0x1eb44d8858b0c5a 0xcec30a87b30dca)) (q (w 0x2d3e35e83b6942f 0x2acc3158b9508b9 0x26c44c98905142e 0x117a482c6150f5a) (w 0x2ace3958a17876e 0xa4c5d1875f0cfe 0x1b943d689930dd6 0x2a445518bd70f66)))) (q (q (q (w 0x1a6c07b803d0076 0xc8a375c6150f6e 0x1ae25acc16502c2 0x10dc2fc82070406) (w 0x174c5ac86ad0e9a 0x1c34375822f0dc2 0x2f5c3d986e50f56 0x3dc01e8a911546)) (q (w 0x80e30a87b70d36 0x80c2e9c7411565 0xec55187ad1326 0x18543db869b01ee) (w 0x22cc33588bc8407 0x80c05a8bd10dc3 0x1ecc3728a9f0a5e 0x19ac48946eb8c2a))) (q (q (w 0x12bc25f86eb1202 0x1eb44d8862d096a 0xe8422d46eb8c2a 0xbbc16e87a29567) (w 0x1a3c5cac1c91717 0x22a25cdc0b50e96 0x2e8605a8b9d97a2 0xa940e3823116b1)) (q (w 0x1ba40f18b650526 0x1a1433f86830dfe 0x1edc37e87ab0e1a 0x2e8402080f5172a) (w 0x1edc34d8bd70a5e 0x2e43d689931566 0x22ac05a8bd10182 0x18ac22e80b517a2))))))) (q (q (q (q (q (q (w 0x1eb44c986eb0b02 0x2d3a375c3390c2a 0x1d041498bc10e56 0x1bfe3db86fd13f2) (w 0x2d6620f84230a19 0x2dfc2308b930dfd 0x264c55987b70d36 0x1ed43b98b590f5a)) (q (w 0x1ab414981868dff 0x1adc5434b958cfe 0x2e5439583b71782 0x1b9c3db86fd08b6) (w 0x2d643d689931566 0x30405c87b50ee6 0x1f7430a852f0dfe 0x1bfc05a80ef17a2))) (q (q (w 0x65c31685910b02 0x1eb44d884b5030a 0xc8a37fc52f0c2a 0x24ec2b6815f02b6) (w 0x2dfc3d5870d0be6 0x1b9454f87b70d36 0x17e22b6c6150f66 0x18b2045c2a50116)) (q (w 0x2a1e25f893b8b22 0x1bfc370cbbb0dc1 0x1ac635889050dd6 0x2ee454389150405) (w 0x1ecc3728a9f1326 0x1eb44d8862d095e 0x2a9447542038c2a 0x214c06287b88dd7)))) (q (q (q (w 0xec5dc85d28dff 0x1bac37087988ba7 0x12d430a87ad1326 0x2b9431786310afa) (w 0x18543d689b10d62 0x13d42bc865e8d63 0x241602083d08dd7 0x239448acbbb115d)) (q (w 0x2842ea86b1150f 0x256c333896a8bab 0x10ec1e946b192ce 0x2ed435b874d0082) (w 0xc7422f834b0d5a 0x1ac235bcbe716fe 0x2a962be85850a7e 0x24bc49a86671279))) (q (q (w 0x2e860ca8388972b 0x24044fc4ba38542 0x242c4fc4bb58ffe 0x244c4fc4bbf9012) (w 0x2efc3338bc19022 0x2edc5ca8ba3176a 0x12d420284af154a 0xcd45d9862f0c62)) (q (w 0x1eb44d887b70e4e 0x23a433388f2954b 0x18b45dac4b5172b 0x23bc30a87ad1362) (w 0x2f1605a8a44977f 0x61427c4bcd833a 0x1d9c21c85150a1a 0x2d9c55587430e9e))))) (q (q (q (q (w 0x264c3db869b1726 0x18543da87730f5a 0xd340e783228ecf 0x1a0c385871903b6) (w 0x73e38681c700da 0x1e842ed861f1609 0x486090811d0f96 0x1d0c020874f0871)) (q (w 0x14540b384f701ea 0x1eac0e781850a1e 0x1dcc3db869b0dfa 0x30405c86150f6a) (w 0x14cc22d41cf8ece 0x65c28a808d0426 0x1f413381cf007a 0x14c02b810f0242))) (q (q (w 0x1d9c05a815702a2 0x1edc37e85090cf2 0x1ed43b987ad1326 0x236c47088ef0c2a) (w 0x15f43f388e30fca 0x73e1d688de8243 0x4845ca434d88b6 0x2f3447585850b2e)) (q (w 0x22144218bbf0c56 0x264c31483390676 0x48647786150f5a 0x23bc0908bb50c61) (w 0x18543d689b1154a 0x257c33489628243 0x19cc335897489ef 0x18b427bc4b509ee)))) (q (q (q (w 0x19e630a87ad1362 0x1eb4385c99308b9 0xb6c00c47678c2a 0x2e2a552c2ef05ba) (w 0x2f4445e4aab93fe 0x2d45528669160b 0x19e633c862b0ece 0x48433c84f70c61)) (q (w 0x48630a87ad1362 0x2a443c980d1171d 0x22bc05a80c505ae 0xa2c1a3819d04be) (w 0x6644278389070a 0x25343338943097a 0x1edc39385891122 0x26c4317857d0c62))) (q (q (w 0x239419a86150f5a 0x250c333894c89ef 0x101427b874b0956 0x2e8c31786310d22) (w 0x239419a8bb3176e 0x1c9c49488f90fee 0x18543d689b10f6e 0x3dc020891889ef)) (q (w 0x13dc334894c8cf3 0x2842ea81211292 0x78c012845e8243 0x20c05a8213030e) (w 0x1bbc1a581c7033a 0x1d2c3a183890706 0x160415185930b16 0x1bf441387cd1042)))))) (q (q (q (q (q (w 0x1edc3938bb31326 0x18c4257862f080a 0x207c19a87ad1362 0x20d43338838804b) (w 0x18c425a882f004a 0x207c19a87ad1362 0x19ac41c40258c2a 0x18b427bc4b5105e)) (q (w 0x1ea22eac7ad1362 0x1bbe17782dd05b6 0xeac37780b508c1 0x18ac2c588310a8a) (w 0x1eb44c985d50afa 0x2e2e5dd88bc8bab 0x26c42ea84f70c61 0x19a441c44f78f5a))) (q (q (w 0x14e227bc4f7106a 0x18522eac3b303c2 0x484415802509ee 0x7dc2a540258142) (w 0x31450488d30243 0xa8c2f985d1033a 0x18543d986e5117e 0xb7416d8a0889ef)) (q (w 0x13dc18a8b4a971f 0x18bc45f83411082 0x13de30a87ad1362 0x15c5048125168d) (w 0x23245f6815702a2 0x233c33388d8972b 0x26c43168bb5896a 0x18543d684f711aa)))) (q (q (q (w 0x13de01280a11196 0x176c30f8a470cbd 0x2d1c24a84f511b2 0x1f8c347874b091a) (w 0x231c46087e11192 0x1eb44c98982891b 0xc5417844958c2a 0x18ac5e684949307)) (q (w 0x18543d689930142 0x125627b80251196 0x162c46a8bb50c61 0x2ed630a87ad1362) (w 0xe225dfc57d0f31 0x301614b8bdb8332 0x12545da8bbf11a1 0x18543d689930142))) (q (q (w 0x125627b80251196 0x12d4467866b11b1 0x18543d689b10c5a 0x2d45c782ee89ef) (w 0x264c2c588d1148a 0x19a446c4a458f5a 0x13dc30a8a4511aa 0x18c425a86e089ef)) (q (w 0x13dc30a87ad1362 0x9446580a1092a 0x26f41498a96804b 0x67406287a10392) (w 0x1ecc37282030116 0x210c3f288db11c2 0x12bc5ee84b50676 0x18bc19a862d097e))))) (q (q (q (q (w 0x125630a87ad1362 0x13fc3e5805716a5 0xf0424044f789f6 0x1eec1e9844f01a2) (w 0x122c46f87cb0082 0x14a4293842f087a 0x18543da86e709ee 0x2c1c15885c487a7)) (q (w 0x151447542b18a52 0x1041ea83ab075a 0x16a4158842f11be 0x18543da86e707a6) (w 0x23cc158c7e711c6 0x23a45ee849511de 0xcec25a88851086 0x18bc31683350672))) (q (q (w 0x1eb44d880a1004a 0x264c3cc43d38c2a 0x23ac2be86150f5a 0x1ada0e5c1cb0b16) (w 0x15ac2c28bdd0e1a 0x12fc25a862b07be 0x13de5568916892b 0x13da35bc5dd0add)) (q (w 0x13de30a87ad1326 0x23d427b879901a9 0x1eb44c987b70d36 0x27e227bc57d0c2a) (w 0x13da3f3c7d1108a 0x1b9c34d849517ba 0x12fc25781cb0f6a 0x1c9c5d18bb3176e)))) (q (q (q (w 0x1eb44c9862b0f6e 0xac227bc6150f56 0x210c474888517ba 0x72c01284f711de) (w 0x28425a84c307a6 0x12fc2578bc08563 0x1c9c5db8bb31746 0x2ecc24a86150f6e)) (q (w 0x1b9c0e5862b0e4e 0x1a6c3d689930f6a 0x18543d5893d0f6e 0x2841e982b111e6) (w 0x2edc29f80d48397 0x1edc3938ba31766 0x2a8c2e940d58c2a 0x101c34242b181ee))) (q (q (w 0xa3415880b90182 0x1aac3a28691033e 0xc7a146c74b0dbe 0xac40af815b82b6) (w 0xc840b1831c892b 0x2e406086850456 0x1a3a24ac745092a 0x84c12781dd098e)) (q (w 0xa3401e8299030e 0x236c3f2874b092a 0x16642c480d511c2 0x12d425784bf0396) (w 0x1eac386862b0986 0x1edc34d86fd0e0e 0x15f430a87ad1326 0x195a06ac0a107a6)))))))) (q (q (q (q (q (q (q (w 0x23aa0e5c5db0c3e 0x18c419a8bcd069a 0x264c05083d301aa 0x35630a87ad1362) (w 0xc040ae87bb1151 0xa2c149839d0db6 0x2dfc101808b0ada 0xcec1bb87b70d36)) (q (w 0x12fc25784b50c5e 0x2a7c3d689b10c5a 0xf8430a87b30dca 0xa41e88b9c851b) (w 0x2d43da86e7005e 0x1eb44d8862d08b2 0xa4c13b402f8c2a 0xa6616d87a284ef))) (q (q (w 0x2eec55543d185ba 0xa3614680b507a7 0x1eec079803b142d 0x1b74395819f02ba) (w 0x1d0c3a087eb0116 0x1edc34d8bb90406 0x12d4317833b1326 0x26c431684bf095e)) (q (w 0x1ecc3728a9f0f5a 0x2eec5cd408b8c2a 0xf865e888a48407 0x1ecc3728a9f0405) (w 0x2e4060802f07c2 0xddc146808b016a 0x26c431684bf095e 0x25d2017c6150f5a)))) (q (q (q (w 0x1aa41ce889f0582 0xa36454808b8602 0x22e44598a71116d 0x5745514495917a) (w 0x22c24a44c78f76 0x264c556828c89ef 0x117a146c6150f5a 0x61c10981e30d7a)) (q (w 0x12d401784f68adb 0x26c4317862d0672 0xeda017c6150f5a 0x1b74395819f098e) (w 0x2ee43a187410562 0x67c0ae80f2898f 0x1b7415884c70076 0x67e22f8bb90e86))) (q (q (w 0x15b2263c53f1261 0x67c376803d054a 0x12d425784c707ca 0x1edc34d86fd0986) (w 0x162c2c0857d06ee 0x264c5dc85910b26 0x264c22e86150f5a 0x22a22b6c6150f5a)) (q (w 0x2c141e186a9120a 0x2d41f082028ba7 0x240f1820e8407 0x1bb41018029005a) (w 0xf843db86fd07ca 0x15f425784c7016a 0x2e42c8858b0b02 0x18542b685930182))))) (q (q (q (q (w 0x1aa42a288b48407 0x1af622d83ab160a 0x185405a87ad1326 0x15f42c5856d0406) (w 0xbc2cc828c8407 0x15b619d89c6851b 0xf843a187330ba5 0xd1c18f43e1816a)) (q (w 0x24bc0a888a7021e 0xf8449a884b111a 0x18ac25a84af08b2 0x16642cb85850e1a) (w 0xeb445443e1816a 0x832045c45b0116 0x22a139c27304d6 0x1eac2cc828d07c2))) (q (q (w 0xbc3da86e71326 0x18543d689b10ada 0x77408886848117 0x61c10980f3049e) (w 0xac40cf8089007a 0x1bf43d5870d0e8a 0x2ee43db869b16fe 0x131c30a87ad1326)) (q (w 0x12bc25f84f70b12 0x15f41bb862b096a 0x1eb44d8856d005e 0x264c22e808b0c2a) (w 0x1252044c6150f5a 0x1af405a84b517a2 0x80c0458089016a 0x264c06a802f0afa)))) (q (q (q (w 0x28401286150f5a 0xcd45fa8116805f 0x22bc35b89468113 0x1fe4495894d1282) (w 0x16144fc84ab1286 0x1fdc494840511f2 0x3560cc86788117 0x354262818b0cf1)) (q (w 0x2ecc19687630d36 0x1edc3938ba3176e 0x2f743fb89290c2a 0x1e44202859f07c6) (w 0x24a45d18bb300da 0x1edc3938bb70fee 0x1e4a036c8e50c2a 0x93c10940d5818a))) (q (q (w 0x29c19080ed0223 0x67e2038682822f 0x45c19080ef0221 0x3004248878b033e) (w 0x162414b89f90712 0x1c3447c808b00da 0x71c37e87070f56 0x26c43178631080a)) (q (w 0x2ecc35686a50f5a 0x2edc3fb89291746 0x252430a87b70e4e 0x239404488e5066a) (w 0x1b601780250142 0x22bc044c3011709 0x18bc19c808b9122 0x24ac3fc87ad1362)))))) (q (q (q (q (q (w 0x164c04541118c2a 0x22e088892b0ff2 0x1fe44958795115d 0xbc036808b1292) (w 0x20c2017c0250142 0x207c19a8ae50f32 0x14fc418406d8afa 0xe12045c57d0b0a)) (q (w 0x28ea088c34b02b6 0xbfc416856f01c2 0x206c41487cf05ae 0xd1c108883903ca) (w 0xa841c483830106 0x2ecc3e689f900fe 0x4444138821105e 0x1c3403688350116))) (q (q (w 0x1edc37e87270f56 0x12bc25a862f1326 0x1eb44d88631097e 0x20ac40f83350c2a) (w 0x20e362876c80db 0x22e0ae81670a1d 0x44640c80891035 0x45e41487cf0672)) (q (w 0x4420adc42b0f85 0x20a43e78ae30b26 0x20d43ca881a8223 0x20a43e781170222) (w 0x284012802f00da 0x1b60f1820c805f 0x4462c58bcd11a1 0x14b4467870f11b1)))) (q (q (q (w 0x18b425a88cf0a52 0x1eb44d880250142 0x22fc15185f9085e 0x232c30a87b30dca) (w 0x1eb44c98111005e 0xbc05088cb0c2a 0x72424689828223 0xdb40fa82fe822f)) (q (w 0x13f427f85c501ca 0xb6c00988c90fc6 0x10f44c3865a82bb 0x5744d68529148e) (w 0x23120aec8c90fc6 0x234429a8167875a 0x1eb44418a1f1376 0x67e01788cb0c2a))) (q (q (w 0x187c0298a470cb1 0x2fb45ca81570bb6 0x228446487e302ba 0x5760178841004a) (w 0x47457d8b2f046d 0x43c08b8b951412 0x55c0a8805700a6 0x1c2c05a80b90182)) (q (w 0x16142cb857d0c56 0x1f8c4dd88d1033e 0x232c30a87ad1192 0x220c1a08841103a) (w 0x235405088bf067e 0x2282088c02f0222 0x22646487e30112 0x45e46c86a91141))))) (q (q (q (q (w 0x67e46a87951141 0x4420eec0411189 0x4460178025022e 0x161446a89bb11a1) (w 0x7403641178b02 0x27e45f682710392 0x26741c18183033a 0x57446a82a315ca)) (q (w 0x45c3a086e911b2 0x231c46087e10496 0x1c9c45f8ba30dfa 0x12fc257862f0f6e) (w 0x12d446784c31082 0x1eb44d881110c62 0x284465881d0c2a 0x2d3c22f406d805e))) (q (q (w 0x2f7413882110082 0x1d040c1872b13f2 0x16242cc899d0706 0x1f840368883052e) (w 0x264c37e88c71182 0x1edc39388bf1746 0x18c425f84af0c5e 0x18543d689b10222)) (q (w 0xbc46580a1103a 0x45e5ee845c80db 0x26c43178593033d 0x1f8c46486150f5a) (w 0x44403680891106 0x9601780250142 0x150a017c33511bd 0xfdc21c406d8756)))) (q (q (q (w 0x66425a851508b6 0x215c06287888113 0x248c4dd891e8223 0x5762ac85630abe) (w 0x249c0cfc6671239 0x2f5c56741e3896a 0x2e8c5db81990112 0x67c5ac88df0113)) (q (w 0x1a6c393855f0ac6 0x1f1c3b987550f92 0x1a1a0cfc62f0f86 0x24f41158ba3176e) (w 0x67c44f881111e6 0x43c190831f04da 0x2e40608a6b02a2 0x2acc31980b5017e))) (q (q (w 0x1c9c3aa89d703c6 0x1ef43e487c30e1a 0x67e2b1802f0c5e 0x22411587e50d1d) (w 0x1e3c2b5826d0b3e 0x1cc43978321063e 0x10040a883b7021e 0x29ac05a80b90182)) (q (w 0x2d645ba8a6108b6 0x1d544eb87731566 0x1f1c38687270d36 0x18c43de87c90f86) (w 0x78c4914089896a 0x284012855f0ac6 0x1d54594853c83c7 0x1ac40f186310f86))))))) (q (q (q (q (w 0x248c0cf857d0112 0x15642b1855f005e 0x226050802502ba 0x226444986b71101) (w 0x67e3ed888f112a 0x27e4026822d04b1 0x23f449687fb16a6 0x188448e84fd09fe)) (q (w 0x2bfc2ee86590cba 0x67c14b8747068e 0x2e8c5db8bb30ac6 0x275c535892711be) (w 0x1f243e187270e0e 0x1362b1802f0c5e 0x180c22182790599 0x2bfc2ee854b0c02))) (q (q (w 0x1342be8927123a 0x130c25a84af097e 0x1362b1855f1246 0x18c43e18755022d) (w 0x2240268563005e 0x2094050802502ba 0x116a017c0250ac6 0x2f42026c7c30eaa)) (q (w 0x19a44b54089816a 0xce444541179376 0x22f40448a6082bb 0x57431887c30eaa) (w 0x19cc08b891d096a 0x158c2af89230cd2 0x1aa445440898ab2 0xbc2b18089124e)))) (q (q (w 0x158c48c80a1004a 0x158c48f402f804a 0x26542b640898ab2 0x18c208bc0bf0986) (w 0xb74309415d9362 0xbc462419f88a6 0x26d2012c0250ac6 0xa8c4e9402f896a)) (w 0x80e06282ee83c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(10,1053962173398220947),(11,1053962173398220963),(12,131952268165232),(14,10920940892388331929605),(18,66498742336053757865033769),(19,10872832007),(23,37782510914149167978217497),(33,9740205143287027277828),(34,9740205152083120300036),(36,10201727113),(37,11275534473),(38,209463139803204),(44,121506505031821),(51,544757697216952384430357315625),(54,1876037),(61,9224214307852434792592),(65,2875671),(68,15301681193),(69,1585320401322631191),(80,66498742336053757865033852),(83,1878015339741216787),(106,954852191981707348),(107,152834129715218),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(128,17181942011),(136,126454710050844),(139,562996686625153049),(140,864785694038827049),(144,130857387352227),(173,3121256),(174,229256563753020),(179,837725061732933690),(181,76776013998561125484421298),(195,10920940892388331905032),(196,10330361344806667583505),(200,12986944727638283100177),(206,105564391800980),(207,16779010195),(224,1008911880453062808),(227,14462598659850004201478),(229,1153061708514549982),(231,864746659497156672),(232,92369178492993),(234,137453047701667),(238,837701419279785993),(241,96718234826097956214775833),(243,34155991619647569920237593),(244,161631296618535),(245,161631296610338),(253,819750800968704162),(254,1035923583082487970),(255,1035927981531660455),(257,11946664083),(273,8523224525002375504008),(276,1134975278569955337),(313,10920972448372451778596),(315,111225344855154133039439913),(318,1076457628526428294),(332,12215279762),(340,2271823009066154195719340926566406),(341,186922681606164),(343,510089633756252594936701231238),(345,7600927850414539522182),(346,72845381487569829492818054),(347,631422265417103577517823074438),(396,140200686051494),(397,1531270607986597908),(403,104466155389082),(406,14794640053176776130566),(418,16912646268),(422,12544650716782462148672),(425,7600927858112328761478),(426,7121285483450149888157),(428,7600927858112060326022),(433,619032286222306828269533659270),(434,9224214310602354712733),(442,1144019321196298385),(463,10872832067),(466,108312768168070),(467,13355991186),(468,116009349562502),(474,11953868503918762827780),(475,11953940561512800755716),(476,11953940565911115702276),(478,14228750533),(479,15302492357),(481,2670663),(482,14362927238),(483,15436669062),(488,1491123),(489,1581204),(493,89464348029139843910148101),(498,14942340130748496445506),(499,112710814679174),(502,120407396073606),(503,129203489095814),(505,128657491853447),(511,138551418626172),(524,995408229403304106),(531,131955422757008),(539,12396644407632368042000),(540,12396716465226405969936),(541,12396716473473078755344),(546,123159329734800),(547,1004400035360940166),(554,981902380739747986),(589,995415926722871430),(612,1053962173800874068),(631,1135030266232471708),(632,9298154428528259072029),(633,140203907670182),(636,192420910940190),(642,1008928926708973726),(643,2693517401725742686240),(694,1711436583582261277),(699,5192928280498603559502268958359721),(703,6004063715210746646653125668298760),(705,732949363141825763389842145288),(710,65305546110558776927524043133746167844),(714,92366560895016),(721,402940849268354577345419109990568309235720),(746,13134550210373489074181),(747,201218077835310),(754,1080995317913796782),(755,4169432588350281588765),(793,4612172457770383540244),(795,16980598933),(804,1135035763589218428),(824,141304224292960),(826,8707894643665621328029),(827,980472087565787576298069237766),(831,14351864145614343290884),(832,9445602264932320223377),(833,14499438098204019703812),(834,14647012050793696116740),(836,14794766178158820032578),(837,14610172612439680614406),(838,3318039),(839,15089733908562725355524),(840,15089787958356128956422),(841,229253879201812),(842,508960090381426720),(843,4169432570757760000032),(844,3449113),(845,3547417),(848,3252489),(849,3350793),(851,3219725),(852,1153061705292898464),(853,3350797),(854,14351918195407746891782),(855,240186059693386569947027841049),(856,1157550456076796000),(857,117659019386985),(858,1896038535417593891),(860,1860009738398629923),(861,3186967),(863,3252503),(865,1153060609606951085),(869,1711436585461653564),(870,1062962223813861533),(871,3121509),(872,3219739),(873,3416349),(875,3514653),(876,3547421),(880,17248559200),(881,3481929),(882,3481969),(883,3514697),(885,9408965506704082296927),(887,10201759768),(888,3252519),(890,3350823),(892,3449129),(893,12986944727638283100185),(894,3547433),(895,1008895386972848156),(897,3416365),(898,3481901),(899,3547437),(900,207266331328604),(901,229254349103124),(902,3383611),(904,1125997774250328198),(909,3350847),(910,10872832079),(915,3547457),(916,9297717482045074227220),(918,3219781),(919,3252549),(922,3252551),(923,11342651540),(925,18777576763039186147272942555058405401),(926,1657386792259280944),(927,2629736),(929,14499618272979467206722),(930,14610298737421724516418),(931,11806208975238712369193),(932,3219821),(933,15053020595190753755202),(937,2793753),(938,3449173),(940,3514709),(942,3252585),(943,3837305590894179852307),(944,10872832072),(946,94568872820780),(947,57180779356180),(949,92369849565224),(953,3514721),(954,17046978706),(956,1878060425221546020),(957,3449189),(958,1715930838636208196),(961,125355198398564),(963,89070912028700),(964,15436365970),(965,89464347790447414392070149),(966,14362624146),(969,116559105376340),(970,77380144713827433577709702),(971,9445881521098995851454),(976,105563989098560),(977,12215140498),(978,1445708812404367385),(979,128657491853494),(980,89070643593240),(983,207266331197500),(984,138549337931900),(988,123156175143008),(989,328785314464317460),(991,3121505),(992,7859015605118302519324),(994,7600927850414807957638),(997,1053962173263904832),(1001,66498779337624997000790150),(1011,3164318368661698062457567396986896),(1014,65894279507321682803384404),(1015,1148524020402372762),(1017,990909029164671124),(1018,1126002722589663386),(1026,8855464068462991482920),(1041,140200283398314),(1059,139650259017874),(1076,120409074065542),(1079,1053962173263708200),(1091,425883413369146834369548369936),(1092,8191345281055680061594),(1121,8634089657920746111004),(1134,539804124335263322077496975523),(1146,3791507817615253956627998588333557120564887568),(1147,3286111848186943379002858510794756),(1149,9408965507256858501290),(1151,1393950400650569263106893410370587686361759750),(1153,77077913344507014825640081),(1155,1130524467246309524),(1156,89464348029139844178714632),(1158,837764099160416317),(1160,1876180),(1162,14228660308),(1179,1080992568060772464),(1181,1711436585461579853),(1212,131956697645161),(1213,12987016787980898795549),(1214,4340891272430838540123357421125766),(1215,11946762393),(1216,1531279404817883209),(1218,8301962670360853979270),(1220,9445818464106471301265),(1221,2150158270771006118228631549427716),(1222,1458197),(1223,864796144299327633),(1224,16980517093),(1225,3416405),(1227,999919528229519510),(1228,3481957),(1229,11843278096073809494024),(1230,468410099401359392),(1231,1697892797807820832),(1232,9445818463004208210065),(1233,16778936503),(1234,828759099802067089),(1235,1153027620231053481),(1236,117110337847449),(1237,14295687321),(1238,77380144799411771899379857),(1239,101167016419481),(1240,3416445),(1241,3121473),(1243,11806353092076257116185),(1244,12349489173),(1245,16175112365),(1247,12987070831177568092189),(1248,14295646365),(1249,193140408490553001469529890820),(1250,1531292598487195668),(1251,1711436583582269469),(1252,11806208975238712238105),(1253,999917878962200774),(1254,84631891211001264985022484),(1255,137453652058290),(1256,127006882062505),(1258,14295646361),(1259,3449209),(1260,139102315307186),(1261,1507511),(1262,12986944728738130567197),(1263,14161477780),(1264,14295695507),(1265,3121521),(1266,2892117),(1267,1715924790651093024),(1268,2892097),(1269,1715907196182986784),(1270,140204713017537),(1271,1153060609606721693),(1272,100058309795849),(1273,8302007727800892760212),(1274,15772459181),(1275,15369535597),(1276,2150158270771006118235229424582662),(1277,1507491),(1278,1004422574141300882),(1279,1335444),(1280,140754468774093),(1281,101715093749800),(1282,15368822853),(1283,1157564205340819520),(1284,102265454215226),(1285,1532088),(1286,3088725),(1287,869289847181066376),(1288,1535780805421957152),(1289,101167016386707),(1290,12349284499),(1292,1697892797807722528),(1293,99136086640987943144554504),(1294,13134568226422339772457),(1295,3416421),(1296,2292169807269766059423063941128228),(1297,510086913525589006432597049478),(1298,927846538478362758),(1299,869295345141883030),(1300,2924885),(1301,16845856892),(1302,9445881521099196866743),(1303,828762948092846230),(1304,1711436584656011309),(1305,117109935120537),(1306,3088681),(1307,9445881522748665946302),(1308,1153061709319864540),(1310,9408668240540568117398),(1311,16980418733),(1312,619032286222284303674125713542),(1313,510088726914318432774606946438),(1315,9408767324130752200838),(1316,13134568226422340100169),(1317,62266210636771150550663302),(1318,9224214307853240131738),(1319,9445881521098324631742),(1320,9408979025751650787518),(1321,9408767324131020636294),(1322,25692182716771858810929172),(1323,9298167914030587977789),(1324,9297996750854388424749),(1325,1139548160853287085),(1326,3121493),(1327,25233530921),(1328,1531292599292960788),(1329,111225344855152483302383633),(1330,8892258491165993844870),(1331,130857387352233),(1332,1148550411634270377),(1333,25234210844),(1334,132506923622598),(1335,1148557009375551696),(1337,15839567941),(1338,1139531116543770772),(1339,1148548761762881719),(1340,207266331328572),(1341,23576378033472625478598662),(1342,121506639339669),(1343,37782916796561984982482969),(1344,1715907196317302832),(1345,7932928714643804045465),(1346,468410099535577120),(1347,14227767360),(1348,2629913),(1349,10331320618124837068820),(1350,3514649),(1351,3088665),(1352,468391955110477844),(1353,106398385283834862528364574),(1354,33615797797733748519987331612018494027432533819398),(1356,128655344099495),(1357,7010591510958326489251),(1358,16980599013),(1360,990878239079800859),(1361,10330505466592283009044),(1362,16107339888),(1363,84628386370159656615223316),(1364,7932955736791659724953),(1365,1491092),(1366,1531279404348022804),(1367,140754468700245),(1368,102762421346442267177754644),(1369,186923151433795),(1370,107598567396306945705582628),(1371,2924841),(1372,16980598869),(1373,12987016787981905764384),(1374,84628386424220445135052825),(1375,2693517401725944012832),(1376,129757741686925),(1377,12953469097),(1378,972894630655230100),(1379,3837215534295734886432),(1380,3837359652233596502045),(1381,8523251547150365376681),(1382,1053944579265757355),(1383,12433456811741953523718),(1384,2271830445472209030955562512285702),(1385,3481897),(1386,468400752277372964),(1387,1062962223612510365),(1388,9445872497405522714708),(1389,1711436585125814331),(1390,1728660),(1391,118761551593620),(1392,1711436584052072507),(1393,68726725345340),(1394,68727060865084),(1395,139104999932013),(1396,19647258394216945212899336),(1397,1532052),(1398,12953395348),(1399,1711436584387575837),(1400,140203907670214),(1401,3088753),(1402,842270998464348323),(1403,842269898952695948),(1404,131403183644834),(1405,837765198806908986),(1406,111225344855152483302449200),(1408,8634089657919538003996),(1409,42540468476325277838576929632249454726),(1411,77380661380310575825158317),(1412,77380144857950869467300013),(1413,6383294111765882896529),(1414,995415926924337330),(1415,208923115102300),(1416,132506520682669),(1417,92366023991336),(1418,9408924974859943420080),(1419,9445818464106203160752),(1420,1058450378587562157),(1421,563000536660934676),(1422,1130507972424163494),(1423,104465887019143),(1424,1153061707172241598),(1425,1153061707239112883),(1426,7932955736791659724959),(1427,1058443780578132131),(1429,1058450378587521194),(1430,9224227823600260194467),(1431,8892258482369632387206),(1432,7932955736791659724947),(1433,1148555359906414687),(1434,1062978716488278179),(1435,131956697014313),(1436,99135643833548586854195208),(1437,855786745887121558),(1438,77380661308244735987212448),(1439,16107618409),(1440,99136086609449551411879961),(1441,1531277205324406804),(1442,8634058124478226071580),(1443,8634058124478226317370),(1444,1507475),(1445,12483756090),(1446,16778936483),(1448,8634058124478226202668),(1449,66498963696978244198965388),(1450,12349317267),(1451,1080965076511596656),(1452,193520556802127),(1453,1507349),(1454,9335119974268373672000),(1455,9445872497404179644460),(1456,76473302901278404743397420),(1457,137453652074674),(1458,89464679944432381115793433),(1459,10330613552982870097937),(1460,1153060609002799277),(1461,140754468700379),(1462,17181941980),(1463,9445746397716004733009),(1464,15680808885093716000816),(1465,123314344747336099095494722),(1466,1531277205324406809),(1467,1008892082800304153),(1468,30528955996465789566951449),(1469,31435797881084508140503048),(1470,2271892346101135253292025345753104),(1471,153933305774087),(1472,9335119983066211524720),(1473,855784546460033047),(1475,1153061709118161007),(1476,139103993372892),(1477,2080961),(1478,1080969475564830879),(1479,12483715130),(1480,12953510066),(1481,1531277205727518740),(1483,1585381974309847072),(1484,7140240110045289805714232455725072),(1487,1212563),(1488,11806208974138462380049),(1489,11806208974137992618001),(1490,1531276106215890964),(1491,10330604558978157584404),(1492,11806208975237504245777),(1493,1139548160047939757),(1494,1157565308946219104),(1495,141304224292976),(1496,141304223629376),(1497,11806208974139200757801),(1499,11806208974139200626713),(1500,186922681524244),(1501,1581239),(1502,7083837977222285803540),(1505,193520556695584),(1506,102767143947134310095167549),(1507,508942496181854240),(1508,141304223629408),(1509,11585037197538547228698),(1511,14647165196274395291652),(1512,12953510036),(1513,2080916),(1514,729669461498568728),(1515,153933775577095),(1516,89464347903035205851840537),(1517,11806353092076122800153),(1518,105564391800853),(1519,3837359652233529393181),(1520,584378428746855199988344184989),(1521,11806353092076257107997),(1522,139103590449325),(1523,10330469437794794242065),(1524,84631669823050782706180116),(1525,3837359651132138528788),(1526,837758601670074426),(1527,13134568226422339739683),(1528,871587168318328558143272615968),(1529,3837359652233596502041),(1531,9335119940178143903772),(1532,77380144799411771899748512),(1533,76473302901278406085574720),(1534,89464347776934416151093256),(1535,1139548708125802560),(1537,9445872513900143747292),(1538,96717644530287597777657881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2331633,get4 s2331633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2331633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de41e8b550ec9 0x136257804d0c61 0x93e05f818b1545 0xe72146c5991439) (w 0x1d544c042b18582 0xb3625a86310f86 0xf8631789e30be1 0x17ca1f1c6990ee1)) (q (w 0x18d2200c62f13c6 0x13f44e5440593d6 0xb0c2208b08880f 0xb5c18282fa8857) (w 0x12362c38a1c88b3 0x124601d80bd01ed 0x25a224ac16d01c5 0x1a9c0e344c596f2))) (q (q (w 0x4f40a0816300a2 0xad616482b4898f 0xcaa122c1d30489 0x2cb2164c2e70246) (w 0x9fc12244f785ca 0x15ae514853a848b 0x2d2a2b7c9b30c5d 0x1574462459f866a)) (q (w 0x174e02083d48b8b 0xe2233cc6951189 0xb6c1d246879336 0x1ade1768ac505ba) (w 0x1af62368411077d 0xe02362c2a316c9 0xc0c4be46db8e42 0x112430946dd85b6)))) (q (q (q (w 0x79e48681e68dbf 0x62c22e875301e1 0x1e0437e8b648dd3 0x14d4514845a8ddb) (w 0x1cce14485e48e1f 0xe723a0c4571221 0x6641c34753858a 0x1e3e21a85148ec7)) (q (w 0x1e4630d84d10c81 0x17da3ccc58f0be5 0x86a3edc4330ac2 0x11aa3f1c0390516) (w 0x279422d47eb8892 0x1ab4352804e8ff3 0x208621985128d4b 0xbfa414c7c50729))) (q (q (w 0xe0a453c2e103ee 0x2c8c17c48e3867e 0x18b43df850c920b 0x260e3df86349257) (w 0x18c2385c70b0edd 0x23fc317498793ce 0x16062c0862e91ff 0x29ea4cac4a708b9)) (q (w 0xe241c182710306 0x20a24cdc2111746 0x20a60d781a106b2 0x24160b681711209) (w 0x266e39386fd1335 0x18c24dac99308b5 0x1b942f949bd8956 0x2e4060868293a7))))) (q (q (q (q (w 0x279650f853493c7 0x143a4f3c0cd13e5 0x27ce0cc89eb896a 0x18c250bc99314c1) (w 0x1c7c4d88a29896a 0x18ba51dc1990712 0xaf43014a458b12 0x195c0be865894e3)) (q (w 0x199c32b4a978bba 0x241413e4a9f89fa 0x2b161ae8397072a 0x2d2a57fc4e9168d) (w 0x26ec4414b05861a 0x2c1445f4b09867e 0x234446a88631612 0x23142ab855d0ac6))) (q (q (w 0x2c260d0807c960b 0x235c4c885c511a9 0xaf43664991960a 0x232426a8afe960b) (w 0x23442ab88c495ff 0x6bc58449919322 0x13a42db86429613 0x28de3308a369647)) (q (w 0x143c04681690d15 0x18c2594c2690a2a 0x36417e44b18962 0x2cb62c2862e85fb) (w 0x38a5a7c5a91669 0x13f4240847b090e 0x5c1d483a70f1a 0x265a5c2c3f3002a)))) (q (q (q (w 0xfb43c683a70066 0xb741878a12972b 0x106e20d8ac09427 0x75a560c62116c5) (w 0x2172142c281050a 0x14325b1c8d90676 0x21345a247f98ff2 0x2d1616c832a909b)) (q (w 0x261a5cdca1f0a71 0x2541104b9d897a 0xb841d34bb5843a 0xb840fb82fa977f) (w 0x13ec310865a9783 0x2fd60b980e4979b 0x143a600c9b10ad9 0x177c32c470b8e16))) (q (q (w 0xd441ca4c0786be 0x46e249811a9813 0x11b423580c70749 0x239414f88909817) (w 0x303e19f8a30981b 0xba2608c4a70c81 0x304e5aa82998532 0x18745a24c15907e)) (q (w 0x1e0c0628854982f 0x64c25b870a9833 0x2fd60578bf48e17 0xbea60dc5930c5d) (w 0xb8454d4c1d83e6 0x25f6170897c9537 0x307e0f8836d05ed 0x12f44c1c9830a29)))))) (q (q (q (q (q (w 0xcec4214c21831a 0xcc01a82fa9847 0x1af635e846e984b 0x14d4613c6cf0c69) (w 0x11bc23683ab094e 0x12f40c989829853 0x30ae6138a489307 0x184a616c4331841)) (q (w 0xd9c32c4c2f88aa 0x26c2224c318c46 0x30ce3018609081a 0xbda61ac0970449) (w 0x88217dc2fb02f2 0x48c0aa42218092 0x114406f8480986f 0x8865da82209873))) (q (q (w 0x2e7261dc78903da 0x26c431a4b9d8682 0x25f6009897c987b 0x2ac261fc1ef0a95) (w 0x63425b8a11017e 0xf1601b83c49423 0x18b2558c5ab0c7d 0xb7c17b4c419362)) (q (w 0x311620484269887 0x311e5aa89fb0ee9 0x24fc00b80150ee9 0x132c26b8016927f) (w 0x312e54480f09893 0x14fa626c5af0c7d 0x314649f8c4f8b4a 0x1a3a629c23d065d)))) (q (q (q (w 0x30c3ba43af875e 0x1ba626186e898ab 0x1dd262bc1d303f9 0xf1a62cc1510246) (w 0xb645c743c7806e 0x23264648b46971f 0x23ea447c88f16a1 0x19c450348fb8c3e)) (q (w 0x2d1e2d78b80940f 0x3525a8c0c917a9 0x16c429e40d5819a 0x1ee038807a9703) (w 0x2d82423c8471179 0xb741014b61968e 0x301e3348c0697ab 0x2c1259ac5ad1669))) (q (q (w 0xdbc4824b058b76 0x316e19d8aee920b 0x288a4bec01112f9 0xb9446e4a23984a) (w 0x19e100806691bb 0x1b723f3c84b0fcd 0xd044c146dd8026 0x23de01388f69307)) (q (w 0x79a510c5611441 0x2f0c59441e78266 0x15862b0873a9653 0x23fa39dc73d1529) (w 0x1cc16a48ff854e 0xfac2e742cf859e 0x188446442d58b8e 0x1b722e3c6230c3e))))) (q (q (q (q (w 0x77c51045cf8022 0x79e12581e68dbb 0x1cea374c0bf0dd1 0xb5c1e8473b805a) (w 0x222609388889443 0x8f42d485d90af5 0x16ec2d48648952b 0x24262ad890898bb)) (q (w 0x2ad257ac2e515e9 0x2d45754ab7956e 0x1b6e37c86da98bf 0x18d237cc30905f1) (w 0x35a630c5970972 0x2702360c32d0d82 0x169c31f4c6385b2 0x319e2d387a698cb))) (q (q (w 0x31a631f8b2309aa 0x2caa635c66f0c82 0x49c1954b2b8aea 0x3143d14c6d8c4e) (w 0xb040a6826498df 0x1f0c3aa8a6098e3 0x2d42538c738c5a 0x22bc2dc88bb0afa)) (q (w 0x1e9c26788b309a6 0x31c663884170b52 0x1e9a3fac6250fe9 0x13542748c6b0c32) (w 0x31de30f88bc98eb 0x176c2bd857d0c65 0x228419c8c77117a 0x22bc05a84a70fea)))) (q (q (q (w 0xce458d46339176 0x1f7c24d88a118ef 0x31c444080b5094e 0x31d445d80cd115e) (w 0x18ce31987a68937 0x29944fd838b0c15 0x31dc450832706aa 0x126c31984170816)) (q (w 0x1e8c16d8c751176 0x22b406680c5115e 0x51c05a84a70fbe 0xe621aacc711102) (w 0x126e1238acd0502 0x15d42bc8b0309d5 0xadc24d83eb07e2 0x33463a88bd0cd2))) (q (q (w 0x31c40a587df115a 0x1664615414b86aa 0xf440a582ee86ab 0xf463f982ee8297) (w 0x118224dc5a70c89 0x186c6354633896a 0x191424d85b70f4e 0x2b3612087f48937)) (q (w 0x9210cc21903ad 0xc3443088bd056e 0x1f7c45680cd0192 0x31414c42b78296) (w 0x27a14ccaab056e 0x188c603404b8096 0x18341e38480856f 0x2c2415b88bc9607))))))) (q (q (q (q (q (q (w 0xade14c87df115a 0x30ae304840d0c05 0x334177860f180d 0x13d44c384b5115e) (w 0xce445e85df0cba 0x1f7c4568b0902fe 0xe4415b88a11166 0xade14c81b31826)) (q (w 0x9720a5c14b0935 0x2aac0a48c6f0466 0x52c45d82b71102 0x6845328c130722) (w 0xa643ef88ad1612 0xe3c1448c328297 0x6cc5848a650296 0x1f7c45682990342))) (q (q (w 0xa661d686dc8297 0x14da15bc4e1155d 0x126e2af838f8ef6 0x157c30a8a3516c9) (w 0x190c2de87a6915b 0x185251ac61d1712 0x2e422e4aaf8e12 0x189c4348a4c96cb)) (q (w 0x186c3214869824e 0x23c02d4a4d8b7e 0x190202dc15102aa 0x248a603c63f082e) (w 0x5a609c9670ab6 0x16bc00b4c338b82 0xa141b94c6b8b86 0x1fd4312817506c6)))) (q (q (q (w 0x14c00b835314a6 0x4443482e500ae 0x16b461943538472 0x292a619c26306c7) (w 0x292e0088af70576 0x237257ac1ef15e9 0x44434805706a6 0x31be17289c086a7)) (q (w 0x8e41a982af04b9 0x31ac1314c718022 0x98c635897698eb 0x44434823906a6) (w 0x21a463a88ba98ef 0x31dc11c83531046 0x19fc34e4c758022 0x31de20b81528cff))) (q (q (w 0x31e643885591289 0xb9411c81f703ad 0x31f64d8862e98f7 0x8e41a98c331169) (w 0x30ce63d801110d2 0xeb410886930ded 0x32440d88a90082 0x55c0f280b5115e)) (q (w 0xa8c2aa809903ae 0xdcc46e841704ba 0x31c4172807300e2 0xd4c6378c3318f6) (w 0xdce00888690472 0x9740eb827905a5 0x8e417283730d27 0xdce6388af506a6))))) (q (q (q (q (w 0x1d343a182770d59 0x17e402084370e9e 0x31043728211095e 0x1ecc0cc81830dfa) (w 0x18545e387b70f5a 0x12fc38446f78546 0x32440d86f70c2a 0x1bde45287dd1156)) (q (w 0x1bdc0ab84a7155d 0x9740eb809903ca 0x162c2aa8c7b115e 0xd4c6378c751866) (w 0x188c1948a5300fe 0xdcc00882e50472 0x17a411c835304c6 0x4443488dd068e))) (q (q (w 0x208c009884686e7 0xb940eb828503fe 0x47c52588dd0472 0x5c1a982390fea) (w 0xdce1b9801110d2 0xa140ff882310fd 0xa1611c82e503ae 0xdcc1428c7b10c1)) (q (w 0x1fd408f8a4b11ba 0x21a400b83530472 0x16a445c82858022 0xdce0088869002e) (w 0xa141b9882312e9 0x21a411c80170b52 0x208c47942858022 0xabc11c82851146)))) (q (q (q (w 0xd4c11c801104ba 0xa1611c835304c6 0x9740eb827903fd 0x7fe11c835305ca) (w 0x292c43f42af8402 0x13dc1938623023e 0xabe157823906a6 0x292c131811f18ed)) (q (w 0xabc57b8a2503fe 0xa14008823906a6 0x7fc411897083ff 0x16ec13041ff8472) (w 0x5940784261965e 0xc9e18a82e8855f 0x21ea1b9c1570192 0x2641b946f79826))) (q (q (w 0x98c20b85bb0d26 0x8e41a982e504ba 0x31ec6388af5050a 0x12d420241ff83fe) (w 0xc344fd4285867e 0x13a426a801686a7 0x101618182e886e7 0x2322384c30313b5)) (q (w 0xa744fc47f585b2 0x21a61818a0a908f 0x238a46ec5491265 0x10b446e49339366) (w 0x3345e844298852 0x237618282f0885b 0x12d43d74a4b8192 0x2bde0bf852895eb)))))) (q (q (q (q (q (w 0x304e16b830505d1 0x18b2619c1d303f5 0xeb42c5845b14ba 0x31be30e864294bb) (w 0x143a638c73f0705 0x2b9a09ac137026a 0xc3c4d44c75894e 0x164c19f862e9353)) (q (w 0x31ee1a081e298ef 0x32463fc30f05e1 0x320e15183829903 0xc82600cc010f59) (w 0x164431a42318462 0x321607184808b23 0x1a5a0c8c4350321 0xb5c5614c878332))) (q (q (w 0x1f8e3f183869587 0x139c26884e31099 0x139426986489913 0x35a269c94b10b6) (w 0xfe428944e58d7e 0x134426943f98a1e 0x155450e44d387e2 0x155429b4a1d8b1e)) (q (w 0x133c22788889917 0x323625386429113 0xbfa54ac6251529 0x162c1f04c8f81c2) (w 0x541f9871087c3 0x184a648c429161a 0x24fa649c62305ca 0x297264ac4d50b5e)))) (q (q (q (w 0x10a44c24a5d896a 0x1f6214807c930b 0x2992520c4291481 0x10a45114a658852) (w 0x2cbe2148b2e9447 0x294a521c4291485 0x10a45234a538852 0x28962148a24948f)) (q (w 0x5a1acc42906b1 0x10a43e240178852 0x5621480148f8b 0x2f823cac4290f29) (w 0x10a415a4be18852 0x2c262148b08856b 0x2e12414c4291051 0x10a46244b858852))) (q (q (w 0xd8e21483629893 0xaca635c42918d5 0x10a413042b38852 0x7fe21481fe84c3) (w 0x1f2a1b9c42906e5 0x187c324442989c6 0x326614f8bda992f 0x21ba64dcbf50655)) (q (w 0x132264ec4d50b5e 0x327e32085af09aa 0x32864b184e110b9 0x328e4a184e1109d) (w 0x1f24f7c10113dd 0x19642818ca58bbe 0x31ca653ca470cb6 0x157c4ce4c73896a))))) (q (q (q (q (w 0x32ae3308c029953 0x32b62b1855f1245 0x2fee47785a717f5 0x1d82657c2df0c25) (w 0x188c6574cb1802e 0x32ce3d68614995f 0xe22654c2a31951 0x199c4b94cb58416)) (q (w 0x177454f4cb78cc6 0xeec2e085409973 0x32f62f08a2c9977 0x1e2265fc5bd1471) (w 0xe92660c015002e 0xeec1f98015002e 0x5400b87b89987 0x5400b878c998b))) (q (q (w 0x32fe26e8cbe998f 0x102620684090a79 0x32f2664c0150031 0xe9c4e54cbd8c3e) (w 0x135c2418c49002a 0x2efe1718bbe9893 0x24fa665c4510c25 0x712666c4e309a2)) (q (w 0x5440aa816d011e 0x33466618542999f 0x2efe0f98bbf0a9d 0x247e2ae8551123d) (w 0x334e1b382df05fd 0x247c4b385571245 0x33563308640923f 0x184a5dfcbbf0c25)))) (q (q (q (w 0x33666618cd78c3e 0x1e9a66dc5ab0a89 0x29ea66ec4d509d2 0x132c6244cdf82d2) (w 0x185c33186569893 0x8860f9822099c3 0x18fc42e8c95113d 0x1f6a64ac641180e)) (q (w 0x291c5214ce38546 0x291c5924a43984a 0x7dc2a74b2580fa 0x180404e860299cb) (w 0x13f41e3847e813b 0x88a23fc0db090e 0x16bc6624223856a 0x327442f4ce7912a))) (q (q (w 0x5c3c14c9d9076 0x543d44ce9802a 0x33b61a3838499d7 0x33be31085010cad) (w 0x1f2678c42f07a9 0xb22679c1b5034a 0x140432f4cf58c46 0x187c3cb4cf78c42)) (q (w 0x28f606c8a3c8f2f 0xe6c53285030cb9 0x33ee2d6854499f3 0x33f62f1836d0cbd) (w 0x33fe30f8621002d 0x55a675c01719d5 0x1ebc30a4d0180aa 0x34162718cea9a07)))))))) (q (q (q (q (q (q (q (w 0xe0a683c0c70e21 0x64c5ce4d098e4e 0x342e1de8b80973b 0x1202686c3ad1369) (w 0x16e433d4d0f874e 0x10541df467b8c86 0x19ee33d8640882b 0x1d0a688c4111a15)) (q (w 0xfe628783f90952 0x1daa254c0c30e21 0xa5c1c44d1394be 0x345e1a08aee9a2b) (w 0x346630a8563124d 0x346e30a85631239 0x7f268ec0c30f41 0x7f617f832904fe))) (q (q (w 0x347e17f81d30651 0x348619e82971591 0x24fa691cd1f03f9 0x9fc62b4d2589d2) (w 0x169c26a8cc498af 0x18fc3208c0712be 0x1f4e1d487d29a4f 0x1f2694c7730f69)) (q (w 0xaee10d82ad0576 0x213a691c2df1a45 0xcf468a4c899912 0x41c0498a229a2b) (w 0x1152084c0db0212 0x13442144d2b8942 0x34b621989188853 0x143a371c6e30f65)))) (q (q (q (w 0x11cc2a74c8d991a 0x225c1d6888a88e7 0x34be2d788808a9f 0x21ba698c0150ec1) (w 0xb644ec4d338b4e 0x34d614b88e293b3 0x34de00b83f30751 0x25a269cc9fb0f0d)) (q (w 0x10441de4d3b9376 0xa5c19e83828823 0x187425482ea9a7b 0x7402144a985b2) (w 0x34fe06187a2803b 0x52577c9b315dd 0xb9e173812318a6 0x4ba6a0c5a70991))) (q (q (w 0x2bbc1c24d4382ea 0xb6c3c14aef8682 0xcd44414d4585ba 0x64c5774d47913a) (w 0x64c1a0838495df 0xca46a1832e9a93 0x64c19e83849a87 0x27ec69f82ea9a97)) (q (w 0x1cda69fc31105b2 0x28543c947378192 0x14526a6c31113f6 0x32469c4d4f811a) (w 0xc446a8c2f10186 0x35565ad845c9aa7 0x22d26abc3c91151 0xefc3f54d599222))))) (q (q (q (q (w 0x356e4cf8a6a877f 0x27ec6aeca150f71 0x358616d87b89abf 0x358e39089d71a31) (w 0x35964fd8a150ee9 0x19fa3f1c7e301ed 0x359e4e1804501a6 0x13a46b4c5c30c85)) (q (w 0x13a426a8cea9ad7 0x12cc21885149adb 0x301c58684ec9adf 0x34445c04d718c82) (w 0xec07b4b819806 0x211e52288469807 0x1f2a688c61d0c81 0x190a6b9c4e909aa))) (q (q (w 0xb5c17745bd8b7a 0x35de31c80669aeb 0x1a924f4c9e90709 0xc0c17546a58036) (w 0x3143b54d7985ae 0x35ee41d885f03fe 0x35f60ff8bd50031 0x31400c4d7f9136)) (q (w 0x360e05580ce9b03 0x2122508c4331421 0x1bfc1754d858082 0x361e16b830313f6) (w 0x16f2625cc4b070d 0xfec28a45bd89d2 0x139627280f49b13 0x362e02085630425)))) (q (q (q (w 0x1ec26c6c1ff16a1 0x37c3d84d8f818a 0x364e17c8d919536 0x365622880df08f9) (w 0x992601c0c11805 0x7fc60c4d978292 0x8da44bc855112e 0xac360423793f6)) (q (w 0x7fc5ea87a28d83 0x22046cdc83f1b33 0xbbc6bd83031b3b 0x16d433a4d9f85b2) (w 0x22ec181887c8ceb 0x368e093886e9b43 0xdcc635823b04c5 0xb9a6d2c14d09aa))) (q (q (w 0x2cc02b860d08a6 0x114e0918ccf186e 0x2b32127c24f1239 0x6540e34ccf828e) (w 0x36a625786309b4f 0x116a4e3c341138d 0x30ba260c4c10762 0x14ac29284cd0c72)) (q (w 0x36ae14f87988c73 0x18f26d6c0470219 0x26c44e34daf89ba 0x37408e80b29b63) (w 0x3764d989c68167 0x44617889fb0221 0x47617386250029 0x472173c4cf09be)))))) (q (q (q (q (q (w 0x15c0298a410c4e 0x36ce6bd8aea9367 0x5426dac0410421 0x1b126dbc12305ce) (w 0xe8429a46c5956e 0x363e6c7885a956f 0x19da2c1c1870b05 0x138468846778306)) (q (w 0x16bc266884c9b73 0x1e9c19e8d2e9b77 0x18fc603883f099a 0x34be30e8db90c82) (w 0x36e626e85c30c89 0x213630c861b1099 0x21343208dbb0c7d 0x32c2426c90d1b72))) (q (q (w 0x60c6d34cb1802a 0x36ee2a985349b4f 0x21626dec57d0c01 0x2fd45a24dbf938e) (w 0x18b20fec2d703fa 0x23526e0c4bf0b2e 0xcfc19a889b1afa 0x2dbe2538b6e9afb)) (q (w 0x278a5c1cb8301e9 0x11407a4dc3830e 0xd046be88589b8b 0x371e11485a29afb) (w 0x20925a5c3031695 0x2a0463b4dc98aba 0xa9c1c34a81853e 0x2e9447a4c77832a)))) (q (q (q (w 0xab403e4ba5974e 0x62c05f80f0855b 0x63e0c783889b97 0x373601980e100f9) (w 0x17cc2fb83fb086d 0x37462af85949b9f 0xa8c6e9c55f0421 0xb6014802d0faa)) (q (w 0x368a6eac55d1151 0x138419585bd1712 0x157c2a8883b10ee 0x157c40b4da38c3a) (w 0xc1450a8d389baf 0x9fc6194d399496 0x30ce16d89c084ff 0x134a62ec5b918b9))) (q (q (w 0x198c65f44d388ae 0x293626a8a4c997f 0xd9266ac61719a9 0xb8c059436585be) (w 0x327620b8c9c8167 0xaea521c30b1485 0x80401242bb8022 0x31660ff8c58804b)) (q (w 0x1a92170c2e11a3d 0x19a467c46a58102 0xfe65e183f899f3 0x1a92423c33f108d) (w 0x162c24d40298052 0x1a9614788468937 0x282a423c2a31a11 0x2ab44124d09862a))))) (q (q (q (q (w 0x1c4268fc7ad1326 0x2c46954dd9802e 0x1b12695c6130163 0x2f7455146c583be) (w 0x377618182f89bb7 0x30726efc0b113b1 0xc0c5654c1d8606 0x58405286c09bc3)) (q (w 0x1bd637a879a9bc7 0x1e6e16b89af10ad 0x1af24d7c0c70f51 0x2072519ca330c22) (w 0x190a6f2c33515d6 0xa840c74de798d6 0xa862b781e2831f 0x15be57581ff01a9))) (q (q (w 0xbc417482db01a9 0x37ae51082e89bd3 0x62150c58b0541 0x31c3c44ded818e) (w 0x37c64f087869bdf 0x1a1a6f9c9e10f61 0x12d44c34687852e 0x37de19f88809beb)) (q (w 0x1a1a2d9c5b30a79 0x12bc58d468783be 0x1bf42bf80f29bf3 0x16243a5457f8d36) (w 0x2e434745898b3a 0x37ee16b89c08d1f 0x24224f3c48313cd 0x1b6e19882970db6)))) (q (q (q (w 0xcba484c9fb1b01 0x10436d4dfd8aea 0x376e34d8dda8db7 0x1c2a6ffc0a501e1) (w 0xc14554470b817e 0x37844314aa985ae 0x37844a34e0191a6 0x381600787a89c07)) (q (w 0x2072703ca150031 0xcd440a88191b1a 0x20dc6f28341067e 0x1fa63f487429b1b) (w 0x29666a3833f14b1 0x15c08e4d479376 0x26cc6db4de5986e 0xb6400780c5186e))) (q (q (w 0x30de3128c529367 0x672629c6251bf9 0x2d2c4314db78286 0x21426fec0251697) (w 0x214c42c88571972 0xd410f4e0990ba 0x378444c40318062 0x1a3438c421f9102)) (q (w 0x12fc2c8468d81ae 0x1c663338a4e8b23 0x225444d88930c46 0x21a43d14e0b913e) (w 0x159c10f857d17c2 0x1a243178c6d018a 0x2ee46d484bf14d6 0x264c4d8815d0f6a))))))) (q (q (q (q (q (q (w 0x21407b86c9151a 0x159210fc2d90516 0x1d2c298803f0b02 0x1a6425f862f01ee) (w 0xe846fc8b1b1362 0x29544ce871f0e42 0xfe6bd821f0712 0x1f4406281ff11ed)) (q (w 0x400380090fb2 0x1d74575803f065a 0xd3c38a87170e36 0x662f8317068e) (w 0x1e5f38a891745 0x2a442ac89bb1005 0x29ec01587d91012 0xc5c0008ca9000e))) (q (q (w 0x2c4460c400198be 0x382c57581ff1b02 0x117c2f583ab0a62 0x1ed41c48a6b0c5e) (w 0x264c4d88a170e42 0x2a443648699151a 0xd1c000816501e2 0xf6421c400198be)) (q (w 0xaac4fc400989f2 0x165c31a403f9bf2 0x36a459689f9097e 0x14c429f8896843f) (w 0x15f457580b514aa 0x1c7c4d8899d0c5e 0x600082690712 0x2f5c07b80850659)))) (q (q (q (w 0xd3c38b815d0d92 0xe221ecc4c3017e 0x100c263453181ba 0x50423080850036) (w 0x1a6c36c875501ee 0x2fc4e387c90f86 0x14c4374802b0986 0x9a41c4402b8002)) (q (w 0x46d8871f0056 0x29ec3f487128003 0x1c64485402b869e 0x1186480891311fa) (w 0x22e2263c6670cb1 0x21a4459468990d2 0x21ea389c689098e 0x131e3898875098e))) (q (q (w 0x1c4e43f88691179 0x1a140e48af9098e 0xb6419484610e8a 0x2e40608a450496) (w 0x131e25f84b51b52 0x94435c83af0ac9 0x29c22f81e90b32 0x1b1c36489930c5e)) (q (w 0x1e1426380f11522 0xf943a582270de6 0x36a416c84610652 0x29e25f84b5148a) (w 0x29a0f4c6230e25 0xac031816302ca 0x36a418b8347097e 0xae31881e9148a))))) (q (q (q (q (w 0x29ec0b28c5f01e1 0xac3e4869b17ae 0xc5c14f829d052e 0x131c078402b8002) (w 0x162438d834f02ca 0xc5c1a381e908c2 0x18e2c98bd71b52 0xd3c05c868d15d1)) (q (w 0x29e02e8007007a 0x118411386b51315 0x188c49341638652 0x82410280b902c6) (w 0x29ec0b28ae901e2 0x18c2838c03014e 0x28a45eb85930b3a 0x18bc3188da9148a))) (q (q (w 0x1c7c39089b10d32 0xd1c0158389133a 0xae00082d9062e 0x1d1400f83cd179d) (w 0x131c23080f708be 0x18e5228da903d2 0x95452a81d90d1d 0x1aac397804f076e)) (q (w 0x36a438185890e8a 0x18bc2cc859d148a 0x300c283871f1362 0x29e1c487210d32) (w 0x29c489862308c1 0x164c2ce859900c6 0x1a6431786311452 0x1c7c39089931362)))) (q (q (q (w 0x9a41368389133a 0xd1c015806500be 0x167431a40018002 0x2f5c66f89ea8057) (w 0x1f243e3869b0ee6 0x263407b40639452 0x1ba40b283d880cb 0x14c4000831704d2)) (q (w 0x15e412240018002 0x95c010804e814f 0xb24617402184b2 0x2e6311804f98da) (w 0x58e25f840308b5 0x1dd20ecc2c90e21 0x227c42e84f70592 0x54c0558774840b))) (q (q (w 0x7fc26f805718b2 0x258c44f885d127e 0x82631186250c4e 0x27e2015c4bf0055) (w 0x247a122c8fd0ff6 0xeac2e942519222 0x107421d892310f6 0x842be85930d12)) (q (w 0x1d0c3a5874f0d56 0x1b9c5dc8da9148a 0x1ed438389931362 0x94430a87b70f5a) (w 0x15421f8157016a 0x5c03e83f509be 0xa0c2bc8af90022 0x13f4527865f0cce)))))) (q (q (q (q (q (w 0xca4113824b08ae 0xb64195811f18da 0x378468d887484ab 0x1eec48e425792ba) (w 0xb840ce80d1016a 0x22cc43488750f72 0xd1c16480e904aa 0x2fd4170878c84db)) (q (w 0x3a4164826d1162 0x9b616c83470656 0x164c3a586ab0041 0x21646d48a450056) (w 0x1eb433387071362 0x21445358a4f0f6e 0xddc1368b77108a 0x6640ca818b02fe))) (q (q (w 0xca4113800106fa 0x21fa136c2d9068e 0x25c46f083af9a32 0x2d43dd892687b3) (w 0x1dd4170819d01a2 0x2174164886910fe 0xddc074826d117a 0x9b6000818b068e)) (q (w 0x7a449385631b69 0x9c41ec87b70dfa 0x188c4088a7b117a 0xb6418b834704da) (w 0x41be81950306 0x13dc164802683d3 0x12a136c7d90fa2 0xc0c21f8055059e)))) (q (q (q (w 0x29c2bc82f7111e 0x13f458f865f00fa 0x382c44988810bd2 0x100e08f82d9112a) (w 0x10763d18b1f0e21 0x118616c82c909ee 0xcac63684030412 0x100e16c82090652)) (q (w 0x157c4cd80411b9d 0x37843a1883b0e9e 0x17946d485810b22 0x199c4d886e510b2) (w 0x1edc3d687b314ee 0x29ac11e84fd149e 0x211441e883f10a2 0xddc074840316ee))) (q (q (w 0xb641948195062e 0x62c0cc820904da 0x29ec133827502fe 0x6540c1831704da) (w 0x6640f4820906fa 0xd1c000817f0316 0x6640f48209040a 0xd1c000817f0316)) (q (w 0x7a619f87648003 0x1e1a104cbc505dd 0x99e19f883d09ee 0x32ba136c5d114ed) (w 0xb243b240b18162 0x11e467288988807 0xb845fa84c7995e 0xcfc07488810806))))) (q (q (q (q (w 0xb641a380010656 0x107616c841c8807 0x100a283cd790ed5 0x99a201c34708c2) (w 0x2baa133c3470682 0xd1c19582670156 0x814000840305b2 0x419f8341068e)) (q (w 0x7fc5ea8774840b 0x188c44f885d04cf 0x41a0833f040a 0x1f426f8d008003) (w 0x8fc1208017130a 0x100e24f89fc840b 0x164c2fa8c7d0f39 0x1c72298c33f053e))) (q (q (w 0x271a2b2c2c909ee 0x130c09e86d70f8e 0x43c0c58341017e 0x221c2b28b451096) (w 0x293c33389350a62 0x1a40308425083e 0xf7c1ee83d700d6 0x14c649e892d0c46)) (q (w 0xcfc4258461110d 0x1dbc4d88a291a2e 0x14c449781991786 0x1ac0348061068e) (w 0x188c1ef83dd07ae 0x2d4a000c001127a 0xfa230c4df00aa 0xfe116822b13c6)))) (q (q (q (w 0xfc12c81630041 0x1c1c0ca8da70d4e 0x18bc3e187550f92 0x44504021866a) (w 0xe240c58020807f 0x164c31787c90e4e 0x2e82010c335053e 0x16042c889f911fe)) (q (w 0x1eb439389b11b52 0x2cfc30a41638f6e 0x22943ee88b902c6 0xcd41a4834b1156) (w 0xd1c5278667007e 0x1a945d089f884b3 0x9644584531948a 0x197c2ee867c84b3))) (q (q (w 0x261c45b84f50cb6 0xcd44598199096a 0xd1c1bb8259007e 0x13fc65242598c52) (w 0x1596333865b0cb2 0x167616b8ca91c01 0x18ac07a8b6501ad 0x17442fb85f3010e)) (q (w 0x1b9446684fd0cbe 0x1eb43d9869b1326 0x16744c886150f6e 0x1afc2b288d5054e) (w 0xd3c03f81950e2a 0xb5c1a38b1f14f6 0x446387e104b2 0x377406f8a08810f))))))))) (q (q (q (q (q (q (q (q (w 0x32a443183031536 0x2a421a7c8d505ae 0xd3c4c8859d931a 0x5944668a4f0cce) (w 0xb5c000834702be 0x293c466434f84b2 0x36d443145d38cce 0x1d0c3a78437080a)) (q (w 0x36a42c085910bee 0x1ecc37e89b10dca 0x171430a87b70f5a 0x235446088c705ae) (w 0x23222e9c5090ba6 0xb0c2ed82650b76 0x159432c8bcd00a6 0x824468462b8cce))) (q (q (w 0x23542f982098b16 0x1ecc4c986e50c56 0x296442086150f5a 0x9a42e983411322) (w 0x21c02f827504e2 0x2c7c0008629069e 0x17e12c82d7068e 0x1c7c3b78d4f17b5)) (q (w 0x12d40cc8a7b02ba 0x21c02e8062810f 0x18e0cc8a3b04d2 0x197c33e85dd11a5) (w 0x1dcc4f984f50cb6 0x18c4c886150f6a 0x1f84463805f119e 0x4314834706ee)))) (q (q (q (w 0x19642ee895280bf 0x21ea043c667149e 0x25b46f0815d995a 0xc0c088434f85ae) (w 0x21ac088c2d71bc2 0xd3c65485d38aba 0xd3e19a8615022e 0x3604283c0df0a0d)) (q (w 0x8041818a9b1bba 0xa0c12f462b85ae 0x18ac43d8025130a 0x242c42c86a51136) (w 0xa2c16b8b1f08ae 0xf3c6e2462b9b52 0x2c1d0869d0d82 0x17b435683a3000a))) (q (q (w 0xa9c0b18ca90bd6 0x1edc34d80e90c56 0x1ed437387ad1362 0x101443640058afa) (w 0x2f5c00289351952 0x18c431784a7097e 0x1eb434d89b10ada 0x13f432f834f0f6e)) (q (w 0x16043833505ae 0x25546f08ca910e5 0x2d5a005c2d712a6 0xbba1a7c3031536) (w 0x21ec1d1c0251b2e 0x2164352889b069e 0xb5c22b89351216 0x23d21a7cda90516))))) (q (q (q (q (w 0xbbc18180b510da 0x1400545eb85d2 0x92002c087066a 0x378467e887b130a) (w 0x2012315c2d712da 0x18ac65481110a7e 0x18bc53584a70afa 0x275c08b84fd0c62)) (q (w 0x1c7c390800b1362 0x115c07480050712 0x21c19a82d7163e 0x133c26f8936800b) (w 0x197c4b6862b0bc2 0x1a2622b88590c57 0x174e30a855f0ba5 0x164425380250bd5))) (q (q (w 0x26c46d486310b02 0x1edc3d6869b1326 0x13f434485d30b03 0xb5c58f845701d2) (w 0x62c0bf8087066a 0x1aca2f5c005032a 0x25542c086150222 0x5fc0c581950bd6)) (q (w 0x115c0748087000a 0x2b42002c33505ae 0x14541fb83c9011a 0x1dcc2118bd708b6) (w 0x1f1c4c3869b0eaa 0x12d451d87c90f86 0x185412b8a290332 0x1bfc283408785ae)))) (q (q (q (w 0x8041818a9b1bba 0xe8c43a43c985ae 0xb5c22b828b0792 0x21d2283c89510a6) (w 0xe240bf80250792 0x24043ff85310a0e 0x12d425f857d125e 0x36a4318862f094e)) (q (w 0x1eb439389b10ada 0x115c07480870f6e 0x253a1e4c5e9066a 0x1eb44d88631096a) (w 0xcd42f483c9010e 0x16060cc8df48793 0x1ffc4af816304ad 0x13d42c0892f1202))) (q (q (w 0x141e4867d0cb6 0x17c19a83490696 0xd1c1bb825905ae 0x1dd2002c0010c52) (w 0xc0c54d8ddd01be 0xe8c43f405f85ae 0xb5c22b828b00be 0x18bc2be8631094e)) (q (w 0x23642b6885d066a 0x9402f887e84b3 0x115c12c838902fe 0x236419a8631094e) (w 0x12fc298889f12b2 0x1c9c4d88da90c62 0x204407487b70f5a 0x236419a8913127a)))))) (q (q (q (q (q (w 0x22f416b805f87b2 0x1446c83490696 0x2c0a002c001068e 0x137c4d6425989fa) (w 0x177c4c243a3930a 0x30aa2c0c65d0a52 0x122c296898504f2 0x16022f5c4df087a)) (q (w 0x9622c0c43d09be 0x19742c085dd0066 0x962344c66709fa 0x1a362ee86e901a2) (w 0x13f4344865d107e 0x187c31087a70cce 0x1a7659786068d1f 0x141a3868f1161))) (q (q (w 0x1a34420468f9172 0x199c27e86890cba 0x215a346c8cd0b8e 0x96406886e90d12) (w 0x199c27e865d0bba 0x1acc67f87888d67 0x19742ee825901be 0x148a12cc66709fa)) (q (w 0x37844a946b38916 0x82c30a46b58c1e 0x275c1c480f50d7f 0x1f243e187270d36) (w 0x1b1c6de862e8d8f 0x344439802502fe 0x160432785eb05fe 0x2c7c22b80e909be)))) (q (q (q (w 0xcd435a86670c1e 0x29aa2f5c43d0d1a 0x193c34e4117822e 0x20f4359866709fe) (w 0x212c29884a70afa 0x18c431788450fa2 0x1c9c4d8856d1b52 0x17ac08b87b70f5a)) (q (w 0x115c07483f5087a 0x964333860f163e 0x964663868d066a 0x434683490696) (w 0x141a3861f0c42 0x377406f83e684b3 0x14c658f83031536 0x2672327c5e312d9))) (q (q (w 0x18bc2be834f195a 0x148423e80d10d8e 0x5fc4c2864f0cba 0x3a409984df004a) (w 0x13f44048b1f08ae 0x300408b434f87ea 0xd3c43d468d90b2 0x23543468d7d0a62)) (q (w 0x188467f8cc8869f 0x5fc01245318c3e 0x14c41a789548d1b 0x1a3c12c88d50696) (w 0x18343078001068e 0x355c28a4259800a 0x1f1c3aa877308b6 0x2bd451486150f86))))) (q (q (q (q (w 0xd3e4598199096a 0x1a3e00088a1066a 0x1bf40eec1dd0b45 0xc0c3db88630d36) (w 0xde44c8859f0c2a 0x231c46780630332 0x183c00083470fc2 0x18e12c868f000a)) (q (w 0x18c1a4834b0791 0x96400083470d1e 0x2bd404388b880c7 0x257c19a83490696) (w 0xd1c12c806311aa 0x170429f40638002 0x1f7445a80211102 0x2b943d388ab114a))) (q (q (w 0xfc19a83490696 0x18c002861f0c42 0x15f436688828043 0x18bc34b828b1082) (w 0x26c40af8389138e 0x1edc3d681630e4e 0x231c3f080630c2a 0x142e380011182)) (q (w 0x21e2af8e00807f 0x9a44ce817f1bf9 0x21c22b80e9007e 0x141a3860f00c6) (w 0x774431403f8002 0xde41bd859f0606 0x26c44e388c3007e 0x1edc3d6869b0dfa)))) (q (q (q (w 0x187c00080870c2a 0x183c1a3802100c6 0x1ba4088403f800a 0x21e18182f901a2) (w 0xb4436886702c5 0x32a2088c7b70dfa 0x444012816382fe 0x1eb44d88631094e)) (q (w 0x174a088c45701d2 0x21c08881170266 0x21e19a83490696 0x41a38021007e) (w 0xfe03180050c1e 0x19e2088c6951151 0x44678199096a 0x840438063007e))) (q (q (w 0x183c000834700c6 0x17c45e4021800a 0x8446c83490696 0xd1c00080050c1e) (w 0x1649682448003 0x1b32010c15f055d 0x188c46b403f8b76 0x1334663405f8c2e)) (q (w 0x18fc66a85a700c7 0x293c4ab8955180e 0x3312043c05f196e 0x196460385010bb6) (w 0x258433081178cb6 0x32441b984ec82bf 0x13b20eec5010bb6 0x301c28085db19ba))))))) (q (q (q (q (q (q (w 0x198432d865919aa 0x41a384571176 0xd1c000808700be 0x2c342d38cc684b3) (w 0xb6466a8c070c7e 0x17c4ab88cd0cc2 0x190460381dc855f 0x776330865b0cb2)) (q (w 0xd1c0008259055d 0x59439442599172 0xf2655f892486e7 0x1c1b98a7b04d2) (w 0xdce49c880d0332 0x167e43e8da11b25 0xd1c16f800106e6 0xd1c22b815f03ba))) (q (q (w 0x57e16f800100be 0x57c05a82df05dd 0x235c51b88d282bf 0x41a382af02be) (w 0x226c37b8ac682bf 0x77643d8d6b0b7a 0x1c7c07b8cb50c29 0x1b54369869913ae)) (q (w 0xdce25b813c855f 0x37622e9c2410031 0x33d40ee85d318da 0xdca2e9c2d90652) (w 0x174c42c80bf055e 0x305c087895f0332 0x101443d82d9163e 0x57c4b988d505b2)))) (q (q (q (w 0x4043805f04b2 0x198c45d415f868e 0xd1c000805f149e 0xca42ba806284b3) (w 0x198c603863f0c82 0x266a031c2d912ae 0x157c30a87b70452 0x17946f0887d0546)) (q (w 0x17a419485790506 0x197c49c880d05b2 0x293c27e82590cc6 0x402f834700c6) (w 0x96641089248453 0x117a2e9c0011175 0x13e441089c3003e 0xcb43b48b9301ee))) (q (q (w 0x1a5c51a89788cf3 0x47c1778d9f14fa 0x17a460a883f18da 0x8041a382d9182e) (w 0x1b543aa8b748d1f 0x2fc459869d86e6 0x305c08782290d1e 0x34240af85d3068e)) (q (w 0x22ca347c37701d2 0x8a434786b58332 0x37842f2468f82be 0x196443e85790506) (w 0x17a41bb867d1952 0x25840cc82d90652 0x21d236ac001068e 0x165434b46e99952))))) (q (q (q (q (w 0x1a722cacca91b66 0x43c3748595017e 0xd1c16c8405182e 0x1656000805f0daa) (w 0x15f40ce8a7d18dd 0x95c3d986e50be6 0xd9453d855f04ea 0x2ddc49787ff10ea)) (q (w 0x60c0ca819906fa 0x1b5460b84050b2a 0x17c1a3837701d2 0x1a3c11482d90002) (w 0x1c24450422982be 0x664654859590c6 0x235c4668a51119e 0x402f83470452))) (q (q (w 0x101443e415f82be 0x8a645d82d71952 0xb5c6ee83031b21 0x1046e187ba8d1f) (w 0x1b945b28dcf0d82 0x1eb43d986fd1326 0x157c25386150f6e 0x1d34347887d0142)) (q (w 0x6541be8da70d5a 0x115c074822902fe 0x22ec4878939101a 0x197c2e88a4f196e) (w 0x44ab896109fa 0x32a42cf4229868e 0x31722cfc8bb05ae 0x229c62b825f1582)))) (q (q (q (w 0x156469d469d85fe 0x2d434e80d11522 0x21f416b82ef0f62 0xa5c44e82030d3b) (w 0xb5c4ab83470516 0x443e89731176 0x70427780a08407 0x21f41e482030dab)) (q (w 0x115c1bb80e90d1e 0x445d8957068e 0xd2c11481990a12 0x6642cf83170692) (w 0xd2418b83470452 0x44ab815f0696 0x10f465b860a8407 0x25cc310861f0c92))) (q (q (w 0x98454c82fe8453 0x2f846c780df0166 0x1b54099869d00ae 0xa5c44e8c5d0452) (w 0xddc07483c90516 0xb5c407834708ae 0x188430f86490c1a 0x2ce000887d12e6)) (q (w 0x216c114c4df12c1 0x5fc0c581990142 0x3a434780b304c3 0x187c324834708ae) (w 0x418b88bb0c42 0xb5c6f0896e8167 0x21f41308ca88793 0x187c32480b30792)))))) (q (q (q (q (q (w 0x255c45d82030c42 0x41a3845701d2 0x832059c15f062e 0x22da101c55503be) (w 0x95a130c8b9146e 0x1c421e4c2d716ea 0x37741818a9b01be 0x167e16b8b1f1572)) (q (w 0x29445d6811712bd 0x1a3e00a8dd8822f 0x335432c8b210bb6 0x27fa36ac6611646) (w 0x332c44d83ef1b4a 0xa5c44d8b470c86 0xb5c347815d133a 0x2b040eec1dd10f6))) (q (q (w 0x13b237bc2d70daa 0x1c0e5288c071642 0x13e46e583e30a1d 0x4f43b481151bc6) (w 0x2fc00382af065a 0x202449a885910f6 0x115c08b87030cc2 0x129c130859f1572)) (q (w 0x275c1e48a6a800f 0xabe3b787711326 0x1bdc0e080070141 0x422b837701d2) (w 0x2c7c55c8a51062e 0xd2c130859f05ae 0x45a003c3470692 0xd1c55c80070332)))) (q (q (q (w 0x25e434b8880800f 0x17a42de85c304c3 0x2e242d782608793 0x2b043d342618bd2) (w 0x66432183c904c2 0x442130ca511166 0x66413083c9894e 0x9865108a511166)) (q (w 0x1a5c52a806d12f1 0xdca036c5e9053e 0xa9c3db8de30db2 0x66456486151522) (w 0x28fc4bc4373817e 0x1b4440837307c7 0x664130883f017e 0x2ae452888b31156))) (q (q (w 0x2b04347406d8bd2 0x154443b85bd0b56 0x113c6db84a484c3 0x35ac2d7868f0a02) (w 0x190c130869710be 0x115c1bb80e90142 0x270a37bcca91572 0x21aa060c0f50182)) (q (w 0x32a437b84a70d2a 0x18ec5398a5481eb 0x154432d85ef10ee 0x12dc1b984f50a2a) (w 0x20ec05089dd017e 0x1ba407a81c1055e 0x3a4654859f10da 0x2944000845706ee))))) (q (q (q (q (w 0x1b416b8b1f1572 0x3bc22e40f5868e 0x2d943c58683030e 0x2f546d2871081df) (w 0xdce44a818785de 0x2842af84a701de 0x101437e899310ea 0x24bc6d387b70f5a)) (q (w 0x2ddc48087ff04ae 0x3d40bf819906fa 0x1c03682d7163e 0xc5c000845701d2) (w 0xd1c55c8a510692 0x1b040608b92800f 0x1a542878b6509f2 0x2cc003815e80db))) (q (q (w 0x16dc26e8a38800f 0x3063308bcd198e 0x3044a782af13b9 0x13d42ed86d510a2) (w 0x2ae4330865b0cb2 0xada060c2d7163e 0x66400540ef8cc6 0x3d606080ef129e)) (q (w 0x3d4428818b0015 0x2cc00388b10182 0x28345ba4007868e 0x184c24e84548017) (w 0xfcc34740b38026 0x301c633863e8183 0x57e6b580c081eb 0x30212bcddf182d)))) (q (q (q (w 0x18fc26a84558ae2 0x167e32c8641180e 0x3ae07680eb0afd 0x3b660384550c7d) (w 0x115632c86411642 0x158643e85611249 0x25ba14cc2991249 0x19644b9868f8bba)) (q (w 0x158237bc3470002 0x1bdc2e982d7080a 0x293c4b0837b06f2 0x44ab86590ba2) (w 0x24922b0c007068e 0x11dc30946f794be 0x197c388870385c2 0x1a3c67a82d7101e))) (q (q (w 0x2cbc5ea869c8e0f 0x1014407865f0a06 0x332c34e471385ae 0x1c1c52c87130bf6) (w 0x17ee16b840512e6 0x1edc34d86fd1b8d 0x17ec34ec55f0c2a 0x174c16b840510fa)) (q (w 0xdec1bc8001068e 0x44ab80070ac2 0x258427a870a8ac3 0x41a38a4f0cb6) (w 0x13f44ee89608bf7 0xf2c22f470789ea 0x21c492855d0bee 0x264c372865f0ba2)))))))) (q (q (q (q (q (q (q (w 0x1edc3d687b30afe 0x21c27e855f0c2a 0x21e46b82d912ae 0xabc383868f0cbd) (w 0x101443e80870cfa 0x2fc1bc83770ba6 0xccc46b834705b2 0x255c2b0885b0bf6)) (q (w 0x25ca043c0070002 0x188432486890d3a 0x25ca1e5c60f0c3e 0x2840e2842b04b2) (w 0x1ed43b9850f094e 0x197437b84f50a06 0x249212cc96108ae 0x174434789730fb6))) (q (q (w 0xde445d83cb12c2 0x1bdc3d986e5068e 0xccc42d82e91b42 0xdec000805f0c1e) (w 0x15646a389688ac3 0x1db421c8a928aff 0xf435686910e9a 0x17a42bf85a30082)) (q (w 0x1dcc2b082590cfa 0x1edc3da869b0dfa 0xc0c1e589610dee 0x216c45d82e91b42) (w 0xccc1a4834b07ea 0x187c02f8a590c92 0x21c30786230c42 0xd1c1bb80e912ae)))) (q (q (q (w 0x2034003837b06f2 0x30ba02fc0011272 0x2c4195408798da 0xccc46640b185ae) (w 0x294415b806310a2 0x274a031cab90cc6 0x96653d87b304ea 0x25e403f861517d6)) (q (w 0x8fc51a8ae700fa 0xbbc05a87a3028e 0x47c16c8c6d0652 0x22ac3ef8347182e) (w 0x198445988b90fba 0xde416c8cf50b3e 0x1c02f80631572 0x14521e5c3470002))) (q (q (w 0xfd621a8a6318ea 0x2e4c4e184f91041 0xf2c450456181ee 0x2a4406882e08797) (w 0x107617780b5083a 0x167c5d688750abe 0x2ae416b840519ea 0x174e3cf8daa8b3f)) (q (w 0x1b5403e823f0031 0xb5c67a8329163e 0x5742ce423f86ca 0x8fc03f8a7b02ca) (w 0x2c7c36a8809126a 0xd1c55c82d7080a 0x98429f8876847f 0x2faa130c55f0aa2))))) (q (q (q (q (w 0xfd453d859d931a 0x1dcc3728bd71786 0x1edc3da87b30d36 0x2c7c11f82610c2a) (w 0xd1c55c82d7080a 0x1b540ae841c847f 0xb5c2028cf5163e 0x143c37580c0883b)) (q (w 0x15f432184a709d2 0x1ecc3b986e50be6 0x107413086150f6a 0x10142cf823f04ea) (w 0x4031837b06f2 0x17c55c8329163e 0x1c1e582d718da 0x17c22b8257068e))) (q (q (w 0x36945f6423f868e 0x94c32182ef1106 0x9c42f9820d0afa 0xfd42ce8a7b04ea) (w 0x1ecc37e87730dca 0x218c30a87b70f6a 0x1f8446a84050b8a 0x1b5411f88cf118e)) (q (w 0xde41e582d7163e 0x17c0318ab906f6 0x8fe1a38001000e 0xc5400182010ac1) (w 0x1e8c54889fb0d82 0x1a6c07480b5018a 0x1dcc3d689930f6e 0x1a443b686150f6a)))) (q (q (q (w 0xfd417788ab0fba 0x1ed43d987730dca 0x1b5445c83e30c2a 0xddc44087df1166) (w 0x158c49140039572 0x13e41558b9884a7 0x264c05a8b930797 0x18543da87730f5a)) (q (w 0x1a443a6876d05de 0x168c01e80410d5a 0x18543db869b0dfa 0x202449a887b04a6) (w 0x101458f86d5022e 0x61c321441d9572 0x174467b80c10b5e 0x104356874d1b9e))) (q (q (w 0x22542d18d6b007a 0x2ae42028b1f10ea 0x33da2b0c73d17ae 0x15f406085f30ba2) (w 0x129c5b986430ace 0x219c42f806d1ad6 0x1dcc3d689931572 0x2f5c348876d0f6a)) (q (w 0x1b9439e87b70d36 0x222a036c6150f66 0x1bf434d85a30082 0x10146e886150f6e) (w 0x167e56080c08b3b 0x2ee45c987430ace 0x18543d68993016a 0x1b42ce8d6b05de)))))) (q (q (q (q (q (w 0x15846b783f5038e 0x1dcc3728bd70e7a 0x1ed43d9869b0dfa 0x10746e886150f6e) (w 0x1b60018ab9080a 0x2cc0fa85e50cbd 0x91417f88a70ace 0x2a445c9871101a2)) (q (w 0x24b422b80b5018a 0x1dcc6b787ad1326 0xbbc4aa86150f6a 0x1ecc3b986e507ea) (w 0x1c246e886150f6a 0x1b54036894f12aa 0x2ae41a38003163e 0xcc41a4834b1442))) (q (q (w 0x18c1bd8379047e 0xd1c000800700be 0x305c6c182ee8007 0xd1c00180e908ae) (w 0x20c27c406d80be 0x20e5c98b6501ae 0x20fa059c06d1141 0x1c05981f58666)) (q (w 0x2c30a40b38006 0x216443d82530017 0x101422a8661022e 0x264c04141179572) (w 0x18545488beb0f5a 0x171405f84b713ba 0x1b4467884111aa 0x2ae422a866106f6)))) (q (q (q (w 0x2cc0008063055e 0xd1c003805f0006 0x129c55d884880db 0xccc050885310b2) (w 0x115c202806d062e 0xddc07481c106f6 0xabc55c84550cc2 0xc059800100c6)) (q (w 0x17e1a3800700be 0xb6416b81f51141 0xe003800300be 0x17dc28985d11665) (w 0x17e3308b68800f 0x18e26e85c31471 0x1334036cb2b127d 0xb643208c070c7e))) (q (q (w 0x301c036863e8107 0xb6460b8d71024e 0x2ce00188bc80db 0x44bb8ab90c7d) (w 0x169c4ba41f58006 0x21fc266893f1952 0xb5c2028641180e 0xccc0c580b303ea)) (q (w 0xd1c55c808311b2 0x44bb82b710ba 0x156456340838006 0x16c42dc896b113e) (w 0x25c211fcca912ea 0x7d411f887f1bc2 0x25dc0cc80b305ae 0x20c4b183470002))))) (q (q (q (q (w 0xccc64a41f58006 0x23640fa82458662 0x115c1a3808300da 0xc00089771572) (w 0x20e0a382ee80db 0x297a0facca10c85 0x11744c989270f5a 0xc16b840510fe)) (q (w 0x27fc665877487eb 0x190c25383f5016a 0x256400089771572 0xfd600180b305ae) (w 0x61e42e8813030d 0xf6220ecb79124d 0x2f2418b8da304b2 0x6641be80a112c6))) (q (q (w 0x8fc0bf8183032a 0x22f416b840510fe 0x20441a3845701d2 0xfd431d857d127a) (w 0xc000897700da 0x21fc38480b284b3 0xfd412c818b047e 0x8fe000800312ee)) (q (w 0x227c4ba86c5124d 0x16f42e185b712d6 0xd1c6368b2b127e 0x44bb857d1572) (w 0x50c4ff42598006 0x365422784a507da 0x170c28e8521127e 0xcc444f867b0b5e)))) (q (q (q (w 0x21fc12c88d90142 0x3a405982d7080a 0x2ae4409845706ee 0x1b41fa863b12b2) (w 0x8fc000800312ee 0x10dc13a8ace8167 0x2ab42fc85f30762 0x1fc4c986e508be)) (q (w 0x1f43d687b302ca 0x154409486151522 0x25ac2848975127e 0x19ec2dc85c3046a) (w 0xb641948b2b1756 0xcf446c889f182e 0x2cc42e8333017e 0x24f4408834706ee))) (q (q (w 0x18ec2be8ab91026 0xc4bb806d07ea 0x8fc1bd83790002 0xac6d486a48003) (w 0x16446d488fe8007 0x6644f489ea8057 0x293c32d88b309ea 0xa7c12a406d8002)) (q (w 0x1fc3d182391102 0x22e4141807d130a 0x22cc27e86670cbe 0xcac08f82c90652) (w 0x1b43ef88ab05b2 0x445d88b1005e 0x176c5c2406d907e 0x26144d684cf0746))))))) (q (q (q (q (w 0x18d45b785f48167 0x1c7c39189b10dca 0x4a614f85930706 0x3040b2c4df17f1) (w 0x367211fc6570bb6 0x2cc2e888b90252 0x1f7c4c284fd0cae 0x22ca059c8b1107e)) (q (w 0x1f7c52980b3005e 0xda41b580011176 0x22e45408d9c8167 0xba094c6670002) (w 0x4a41a742598002 0x1b603680b31176 0x1034059c4170a51 0x195c44485710182))) (q (q (w 0x245a094c98509fa 0x1b445042c98aba 0x1b431188a080db 0xd3e52788b080db) (w 0x185445b8cb9167d 0xf1c4cb87a686f3 0x22e465c85db02ca 0x1c9c4d883830056)) (q (w 0x5e41bc87b70f5a 0xa241b8898502b2 0x1f7c41f84fd0cae 0x22c445287dd1156) (w 0xc5c0008377069e 0x2a841c2415980da 0x1f243868727063e 0x2b946ac434f8f7a)))) (q (q (q (w 0x13f42c0837d9172 0x22c43ef883f0f4e 0x56430f862108ae 0x103c57b83848763) (w 0x137c3e4834f0e4e 0x10f45128606869f 0x18bc2be837d02ca 0x1f7c41f87a7069e)) (q (w 0x187c1d886510ca6 0x422b81590c42 0x401788b300da 0x2f343448c9682b3) (w 0x56445d4165949e 0xe0c5db802a82b3 0x1edc3d687271362 0x375430a434f8002))) (q (q (w 0x199c45c834f06fb 0x22943ee88ab1166 0x5640368001005e 0x188c32d402f9176) (w 0x566245852680db 0x2e21a7c61f047d 0x17ac66343b185ae 0x118466343d98c3e)) (w 0x19642b285db0362 0x13f427f83b107b2 0x2f3416b8b1f08ae 0x763)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46733606772761),(1,517249968631458558681038401253887506104326),(2,64681442464492038264176656),(3,500954135312069430895459702177450869260320),(4,866659581401112380290655043600),(5,468427693264969753),(6,14942159955973048942596),(10,128657491853459),(11,128657491853475),(12,131952268165232),(14,49186790657690541945617043362045624329),(16,1261042532360593428),(18,8117522257818525302825),(19,10872832007),(20,23576857594766550171230217),(21,517249969199383362370649543304339792314374),(22,1333157856262234119),(23,631425589077177346373317787673),(24,11812544647),(31,1085480221950714013),(33,9740205143287027277828),(34,9740205152083120300036),(36,10201727113),(37,62870636630567371377090700),(38,562999986905186364),(39,75565759887245458265227421),(44,121506505031821),(45,8117486221324723634324),(47,1148557009375428781),(49,9445881522747591991469),(50,1261105754346299400),(51,66498742336049359281422377),(54,1153061707239112891),(61,1126002723126517919),(62,95668115996806),(65,121507981533339),(67,619034704996314794108743032978),(68,15301681193),(69,1585320401322631191),(78,1153054011731837073),(80,66498742336053757865033852),(83,131403183644839),(88,77078245336356345905373367),(89,77379997225459181418029216),(92,77076917161763744733610141),(96,1126028564334477490),(106,89070979162196),(107,152834129715218),(110,1445724205567451165),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(117,71948319382823120852860101382675570711),(118,9445872513900009439410),(119,1148557008301170773),(122,9445872513900143657142),(128,17181942011),(132,65289927187904619238072468),(136,819717261098713120),(139,42374274347645564942881379274225000473),(140,864785694038827049),(141,10404391531424638001170),(142,8043699253277296402579),(144,130857387352227),(148,348491517940595883281493578642876806701190),(154,12986944728736519659541),(165,132504104648861),(172,633893310382813301946463813784),(173,3121256),(174,131952670539881),(175,76473782516624321594892445),(177,725141666776186921),(178,5192928284126082152263987303260284),(179,837725061732933690),(181,76776013998561125484421298),(195,76776124724051664451248156),(196,10330361344806667583505),(199,11806208974137992650769),(200,12987016787981905403921),(206,105564391800980),(207,16779010195),(224,1008911880453062808),(227,14462598659850004201478),(229,1153061708514549982),(231,864746659497156672),(232,92369178492993),(234,137453047701667),(236,75564874330933330774827142),(238,23112782560152016790145723884651453497157127471136),(241,96718234826097956214775833),(243,56219220044651013377073177),(244,6346409624768457744445),(245,161631296610338),(250,9372085537604968906780),(253,819750800968704162),(254,5071171918015530835317683802882200),(255,102815948365981),(257,89464680070533170950643750),(258,4564081959202345858818721358971014),(260,6896479832737993273440440555118650),(268,6826097041476037140617),(271,517249968955994447126829475691276783452166),(272,1040432681274646680),(273,596756921190862108112477814918),(276,9298154421377741848672),(280,6369414459848786694577464793120794),(283,101166612840476),(287,42540468498609104834236603480675713181),(290,77380624540873860674199611),(295,693314125387869077034733117465),(296,16107864169),(297,131948912386089),(298,859451155350360430885778195005144493067816920021099842817017205956624),(299,1139528367697543355),(300,4612122914324849590297),(304,42374274434308923294718113767368826985),(307,139650527502493),(310,1148539963321016431),(313,10920972448372451778596),(315,111225344855154133039439913),(318,1076457628526428294),(319,100067035119783),(322,309517654397525855717827125280),(326,13134644787616005070889),(332,623959260669658789606316154921),(336,309519165702284251852175548441),(340,2271823009066154195719340926566406),(341,186922681606164),(342,6530926617748053295238),(343,106695968578120591530958873),(344,9445818439364708245664),(345,869292046204256390),(346,1085464828318040198),(347,1153060607928541269),(349,55616971036922052972101768),(356,7584161871),(358,4612140935321771122748),(359,1080969475564863656),(362,1135039063399366828),(368,9224227823600595656854),(371,8302030231502895423635),(381,828762948696850591),(382,7010591510957521100953),(396,140200686051494),(397,1531270607986597908),(403,864791195960017048),(406,14794640053176776130566),(418,16912646268),(422,12544650716782462148672),(423,42540468476324370738370336588729417885),(425,12953395363),(426,309516445619311729872514547757),(428,869299743725060230),(433,1067479020399337635),(434,1126002723462045853),(441,5132068667451515468422971870937132),(442,1144019321196298385),(444,13873100098788617019574),(446,25234423921),(455,1896074823731028004),(463,10872832067),(465,5192893613644031812848207485083782),(466,108312768168070),(467,13355991186),(468,116009349562502),(471,25235013800),(472,2854842513473736586709405127997908834008440857),(474,11953868503918762827780),(475,11953940561512800755716),(476,11953940565911115702276),(478,14228750533),(479,8412706208291262996684),(481,2670663),(482,1753287),(483,1884359),(484,995395580791103520),(485,32156939114529455919700175027883029253307603517456),(488,120960574849172),(489,1581204),(493,89464348029139843910148101),(496,37783101322570960462282812),(497,1139542659335299177),(498,14942340130748496445506),(499,112710814679174),(502,120407396073606),(503,129203489095814),(505,128657491853447),(508,973127260261581627911116963872),(511,138551418626172),(512,37783101322573159686701104),(513,122606016749714),(514,12282380457),(515,9408852906269715636422),(516,15369642189),(520,14832795845),(522,15302434957),(524,995408229403304106),(525,15369609357),(526,76770516224727737774088217),(531,131955422757008),(532,9335106465120168443968),(533,9445818464105129156753),(534,117110941868189),(539,12396644407632368042000),(540,12396716465226405969936),(541,12396716473473078755344),(546,123159329734800),(547,1004400035360940166),(553,37222846487515946744272974856313798803),(554,9445881522749269590194),(556,100616455266454),(560,557138911699592948717769171089),(569,1040450825364332710),(575,9408875429215654568089),(582,13134563722822712401961),(584,10330361346456203501573),(586,819743653069250706),(589,15532721522146049073188),(596,9334894775593294045318),(600,1711436583984922653),(608,1531279404348055581),(610,5111731758258414539489968646234137),(611,631414406698254763384814886956),(612,1053962173800874068),(617,995415928467324956),(626,119996217917564905366634504),(631,1135030266232471708),(632,9298154428528259072029),(633,140203907670182),(635,1126004372998037667),(636,192420910940190),(642,1008928926708973726),(643,21559647133577263220227164447261687483344160653340),(664,1148555909796561008),(679,1026915278745280556),(690,77078245457960682669604998),(693,12581165904211053412388),(694,1711436583582261277),(695,102815948316756),(699,5192928280498603559502268958359721),(703,623994624443210739459404832809),(704,5192928280800945838997101926916230),(705,89471357805398652757549064),(708,123315045777652445849600045),(710,65305546110558776927524043133746167844),(714,12482723880),(719,9408965506156004475058),(729,132506520756420),(734,1139548160047816861),(739,140204578537530),(743,963870936913961112),(745,126941380519149862096740397),(746,13134550210373489074181),(747,201218077835310),(754,1080995317913796782),(755,4169432588350281588765),(789,23295470264819542871466170688132164467228979282032),(793,12544348973407935168532),(795,16980598933),(796,42041399458569453439557659473397153938),(804,1135035763589218428),(807,1148549862415261808),(824,141304224292960),(826,8892362084402716844189),(827,119686534126683053747281926),(828,2158008165321736853586754555376486135523025440636582100998),(829,76776124724053316537417901),(831,9777071615334374490116),(832,9445602264932320223377),(833,14499438098204019703812),(834,14647012050793696116740),(835,257522055946651336867326459912),(837,14610172612439680614406),(838,8117522257817987522593),(840,15089787958356128956422),(841,4868253727655068799777709921271948),(842,508960090381426720),(843,4169432570757760000032),(844,3449113),(845,3547417),(848,3252489),(849,3350793),(851,3219725),(852,1153061705292898464),(853,3350797),(854,14351918195407746891782),(855,240186059693386569947027841049),(856,1157550456076796000),(857,633893310382813301946464207000),(858,1008906376451465241),(859,972894629849628806),(860,1860009738398629923),(861,3186967),(862,1026939476592181396),(863,206711474692105),(864,2877899257575767162896),(865,1153060609606951085),(866,2292179710789637620605844837441561),(867,115152582665261530910760982),(869,1711436585461653564),(870,1062962223813861533),(871,3121509),(872,3219739),(873,3416349),(875,3514653),(876,3547421),(877,2048704128861886609078791503609881),(878,34155881083305464107999273),(879,137453383622834),(880,17248559200),(881,3088713),(882,3481969),(883,3514697),(884,67706044513387539006455840),(886,107900798693555476030062617),(887,10201759768),(888,3252519),(890,3006759),(891,206725098471465),(892,7121298996998347890838),(893,12986944727638283100185),(894,3547433),(895,1008895386972848156),(897,619037425190089391466979147939),(898,3481901),(900,1499305),(902,3383611),(903,3984965149814021595204),(904,1125997774250328198),(910,10872832079),(915,3547457),(918,3219781),(919,3252549),(921,1080995317913796799),(922,3252551),(923,11342684313),(925,500914421643819637894367853433639535886352),(927,2629736),(928,1876053),(930,14610298737421724516418),(931,11806208975238712369193),(932,3219821),(933,15053020595190753755202),(937,9445602261633785397393),(938,3449173),(940,3514709),(943,3837305590894179852307),(944,10872832072),(945,11806353092076257017881),(946,94568872820780),(947,57180779356180),(953,3514721),(954,17046978706),(956,1878060425221546020),(957,3449189),(958,1715930838636208196),(961,125355198398564),(963,89070912028700),(964,15436365970),(965,89464347790447414392070149),(966,14362624146),(967,12987016787981905428497),(968,140754468692181),(969,116559105376340),(970,9445818439364641030278),(971,1153061708111863998),(972,111225344864159682825420845),(973,1035929081647144988),(976,105563989098560),(977,12215140498),(978,1445708812404367385),(979,128657491853494),(980,89070643593240),(983,207266331197500),(984,138549337931900),(988,123156175143008),(989,328785314464317460),(991,3121505),(992,7859015605118302519324),(994,869292046472691846),(997,1053962173263904832),(1001,8117526748223207784582),(1005,111225344864155832655675433),(1009,53174799361698675081381447421441286164),(1011,386269332112014665571836854288),(1013,990910679707459780),(1014,65894279507321682803384404),(1015,1148524020402372762),(1017,990909029164671124),(1018,1053962173263798330),(1020,3579091739247865626692),(1041,140200283398314),(1044,633883637574137179581516587142),(1059,15975389310328653709353),(1062,633901772974077914509910450204),(1076,12550856873),(1079,1053962173263708200),(1092,8302034752697527656605),(1107,1040435979809480854),(1110,4169292949822187536409),(1121,8634089657920746111004),(1124,1053962173263855674),(1134,12282175636),(1137,11806479192865823391789),(1149,1148547663124029610),(1153,77077913344507014825640081),(1154,9445881484811621900447),(1155,1130524467246309524),(1156,1080965076175986800),(1158,837764099160416317),(1160,1876180),(1162,14228660308),(1167,16107995241),(1173,4612172460519766851664),(1177,14056981969858388688941),(1179,1080992568060772464),(1181,1711436585461579853),(1183,139653681987788),(1213,12987016787980898795549),(1214,7896035226495780937880),(1215,11946762393),(1216,1531279404817883209),(1217,4612172460518827106333),(1218,1013405584475791494),(1219,4612122919274463854624),(1220,9445818464106471301265),(1221,2150158270771006118228631549427716),(1222,1458197),(1223,864796144299327633),(1224,102261628313658),(1225,3416405),(1226,186931808477204),(1228,3481957),(1230,468410099401359392),(1231,1697892797807820832),(1232,9445818463004208210065),(1233,16778936503),(1234,828759099802067089),(1235,1153027620231053481),(1236,117110941827225),(1237,14295687321),(1238,77380144799411771899379857),(1239,959355791273533464),(1240,3416445),(1241,68010194762983571891372179),(1242,229254349103172),(1243,11806353092076257116185),(1244,12349489173),(1245,16175112365),(1246,1711436584387829820),(1247,12987070831177568092189),(1248,14295646365),(1249,193140408490553001469529890820),(1250,1531292598487195668),(1251,1711436583582310429),(1252,11806208975238712238105),(1253,999917878962200774),(1254,84631891211001264985022484),(1255,137453652058290),(1256,127006882062505),(1258,14295646361),(1259,3449209),(1260,16980263099),(1261,1507511),(1262,12986944728738130567197),(1263,14161477780),(1264,14295695507),(1266,1878060425221546052),(1267,1013428127954256029),(1270,140204713017537),(1271,140754468642973),(1272,100058309795849),(1273,106390084249006641368277017),(1274,15772459181),(1275,15369535597),(1276,2150158270771006118235229424582662),(1277,1507491),(1279,1335444),(1280,140754468774093),(1281,101715093749800),(1282,15368822853),(1283,141304223498304),(1285,1532088),(1287,869289847181066376),(1288,34155881083312061513179161),(1289,12953264275),(1290,12349284499),(1291,1878069770600488980),(1292,1697892797807722528),(1293,99136086640987943144554504),(1294,1603343596529229865),(1295,3416421),(1296,179),(1297,6789226075724264423568),(1298,105015240040582),(1299,869295345141883030),(1300,1711436584387780668),(1301,16845856892),(1302,9445881521099196866743),(1303,828762948092846230),(1304,1711436584656011309),(1305,8412688192240398573716),(1308,1153061709319864540),(1310,9408668240540568117401),(1312,75564763609927145485369478),(1313,9408663734191557648528),(1315,1148522920622030982),(1316,13134568226422340100169),(1317,12282208409),(1318,1139536614504374429),(1319,9445881521098324631742),(1320,9408979025751650787518),(1321,1148522920890466438),(1323,9298167914030587977789),(1324,1135009372222005309),(1325,1139548160853287085),(1326,4612194980717128228937),(1327,25233530921),(1328,1531292599292960788),(1329,111225344855152483302383633),(1330,1085473624947933318),(1331,130857387352233),(1332,1148550411634270377),(1333,25234210844),(1334,132506923622598),(1335,1148557009375551696),(1336,9445818464107209531561),(1338,1139531116543770772),(1339,1148548761762881719),(1340,207266331328572),(1341,23576378033472625478598662),(1342,121506639339669),(1343,37782916796561984982482969),(1345,7932928714643804045465),(1346,468410099535577120),(1347,14227767360),(1349,10331320618124837068820),(1350,3514649),(1351,3088665),(1352,468391955110477844),(1354,1085496718316232877),(1355,9445881521099398504607),(1356,128655344099495),(1357,855785096552456355),(1358,16980599013),(1359,9408965510005838848215),(1361,10330505466592283009044),(1362,16107339888),(1363,84628386370159656615223316),(1364,118210252169369),(1365,1491092),(1366,1531279404348022804),(1367,68726725345372),(1368,1153060609606901989),(1369,186923151433795),(1370,107598567396306945705582628),(1371,1603340847951945795),(1372,16980598869),(1373,12987016787981905764384),(1374,84628386424220445135052825),(1375,2693517401725944012832),(1376,140202431144114),(1377,12953510057),(1378,77380661371280285215678598),(1380,3837359652233596502045),(1381,8523251547150365376681),(1382,129205166956698),(1385,3481897),(1386,468400752277372964),(1387,1062962223612510365),(1388,9445872497405522714708),(1389,1711436585125814331),(1390,1728660),(1391,118761551593620),(1392,1711436584052072507),(1393,68726725345340),(1394,68727060865084),(1395,139104999932013),(1397,1532052),(1398,12953395348),(1399,563003284097843229),(1400,140203907670214),(1401,3088753),(1402,1697925785505669180),(1404,131403183644834),(1405,837765198806908986),(1406,111225344855152483302449200),(1407,9335106465118356217914),(1408,8634089657919538003996),(1410,1085480221749354653),(1411,77380661380310575825158317),(1412,869290396399935622),(1413,6383294111765882896529),(1415,208923115102300),(1417,92366023991336),(1418,9408924974859943420080),(1419,9445818464106203160752),(1420,1058450378587562157),(1421,563000536660934676),(1422,1130507972424163494),(1423,104465887019143),(1426,631414406587574302241830600838),(1427,1058443780578132131),(1428,980554900165229981190756499462),(1430,1711436585059000380),(1431,1085464828586475654),(1432,7932955736791659724947),(1434,1058471818326024355),(1435,131956697014313),(1436,99135643833548586854195208),(1437,855786745887121558),(1438,77380661308244735987212448),(1440,99136086609449551411879961),(1441,1531277205324406804),(1442,137451705688218),(1443,1139541012483776624),(1444,1507475),(1445,102266862780456),(1446,16778936483),(1447,1085496714625130659),(1448,89070979162136),(1450,12349317267),(1452,193520556802127),(1453,1507349),(1454,9335119974268373672000),(1455,9445872497404179644460),(1456,9335119983066211024940),(1457,1144016570403495997),(1458,1531274456545304595),(1459,10330613552982870097937),(1461,140754468700379),(1462,17181941980),(1464,15680808885093716000816),(1466,1531277205324406809),(1467,1008892082800304153),(1468,30528955996465789566951449),(1469,31435797881084508140503048),(1470,2271892346101135253292025345753104),(1471,153933305774087),(1472,9445872513900143747284),(1473,693303852728554641983300378632),(1475,1153061709118161007),(1476,139103993372892),(1477,2080961),(1478,1080969475564830879),(1479,1466426),(1480,12953510066),(1481,1531277205727518740),(1482,122060488851602),(1483,1585381974309847072),(1485,1878058225996693540),(1486,563003286044024861),(1487,1212563),(1489,11806208974137992618001),(1490,3791507817615355368676016846771254045834379280),(1491,10330604558978157584404),(1492,11806208975237504245777),(1493,1139548160047939757),(1494,1157565308946219104),(1495,141304224292976),(1496,141304223629376),(1497,11806208974139200757801),(1498,101166412513425),(1499,11806208974139200626713),(1500,186922681524244),(1501,1581239),(1502,7083837977222285803540),(1503,1126026914529992873),(1504,1040432681274597526),(1505,193520556695584),(1507,508942496181854240),(1508,141304223629408),(1509,11585037197538547228698),(1510,1153061707440677054),(1512,12953510036),(1513,2080916),(1514,1286291),(1515,153933775577095),(1516,89464347903035205851840537),(1517,11806353092076122800153),(1518,105564391800853),(1519,3837359652233529393181),(1520,71335257415371104779002013),(1521,11806353092076257107997),(1522,139103590449325),(1524,84631669823050782706180116),(1526,837758601670074426),(1527,13134568226422339739683),(1528,871587168318328558143272615968),(1529,3837359652233596502041),(1531,9335119940178143903772),(1533,9335119974268373172288),(1534,89464347776934416151093256),(1535,1139548708125802560),(1537,10330559509787811454981),(1538,96717644530287597777657881),(1539,140754468946125),(1540,9445602263284059660464),(1541,8117540287063797284998),(1542,7822284272946888998961),(1543,1711436584656052269),(1544,140754468946013),(1545,1499289),(1546,12349521948),(1547,139100973129882),(1549,1711436585461317677),(1550,1040432131183288470),(1551,9408668240540568248489),(1552,37782916796570231319535641),(1553,7084252354570109820987),(1554,101167352135815),(1555,1607853793696514108),(1556,4381527900319562712592897033412668),(1557,1153054011731583152),(1558,309519165960682791220285775897),(1560,1153061708312830135),(1561,14295523485),(1562,941353489002733713),(1563,1058448728716058778),(1564,999917328065290387),(1565,8486331036854486499474),(1566,1878069771338743868),(1567,130857387237539),(1568,229256563884124),(1569,855786745887121574),(1570,131955422699664),(1571,17047158941),(1572,8634089658472852021461),(1573,19647332181193240051105812),(1574,1153060609606901933),(1575,16175161573),(1576,1144046811872968908),(1577,1067482316853887130),(1578,139648849617045),(1581,1711436584387567645),(1583,1531925),(1584,14020088501504527933500),(1585,14295720093),(1586,1153060609606951147),(1588,77380587633869977040634013),(1589,1139541012483776675),(1590,986392784549593245),(1591,139104060407995),(1592,468410099535675440),(1593,563009333559468052),(1595,11806425149670294757393),(1596,1026937274548166740),(1597,96718677764131256136867865),(1599,12953264276),(1600,12953297049),(1601,11806425149670295044137),(1602,549710364954037452123745222802),(1603,34155991763765507781926937),(1604,9335106465116342353948),(1605,13134590746619499847716),(1606,106394807304618320132292640),(1607,7932955736241568268447),(1608,619040749957517312626043273378),(1609,140201826934947),(1612,96718234970215894344900633),(1613,75565759788164616591442071),(1614,76473302842704113206362140),(1615,5192923331761314468430139832377428),(1617,9335047913369357680668),(1619,633902378359572655932993306758),(1620,508942496047636512),(1621,9408979025752724644060),(1622,16106987561),(1623,140201826934967),(1624,128657491853384),(1625,3407976),(1627,1157565307067269232),(1628,9408965510005369086167),(1629,125908377247917),(1630,9445881512852389896375),(1631,1148557008570163405),(1632,128658297274572),(1633,1053968221517553861),(1634,1053965472738410592),(1635,128657491935436),(1637,137453383336083),(1638,1144053409278304469),(1639,8670965112976415367317),(1640,128658230165717),(1641,1148520721598955670),(1642,140204713058524),(1643,140203504844978),(1644,77077470591120199711760562),(1645,139103993372868),(1646,1139539363417735325),(1648,1148557009174143198),(1649,111225344864155832655814697),(1651,76473302856242410617045036),(1652,1053967671761666148),(1653,1053962173263577112),(1654,1441256888481579040),(1655,1153061708313092311),(1656,12102005421855090442248),(1657,869290396399902854),(1658,1148522371134759059),(1659,1148548761561784510),(1660,5172611207969130747720375494508678),(1661,129207985799341),(1663,140204578537635),(1665,68726456811580),(1666,76473192162267170082062360),(1667,9224331401442813452422),(1668,864793945007521944),(1669,1139543212245549260),(1670,1878056576125411401),(1671,8191322758106519355538),(1672,140754468700347),(1673,1693445829740871753),(1674,11806208965891655467037),(1675,1711436584387616797),(1676,25235013673),(1677,206723219193897),(1678,864780199165861952),(1679,13909529634251403886612),(1680,3837359652232589811741),(1681,75566350083974975632769174),(1682,9372085528807870251165),(1683,77380587633860626896257120),(1684,3088737),(1685,1126017568815333531),(1686,954825249919762513),(1687,77380587521250296924217405),(1688,1053962173263659080),(1689,76473450488741795449864232),(1690,11806479192865823367209),(1691,1053962173733765266),(1692,12282175516),(1694,11806208975237772812317),(1695,102816552394905),(1696,76473450488741795987030100),(1697,75565907348601459046580370),(1698,15302287460),(1700,11806479210458210877469),(1701,11806353092076256993309),(1702,116559575195732),(1704,12349284380),(1705,11342651420),(1706,186929325506645),(1709,5755676919062046441500),(1710,1008907482473635936),(1711,123157651595360),(1712,123157315993696),(1713,21544026153),(1714,17047158937),(1715,869827075031431587910174327554077882369228804),(1716,1139548159443837101),(1717,1139548158436941981),(1718,9335106465116410019864),(1719,12987016787981436035104),(1721,9335106465118758871104),(1722,1499284),(1723,5213205741666275139436277922758697),(1724,12282306708),(1727,1080966725443125292),(1730,702584083737419785),(1731,1008906933187117084),(1732,12986998773583396315168),(1733,10920801280799883427865),(1734,1134990673343651864),(1735,1134996176539451420),(1740,102816552427677),(1741,102816552427548),(1742,102816551370780),(1744,138550881255464),(1746,9335047891933377831061),(1750,65288783422205408773832849),(1751,9445872513899808170189),(1753,842265492248133660),(1756,1153060607928934573),(1757,13134590746619500109892),(1759,114856808003175421045284929),(1760,1711436584656216141),(1764,83570467872792),(1765,10330559522981749661718),(1766,968374536876777616),(1768,11275214953),(1769,10920981424784978264072),(1771,756688307866116120),(1772,75566497784037700388667526),(1773,1072114108659271416307723272217),(1776,1040435979809603753),(1777,351306061514465296),(1778,66498963701488990584733843),(1779,9335178522164785946787),(1780,12349317204),(1781,184),(1782,1080981019430133872),(1783,126458132709525),(1784,959367886572584988),(1785,1135024216435081340),(1787,819749698570559549),(1789,14295687325),(1791,10330320811310509621267),(1793,7822275271799310983252),(1794,89070643503128),(1795,1080965076511563888),(1796,1125985676266569756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2331633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c67f80150f11 0x19742c0865b0bba 0xb5c58f8bcd0762 0x173c5aa878c8763) (w 0xa2c30443d98606 0x18c43e487270706 0xf644398025094e 0x1ff452389850886)) (q (w 0xd9c1b684fd0caa 0x19444c48b0087eb 0x26b4267823f0c3e 0x10361b68a47130a) (w 0x147661283030fad 0x297a206c2d7081a 0x543e1876113ae 0x8fc30f8cff0c62))) (q (q (w 0xe8c4d684a7099e 0x14861b68a47130a 0x8fc52f817f133d 0x2e54240860d0fe2) (w 0x3c0198011006e 0x187c66340378a42 0xe8c4d684cf047e 0xdc3fe8a47130a)) (q (w 0xec41b683f5081a 0xb5c000845701d2 0xa8c2af8c70806f 0xf644aa88730763) (w 0xbdc181887887b3 0xa1e16b85e3050e 0x14a4572840910ed 0x37844378b0110f6)))) (q (q (q (w 0x2c7c14385e5130a 0x13f432e8bcd05ae 0x1f22143ca4f0c3e 0x137c3188531108e) (w 0x193c4c243f5894e 0xfd4012817f178e 0x293c32e8623050e 0x422b80e9163e)) (q (w 0x35e2143c4fd05ae 0x102643d83031212 0x1c42206c3e908c1 0x114417482f303ae) (w 0x167c16b85790c26 0xb5c5238985081a 0x195c1b3836d06de 0xb5c28e42f389fa))) (q (q (w 0x187c202886e88a3 0x2614179840d0c42 0xdbc16b8451148e 0x340a179c36706da) (w 0x261401284a702ba 0x1186100836706da 0xa1c17983b11016 0x115c074803707b2)) (q (w 0x244443b40378002 0x1024202845715ca 0x1fc12a428785ae 0xa0c14b898500fa) (w 0x14241b288231afe 0x414383b1126a 0x13f432f82d7163e 0xec422b80e90c56))))) (q (q (q (q (w 0x2c7c00084fd050e 0x32b430a425585ae 0x5fc1c2872113ae 0x3a431183f5004a) (w 0xbce000866708ae 0xbcc405846104a9 0x199c1ec82870762 0x422b80e9006e)) (q (w 0x87c4dd8854806f 0x2164384883b0522 0x654001802b107a 0x26c41c283830306) (w 0x29ac3db87ad0e4e 0xdc42287d11096 0x361c43a40038002 0x14c67f8ca68057))) (q (q (w 0xbbc13286cd0dfe 0x225410f895b0b6a 0x34d40c1828b0522 0x26c41c283831746) (w 0x43db87ad0e4e 0x1ffc497890105ae 0x141a01bc80110a6 0x14c0a68239148e)) (q (w 0xbbc132825f0dfe 0x225410f86b10b6a 0x34d40c1828b0522 0x26c41c283831746) (w 0x1edc3d680370e4e 0xac1d8895f1a36 0x24bc3ff88531002 0x3a4001894f1202)))) (q (q (q (w 0xe12c82d70002 0xba01bc7091075 0x368417440038006 0x133c1a7864884ab) (w 0x291c4c280250746 0x32dc0b2836d06ce 0x13f440783b112e6 0x1c844eb86f682cb)) (q (w 0x5944b08199070a 0x596000845701d2 0x9662678b070c91 0x8fe11f84cf1359) (w 0x216c12a816512ad 0xe01782d70006 0x8fa017c55d1249 0x196c2ef8a53130a))) (q (q (w 0x59631182d90cae 0x8fe09182e71365 0x20fa143c58f0d89 0xb9e0018663056e) (w 0x17a42848ab91c11 0xbce0018663056e 0xbcc42c83b1006d 0x198c15b800105ce)) (q (w 0xe9c57842e78006 0x1dcc5f842f38f12 0x6642b88c990e4a 0x2ae443a886f193a) (w 0x5bc1b8434f894e 0x129c5738a4887eb 0x66455c8abb0aa6 0x22d42d58cdc88c3)))))) (q (q (q (q (q (w 0x33142d3895e8a0f 0x2ae407a88b88a3b 0xa7c0cc8ce681eb 0x1edc3938383070a) (w 0x141c07a85510c2a 0x190431f8c0709aa 0x22e207acab90002 0x275c1be45078cc2)) (q (w 0x6641c2837d8e42 0x407a85071166 0x6640ee40f58006 0x102428e880b0402) (w 0x18fc60380c10b4e 0xdbc07686570a0a 0x190426a82d708aa 0xec4202834e83bb))) (q (q (w 0x18fc60384d503ba 0xc55c80010c82 0x18520eec0f505ae 0xe1439089d702ba) (w 0x2eb420481990402 0x27ec388434f8cc2 0x98416b830316aa 0x1c844eb861507b2)) (q (w 0xac2288199070a 0x774330834f0762 0x407480f505ae 0xe17380031572) (w 0xb9c0018b771ab5 0x3741c240038002 0x180451280b281bb 0x10f42ee8c2b0cba)))) (q (q (q (w 0x3d606e88ba8167 0x3d20eec5b71b5d 0xde207ac18b0002 0x41c2872113ae) (w 0xc07a8ab90316 0x30e409640f59162 0x32e427e84a5078e 0x372173c4cd089e)) (q (w 0x25bc06ec18b0002 0x37465c896e869f 0x291c2b243798006 0x25cc1bc895687b3) (w 0xd3a1bcc00301ba 0x192440784fd0166 0x255c06e86210c3e 0xc06e897306f2))) (q (q (w 0xd9c1b782e68167 0xbd468742e794a2 0x30400a80170c22 0x13f452881cb05ce) (w 0x145c31e42e783ba 0x13ec1f985a714de 0x13341f942f583ba 0x6f417a81cb02b2)) (q (w 0x7741bb83d900ea 0xb5c060415985ce 0x133427d86b285eb 0x5642218a6f05ea) (w 0xb9c0ee845701d2 0x4cc07a80b31572 0xc0c10d41598006 0x248c36d887b03e6))))) (q (q (q (q (w 0x14a444d8a250126 0x1374031843f12ce 0x291c27e8001197e 0x29441b388d51016) (w 0xb8c56040639572 0x133422784a5025a 0x25b42f08063126e 0x294432b836f06ce)) (q (w 0xc0c5813309fa 0x2cc0ac89551572 0x29409c406381ea 0x11402e808101ae) (w 0x1cac39886bb0d46 0x7c2ae8551076e 0xaac6e580f70c2a 0x264c34c89d708be))) (q (q (w 0xe1438f87210da6 0x62c00080630762 0xe1202ec003017e 0x2582031c18b0002) (w 0x3740c580010d5e 0x18e03180028167 0xc03187a512b9 0x18c3d288b281af)) (q (w 0x21d207ac05d0006 0x35c16b8c1d049e 0x1a646e580d101ea 0x17403187210f4a) (w 0x198c459405d8006 0x198c49240639176 0xb5c60e86e881af 0x35c059895d175a)))) (q (q (q (w 0x185406883cd00c6 0x275c22f8dcb01ee 0x1c843d289930d32 0x17406e83850e3e) (w 0xc05f818b0002 0x264c05f89c48007 0x18e262887c80bb 0x22f2059c267113d)) (q (w 0x25aa06bc7090006 0xa4444f821f0cea 0x2e8c69a81830516 0x1c9c4d883850706) (w 0x249c52f87b70f5a 0x244c49e881108ae 0xec44ba80dd10ba 0xc00080d710fe))) (q (q (w 0x264c556892681bb 0x62c05f83850e3e 0x433682b710ba 0x3d600180dd12ee) (w 0x77407a8d0b12d5 0x25d455c84570cda 0x406b887f0762 0x37600180dd12ee)) (q (w 0x258c0cc8d630709 0x35c43f800101ba 0x129c62040038006 0x37633086c281af) (w 0x226a07ac36704ad 0x4b65a38b610b4e 0xfcc19f8b050ec9 0x72c0078011101e))))))) (q (q (q (q (q (q (w 0x4e627e888902ca 0x3c00881e9101d 0x26144818a5282b3 0x2e605c836902b2) (w 0x8fc15e80310e21 0xb6422b80b903fe 0x314a018c0030272 0xaf40ac40b99a56)) (q (w 0x145c05c8607056a 0x3040e585db09fe 0xc205cc4df099e 0x3a409c80b90916) (w 0xc616c800308ae 0xcfc49283ad12d1 0x1eb44c9845f0a9e 0xef42a282510c2a))) (q (q (w 0x10fc0488157016a 0x261452981290a52 0x13f416c845702b2 0xd9c6cd8a4f06d2) (w 0x224a05cc133149e 0x22c2094c957067e 0xc400180b90e12 0x15e4041832e8063)) (q (w 0x137c06084fd0cae 0xc409484cf05b2 0x51c61b40838006 0x133c060808315d6) (w 0xc616c803109be 0x10fc64984730a49 0x261403e80c10bca 0x29c08f857915f2)))) (q (q (q (w 0xca4195865f0506 0x27a041c4fd1112 0x27ec10c81d7042a 0x54c06283250e22) (w 0xb6421f805502ae 0x15ec2a182d480ab 0x3141de87110482 0x304177809f85b2)) (q (w 0x192c529898500aa 0x199c16c808306d2 0x197a041c4fd1112 0x29e1b483290506) (w 0x3762027c2d9009d 0x54c062809f024e 0x154292809102ae 0x193432582d90916))) (q (q (w 0x294c1b4898501d2 0x115c0418667009e 0xc600181590062 0x4cc12587091b39) (w 0x51c5668710809f 0x30417782d9018a 0x56401884df099e 0xc616c8003009e)) (q (w 0x12a02ac1e91b1d 0xb3c060807d087e 0x199c120811f028a 0x222452783290656) (w 0x12e27e80a7130a 0x12c041c367064d 0x314388837701d2 0x12e001815905b2))))) (q (q (q (q (w 0x3140258083010d 0xb6422b837701d2 0x197c27e80b08097 0xd94636820515f2) (w 0xbac18a83671046 0x12c0ac82d906ee 0x12e001845701d2 0xcc01a8cd3064d)) (q (w 0x1c4416c837701d2 0xc402581ff047e 0x37dc45d403185b2 0x31402a89fb0606) (w 0x542025c0030266 0xbba048c155011e 0x952025c2d90096 0x131c625833f052e))) (q (q (w 0xba418a82e101a2 0x115c1bb80e9010e 0x15405a82d90002 0x20c0018133018a) (w 0x66416c837701d2 0x674025800314ae 0x12e1bb80e90096 0xcc01a8cd31a11)) (q (w 0xddc07480c50e22 0x12c02782d903fe 0xd9c58f81d880ab 0x13c02a82eb062a) (w 0x12c0ff837701d2 0x1512018c03105b2 0xcd4450404b86c6 0xc445d804f8006)))) (q (q (q (w 0x2fb40f687e280ab 0x418182f1016a 0x2bec0d880248107 0x72c2ef836f1186) (w 0x4cc27e8a9f149e 0x1a6c5f440878cce 0xcd44c886150f6e 0x218c4c6809f8006)) (q (w 0x1c9c02a82d70106 0x264430a87b70d36 0x20e0018031066a 0x34415d803901e5) (w 0x2fb40f68a2f05f6 0xb5c18182f1016a 0x235404388cc8073 0x942538c410412))) (q (q (w 0x115c074808302fe 0x218c3d6899305ae 0x18543db869b0072 0xc452c80551322) (w 0x27a041c003066a 0x22c36040878332 0x233c4c68086813f 0x1a6c01c88630106)) (q (w 0xcd44c886150f6e 0xc402a82d714b2 0x1c2402a40398006 0x19c20682588107) (w 0x1c40d882c30886 0x203c4b98cb707b2 0x157c4c6876680e3 0x2f1c0bf8067094e)))))) (q (q (q (q (q (w 0x3a4041887d00e2 0xb5c52c800108ae 0xc401c800300aa 0x173c5da8b2480e3) (w 0x307c1788d8f03da 0x203c16b80e90606 0x1da43a683ca8107 0x1ed43b9832d0d5a)) (q (w 0x2e4c3db869b1546 0x21e30a87ad1326 0x1d3c3428bcb07f1 0x12cc28984390ea2) (w 0x21c3af808b174e 0x1eac3868bc71bc6 0x300c5d487b50ee6 0x439383870522))) (q (q (w 0x18543db869b1546 0x2634043c1991522 0x21f45e389730afe 0x1c44b081990106) (w 0x15416b81330002 0x203448789390006 0xc6018803911ae 0xe60018341107d)) (q (w 0x293c32c85dd03f9 0x1561b384f70cce 0xa8c07587bb1091 0x442c8bc70abe) (w 0xb641b388691076 0xc1a08a6b0f6e 0x21a4074805518be 0xc1a0833f107a)))) (q (q (q (w 0x348c057878680e3 0x216427a8a770bba 0x2ddc4298bc713e6 0x13dc434883b00e2) (w 0x1dcc01c8367168a 0xcfc535883d0f6a 0xe600180010682 0x2492038c0311176)) (q (w 0x258442d89bb00c6 0x21f45e3897300aa 0xcf444e80710e12 0x3a401c885b0316) (w 0xe600180310002 0x1561a083351081 0x15446b833310b5 0xc600180310072))) (q (q (w 0x2f1c145803f11a9 0x1c9c02a8001070e 0x218c4c886150f6e 0x29642e3804f0e12) (w 0xc19a80310c46 0x9426f88ce8073 0x218c01c817f0332 0x1542e3804f0e12)) (q (w 0x188c22b80e9066a 0x1bda01cc0030062 0x16ec366828b1432 0x187c3248bc712e6) (w 0xfe30782550c42 0x5fc0cc822900cd 0xccc42d8255007e 0x296401c88d70c92))))) (q (q (q (q (w 0x183c31186210c3e 0x422b80e90062 0x198463440318006 0xc455c88b919aa) (w 0xfe14f88808073 0x401f837d070d 0x349a01fcd990072 0x3bc459404f975a)) (q (w 0xc401f819900ab 0xc3318d2e807f 0x343442440638062 0x335431f84a717ee) (w 0x29ac42c87ad0cc2 0x28645354071867a 0xc03888808107 0x22e2038c0311572))) (q (q (w 0xfc55c807101ba 0xa7c04140718062 0x40018881067a 0x18e03188b28107) (w 0x264c3b98b65013d 0x185454887ad0f6a 0x22ac41f83e3096e 0x17a414a82a700c6)) (q (w 0x1c40418aeb016a 0x1852031c031007e 0x1c844eb80a787c6 0x17a40418063070e) (w 0xfc018800100e2 0x18c0c5883e80c7 0x3244637403f807e 0x4b40ff8d6b1632)))) (q (q (q (w 0x1c9c1c382971136 0x10240ae86150f6e 0x101463684550cc2 0x2862031c2df06ce) (w 0x9846d98615053e 0x3d42028063178e 0x2552031c2df0266 0x18c22a8661022e)) (q (w 0xfc16f8367163e 0x115c00080311572 0x1a6c4c9867880e3 0x1eb4157808b052a) (w 0x2a441c38c770f6e 0x37443d284b70c2a 0x2fc43a886d0faa 0x18c0388bc7006e))) (q (q (w 0x198c58f800108ae 0xd9c38482df08aa 0x18e0188ab9007e 0x2b9c381826d0be5) (w 0x1b940ce81470dfe 0x3d42af86150f66 0xdfc5bb802b009e 0x1c24031818b0332)) (q (w 0xddc07484550cc6 0xc1b3832b08ae 0xc455c803f05be 0x4b41988afe807f) (w 0x335431f84d50b4e 0x264454240638cc2 0x2204038c331053e 0xc2041c0010006)))))))) (q (q (q (q (q (q (q (w 0x2e94646405580aa 0x2f0c55c85670b5e 0x117c1d98d66815f 0x2ee452688b5155a) (w 0x2bc3d181c90f4e 0x2d406280f101ee 0x2ae46b58bc705de 0x2f5c63b87ad1326)) (q (w 0x1c9c1c382950d36 0x2f0c6b780010f6e 0x20c05387b50ee6 0xc402a8a210bd2) (w 0x3bc35a803f0072 0x2f7404340398062 0x2024204820104a6 0x18c46a890b126a))) (q (q (w 0x2ae41bb80e9009e 0xc0778039007e 0xc0c11b404f8062 0xc8a02ac13310be) (w 0x34c341858d039a 0x1144e1869f02c2 0x21dc230845f003e 0x2e4c05780c1149a)) (q (w 0x35ac00080f101ee 0x1f54433886d1572 0x3a45ee40459ade 0xe1c63b8295008a) (w 0x1a6c4c98a1f0ee6 0x1eb43da870d0e4e 0x374430a87ab0f6e 0xac5a580550e12)))) (q (q (q (w 0xddc0278bc700e2 0xb5c099803f0002 0xc400180ef0072 0x19c1988372808b) (w 0x66401588cf1002 0xb5c077804502fe 0x18a4001845701d2 0x4cc01f80311572)) (q (w 0x14c03e402b8072 0x16bc464403984ca 0x190431f8333099a 0x24343318db9109a) (w 0x23545e38594808b 0xdc41f404f8002 0x13c1998859178e 0x1145bb80030002))) (q (q (w 0x24340188ab901ba 0xae001803f0056 0x1dd2018c33f0165 0xc40014037818a) (w 0xac45e40318056 0x12742458638807f 0x2e2449f89d9089e 0x115c074896b0b7a)) (q (w 0x25dc2708a2b05b2 0xa1c39d8202808b 0x31418d8045052e 0x6540c1817f016a) (w 0x1eb44c98001178e 0x17e421787b70dfa 0x15f430a87b30dca 0xa5c515813303ea))))) (q (q (q (q (w 0x21fc2848bc90abe 0x25dc15b803f0e12 0xb64177802b0062 0x258c6b18762808b) (w 0x21fc0008297008a 0x116015803f0e12 0x8fc22984d50239 0x7fc6b580370eea)) (q (w 0x25dc5158045113e 0xac1bb80e90062 0x1c2401f403185b2 0x296c4ba8bc710fe) (w 0x227c515818b0002 0x21741a08977067a 0xde01580030062 0x1a6c3d686bf01ed))) (q (q (w 0x21fc5ba875b1326 0x1e941c3803f0e12 0x62c05f803712c6 0xac000803110ba) (w 0x2840bf8bc68063 0x2f2401f870910fe 0x115c074850909c2 0x914199885d0002)) (q (w 0x236419a89771572 0x601580030062 0x19ec16b8ab9030d 0x2ae41bb8331113e) (w 0x25dc199803f0002 0xc01888d9066a 0x120c20340018056 0x185c33186408007)))) (q (q (q (w 0xc630b8caa8057 0xde4a585991289 0x6f201fcded05e1 0x330c2d940458136) (w 0x2ed4156821c809f 0x18e2418b3c80ab 0x2cc2038c58b1289 0x133c264408385c6)) (q (w 0x35ac64f863e810f 0x2be00088ae814f 0x6c41d180871359 0x30e460e83c6810f) (w 0xbc2058c2d701be 0x72c04380b1019e 0xc0c60f84fd164a 0x44a0408785ae))) (q (q (w 0x21e00080e9010e 0x380a058c57d1341 0x1c9c4db80b3868e 0x2e616b80010f92) (w 0x164c1a389330c5d 0x21c4a48577181a 0x224419f837709fa 0x252c18182d7183e)) (q (w 0x2c44a440878002 0x250c05c862f0b26 0x114460f8b25010e 0x224419f82d70606) (w 0x250405780011296 0x2cc47140878002 0x18bc16b87c90e4e 0x164c1bb8c0d067e)))))) (q (q (q (q (q (w 0x199c00088911292 0xda057c001115e 0x2e4317857d0a7e 0x250c000894b067e) (w 0x252c04388af015e 0x11201bc0011122 0x11f4031852302da 0x11624184fd0892)) (q (w 0x18e14f859314fd 0x279a043c6470c25 0xf1c00140af8892 0xb5c18082f68007) (w 0x2ce0b680e48163 0x23c44428339117d 0x185c32140b994b2 0x22140ef88648183))) (q (q (w 0x166429b40d391d6 0x23c4518888481bb 0x26c468b40df91d6 0x2dc07b40eb8e3e) (w 0x23410586c7013e 0x1dcc6f0851510be 0x1f243e382d70d36 0x185468b88991102)) (q (w 0x3ac5ed84bd0332 0xd1c3d7888d0682 0x3ac5ed8269097a 0x93409f409f8682) (w 0x1da427c84930642 0x1b645eb832d14f6 0x108c0b4870d0d36 0x345c5ce87bd0f92)))) (q (q (q (w 0x12f40cc809f053a 0xd040758bdb04d2 0x1da43a68008813f 0xaa419686ad14be) (w 0x2f5c28a808d0bde 0x108c0b4869b0ee6 0x345c5ce87c90f8e 0x9a425e81990c2a)) (q (w 0x92c1a080eb17b6 0xd0425e87af013e 0x2362ad828c8013 0x173204fc29b0405) (w 0x350a075c3e907e2 0x1dec50e40ef8c4a 0xfa41f885c881eb 0x190430d8c6a822f))) (q (q (w 0x31ac132411d8c8a 0x4b627d8ce08253 0x2f3209cc4d11a09 0x1902096c12d0e66) (w 0x372441a41398272 0x184c16d8c0a827f 0x1cbc3a841458892 0x5562c2862c828f)) (q (w 0x5662c983430c69 0x237a0b0c4491851 0x2ac1954165859a 0x61e5bc88de8307) (w 0x65642185a71ae5 0x72627e86670395 0x7362e085ad0f95 0xa7c30a8af30bf1))))) (q (q (q (q (w 0x7765ae888483b3 0x7a607c80a90929 0x2360468599184d 0x5620fac1b50739) (w 0xd745544159897a 0x80e6fd88a283fb 0x8040ce80b514c1 0x3244ff87a0840b)) (q (w 0x18543d68993040a 0x80c47288f117aa 0x36ea101c8df0ac6 0x11fc45b42058b16) (w 0x254a104c97112a6 0x112057c857015e 0x25c44a982090cce 0xddc4b680af0266))) (q (q (w 0x1c7c50f80dc808b 0x2be2ac81df1a2a 0x254c27e81c91891 0x1164b6804512e2) (w 0x1b2c0228d1712b9 0x251a022c9650682 0x56a022c045138e 0x11602289650ab2)) (q (w 0xea206eca1f0519 0x20ca025c44d0096 0x56e47680011826 0x3762ac80dd1965) (w 0x208a004c00915dd 0x22644698d070472 0x32a419e833305de 0x25bc330861712da)))) (q (q (q (w 0x276c18288330012 0x215c0c982d7100e 0x251c38488791bf6 0x251a0adc8ed02b6) (w 0xbb405a80cb1636 0x12f41a0830505ae 0x82616b897e8393 0x1e6c47681c912dd)) (q (w 0x37ec42b41c9860a 0x20cc00089470012 0x726476896f0392 0x33045e385a712d9) (w 0x301c22a84d1068e 0xb5c43c863f0c82 0x1c2400089470332 0x304c08089711066))) (q (q (w 0x23b44b8815b0392 0x112c232804a82b7 0x11bc2658cc28097 0x297c49041c988da) (w 0x72666b81c88417 0x3302105c20b10f1 0x32ec0258cd7179a 0x25b444c83470cce)) (q (w 0x62c0f18d15070a 0xb5c40380cb1066 0x215c1a0815b12ba 0x23b443c89711bf6) (w 0x12e10587b70e4e 0x7260e4848312a5 0x19642a285db1985 0x22641a386670b6a))))))) (q (q (q (q (q (q (w 0x78c68a838512da 0xbb418288330316 0x12c0e4860d0896 0x21e410587b70e4e) (w 0xd040ad895d05ae 0x23b44b88dfb10ae 0x8244be8dee8097 0x12c1818d790006)) (q (w 0x25c40ad895d12de 0x16ac0968cc08007 0x185c65f80310c7a 0x257400184d90cc6) (w 0xaa001c97102b6 0x25c40ad895d09b2 0x32c0638c3a8057 0x11443c830305da))) (q (q (w 0x215c001802b12de 0xe47682d71bf6 0x56c4ae847f12a5 0x251c000883312e2) (w 0xe5dd88ed0006 0x35da015c0b51af1 0xce460d40318c52 0x12e255862c808b)) (q (w 0x22da096c6611471 0x121423640038006 0xa942fc415b8892 0x25408241c9886a) (w 0x82e37a85d6820b 0x204a10ac0170491 0xd40198afb19a6 0x1f7c03b807500de)))) (q (q (q (w 0x28841808c2480df 0x11643e740758fbe 0x1f7a03bc7930002 0xd1c4e4421988a2) (w 0x28846fd82ff0f0e 0x1f7c01a80331c0a 0x18543db872700de 0x1fc43d082190ac6)) (q (w 0xcc22c8011001e 0xcc03b87df006a 0x3c3d087df006a 0x11b2007c0750022) (w 0x15442fb401195ba 0xd60658c7e8067 0x1fba037c4af08b9 0x15ac22d407585b2))) (q (q (w 0x8662ee800280ef 0xa10dc5490005 0x1534001421f8a96 0x7ce0f980028453) (w 0xa11bc5d90005 0x178c001423f8bc2 0x7de0fb8002848b 0xa0f7c1ef0005)) (q (w 0x7e400142498a8e 0x936578800283f3 0xa127c8fb0005 0x2c5400141218242) (w 0x95654b800284a3 0xa12bc8a70005 0x2efc0014259952a 0x99e65e800284c3))))) (q (q (q (q (w 0xa136c7970005 0x88400142238446 0xa0e5e080028443 0xa143c9d10005) (w 0x3784001428d9596 0xa9660e8002852b 0xa153ca670005 0x29b400142a9987e)) (q (w 0xab627980028557 0x17ca001ca690005 0x171c68342af8536 0x1e4c510877507ce) (w 0xade00787a90002 0x3c30b8a210e21 0x32bc3d142bb8eea 0xfb446487750752))) (q (q (w 0xb3600783ef07ce 0x1f4c16684a715c1 0xb3600780010f26 0xbfc3b28a9904bd) (w 0x18bc3d1857d0b12 0x288415b8691062e 0xd1c010808501a2 0x3dc078828b04d2)) (q (w 0xd042588389070a 0x2d406a87870316 0x1c9c34d89b1059a 0xe7c1f787b70f5a) (w 0x4074871d004e 0xa1c6894027801e 0xe9c01387610f46 0x9c15d87b0804f)))) (q (q (q (w 0x20fc0a588b8804f 0x2522134c8a30297 0x3c03e407180e2 0xade0078a4080fb) (w 0x299215dc00f088d 0x3c13e42cd801e 0xb3e0078b2e84fb 0x291a16ac00f14a5)) (q (w 0x3c51242df801e 0xbd6007835885cf 0xea218dc00f07cd 0x3c1f74321801e) (w 0xc9e00783ec864b 0x1f12196c00f0749 0x3c3ca434f801e 0xd9600786b686b3))) (q (q (w 0x2c2215ac00f0569 0x3c5624373801e 0xdf6007882886f3 0xaca1bfc00f1815) (w 0x3c68342b3801e 0xe8e0078cf8873f 0x33ca111c00f0445 0x3c25443a5801e)) (q (w 0xede00787d28753 0xe202ac00f00a9 0x3c0a24039801e 0x138c2688936801f) (w 0x8e40ff8d42828b 0x284c00c43c78026 0x5b404c807c8033 0x56a1e5c39704f2)))))) (q (q (q (q (q (w 0x36403e415b8196 0xf66185828c879b 0xc4c1c682fd0565 0x9ec16f837085fb) (w 0x180c04e817d05aa 0x86413dc6590cae 0xd2c0c0838487c7 0x186411b857a8303)) (q (w 0xfb64f087b887cf 0x357437f8133019e 0x2d24186835315da 0xfb44a140cf861a) (w 0x33c474882f0002 0xc0c45940cf93f6 0xcf434b40cf819e 0xc4450a8d6087db))) (q (q (w 0x2ed452143ef819e 0x1ee44b188b303da 0x33c1888a1507de 0x7b607a8720819f) (w 0x4221f7c2190cad 0x113430943f3890a 0xc146af43f985ba 0xf0411444059166)) (q (w 0x101406781d0880f 0x2a343da8a5e83a3 0x2d40668b7701ee 0x4020894303a2) (w 0x21d448e8405105e 0x2eec45940cf819e 0xb32067c0cf11d2 0x1bb455a41a5834a)))) (q (q (q (w 0x10165608cd883a3 0x19621aac4c306a9 0x6d46d644098432 0x10360fb81d6836b) (w 0x164c07a87c30c5d 0xed40a38436888f 0x7dc18c414787ee 0x7be0f782ac886f)) (q (w 0xc0c0f982fb00a9 0xadc0a8405585ae 0x5b459d40918122 0x114615c89a6856f) (w 0xf3a229cc0d1291 0x5438e43cf8dc6 0xa8c0194455802e 0x6ce0d980ce8067))) (q (q (w 0x33a22cc66b019d 0x19b4067445f8cc6 0x119626c80ce88c3 0x33a239c489019d) (w 0x1384067447f8ce6 0x6c60d880ce8913 0x33a0d6c1ad019d 0x199c067448b89b6)) (q (w 0x127626e80ce892b 0x33a254c4df019d 0x10f406744af89ae 0x12c627e80ce887b) (w 0x33a259c4fb019d 0x145c06744c589fe 0x135e28c80ce898f 0x33a221c443019d))))) (q (q (q (q (w 0x147c067443f887e 0x136e28d80ce89b3 0x33a243c487019d 0x6e406744838906) (w 0x132e26580ce8373 0x33a266c4cd019d 0x6a406744cf899e 0x69e0d380ce8353)) (q (w 0x33a0d1c1a3019d 0x6dc06741bb8376 0x137629680ce836f 0x33a26fc523019d) (w 0x14a406744e18a4e 0x33e29580ce89e7 0x1412277c50909dd 0x14240e044f98a12))) (q (q (w 0x111628484448383 0x13aa27dc5090cf9 0x142427644eb8a12 0x71628481c489db) (w 0x6fa0e1c5090385 0x119465141bf8a12 0x6d618981b489fb 0x301215bc16f056d)) (q (w 0xccc0c04313867e 0x13e1f4804e8303 0x37a031c33f00c5 0x119432040df8172) (w 0x1416258865689ff 0xc144708001104d 0x22ac16b82e91776 0x142615188ac8a0f)))) (q (q (q (w 0xb5c28386df1251 0x1a403080051156 0xf7c1ee83d700d6 0x1228bc93d0c2e) (w 0xf3c30a45198962 0x137a1e7c421083e 0x335a04dc4e10136 0x132c38e845505b6)) (q (w 0x11bc23580c7095e 0x10841d583ce8843 0x120c2248917127a 0xf3e49689350592) (w 0x137a28dc4831259 0x115228ec43d095e 0x140e5821919de 0x1ac0348061127a))) (q (q (w 0x14741ef83dd07ae 0x24f21e7c3cf0a36 0x1ac03480610a32 0xf3c1ef83dd07ae) (w 0x10162248404879f 0x10141a083e11261 0xb5c6fd84210fce 0xb2400288ab0892)) (q (w 0x24f424a89350a36 0x184212841f11c2 0xf741eb806b00d2 0x145c49c83cf07be) (w 0x1422c893c800b 0x297c4364005879e 0x1dc41ae89d7052a 0x108c5ce8b5911c2))))))))) (q (q (q (q (q (q (q (q (w 0x145c49c84bd05ae 0x22ac6fd87e7122e 0x1ac0348061127a 0x141ef83dd07ae) (w 0x142838928800b 0x186694850e800b 0x1a640c80011109 0x4035c7091035)) (q (w 0xb2401288168593 0x115c1328149029a 0x406287a903fe 0xc544fd43cf8192) (w 0xf76119807c87af 0x940eb80990346 0x18c451484a703ee 0xcd422b871f1362))) (q (q (w 0xf7e00081ff103a 0x5fc01284a71635 0x2d419a83df0712 0x1ea40ff881d05b6) (w 0x205c1e7828b018a 0xf3e00080c908ae 0xf5a060cda50181 0x20e40608837079e)) (q (w 0x406480c50f52 0x1ae064800100d6 0x18bc3de870d0639 0x10c2c140c1866a) (w 0x1bc455685d50546 0x1a2c2ac88350d42 0x85403f88310b76 0x20b45608dcd06c6)))) (q (q (q (w 0x3041a3834b05fe 0x1dec11382331766 0x75c39386fd0eaa 0x7dc3e487c3164e) (w 0xb2440b881b0c5e 0x20e43e680b5066a 0x1ea40ff881d05b6 0x15f40648001018a)) (q (w 0x1852035c00500d6 0x20c441a85511a3e 0x185c6d28bab00be 0x1ea441c806b106e) (w 0x1a406280b50002 0x1c24451405f8192 0xf7203fc05f00d7 0x2b5c060cb8d0132))) (q (q (w 0x186c0188bff17c2 0x369408e86430c32 0x3143d081ff0192 0x14c169422790ca) (w 0x2c9c11d827904c6 0x2b5c06081528593 0x2f82169c0170836 0x4c41694363966a)) (q (w 0xb6c1b18b8d0592 0xfa41de413183fe 0x151420885450262 0x89c478858b11d6) (w 0x15f406287a10bd2 0x68c16782648263 0x126410180250292 0x32422786130c36))))) (q (q (q (q (w 0x3143d081ff05b6 0xb260a68024844f 0x15f40ff82630292 0x13a410184a885a7) (w 0x5d40b7815306c7 0x15c16780e105fe 0x8cc11d821517c2 0xc5411382d303a6)) (q (w 0xb6c064813111de 0x219406287a103fe 0x68c01240578afa 0x2cc17382fe81c3) (w 0x80c08e86430062 0x2f84167836301c2 0x74c119823b042a 0x239a018c1ff05b6))) (q (q (w 0x98a02bc45700ae 0x2ce0a482650182 0x30625084a30c25 0x6c403e82330d25) (w 0x9208ec1490346 0x1e8426781ff0192 0x18a40504131818a 0x4c6098886482a7)) (q (w 0x54e0ff8da502a5 0x4c40a98c7311e1 0x1e8406480b508ae 0x2192098c057018a) (w 0x186c30941758406 0x9720bac44f02ea 0x1f4119811d059e 0x5d408ec1a30362)))) (q (q (q (w 0xb6c47381310292 0x472098c0c50f42 0x52406287a105b6 0x23ac52e88de823b) (w 0x2cc5ae81cd11e2 0x323c01840b391de 0x98c17382cf03a6 0xc541018c6b0252)) (q (w 0x115c0a4811d0166 0x3143d082db0192 0x382018c13110ca 0x98c11d821506c6) (w 0x2f8203cc07903fe 0xb2403c40b3969e 0x7fc06480b3059e 0x1f2a03cc0c50f42))) (q (q (w 0x80c03c85bb0b52 0x3143d0815310ca 0x35c3d640798192 0x115c2af8615004a) (w 0x23c4098807911de 0x15c018845702a6 0x1e8406481ff10ca 0xb6c03f82e9018a)) (q (w 0x324034805f0f42 0xd6c1a74031818a 0x15e1be8397073a 0x22b203cc17f09b9) (w 0x6ec17a407f8536 0x38621e84dc8167 0x29ea08ec0051385 0x143454129800a)))))) (q (q (q (q (q (w 0x52600287448263 0x71a0a9c0050d59 0x143484175800a 0x736002874a838f) (w 0x27e20e9c00507c9 0x140144215800a 0x89e00286768053 0x2df2119c0051315)) (q (w 0x1ecc30a4005800a 0x17e41fe80288593 0x1c14372821304b6 0xe0c1a582c915a6) (w 0x157c14b83311766 0x142014c55f0e7e 0xe2200dc01b07fa 0x132c3d3425b8546))) (q (q (w 0x1cb41da42c9895e 0xcfc2c98a7885a7 0x12c424a81ca86b7 0xdf645e88b106c7) (w 0x5221e7c0cb13fd 0xf5e1da81498e5e 0x1874195838b1415 0x16f400a438b85b2)) (q (w 0x21721eeca9d1712 0x24fc26a84cd083a 0x301c2d885a712d6 0x2ec455c86410c7e) (w 0x6721efc9750002 0x3a406689ef175e 0xf861ef894d0402 0x4f21f2c3fb0b41)))) (q (q (q (w 0x24fa05bc113016e 0x33421f4c4af0996 0x7e405843fb989e 0x10460d98358880b) (w 0x24220dc4cd0991 0x1902048c627024e 0x37943c9441d89fa 0x7fc16c80d50122)) (q (w 0x107e15a86088123 0x1322210c28100f9 0x195c0e5842b0c42 0x13220e5c65d05be) (w 0x1e4a211c5bb0b52 0xb5c457442593f6 0x1904603841a88ab 0x107220dc61708be))) (q (q (w 0x16dc6a044a188be 0x2bac05584028947 0x33d43c944038ade 0x301c2d784c889fb) (w 0x2462283c94b0c7e 0x100c19545178aae 0x1852201c62305b2 0x1954201406180c2)) (q (w 0x2ac048812e8807 0x127c0bb8aeb14fa 0x252c30e85068157 0x141c24b8ad88a0f) (w 0x1d44a645079296 0x6ec03e40758156 0x188c4a645198352 0x146e16c817d0656))))) (q (q (q (q (w 0x181a06ac0d51615 0x34b44a4451f859e 0x14442be842f0a3e 0x1c944d887730c6a) (w 0xd040c984bd0e3e 0xb5406a884f1a92 0xcbc5a28239068e 0xb644a686230806)) (q (w 0x1d428d88e509ea 0x105c36640d58156 0x18a424b84eb09de 0x3543118b4505ce) (w 0xb560558507129a 0x7043c980c315d5 0x8e406a82d50122 0x253431182d9065e))) (q (q (w 0x1d603a80ab0a0e 0x253403a84b11281 0x2ae1b388ae80eb 0x1b64a6807500da) (w 0x250202bc30100ad 0x108c4a6821919de 0x2514572894880eb 0x1b4465833500ea)) (q (w 0x2e1a03ac911150e 0x253420083470c42 0x1f2439382a31906 0x78a06ac3350c5e) (w 0x1c9c5dd88e50666 0x304c41586150f6e 0x22bc2a8870910e2 0x16e44a4806d1196)))) (q (q (q (w 0x29c42785bf128a 0x170c2d784c90c36 0x22ba03ac0751296 0x40431f40a79826) (w 0x251216ac07503c7 0x108e28b84038a7e 0x13be472833515c5 0x992283c9490582)) (q (w 0x108c283860b081e 0x252c03a806d1196 0x100a207c94905aa 0x1d430a84038aa2) (w 0xcec31787c313ae 0x232c16a894b081e 0x5bc210442380da 0x232c02b84ee82df))) (q (q (w 0x100c16a894b00da 0x108c4278075081e 0x5bc12f4057915e 0x18520b7c265011e) (w 0x275c10089bb18f2 0x239419a862f0f86 0x232c16a894b122a 0x864538440f80da)) (q (w 0x1d42078871129a 0xd1c13684c8881f 0x25344388c8301aa 0x252420188af00aa) (w 0x18bc3e48727081e 0x15c48a88e5066a 0x1b446582d51296 0x12c423d405580ea))))))) (q (q (q (q (q (q (w 0x35629f807080af 0x253430385df00f9 0x12ac14581b10346 0x2e8c0bf82150712) (w 0x23e44158025176e 0x232c19a8bb30fee 0xaf410e42d5894e 0x9b2201c30303e6)) (q (w 0x110c21e84c905be 0x2e7425984c50a3e 0x253410c81cb09ea 0x9b645780550afa) (w 0x3520b1c16309e5 0x213c02a857d04da 0x10f40b881c481ab 0x1c9c25382d5004a))) (q (q (w 0x10ac52f87b71a06 0x188430f8a4b0992 0x16142cb80d5066a 0x72c63c8871128a) (w 0x100c4a689190432 0x22bc038806d1196 0x1b602a857d11ca 0x1024167836d0071)) (q (w 0x1c44a6806d04aa 0x35445780550afa 0x1542be853f11ca 0xe645782d71722) (w 0x15f401c81e31295 0x2640df403980aa 0x1aa41ae8905072a 0x23944a688af0602)))) (q (q (q (w 0xe444881330bce 0x1564a489450aa2 0x1aa41ae840506e5 0x1c61988c8680db) (w 0x23944a6806d115d 0x20ac02a884f00e2 0x25142a880391122 0x7f44a040559292)) (q (w 0x154036c94d115e 0x21c40ef802880e3 0xa62c7884f0e6e 0x21c206ac1ed1a29) (w 0x64c06a81719a9a 0x15403888e50052 0x25244a280391122 0xc5c2a881e680ab))) (q (q (w 0xd1c554894080e3 0x3d445787211a7a 0x1c44158d4d10e2 0x1c64a280391122) (w 0x1072014c0291289 0x21c401b80d58202 0x22444a6872101ea 0xa5443841bf8072)) (q (w 0x252a0e2c2d701ea 0x7143e1804501aa 0x6fc1c188af068e 0xcc403880291056) (w 0xe444888e508a6 0xa602a89451292 0xe541cb81a90565 0x28b44574071861a))))) (q (q (q (q (w 0x4044f6841b0ae2 0x1f0a06ac94b129a 0x77c06a80450936 0xe4448807110e2) (w 0x44c08a8232808b 0x25341ae88ae80e3 0x252402a8029008a 0x2a0c4a04029928a)) (q (w 0x3534415404583e6 0x17cc13a812880ab 0xb641b3829481ab 0x44e01488cb129a) (w 0x17cc2e88c311299 0x44c43880f50f3e 0xe4448858f08a6 0x232c4a489450aa2))) (q (q (w 0x9e462141138052 0xadc04c82b305a2 0xd441808c09072e 0xa446580390226) (w 0x7942034029915e 0x44e19c862e8133 0x128a08ac2d71479 0x33541f7863f092e)) (q (w 0x25344a580290c2e 0x173413388ae837f 0x86431482511856 0x72e06e8870838b) (w 0xe444881c5058e 0x25340df8029128a 0xc4402288ae8053 0xe444880dd10e2)))) (q (q (q (w 0x1164a281bf08aa 0x72c01bc201006d 0x23944a680451056 0x25140df86290052) (w 0xa648880391122 0xfba01cca9d1701 0xadc16640458966 0x6fe18083591812)) (q (w 0x266429d81470bf1 0x119431e41478dca 0x72e1888a14838b 0x29220f3c9e50f59) (w 0xbec11141ed8aae 0xac20fec2d703e6 0x904077425188fe 0x906245885c81df))) (q (q (w 0x22f2007c483001d 0x135469242678e12 0x20e452588bc84db 0x17a4133887f07c2) (w 0xb4663188d8856f 0x333467d846917a5 0xb5654e85bf0c86 0x4046268ccd0c81)) (q (w 0xc5e2328b6c85f7 0x21fa1a8c2dd1995 0x27ec6f8437384ce 0x11fc0dc839a87c3) (w 0x207c1868816880b 0x2b40c144079406 0x60e1018842815b 0x80e06687f31381)))))) (q (q (q (q (q (w 0x3346198b9f076d 0x127426689368813 0x106e2268320881f 0x69e0db81a700f9) (w 0x15e241844900ad 0x13e20dbc571043d 0xc2c17c441d892e 0xacc112442185ae)) (q (w 0x108406c80ff0847 0xe344d240ff8616 0x3fe18580ff05ea 0x87618582fd0439) (w 0xc2c0da83cd020d 0xbd41c94107874a 0x3fc0858217008e 0x8740f883a50616))) (q (q (w 0x36407d84228217 0x7c4083830b0216 0x1a0207dc0ff043a 0x3ec16b8a4306ba) (w 0x11cc08640fb84ce 0x11c03e40ff8372 0xa0c62a82ec820f 0xc1408a80d905ae)) (q (w 0x4361828d648217 0xc1416b84870211 0x6d61e28228822b 0x100210bc45f0c81) (w 0x304252421d8ba2 0x5ce0b984a48183 0x2aea17acb0f0a79 0x27843b242fd8326)))) (q (q (q (w 0x224c06d82828617 0x1a41828a150eca 0xc0c4fd830a80d3 0x32c4be839e8617) (w 0x112416b830305da 0x1a44d58890871b 0x18546ed87b68727 0x222c185885f0ac6)) (q (w 0x22446fd883d0316 0xe4c40c888500d2 0xc2e24187ea80d3 0xb32034cbbb00d1) (w 0x5b403e43938352 0xe961e58394873f 0x11fc1cb83930729 0xf2e2b18bd88727))) (q (q (w 0x197a034c0691101 0x122410b43cd847e 0x8c00f80f6842f 0x746e9401f876a) (w 0x8e0cd878e803b 0x11b20cdc4f50799 0x13e2200c4490906 0xd920bbc49f02ee)) (q (w 0x1bea1b2c0cb08e6 0x49c1c54421897a 0x11c41ee8d368717 0xf762738b8914ea) (w 0x4944e082db076d 0x3341ee805b1986 0x2a742738b890b7a 0x49630c8ab080b7))))) (q (q (q (q (w 0xc921eec1f70369 0xacc301442385ba 0xf8e12a821907c6 0x86430182cd04f5) (w 0x19844f7425584aa 0x20dc4158839102a 0x123c289427b906a 0xc4460a443d8a2a)) (q (w 0x139c10144539036 0x115619e8ac88407 0x11b641584831059 0xee2247c4831395) (w 0x31020a4c3a10292 0x1aac0e643b9896a 0xb061608068839b 0x24ea102ca1f0409))) (q (q (w 0x129c200449f8972 0x12ae2c985f28947 0xc6e18d832709d5 0x2b7a25cc9f110c1) (w 0x26ec03444c9865a 0x141e000883089df 0x144600b8015074d 0x6618789fb0031)) (q (w 0x17c228bc4e30259 0x732135c5f904d6 0x20400d83fd0926 0x50409e850f0a2a) (w 0x2a3436b877301ee 0x162c4c1401b831a 0x11241e240818866 0x1a209ec261050e)))) (q (q (q (w 0x37ec40d41419756 0x35e440d41cd902a 0xa7c0f7883484c3 0xcc43a38383102e) (w 0x20ac377805f16a2 0x205441c8377039a 0x35b20f7c7b70e4e 0xa1e66a866118ca)) (q (w 0x375a1fecccf1ad9 0x17e42fa85d10552 0xff4573845d0a16 0xa1c41a829f070e) (w 0x17c5a888390c46 0x33441580b506ee 0xa1c50b8836850f 0x264c05a80cd1056))) (q (q (w 0xff64d88dc0850f 0x207416c828705dd 0x1ecc39386e503de 0x7be40a87b70f5a) (w 0x20942b182a7102d 0x4fe09f88390432 0x174a143c617106d 0x185c1a842a781ea)) (q (w 0xec419981ee8927 0x20741a388170c2a 0x4fc66982ff054a 0x20e418c881f05ae) (w 0x205402f82ee854b 0x26c437289c70956 0x185415187ad0f66 0x117c22c8837103e)))))))) (q (q (q (q (q (q (q (w 0x58c2538d0280bf 0xc041bc4163866a 0x373421f8163103e 0x120440e883719d6) (w 0x183431186170c42 0x15c415805f0cb6 0xa5440b882d027e 0x8fc12285d105ae)) (q (w 0xcd468140579072 0x26c31184a7103a 0x21c32d82870cb6 0x207c23c8dcd08ea) (w 0x15c124831905fe 0x91416b882d027e 0x2bcc67140579072 0x10dc3d4405f94be))) (q (q (w 0x20b418080831072 0x174402b805f103e 0xb5c14a8817104a 0x10dc04187a880af) (w 0x20b441c84fb0602 0x129c346405f8bd2 0x20e22b8d031952 0x11b4257812106fd)) (q (w 0x207c19a80831056 0x33ac41b805f08b2 0x207430686170c3e 0x29dc32f865d19ee) (w 0x4fc14a881700ae 0x15e16b882d1072 0x205c18181f31769 0xcd416f83470762)))) (q (q (q (w 0xd9c40e835d103e 0x88202fc0571072 0x7bc10b40838606 0xec430a8333102a) (w 0x20dc30b8083102e 0xd7440e881f00be 0x4fc02b834706ce 0x7dc3d440579072)) (q (w 0x124c4d18477054a 0x20b402b84b10c2e 0x2814418405f9072 0x12d452e87f91256) (w 0x1efc62d40838866 0x32bc25e881d0a1a 0x20ac6fd8449102a 0x10cc02f88370106))) (q (q (w 0x209402b84f50962 0xe8a02bc82d1072 0x207c4c3830102fe 0x12c43298b9d097a) (w 0x20d410c882d09ea 0x340a02fc83900ae 0x11b428e4083897a 0x4fc02f8083092a)) (q (w 0x1b7c02b883508ae 0xb5c66b8ac119d6 0x1124657881d0676 0x20e46fd8815105a) (w 0x1254258865c80bf 0x18a46c68a28810f 0x58e21580688243 0xb7c40e8ceb0e8e))))) (q (q (q (q (w 0x21c6188cef068e 0x26c40908363092a 0x18543db87ad0e4e 0x8640018817027e) (w 0x20b402b88351072 0xbe2001c05f1056 0x2c4334805f874a 0xc40f835d0602)) (q (w 0x20e402b883505ae 0x15f41f188168007 0x26643d6853514be 0xeb44c087571326) (w 0x304422b80391062 0xe641c86170cc2 0x335c67585b70a2d 0x209401c882b0892))) (q (q (w 0xc41b866119de 0xb5c02b88350432 0xe09f8839105a 0xe6266849d19d5) (w 0x20e202bc0031035 0x12c4416408788be 0x190401c85710cae 0x21c08088390c7e)) (q (w 0x21e1c686128073 0x1e62080c2710251 0x313409c41218536 0x4e65cf87a08253) (w 0xa209fc25100d1 0x82443241ef88be 0x97403441f39146 0x8d611a8068842f)))) (q (q (q (w 0x1a2128c9fb1c0d 0x109c067425d84be 0x9c618188b884bf 0xfa128c31104a1) (w 0x44a4827113f6 0x2b0c4778251106a 0x1864207403f9172 0x22e2128c63f0c8a)) (q (w 0x252400088ef1776 0xa1e01e8bfc84e3 0x103c2b8850512a9 0x117c55c82510c82) (w 0x2162128c94912ea 0x2a9405a80c91686 0x94c30a87ad1326 0x9c441a803f10f6))) (q (q (w 0x572129c94904a2 0x3246df415d807e 0x18543d689b1154a 0x5764b9883502ba) (w 0x18ca152c4b51369 0xb7e3d6899316b6 0x23bc00cc0191069 0x2524138825302ba)) (q (w 0x94e15f806882bb 0x1a2138c2bd00d1 0x16ec03442bd8b72 0xbfe2d48068857f) (w 0x1a2132c26500d1 0x170403443198b86 0x98e131806886c7 0x90a123c24b048d)))))) (q (q (q (q (q (w 0xae403442438496 0x8e611c80688573 0x17321bcc24b0b91 0x16b4034437f8496) (w 0xe8e2d78068871b 0x1a21d2c24b0b95 0x8f4034423b8476 0xb0e1618068847b)) (q (w 0x1a2029c05300d1 0x2c6403443e3941e 0xb3e1678068881f 0x1a2213c24b15f1) (w 0xd3c03444198832 0x10ae3f68068869f 0x1a208cc24b0231 0x32ec03442b18562))) (q (q (w 0x10fe27b8068886f 0x1a222ccc6b00d1 0x2f9403441ff83fe 0x57e0af806888db) (w 0x34a23ac9f500d1 0x92c06f40d38496 0x2e612580b881bf 0x1a223bcb2700d1)) (q (w 0x92c07544799bce 0x124e538806881d7 0x1a212cc25900d1 0x114403444ab989a) (w 0xf1e1e3806888a3 0x1a201bc24b006d 0xb54034416f82de 0x100e201806885ab)))) (q (q (q (w 0x1a217dc2fb00d1 0x35a4034407580ea 0x141628f806889ef 0x16a048c09100d1) (w 0x92c08b405b8496 0x1a60948068822f 0x4a6209841708d5 0x210a125c3351845)) (q (w 0x12aa018c56d0062 0x141c47544138c32 0x12ae0638b9e88d7 0x54283c0270f51) (w 0x18341e3841a8a1b 0x112c23184788a2f 0x4e64ff813888f3 0x206a235c46b1289))) (q (q (w 0x228c457851b8002 0x2ee05d845c8a3f 0x11762a8840302b9 0x21ea286c0170a19) (w 0x448c4521807e 0x44a54523904a 0x8244584525906e 0xd561a183548a4f)) (q (w 0x217462383011179 0x2d45e8819c8a53 0x99c43f80e91516 0x99c1d7452b917a) (w 0x1edc34d852a875f 0x18dc17743af875e 0x281c18b452b8c1e 0xadc42e818d0316))))) (q (q (q (q (w 0xf7c1b942b7875e 0xade2f482b7129a 0x40c582411299 0xdce62783e88483) (w 0x217425484cf18a1 0x346402e87ac8a5b 0x99c43f82b712ee 0x1761b9894d0a5a)) (q (w 0xc2c26e83ab19e1 0x10044ac43738906 0xebc0c5885d019a 0x14b63a0894d00ba) (w 0x1b9c1b9c37312b1 0x23cc23f85630f6a 0xebc0bf805d0a5a 0x253449380411a32))) (q (q (w 0xc1c110405d8e82 0x14b4479805d10fe 0x217202ec0e9117a 0x62c120894d0812) (w 0x104445e42218002 0xebc11088f308fe 0x102668689268483 0x34643d6896b0986)) (q (w 0x25dc02e826710fe 0x1041b94411856e 0x2174208894d124e 0x25ac2ac817f0482) (w 0x11fc68c87b50dce 0x99c43f822111e6 0x30f2120c3af00ba 0x6fc09f8b630b32)))) (q (q (q (w 0x30f209fc47f0602 0x1620dfc5990686 0x99412e823d06ea 0xbfc1cc848b07d2) (w 0x217409f81bf0582 0x25ac0bf83e90916 0x23cc23f8d190f5a 0x174133887f0442)) (q (w 0x129c1d782b712ee 0x10244a640598482 0x25ac12084a700b2 0x99c43f8d190f5a) (w 0x634294405980ba 0xebc02c819911e6 0x27ec68e82ea80b3 0x4fe15e81e280bb))) (q (q (w 0x162c36586cf1915 0x88614481a683c7 0x20fa11ecafd1091 0xc1450542419776) (w 0x2054609883e84bb 0x90442142b78002 0xf8442742b7856e 0x9c4d742bd856e)) (q (w 0x160a1b9c0cb018e 0x205411386f11b0a 0x96c5d9883f060a 0x1edc37e87270fa2) (w 0x89e151855f14d6 0x129c644819b0a1d 0xed40f3857d0c86 0x10c421a81750e5a))))))) (q (w 0x20541ed80070866 0x1f0441f89ab0c2e 0xd241a5837b10ba 0x1bf415b884f0fa2) (w 0x1b943da87730f6e 0xa8c2af8a6b0f66 0x790b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,12282167320),(2,277330608654923735874344075280),(3,2118783150662693961082038355203605797104066588),(4,563003284097572889),(5,468427693264969753),(6,14942159955973048942596),(7,1126020867551830112),(8,120960776315028),(10,128657491853459),(11,128657491853475),(12,131954348261400),(13,71282001449572276111986959716123353108),(14,49186790679983134944786047729284612112),(15,802269773363694759718796132377),(16,1261042532360593428),(17,12987016787981905698833),(18,8117522257818525302825),(19,89070240276505),(20,17181605972),(21,12282306581),(22,1333157856262234119),(23,138546787524713),(24,940892463793923241776127631404),(25,111225344864158032148832297),(26,14295769241),(27,77078319114301793599070233),(28,139098422247448),(31,16107511920),(33,9740205143287027277828),(34,9445881521099398406240),(36,10201727113),(37,1711436585126076507),(38,562999986905186364),(39,1085496168426414285),(41,86321394720812),(42,116559574630424),(43,1245208),(44,17047625753),(45,1139536614101590061),(46,864792295471521856),(47,77378373754333815620649127),(48,468427693869465632),(49,4612194978515957162009),(50,1261105754346299400),(51,66498742336049359281422377),(52,77380587633854579246202904),(53,12886286400),(54,116561185808468),(55,1531292598890307604),(56,2150123604822501335320604474130436),(58,1153051810962505772),(59,32644834507276464907911204),(60,9445723876418527166497),(61,1126002723126517919),(62,11678236816),(63,4169292948172920094745),(64,37783101282034713646080029),(65,563007134536007709),(67,1126017017113362601),(68,15301681193),(69,1585320401322631191),(70,37782658519631352958394409),(72,8117522258368079233068),(76,15972491303),(77,9445732885817342435424),(78,1153054011731837073),(79,10920981453922304860198),(80,66498742336053757865033852),(83,14228332628),(85,1148534466031345748),(86,1126004372997841043),(87,37782658398018768581427229),(88,106115624263846),(89,869299743725199456),(91,703177749821822151431014260755),(92,1135012671696379949),(93,1531274456545337363),(96,9224371956933029675186),(103,9445732883617782431840),(105,8412580081103282741285),(106,61146779985817825673836139005127819270),(107,229263006474348),(110,68726255099945),(111,114857251049329201850613805),(112,77380144776890474221011040),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(117,1135037413527871533),(118,9445872513900009439410),(119,71032435525046599171670162),(122,1896077572308312105),(125,106115154387097),(127,64382421166437909448949856),(128,2324550983508281131014),(130,55617118570335098304102545),(131,783719254499467401),(132,65289927187904619238072468),(133,12282224793),(134,17047150745),(136,819717261098713120),(137,1711436585125765165),(138,968374535467466848),(139,1080994217999425581),(140,864753254150807593),(141,10404391531424638001170),(142,21762362033678585266511876),(144,111225344864159682825396265),(146,140754468823269),(148,1067471873238515917),(150,1148557009375559900),(152,1783450743219552262),(154,12986944728736519659541),(156,12886114368),(158,137453249159337),(159,140754468872236),(160,1139548160047939628),(162,9335133493865295290480),(163,4739062180264293245549874890880678384057319428),(164,32040223973972566092587012),(165,106115086811164),(169,1751925545827958790),(170,1711436585059000412),(172,14020088508101597437981),(173,120960709206169),(174,16107864176),(175,76473782516624321594761260),(176,4381532852986414218824968510939196),(177,9445818464105128927276),(178,58033051482437522156945468),(179,837725061732933690),(181,76776013998561125484421298),(183,1062954527232368684),(184,116558500888616),(185,75566055071195379098968215),(186,1765436344710070278),(187,122609909063777),(192,1441187618846138397),(193,9298023757608678400028),(195,475399504041582486403028328473),(196,10330361344806667583505),(199,11806208974137992650769),(200,12987016787981905403921),(202,76473450488743443911147548),(206,105564391800980),(207,16779010195),(209,88521357631584),(210,1085473624947957913),(211,95668317397088),(212,106113677910112),(214,88521223381088),(216,88521223315552),(217,106113677893728),(218,15973662886),(219,15906726054),(220,106113677860960),(221,106113677795424),(223,15385147562958698946589),(224,864779649611399265),(225,7084274890716363227233),(226,9445872513899808071776),(227,1841997538375368710),(228,111225344855152483302187025),(229,11342651539),(230,117108189134872),(231,864746659497156672),(232,2292179710789637620596498720129049),(233,1824016129241743426),(234,137453047701667),(236,4169450606598088564781),(238,9335119974268372779052),(241,4612194980714644840484),(243,1697916440126726212),(244,100066363891861),(245,161631296610338),(246,1603340847750488137),(247,1148557007428255828),(249,105563384447016),(250,9445602261634255102097),(251,12282290339),(252,12282355879),(253,819750800968704162),(254,1085468677548351624),(255,102815277228076),(257,139102516707485),(258,15385147569556372922436),(260,12282306713),(261,162185415049262),(266,262470491963644309505084358662),(267,96768432898092),(268,17114734831),(269,1949894),(270,72237929916958659077177392),(271,1949862),(272,1076465325107781728),(273,8892159406476096684168),(275,458084966811812599873935843356),(276,15973531814),(280,6369414459848786694577464793120794),(281,262470491963644302907209203716),(282,102816082649132),(283,16175194347),(284,102815814148140),(285,129204093214764),(286,911171021190455459462798245916),(287,17114718443),(288,12953288732),(289,837765199679471661),(290,17114718383),(291,1053944579064422445),(292,16040648871),(293,864776898751209531),(294,17114734790),(295,140203572158634),(296,1139542661348065376),(297,106114751537196),(298,1153061709118578924),(299,104465886896278),(300,132506923261996),(302,12550856857),(303,633897843854618836906311549024),(304,92918934306840),(305,129753781731372),(306,129754184384556),(307,2080937),(308,100063074844700),(309,13577312604388730732591),(310,1144053409278304413),(312,132503030800428),(313,10920972448372451778596),(315,111225344855154133039439913),(317,5608368706339786162200),(318,131403519107230),(319,100067035119783),(321,101167352012950),(322,309517654397525855717827125280),(323,89464347776934416151158801),(326,855785096552530089),(330,104465887019177),(332,623959260669658789606316154921),(336,309519165702284251852175548441),(338,1878069770600489028),(339,34156213156239381232984105),(340,15973294243),(341,16175161542),(342,17114734758),(343,111225344864161882049978409),(344,9445818439364708139052),(345,106114751733918),(346,132503030800542),(347,10469679132),(348,106114751733804),(349,122607426191521),(350,12349308956),(351,132507057627180),(352,132504104607788),(353,132503030603820),(356,1053963823135244384),(358,132504104607902),(359,132503030710316),(360,139652272201786),(361,14499519186090680950788),(362,1144053408942694444),(367,13909673762634425081924),(368,9224227823600595656854),(371,12819243169),(377,140203907104914),(378,1711493765636530268),(381,1153061159563862060),(382,106389641527147772022104093),(383,132507057872940),(389,990910129817288800),(393,96718677692073662367473689),(395,140754468642912),(396,139104127393836),(397,9298154425226368270433),(400,14161297554),(402,15771910290),(403,14698168466),(406,13221773458),(418,16912646268),(422,12544650716782462148672),(423,106114751643692),(424,16778977427),(425,12953395363),(426,37782769240634789804220445),(428,1153054008711504032),(429,1697925786579247149),(433,130307497500716),(434,117110337642592),(441,117108861214785),(444,8855504637150434525229),(446,132506923221088),(447,9298226494919463764013),(453,9482765985001911050397),(454,130307900350508),(455,1896074823731028004),(457,1085473625820561504),(463,95668317380752),(465,139104127639596),(466,9298240007368015970349),(467,13355991186),(468,1139513522411290777),(472,508942496182009897),(475,990909026882715794),(476,1878069771338784853),(478,14228750533),(479,8412706208291262996684),(481,2670663),(482,1753287),(483,9224353924389826486316),(484,995395580791103520),(485,10920801276951391404057),(486,1148555359705350334),(487,14295523481),(488,120960574849172),(489,1581204),(491,262470492258837264976979705860),(492,855784546461098137),(494,130856246501539),(495,9372085461728532701209),(497,869287647956238380),(498,110016824881924623630475308),(499,1139543212715499690),(502,4169432570756753260573),(503,1153061709118578910),(505,64987621946024667106189460),(506,7084410014100092207265),(508,16778961043),(509,132506520862933),(510,1878069770868924493),(511,138551418626172),(512,990910129816895584),(513,132503433453612),(514,72844901930778955745534048),(515,101709120864280),(518,100617260712099),(519,1058450378587562028),(521,140754468823084),(522,15302434957),(524,995408229403279404),(525,14295916706),(526,1004424227301081185),(527,9445818464105330450590),(528,12987070831176628543513),(529,15772049570),(530,116560581771348),(531,131403116462125),(532,9335106465120168443968),(533,65894279507321682668453932),(534,117110941868189),(539,125908377247788),(540,12396716465226405969936),(541,12396716473473078755344),(542,1585320401255923744),(543,1126004372997955628),(545,132505178087520),(546,114912656490593),(547,4612194980714644873257),(552,1153027620230996012),(553,100066899755032),(554,3837359652232791171101),(556,1139541012483694636),(558,7822243738900438491180),(559,141304359002208),(560,141304224686176),(562,139103053717600),(565,1026937276159164516),(566,139103590449196),(569,119311307055200),(570,15772459052),(571,1058443780108345388),(572,76473782422044880122585132),(575,141303418986592),(577,119311441764448),(579,119311441272928),(580,139103053258848),(581,121510330343520),(582,13134563722822712401961),(583,999917329072046176),(584,10330361346456203501573),(585,9445818464107209498668),(586,141304358903904),(589,15532721522146049073188),(590,139103053652064),(591,1711436585461620813),(592,9408979025742992670748),(593,968391027805913181),(596,121509793472608),(597,1745043),(599,121510330736736),(600,140202699579488),(601,140202699612256),(604,100066832621577),(608,1531279404348055581),(610,140202699120736),(611,122610379268192),(612,972894628373233810),(613,121510733455456),(614,139103053766752),(615,121510732996704),(617,995415928467324956),(619,122610378874976),(620,121510061940832),(621,122610110832736),(622,9445723876418527690848),(623,9445732885817342951520),(624,9445732885817342558304),(626,119996217917564905366634504),(629,9298154428528259072097),(630,8154442781860312612961),(631,16175112236),(632,9298154428528259072029),(633,9445732885816805687392),(635,1139548159443836972),(636,1004422578033639521),(637,1157563658807017569),(638,77076843275706607147917396),(639,1153060609606721632),(642,77380144857966262831267884),(643,89070643593281),(644,4169292959168036372505),(646,1053962173263577153),(648,128657491853511),(651,8043739798869021966380),(652,106114550341728),(653,100065759371329),(654,77380144785897674012991584),(655,116561118937240),(656,16107044904),(657,116558433681473),(658,1135023664531472449),(659,14362681497),(661,2072827),(734,1139548160047816861),(743,963870936913961112),(746,13134550210373489074181),(755,4169432588350281588765),(795,16980598933),(804,1135035763589218428),(824,141304224292960),(831,9777071615334374490116),(833,14499438098204019703812),(834,14647012050793696116740),(835,257522055946651336867326459912),(842,508960090381426720),(843,4169432570757760000032),(844,3449113),(845,3547417),(851,3219725),(856,1157550456076796000),(860,1860009738398629923),(862,1026939476592181396),(872,3219739),(876,3547421),(878,34155881083305464107999273),(879,137453383622834),(880,17248559200),(881,3088713),(882,3481969),(883,3514697),(892,7121298996998347890838),(894,3547433),(900,1499305),(902,3383611),(903,3984965149814021595204),(915,3547457),(919,3252549),(922,3252551),(927,2629736),(932,3219821),(937,9445602261633785397393),(938,3449173),(940,3514709),(945,11806353092076257017881),(947,57180779356180),(953,3514721),(956,1878060425221546020),(957,3449189),(958,1715930838636208196),(961,125355198398564),(963,89070912028700),(965,89464347790447414392070149),(966,14362624146),(968,140754468692181),(969,116559105376340),(976,105563989098560),(979,128657491853494),(980,89070643593240),(983,207266331197500),(989,328785314464317460),(992,7859015605118302519324),(997,1053962173263904832),(1005,111225344864155832655675433),(1018,1053962173263798330),(1079,1053962173263708200),(1110,4169292949822187536409),(1134,12282175636),(1155,1130524467246309524),(1160,1876180),(1167,16107995241),(1179,1080992568060772464),(1183,139653681987788),(1213,12987016787980898795549),(1223,864796144299327633),(1225,3416405),(1226,186931808477204),(1230,468410099401359392),(1233,16778936503),(1236,117110941827225),(1237,14295687321),(1240,3416445),(1244,12349489173),(1246,1711436584387829820),(1247,12987070831177568092189),(1248,14295646365),(1252,11806208975238712238105),(1254,84631891211001264985022484),(1255,137453652058290),(1258,14295646361),(1259,3449209),(1262,12986944728738130567197),(1263,14161477780),(1275,15369535597),(1277,1507491),(1279,1335444),(1280,140754468774093),(1288,34155881083312061513179161),(1289,12953264275),(1290,12349284499),(1293,99136086640987943144554504),(1295,3416421),(1296,179),(1297,6789226075724264423568),(1299,869295345141883030),(1300,1711436584387780668),(1305,8412688192240398573716),(1326,4612194980717128228937),(1327,25233530921),(1329,111225344855152483302383633),(1333,25234210844),(1338,1139531116543770772),(1345,7932928714643804045465),(1351,3088665),(1352,468391955110477844),(1356,128655344099495),(1357,855785096552456355),(1358,16980599013),(1361,10330505466592283009044),(1363,84628386370159656615223316),(1364,118210252169369),(1365,1491092),(1366,1531279404348022804),(1367,68726725345372),(1369,186923151433795),(1371,1603340847951945795),(1372,16980598869),(1373,12987016787981905764384),(1374,84628386424220445135052825),(1375,2693517401725944012832),(1377,12953510057),(1380,3837359652233596502045),(1386,468400752277372964),(1389,1711436585125814331),(1390,1728660),(1394,68727060865084),(1397,1532052),(1398,12953395348),(1402,1697925785505669180),(1406,111225344855152483302449200),(1417,92366023991336),(1419,9445818464106203160752),(1422,1130507972424163494),(1428,980554900165229981190756499462),(1430,1711436585059000380),(1435,131956697014313),(1436,99135643833548586854195208),(1440,99136086609449551411879961),(1442,137451705688218),(1446,16778936483),(1453,1507349),(1455,9445872497404179644460),(1459,10330613552982870097937),(1461,140754468700379),(1464,15680808885093716000816),(1468,30528955996465789566951449),(1469,31435797881084508140503048),(1471,153933305774087),(1473,693303852728554641983300378632),(1477,2080961),(1479,1466426),(1483,1585381974309847072),(1485,1878058225996693540),(1489,11806208974137992618001),(1495,141304224292976),(1496,141304223629376),(1497,11806208974139200757801),(1499,11806208974139200626713),(1501,1581239),(1502,7083837977222285803540),(1507,508942496181854240),(1512,12953510036),(1515,153933775577095),(1517,11806353092076122800153),(1519,3837359652233529393181),(1521,11806353092076257107997),(1527,13134568226422339739683),(1529,3837359652233596502041),(1533,9335119974268373172288),(1535,1139548708125802560),(1539,140754468946125),(1543,1711436584656052269),(1545,1499289),(1546,12349521948),(1547,139100973129882),(1552,37782916796570231319535641),(1557,1153054011731583152),(1558,309519165960682791220285775897),(1562,941353489002733713),(1566,1878069771338743868),(1568,229256563884124),(1570,131955422699664),(1571,17047158941),(1581,1711436584387567645),(1584,14020088501504527933500),(1590,986392784549593245),(1591,139104060407995),(1593,563009333559468052),(1596,1026937274548166740),(1597,96718677764131256136867865),(1600,12953297049),(1602,549710364954037452123745222802),(1604,9335106465116342353948),(1613,75565759788164616591442071),(1620,508942496047636512),(1622,16106987561),(1624,128657491853384),(1625,3407976),(1633,1053968221517553861),(1635,128657491935436),(1645,139103993372868),(1652,1053967671761666148),(1653,1053962173263577112),(1654,1441256888481579040),(1665,68726456811580),(1670,1878056576125411401),(1672,140754468700347),(1674,11806208965891655467037),(1675,1711436584387616797),(1676,25235013673),(1678,864780199165861952),(1680,3837359652232589811741),(1688,1053962173263659080),(1689,76473450488741795449864232),(1690,11806479192865823367209),(1692,12282175516),(1695,102816552394905),(1698,15302287460),(1701,11806353092076256993309),(1704,12349284380),(1705,11342651420),(1706,186929325506645),(1714,17047158937),(1722,1499284),(1724,12282306708),(1732,12986998773583396315168),(1733,10920801280799883427865),(1735,1134996176539451420),(1780,12349317204),(1781,184),(1785,1135024216435081340),(1789,14295687325),(1791,10330320811310509621267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2331633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc127827f043d 0x190c40a8c891a72 0x21743e086170ec6 0x216c10082b7109e) (w 0x1c9c42082270496 0xa8c15e8a6b0f6e 0x1f020cdc57d1086 0x1b9415b884f047a)) (q (w 0xa8c2af8a6b0f66 0x210c42082270496 0x1c0cdc19b057a 0x210c15e82270496) (w 0x27fc3c340079082 0x12ac236814108d2 0x50615b884f153a 0x215400383470335))) (q (q (w 0x89c125885b0282 0x1e42182bd1082 0xdcc18a82390819 0x1c57582d90196) (w 0xaf415b884f0402 0x20fa003c84310b2 0x1c0a0c83b0606 0x18dc36f4007857a)) (q (w 0x66e16d82b7109e 0x50619882270281 0x12840b583dd107d 0x5ae30e82db056e) (w 0xd1c06882e1107d 0x5ac0cc838701e2 0x1edc34d872718de 0x66c05a829f14d6)))) (q (q (q (w 0xadc42780cb102a 0x1c0a088410c3a 0x5ae42182bd10b2 0x5ac64484d301dd) (w 0x210415b884f10b6 0x210c42c80070282 0x4e15e82db0026 0xbba077c35b14d5)) (q (w 0x1c07782db0026 0xbba009c84310b2 0x210400982d906e6 0x210c42c80070282) (w 0x1e15e82b7109e 0x210c1b98d75107d 0xab2009c2b7109e 0x1c41f885d03ee))) (q (q (w 0x183423c40078026 0x3be22585168027 0xe62003c241000d 0xcec3174141869e) (w 0x66e19d863082d7 0x12345f7820b03d5 0x1bf450f809f04e6 0x163c0ef87b70f5a)) (q (w 0x1a105c615013f 0x127427b42279902 0x6ce0d98006847b 0xdca120c30f1ac9) (w 0xbbc18a824b93f6 0x2b6c1688006849f 0x25d44a6858b18f6 0x1c9c4b580590002))))) (q (q (q (q (w 0x34643d689b10f6e 0x2e2c479826710fe 0x43445e425b92ee 0x96e12d883904e7) (w 0x334551818b000d 0x1edc34d819d016a 0x20e4000894d0c2a 0x25ac2ac837704e6)) (q (w 0xab6493826710fe 0x2d434a84a707a1 0x1a15bcaa7031a 0x286c1d582b70406) (w 0x1edc3da869b0dce 0x156417d86710c2a 0x96c15688f312d6 0x99c43f89270082))) (q (q (w 0x1fa101c05912ea 0x1644ba820303be 0x249c4b5826710fe 0x1fc01a883880ff) (w 0x1fe15688f3129a 0x18fc253857d00ed 0x249c1d685590c82 0x77c12d807f1572)) (q (w 0x1de133887f12d6 0x1dc5d786dd0ce1 0x23cc12d826710fe 0x249c03f83ad055a) (w 0x1b8c50d407792d6 0x1332101c6710c2a 0x9b449f800716f2 0x80c2098641180e)))) (q (q (q (w 0x90441c83df0082 0x1fc1d68ab900ee 0x249c12d82ad11e6 0x99c43f896b0ab2) (w 0x63434a892680ef 0x9b449f8007099a 0x19045008125094e 0x1644ba8077153a)) (q (w 0x4960c583ec80ff 0x20e2101c05b000e 0x80c16a407f80fe 0x1dc4798001129a) (w 0x20e402c89750abe 0x522101c26710fe 0x286c25685f90ad2 0x10434a84330fb6))) (q (q (w 0x1e2c0c6897b124e 0xb5402d829b000e 0x1bf403b852f129a 0x1ed43b986e70f6e) (w 0x19c430a87b30dca 0x1644ba855f0406 0x1fc133887f1072 0x24fc1c5806680b7)) (q (w 0x16f41c88cdb04da 0x286c00383ab188e 0x2a743148041157a 0x1b9c3db869b00ee) (w 0x80c33886150f6a 0x20e402c89750abe 0x115c03f826710fe 0x16e139892700b6)))))) (q (q (q (q (q (w 0x23cc0008dfb1299 0x1c41c88bd1776 0x25d2033c8bd021a 0x43441c805918f6) (w 0x19c5c588f3117a 0x25dc68c87b70e4e 0x166133887f00b6 0x1e202dc48b000d)) (q (w 0x6b40034067885e 0x2ffc0ee863e80ef 0x1e65af849d099a 0x1012022c04500b1) (w 0x2374430407f859a 0xcb20a4c0cb021b 0x80e23781ad969a 0x1a120c24d00b1))) (q (q (w 0x2418a88711bf6 0x93640b83770002 0x934432830110c1 0x2704003424d90fa) (w 0x336066800684b7 0x21aa133c18310c9 0x21f443b887114ba 0x464477426d8a42)) (q (w 0x12746634119852e 0x131c3004273899a 0x169c09685a708c2 0x176c32b412d8bb6) (w 0x4b630b8461025a 0xab6266849d0f95 0xbca15bc44b1345 0xfbc2598017002a)))) (q (q (q (w 0x16dc096861708c2 0x4b42308254825b 0x4438412d8c2e 0x4b402c425590ca) (w 0xaf62ac8b12825b 0x39a168c11511cd 0x39e0b681e90802 0xbdc17c81f9073d)) (q (w 0x7e629288f082db 0xf8c15c8a99042d 0xb8626a800685ab 0x1a13fc27f0af5) (w 0x2cc1c942f3885a 0x2ce180847f06b2 0x1a17dc3351451 0xae410b415782ae))) (q (q (w 0xcc62588058842f 0x1921acc49500b1 0x100c63c4065840e 0xac07b42078c2a) (w 0x8545d1808510e2 0x2f6c59689bd18c2 0x1eb4393869b1362 0xd2445782070f6e)) (q (w 0x66447c87f70696 0x25140148059092a 0x275c103402b866a 0xac1c28721115e) (w 0x16424a8199066a 0xd9c27e402b8052 0xac46588af03fe 0x16424a8009000e))))) (q (q (q (q (w 0x2ac02c402b8052 0x2462548090810b 0x21c2055c2d90529 0xd0445780ab0542) (w 0x10aa055c15d000e 0xca40558c6d0122 0x16416c8623010a 0x18a4014837709f6)) (q (w 0x232c19a8ae4810b 0x2514015815d010a 0x1cac00f85348057 0xd2c1a4843102a6) (w 0xa8c3b185f915fa 0x1edc34d87270332 0x1b9453187ad143e 0x2162a886150f66))) (q (q (w 0x2464388709115d 0x117c46587f7010a 0x57a042c0590052 0x22bc26a82d7079a) (w 0xe1c1998347000e 0x145427a85ed17e6 0x185c32184a70a1e 0x1edc39381991196)) (q (w 0x117c30a87b50ee6 0x15f42a880590052 0x242042c94b010a 0x1e4a048c199178e) (w 0x10fc16c82ef015a 0x4d401040ab868e 0x185c055402182d2 0x574042809100b2)))) (q (q (q (w 0x252c02c81ef1296 0x2463308028810b 0x164015894b010a 0xd04041402b928a) (w 0xac053882a810b 0x154410582a68057 0x2ae0158945014f 0x2fcc0f740ad82e2)) (q (w 0x16419e80ad1056 0xac14f89450aa2 0x37a418188ae815b 0x2b400380ab10e2) (w 0x16401b8054815b 0xac0558871015a 0x20ac048803680ab 0x57401580590412))) (q (q (w 0x24402c403780aa 0xde01b88ae8123 0x21c404880dd1295 0x251402a815d006e) (w 0x13a015c9110056 0x19c45b5403787d6 0xb5c02f80b0809f 0x1b7c1e240558602)) (q (w 0x24622f805880bf 0x1432055c4e309ed 0x162056c363071a 0xd241c040f78966) (w 0x164c49241358522 0x54e2fb85f30866 0x23920afc12d04a1 0xb5c14a402b8056))))))) (q (q (q (q (q (q (w 0x7be2d383e682e3 0x13a077c2d901dd 0xb9c0b7404f899a 0x7fe17283c682df) (w 0x21820fec30303f9 0x12dc17e420788a6 0x4862aa812084a3 0xaba148c3a107ad)) (q (w 0x157c00e42958abe 0xa9e3118058803b 0x162157c61f00b1 0x199402c42e78c42) (w 0xd2e330805885fb 0x1621bac64700b1 0xd9c02c437b8cd2 0xe0632a805886cf))) (q (q (w 0x16210cc21900b1 0xd7402c43878bbe 0xd5e1ab805886bb 0x162122c24500b1) (w 0x140402c438b8a06 0xdbe1b78058871b 0x1621b6c36d00b1 0xd8402c435f86be)) (q (w 0xdae1b5805886c3 0x1621b4c36900b1 0x131402c423f847e 0xe4e32e80588723) (w 0x1621cfc65900b1 0x195c02c43a18cb6 0x16632f8058875f 0x1a091c123000d)))) (q (q (q (w 0x49c003411f823e 0xed62748006824f 0x1a064c0c9000d 0x139c00340c5818a) (w 0x6ae0d58006878f 0x1a0d7c1af000d 0x53400341438286 0x14e0298006829b)) (q (w 0x1a0d0c1a1000d 0x12a400343cd899e 0xf6e244800687af 0x1a0d8c1b1000d) (w 0x54400341a38346 0x1e0a7800682a3 0x702097c133025d 0x4cc0de414f8266))) (q (q (w 0x70609984ec837b 0x182a099c1330385 0xbfc28241c389b6 0xf7e17087ca87bb) (w 0x237a1f0c0c50f41 0xed41ef41d183a2 0x112409483be87bf 0x5de0bb83a08253)) (q (w 0x8e40ff8127065d 0xcbe1b3839e83ff 0xefe1f0805302ad 0x1124241833108f9) (w 0x155c0f3861487c7 0x79e47583ad0b16 0x181a0b9c17b02e5 0x86a0bdc5b70882))))) (q (q (q (q (w 0x125c2d383e78a22 0x1f40bd86410c7e 0xebc1b0835f059a 0x19bc2958219073e) (w 0x75423182ee87d3 0xe2c1e243eb85b6 0xb341b083930436 0xf9a1c5c21906f6)) (q (w 0x13aa1f6c2e7055e 0x125c26381fb07d6 0xfb41cf83af06be 0x8641c58b170c12) (w 0x7ea1c5c3e906f6 0x244407543eb83aa 0x100e1ae83a087df 0x102617382af19d1))) (q (q (w 0x122206c50d0f95 0x12630482250886 0xf9a112c359075d 0xf9e1ac83ed008a) (w 0xe7c263817d083d 0xd7c03e4411875e 0x6cc1ce441f86c2 0xd961b289108857)) (q (w 0x1322216cced0741 0x11cc0658017002a 0x8641f344318996 0xc3c20243e7882e) (w 0xaae15583e6880b 0xf1422481d50649 0x15cc10c82ab043e 0xf9c2b983f907ce)))) (q (q (q (w 0xdfc1b2804883ab 0x13c426c83f10562 0xc34163842b0c12 0x11fc10c8417025a) (w 0xfbc278404983aa 0x17fc26c842b0562 0x11fc0ea8417025a 0xac60ea89108557)) (q (w 0x3ac27880b304d1 0xaac30482c10562 0x86420b812d0bd2 0x2ce23f81d506ee) (w 0x2cc180838b043d 0x8a2024c0490432 0xcc41d740b38a22 0x10440eac87301d7))) (q (q (w 0x87e2b8857306b2 0xdfa155c331091d 0x87e0968417043e 0x5c00a82ab0f19) (w 0x87c158c2ff0a22 0xac210fc4cb082e 0x239a158c4cb082e 0x30f438f80491a6a)) (q (w 0xebc1cf8331068e 0x15cc1ac857d094e 0x4b420b837f0ae2 0x87c02d82b10686) (w 0x15c407589568093 0x132c02486490ae6 0x1260968359082e 0x87e01483ad0e1d)))))) (q (q (q (q (q (w 0x1241ac857d094e 0xb9c1578cb08093 0x864075891a8563 0x1241ac84170562) (w 0xfb4208886a8093 0x1242ab80890432 0x2542024c359082e 0x124204835901d6)) (q (w 0x112024c219082e 0x38a158c3590932 0xe4c0bc840d06ba 0xcc423d8481090e) (w 0x331c071c0150a22 0xac400b80150642 0x105c02485a50432 0xdb41cf404986b2))) (q (q (w 0x38c205860082f3 0x3ac30682e7055e 0x4b4024835912ae 0xe0430340e38432) (w 0x182a158c049019e 0x11a41de43658092 0xe2e20a815686ff 0x14e21dec0cd0339)) (q (w 0x16c008401f803e 0xa7c29043e7819a 0xcf46a58383025a 0xfc624286bc87df) (w 0x4a2148c3f70521 0x27ec6f941298906 0x8d611a832887ef 0xd74194caa912ad)))) (q (q (q (w 0xd74370839a87f3 0x8641bd839e8817 0x86c07583c48823 0x14fc1d2823f055e) (w 0xabc13f82288857 0x8641cf4229847e 0x109c140839e84ff 0xb6c16c860f0486)) (q (w 0xb7416d85068487 0xce4450428181d2 0x8641d743399176 0x12445478614884f) (w 0x110646e88ba886b 0x1042229c2091175 0x104610c841f07da 0x33a030c18d00c1))) (q (q (w 0xcaa22fc1b908fe 0xe2c1e8411f823e 0xf4646e88b48717 0xbba09fc34b027d) (w 0x118e41884618502 0x11a606480cd08d5 0x184a231c3d108c5 0xb6c009846d8a56)) (q (w 0x11e6231896906e6 0x1e0c4fd83051169 0x118c23c846b0186 0xda411a40c386ee) (w 0xdac08f4235854e 0x304c45a411f854e 0x26ac1b4c37708d6 0x340c05a84a286d7))))) (q (q (q (q (w 0xf8c04480d11522 0x62c00489510113 0x21dc1b480c30682 0xbba061c36b1062) (w 0xb5c061836988d2 0x22d2061c8b506ee 0x5b2061c0c30e12 0x5b60d5807d06da)) (q (w 0xbda1b5c4b51a05 0x35141b4446386da 0xd2c213436986ee 0x14ac59b84f5084f) (w 0x244b48d210a1e 0x64c68a87250ee6 0xc141f9895088d3 0xb5c23488310196))) (q (q (w 0xda425380c3116a 0x32c6bc88b488d3 0x21a23cc46910ee 0x244b488b50a56) (w 0x21dc23c88310502 0x2542043c36908d2 0x20c414084090dbe 0x22d2234c087095e)) (q (w 0x11a40658951022a 0x32c5194087810e 0xf4606583d0822b 0x1ac41d0851d0811) (w 0xd2c1d0440992ce 0x102400489690a56 0xe1414f834712ce 0x3c434c87210712)))) (q (q (q (w 0x62c19e847d01a2 0x11b44b443858892 0xe1424184098012 0x20c414080c3016a) (w 0xe16224836907a2 0x109e2958427123d 0x259c393834b0859 0x109c30a86970f6e)) (q (w 0x100400489690a56 0x21c061833d070a 0xda41e888310316 0x21c2048330810f) (w 0x20c414083690892 0xdcc6bc408787a2 0xd2c68840c38b9e 0x21e043895086d3))) (q (q (w 0x2a0c50a81f70f05 0x11ac18282d712a2 0x21e45a8377010e 0xbc208bc1170381) (w 0x6ec3a94385819a 0x1561ae805487a3 0x104210ec21d0725 0x8643048c2b0886)) (q (w 0xbe405487828813 0xb5c04388eb06ba 0xd7405881f7116a 0xbc445a808711d6) (w 0x33402d838a8153 0x8d616c82348717 0x181a213c2a70741 0x22d2024c4f30092)))))))) (q (q (q (q (q (q (q (w 0x21c47580a90602 0xe4c1c8807e810f 0xac426e40a986f6 0x7d616681f48563) (w 0xd3a0ffc2e503fd 0xd841a742e58722 0xc6a216c39d072e 0x48c27584190472)) (q (w 0x14c0ab8007024e 0x49e1b3840e800f 0xb1c11cc6e10811 0xe84307828c8637) (w 0xa361cd82b30722 0x1b840d9835d060e 0x100c19880e48813 0x289c17b8b1d05c6))) (q (q (w 0x3ec0d4851903e2 0x3961ae86e1060e 0x3ee01581e711bd 0x79e06488dd1145) (w 0xb4645180c905a1 0x47e11a811f00f9 0xeb430a82050f59 0xbc418288a90ab2)) (q (w 0x7fa102c0870192 0x8140ae42e3854e 0xa9c197420588ae 0x1140b180b2865f) (w 0xcbc12c811f03f6 0xb6411a82a703fe 0x182a022c21906b2 0xb6408f84430586)))) (q (q (q (w 0x2e6c3d640b386b2 0x7ee2ac83ad0c2a 0x21c0fd88dd1151 0x11445041fb8192) (w 0x18543d689b115b6 0x8c2022c0870ab2 0x5443808bb3021e 0x129c0e9870d0e4e)) (q (w 0x1ebc02687ab0f6e 0x229445083350c2a 0x16142cb85330166 0xbc418280450afa) (w 0x1dc06481fb03b6 0xb4410280870ab2 0x114064810c808b 0xac23983e6808b))) (q (q (w 0x26c46074045808a 0xaf4026c6150f5a 0x21c168804500ef 0x2441ed8640808b) (w 0x3241a240b38a56 0x10bc2e88032821b 0xce19880cf01d6 0x11602280b30219)) (q (w 0x4b4270833112ad 0x121c4ab40cf86b2 0x33e09680e3019e 0x96a071c3bd0055) (w 0xefc08f410d8502 0x9416c82a703fe 0x22fc018819c821f 0x68c0d8807d046a))))) (q (q (q (q (w 0x26c462084a7021e 0x156422b86150f5a 0x21c47780e30b16 0x3ac4734031808a) (w 0xf5c20682af046e 0xe4a0a8c359079a 0x239c451833106da 0x43c0d181b100fa)) (q (w 0x54422b83590432 0x114478803101c6 0xc28f40318166 0x68e22b800102a3) (w 0x38a0d8c3ad0a45 0xc602280310346 0x237a071c039106d 0x77c08c88ef115a))) (q (q (w 0x1cd43a8843a8347 0x1b9c1e1828707aa 0x1dfc5bd84bf0dfa 0xeb429d821f0f02) (w 0x16642ac81df0082 0xd642f4802b11be 0x33420088e683a7 0x207c0d181d300b6)) (q (w 0x68e02280870062 0x2ce0d180b311e1 0x68e0ef850912a9 0x74e295809109fd) (w 0x33420081a3124a 0x38c000802b00b6 0x114043803101ba 0x10044ab41a38166)))) (q (q (q (w 0x16c0d1812d019a 0x37407180010056 0x11404380310166 0x2ce0e9887c8063) (w 0x205c140825b04a9 0xc6022803110ca 0x3ac27082210741 0x116048852b0662)) (q (w 0x2a0c08481f71a39 0x121c45182d7060a 0xf14114410991ce 0x7ee2c58aae8347) (w 0x864240860d01d5 0x3cc59c80d10782 0x10468686c90e72 0x23bc47388df0662))) (q (q (w 0x23bc1ac855903f6 0x156426180bf03f6 0x162c2ac8aae81e7 0x10fa110c087040b) (w 0x26c622422986ce 0xcc4241830b09be 0x23bc11084a711ce 0x42440f80f30056)) (q (w 0x1032118c0870062 0xa1e2828259857e 0xb3c0e182ff04b1 0xa1a0e1c39101ee) (w 0xe4c17382af06de 0x58c2064225844a 0x8dc075425987ba 0x26c0de4287855e)))))) (q (q (q (q (q (w 0xb9c265817309c2 0x120c28e8287081a 0x26e19883e30892 0x3cc015823111ce) (w 0x21c084881f0062 0x34405a8bbc82e7 0x129c47383e30802 0x5cc1ac88ef0442)) (q (w 0x42440f80f30056 0xab2079c0870062 0x121c0758045047e 0x426048852b11ce) (w 0x77c08481d10071 0x24403c858f0232 0x239a03cc12d11de 0xac0e284650252))) (q (q (w 0x23c4295809100f2 0x340a03cc08701e6 0x3ce1a084c30ab2 0x21c01580790062) (w 0x46660988b08213 0x235c21383671175 0x1fd407641738662 0x18fc1d784cd0746)) (q (w 0x5cc295823d008a 0x121c198833d0666 0xd1c55488ba81db 0x1b9401941738762) (w 0xa241c181a70e46 0x14ac1d783a1068e 0xcc424380ed02e6 0xce04382a30232)))) (q (q (q (w 0x36c0f480fd05d5 0x183c30680cf08fa 0xcc4243821901d6 0xcc0af815d12ae) (w 0xce03c80310212 0x2ab2067c0f312ad 0x24941d6845b026e 0x18543d6899302e6)) (q (w 0x57404380f30aaa 0x2441ac8087019e 0xac03c80310066 0xc407980e28067) (w 0xac0008033010e 0x12bc218403380f2 0x15640b088b0819f 0x56a076c3410b16))) (q (q (w 0x22e4458837d0592 0x32c23989ab01da 0xcc03c8031010e 0x3ce065844081db) (w 0x11940ad89ab1161 0x3b601980ed01e6 0xa9c077c0ef0c25 0x96407b822481fb)) (q (w 0xdb41b7807d0886 0xb9c157850c8213 0x62c04488b08233 0xa8209bc3411036) (w 0x21c09b80030682 0x22e404d88b0826f 0x58616b80fc82bf 0xd04044c08912a9))))) (q (q (q (q (w 0x58c0de41738316 0xe440e184af01c2 0xc41cf83930232 0x424076803300f2) (w 0x57c00181730432 0x1e401980ed026e 0x62c00140e18062 0x4dc0af80e1015e)) (q (w 0x1e401980ed010e 0x62c04440af8062 0x4dc0578359106a 0xcc07680310682) (w 0x51c391408980f2 0xe2401e80410076 0x155414b81df0d0e 0x93c019403b8b1e))) (q (q (w 0x3b404480e30502 0xd644b9403d80f2 0xccc65440af8122 0x3860b0818b11ae) (w 0x26c4ab4109862e 0xc5c084813792e6 0x38c03c80330062 0x42601e80ed0112)) (q (w 0x2441ac80e112e5 0x1e401980310212 0xf4076808901c6 0x7140948954807b) (w 0x4dc295812d08ca 0x38c0c5833d0076 0xec057808708ae 0x38c0c5803d067a)))) (q (q (q (w 0xcc22b80ed0112 0xce018808700f2 0x133401dc3a310dd 0x21c5898d02807b) (w 0xaa03cc4c30682 0x219401880790292 0xf432040798066 0x14ac048863f047a)) (q (w 0xf6019807910fa 0x2b94290809b10e5 0xf440b8255010e 0xcc43280310682) (w 0xd64572852080f3 0xc4043834100f2 0x954059803310ca 0xc6019803d102e))) (q (q (w 0xc4019807710c9 0x15c40ea403d810e 0x14ac31f8c0706f2 0xf443e812d0122) (w 0x47a018c0310066 0x864249403385b2 0x1de0f88462807b 0x97a03cc20103e5)) (q (w 0x127414483f5131e 0x121c02280eb0742 0x4b4048852b0662 0x22657580de808b) (w 0x228c048c7090061 0x2ce10488a8815f 0x2cc6a984c3043d 0x37e01585510b16))))))) (q (q (q (q (q (q (w 0x155c10f857d0079 0xfc6a984c31152 0xf6104802b01be 0x1f0c3bd81ed1151) (w 0x354c1a084c30c6a 0xf41ac803f0b16 0x2bc22982090056 0xaa01ec0870062)) (q (w 0x401e80030a36 0x182201ec0af0056 0x1df431740df8432 0xcfc2cc8557075a) (w 0x384059803081c3 0xc42298087015e 0x148a076c03d0056 0x3b4071810981c2))) (q (q (w 0xac0008087007a 0xc446f5403d815e 0x11669f804481db 0xac00085270071) (w 0x47e018803d015e 0xe408f82090089 0xc40158001007a 0x11cc08a4039815e)) (q (w 0x206a01ec0390062 0x35e201ec03d0122 0xe2022c3030496 0x2bc01e828104b6) (w 0x4561a08ae48123 0x26c07480c31161 0x3a408a803f06b2 0x21c01c80310122)))) (q (q (q (w 0x22ea01ec0af007a 0xc401e8091808a 0xe40e98039015e 0xc40d9838a8063) (w 0xe6417284268073 0x1b841ab82350a32 0xf8c07384e0807b 0x241a04dc4830662)) (q (w 0x32c23982af019e 0x3dc226812e815f 0xe84309832b0722 0x30e37082a705b2) (w 0x1b8420f84430561 0xc3c21640cf8372 0xe7a073c6e10372 0xc208ac2af047e))) (q (q (w 0xb34067411f844e 0x39c01840cf86c2 0x4a60d9839881cf 0x1b8407380551035) (w 0xd5445440e78062 0x22e2097c4730052 0x89c09780cf03c6 0x1b841ab835d0672)) (q (w 0x39c0ef85590062 0xd0c22340cf810e 0xe442fe845e826f 0xc3c202807f0152) (w 0x2a637088b9025e 0x2540ae80cb01fd 0x9e406c807d00fe 0xe6c16b80b10df2))))) (q (q (q (q (w 0x47c09b80a90612 0x1b840438559019e 0x1fe01881b901ce 0x21841ae8309072d) (w 0xc437081b900fe 0xfe445d407f80ae 0xc403f80e3012b 0xe406b802480ff)) (q (w 0xc420f81bb06ae 0x7ea012c0870b16 0x32ca01cc5590986 0x21c2ac80e9004a) (w 0x2a619d8ae4804b 0x21c1ab88a1004a 0x1eca012c07f0062 0xe4430a839316e2))) (q (q (w 0x1b84094828b069e 0x1fe04385590062 0x1fc01e80a91141 0x21c2c58031004a) (w 0x9601886e100aa 0xe040b183dd0f4d 0x13ca01ec44301ee 0x22e4221803d06ca)) (q (w 0xd8420f834f0376 0x22c201ec0310dc2 0xe1c45c407f8662 0xe6416088b88153) (w 0x1fc1c980a90a32 0x15401886e1007a 0x9601886e1004a 0x1b8401ec05510c1)))) (q (q (q (w 0x2282012c0250062 0x1f0c089835706ba 0x2a62cc81df0936 0xe7c15380551141) (w 0x44c09085d10152 0x1b8424d87c30f3e 0x1fa054c1df0b32 0xb3402440cf86ba)) (q (w 0x33c45c84430432 0xd741b0841f0376 0x22e2024c0a90dc2 0x86401880870152) (w 0x124370807f0726 0x8e2067c0870062 0xe441988955059a 0x9404380310152))) (q (q (w 0x2c412482aa81af 0xe4c054895502ba 0xe4c10c86e10092 0x1b8402480cf01ae) (w 0xf404380250062 0x15445d80310dc2 0xf42012c0310dc2 0xc420f86e1061a)) (q (w 0x6a413e403d804a 0xfa024c397072a 0xc341cb40a98636 0x872067c6e10366) (w 0xe6c14582b30722 0xf401280310dc2 0xd0c043858b0aa2 0x1fc122839281af)))))) (q (q (q (q (q (w 0xc3422880d70a32 0x9401886e1019e 0x9401880a9007a 0xb1c06b803e807b) (w 0xc1c072840b0572 0x94018803d0812 0x394146403d9176 0x9401e835d060e)) (q (w 0xc2012c0310dc2 0xc84642403d861e 0x144413980150662 0x56370841308b2) (w 0x15c403fc0eb1161 0x1904603801506f2 0xd8401e804f0c7e 0x4b429580310dc2))) (q (q (w 0x15c41bc4015804a 0xe4426b8140807b 0x5432083a10dc2 0x9401886e10a56) (w 0x127401e863e809f 0x541cf812d0c82 0x9401886e10a56 0x301c01e4015809e)) (q (w 0xc0400a403d8c7e 0x135c32040158062 0x1b841cb80490726 0xf403f40498a56) (w 0x107c0dd839d04a6 0xc4370804906ba 0x54012812d0a56 0x18541dc87ac802b)))) (q (q (q (w 0xc62aa858b004b 0x17a4136802b1176 0x1ea2024c087002a 0xb0c00380c50192) (w 0x1e153803303fe 0x2282027c1670549 0x1fe3d689b105f6 0x1fc054cd17000d)) (q (w 0x37430a87ad1362 0x22ec0ae802b0ab2 0x54451804910c2 0xcec0b24049810e) (w 0xd9c55488e680ff 0x23c440f807f117e 0xac00a808704ce 0x2314054815c80ff))) (q (q (w 0x37418282df075a 0x18543d689b105f6 0x1a054c0310ab2 0x2a440e8af50682) (w 0xc406e82fb02ba 0x156430a87ad1362 0x2aa40bb8b44800f 0x3542018c2a706ce)) (q (w 0xa8c01888d717be 0x7e4182815d09f6 0x2f8c1a383288063 0x1c9c6a8825d11ae) (w 0xc142ac86150f6e 0x54043800703f2 0x1e024807f0056 0x218c19a8b1306d5))))) (q (q (q (q (w 0x21f440b80a984ba 0xac00a8087000e 0xa12003c04900fe 0x340a024c2970b32) (w 0x4ca067c1ab0682 0xa9c16c803300f6 0xbec02480cf009e 0x156430a87ad1362)) (q (w 0xa92027c17f096a 0x18543d6804f0362 0x21c01580150ab2 0x13e45d88a3000e) (w 0x33c51180f911b9 0x1ee25a82d7060a 0xd9c19581230f51 0x53c40e82e3054e))) (q (q (w 0x1eb44d882fb00f6 0x12416b85590c2a 0xf92024c17f0056 0x76c5f786b9045e) (w 0xbdc342874903ca 0x2ecc1a38b2902ea 0x63c0c085151592 0xccc5f180bb0baa)) (q (w 0x97446b8d39096e 0x20340bf80310bd2 0x7e418282d7121e 0x264c3db87270f56) (w 0x1ed43b987ad143e 0xc62ac802b0c2a 0x1c9c0188d1502d9 0x42c2ac86150f6e)))) (q (q (q (w 0x1240fc82d7060a 0x1c0bf8015010e 0x2182003c04f00fe 0x219443e88170152) (w 0x54043802b000e 0x32c1f988e6800f 0xc645182d7060a 0x2752024c007103e)) (q (w 0x3542027c335171e 0x11c420a81570206 0x460658add0022 0x1f0c4eb8a5f1151) (w 0x44253807b8c62 0xd0403d404f809e 0x1c00a804f097a 0x1a024c81b0092))) (q (q (w 0x12400180491356 0x13e07988368093 0x205a024c0070092 0x1e00380490292) (w 0xff403781890009 0x1a6c05f8b790072 0x26c40aa89930f6e 0x1ed43b985150f5a)) (q (w 0x12f40c685590c2a 0x14077802a800b 0x316c45f82a705b2 0x18543d689b1037e) (w 0x236c13384bd0ab2 0x1260438007002a 0xac06680e90339 0x1de43d6406f8002))))))))) (q (q (q (q (q (q (q (q (w 0xa4429a407b8c2a 0x1fe025851502aa 0x1be003806f0091 0x12403780090029) (w 0x4340fc4049800e 0x12400388f101d2 0x23c412781f880df 0x33e2ac807a8153)) (q (w 0x35e0208b830795 0x35c00f84bb1b11 0x194397801f819e 0x2e8c5d983470262) (w 0xccc5f18181133a 0xa0440680fd11ae 0x1a6c39381990002 0x1eb450f87b70dfa))) (q (q (w 0x156430a87b50ee6 0x7a067c015010e 0x1a6c0cc82810002 0x1eb450f87b70dfa) (w 0x156430a87b50ee6 0x7e406780a8803f 0x1c478828101d2 0x3482054c06f0092)) (q (w 0x1bc05480cf8ab2 0x54043804911e2 0xbac00480cc8093 0x21f412a8281049a) (w 0x1c074804910ca 0x65431f4007802a 0x14ac4778bb10c82 0x1be0f3881e8093)))) (q (q (q (w 0x84c107829303d5 0x1a0c379869f0086 0x1edc37e8bef001a 0x34343da87730322) (w 0x287c25b85d50176 0x156430a87ad1326 0x1eb468688de801b 0x172021c5590c2a)) (q (w 0x10a02ec2d7060a 0x12140d14043896e 0x29d423781dd0f96 0xbbc16e832c8153) (w 0x32c56e80ab0152 0x1c02e852b079e 0x174021802a80bb 0x1bc40f8015010e))) (q (q (w 0x8b41d980708087 0xc7c22d84c10456 0x1dfc3868759063a 0x14ea02ec3370eee) (w 0x22fc1a3805d039e 0x2ec410c832f073e 0x1f94295800d11de 0x228c25b855911b6)) (q (w 0x347415d810480bb 0x36c0e0828302f6 0xdbc20e849700fa 0x8640bc839f075e) (w 0x2ec431e83050a56 0x1742be858f11de 0x34c29584571146 0x5440f806f0086))))) (q (q (q (q (w 0x1072021c007010e 0xebc121817d0dbe 0x17629581ef022a 0x207c02180310055) (w 0x34c40cf83268063 0x15f418c83a315fa 0x27fc15185590a56 0x108c17740438192)) (q (w 0xb841da8d0d1a62 0x27fc0218643094e 0x1b943d6852b0192 0x156400a86150f66) (w 0x4fc0ae8031010e 0x141a021c457000e 0xc544fd819d018a 0xa021c0310086))) (q (q (w 0x19fa021c0431a72 0x404106801d03b6 0x1754559833302d2 0x2ec1288bc70046) (w 0x64c25b8ac913ba 0x287c3b9802d0086 0x1eb43da86fd1326 0x57430a82a30f6e)) (q (w 0x21c22b813f0ab2 0x760188007002a 0xf1c06680110339 0x8e34a8d308023) (w 0x2ac3208791094e 0x56c4584043879e 0x64c1d180430c76 0x190a021c0cb11ba)))) (q (q (q (w 0x32c46e80430792 0x15c00a81930a56 0xc400e802b0022 0x237445c4043800e) (w 0x4fc02188350196 0x76003801d0056 0xb842d38d0d1961 0x301c31f87ad094e)) (q (w 0x5741a586150c82 0x10e2ac852b0056 0x9ec0ad88dd1161 0x10c22b83c7019a) (w 0x740188629014e 0x1902021c007010e 0x1be603863f022e 0xc400e80cf0085))) (q (q (w 0xbc200ec015010e 0xc544fd803187c2 0xb840ee404381d2 0x237a038c6410c7e) (w 0x50c177407d8d2a 0x7741c6844f094a 0x29e295810f0c86 0xf840a6823b04c5)) (q (w 0x29c1ef863b05de 0x10c16b807111ce 0x1c00e80e90a56 0x54043802b030e) (w 0x2d44e64043803a 0x10c1de818d033a 0x3a430a87b70d36 0x7400a80870ab2)))))) (q (q (q (q (q (w 0x4008802a8087 0x1c6003801d0086 0x143427a823f00b1 0x14ac25384d100c2) (w 0x35202cc34701d2 0x164321857d14c6 0x2ac03880210666 0xa8c1c4802d0056)) (q (w 0x10c0008199178e 0x1a6c37e87730dca 0x1edc3da87b30e4e 0x1564003852b0c2a) (w 0x8600e8015010e 0x7a016c13f11dd 0x71c1a380650e62 0x2edc5f18ac9031e))) (q (q (w 0x1c9c1408333026a 0x18543db869b17ae 0x305a00fc1990ab2 0xd9c01389370256) (w 0x7c46a81270452 0x4fc12780110156 0xb400082810056 0x14ac00a80870042)) (q (w 0x7e00e80e9000e 0x18543cf809f0be5 0x156414d80f50b1e 0x9e0c380488043) (w 0x8641d7838d11cd 0x2ec4477852b17f6 0x10a411b805c805b 0x9c015802d0c7a)))) (q (q (q (w 0x9e29588ef1762 0x19046c5834b1245 0x18541e387b70dfa 0x414b8d210056) (w 0x7c0ef8021004e 0x54043801d0ab2 0xea00ec0070a56 0x304c430401f8632)) (q (w 0x34ca010c01d102e 0xd2c3c8863f180e 0x273c00f40278a42 0x219414082550a56) (w 0x2f408e84e4803f 0x2dc00d83491652 0xccc4e48bb7133a 0x21bc2b3812710c6))) (q (q (w 0x129c2688abb0322 0x1b643b9801f0c86 0x1edc3da87270d36 0x2ac290891f0c2a) (w 0x14ac09f824f0022 0xa0407487d510ce 0x8412a80070332 0x4600e8865002a)) (q (w 0x3a42a885e70779 0x44013886504aa 0x14ac00e802104aa 0x1e00a8087000e) (w 0x94015401180d6 0x2cc0408d528037 0x7e0668260803b 0x1c043801d00ad))))) (q (q (q (q (w 0x22a200ec011002a 0x6c010c55708ba 0x9940298032804b 0xbec0428d53103a) (w 0x9c430a87ad1362 0x942be8021007e 0xd0431a40218056 0x2146a94025897a)) (q (w 0x860108085003e 0x842ab87091151 0x1c00a8087003a 0x114c41b401d8022) (w 0x96a00ec007003a 0x401582810012 0x860088015003a 0x1c00080910055))) (q (q (w 0x600e80210022 0xb7400ec2db0659 0xdcc00986128043 0x206c28f828105de) (w 0x14ac00380ed0e12 0x22a2000c0110002 0x3241f840139af2 0x15442c7801a804f)) (q (w 0x9c293401b88a6 0x6c064831113be 0x540008087000e 0x1eb44d880888037) (w 0x23c407d80cd0c2a 0xb604385510002 0xce19f8bf302a1 0xa7c0198063003d)))) (q (q (q (w 0x434292401f8aa2 0xb400f8033906e 0x400380150036 0x2a6c018401b810e) (w 0x2e4451830306ce 0xac25a834c803f 0x7c31a87c30eaa 0x23c42cc802b096a)) (q (w 0x3346bc88a2803f 0x400a8087003e 0x384059401f800e 0x9c1e28240805b) (w 0xc44016802b13be 0x6c01f801f0192 0x6e00380870002 0x6e00d8453000d))) (q (q (w 0x132013c1090055 0x9c06680130aae 0x21c00f801b0066 0x1a009c001000e) (w 0xdbc111401b9aa6 0x169c206401f84fe 0x1904603863f05c2 0x148a013c52b0696)) (q (w 0x14842c781d90866 0x81a016c201004e 0xb4066804508c2 0x80400a8027123e) (w 0x21c0098001000e 0x263a008c0110036 0x30ac2228047003e 0xea40be82b501be))))))) (q (q (q (q (q (q (w 0x86413f82a9075e 0x4e188852b0696 0x1eb44d880251175 0x4c45485570c2a) (w 0x21c00a80070022 0x1dc1b781068037 0xc4416b81fd07b2 0x6c2cc8452803f)) (q (w 0x40038013003e 0x2e5a009c015010e 0xad439280df0ee6 0xd1c27a817d07de) (w 0x80410c827f075e 0x5400881930002 0x1c01f834b0a56 0x249400488248037))) (q (q (w 0xd1c0b888ba803f 0x1c9c4d88d4b004a 0x155c30a87b70f5a 0x10f40b48214804b) (w 0x18146a5842f0a26 0xa3c14e87270ee6 0x2b243db87b50516 0x161c406890f0c2a)) (q (w 0x942be859b0b32 0x6c00f85570432 0x1c043803f0026 0x44000833d0326) (w 0x154422a4013802a 0x540438013053e 0xdc2009c0110002 0x1cc0fe849706d2)))) (q (q (q (w 0x30ac222809717f6 0x5f415a80df0c06 0x14ac1a5827f075e 0x20a00dc03f0432) (w 0x1c00d88f10686 0x21c2ab80110002 0x6e00a801311be 0x2844015813d1145)) (q (w 0x7e2958079103e 0x23c2012c5570c29 0x1eb44d8801f02b2 0x4c46f801b004a) (w 0x21c00380010022 0xf1c3204001802a 0x4617e8396800f 0x4e1b081f5083d))) (q (q (w 0xc3c17482db064d 0x6941cb401b9426 0xc92009c013072a 0x108c175401f818a) (w 0x7e1868353003e 0xe541ce81af083d 0x107c0d08396804b 0xc3401282c50566)) (q (w 0x107c0d08010804f 0x1e7c10582948023 0xae2ac859901ea 0xc9200fc01f10c1) (w 0x7c03786df05b6 0xebc1b0841d06a2 0x15401e8379073e 0x18fc32083e9082e))))) (q (q (q (q (w 0x400a82fd0a56 0x182461a8410803f 0xdec10c82c71856 0xc3460a402d861a) (w 0x2018c0011586 0x2974454402d805a 0x277c1f888b08067 0x114c01988af0196)) (q (w 0x7c00a802d0a42 0x4561830d010e 0xee56188ba8067 0xd0c40d8c2d1151) (w 0x2b0c00a80330076 0x14842c780310002 0x7e043801f005a 0x21cc430835d1551))) (q (q (w 0xc65ad8c72805b 0x400f8bbb10c1 0xdec02a88ba803f 0x6da019c00107d2) (w 0x13e401dc44907d6 0xe7c1d7836106be 0x1e4401e814500aa 0xbf4295863f0c82)) (q (w 0x54019897302ba 0xce00f82010002 0x12f4318838f0f85 0x154134403f8686) (w 0xdec01f804386ee 0x7c2ac81df0002 0x5401980870b32 0x1165e888b8807f)))) (q (q (q (w 0x11e1a184bd0119 0x248c02380cd0089 0x54019803f02ba 0xce043801f0002) (w 0x1ba003c52b000d 0xcc2f480150a56 0xd7c01d841c807f 0xde41cf83af06c2)) (q (w 0x301c01e864100aa 0x400a852b0c7e 0xcc2f4801f0402 0x15445688a88077) (w 0x77c00082fd00ae 0xcc00f80870536 0xf414c894a807b 0xcc00f8087044e))) (q (q (w 0x1a01ec001002a 0x3345e888bb05fa 0xfa003c001007a 0x3201ec00105fa) (w 0x20342c781df01d2 0x2fc3b3400d921e 0x252c25b800d106e 0x7c0438555007a)) (q (w 0x1e00380150066 0x3600082fd0075 0xd7405881e515a9 0x4003800d1176) (w 0xa6c043855503be 0xcc0158033003e 0xd3a003c087003e 0xbf401282530022)))))) (q (q (q (q (q (w 0x70400d8056801b 0xb841878cea8023 0x301c3208413001a 0x42006c52b05fa) (w 0xbf42958641180e 0xd4034400d801a 0x14ac00082fd000e 0x1c0008015001a)) (q (w 0x15417087a6801b 0x14ac3208c070826 0x2c03a401185fa 0x51400b80228017) (w 0x440c6800b0f22 0x301c253891f001a 0x18fc09f84130c82 0x1c00a82fd0a56))) (q (q (w 0x36229800b8002 0x2bb418689fb1b1d 0x46005887d0002 0x24c10b857505a9) (w 0xd5c20f816f011e 0xae41868451073a 0x25cc50889248037 0x20dc008801b06f6)) (q (w 0xc341fb894b001a 0x400a808710fa 0x20da006c0070016 0x460058001012a) (w 0xb8c0bf89950141 0x80405a8d8f01e2 0x1eb44c9869b01d2 0x115c2ac86150f6e)))) (q (q (q (w 0xffc17c80d105e2 0x7e45d835d05ae 0x22ec00f82f31295 0x6344dc8a90803f) (w 0xb5c17c80d1003e 0x441ff88bb06ba 0x21c005800d0ab2 0x2e0038001002a)) (q (w 0x361bd82c10049 0x462c5855100f5 0x7e0ba82d30a69 0x8e0cb850b04d6) (w 0x9d419180a31bfd 0x9dc2f9823304de 0x784011801f0526 0x1a6c3d5870d0022))) (q (q (w 0x287c5f783b90f6e 0x1ecc37281c90096 0x26c42c5862d093e 0x462a886150f5a) (w 0xb200fc4bd03f5 0x101c60a80031586 0x10a011c00106ee 0x96000801906f6)) (q (w 0x81425a81cd1055 0x21c0118025044e 0x8e00a800b0002 0x1b2009c37b0025) (w 0x3552012ca211352 0x9431687c30eaa 0xc3c00980190b16 0x540118057097a))))) (q (q (q (q (w 0x4e00080870016 0xdec00680270499 0x66186824c801b 0x21c457680c50849) (w 0x14842c58031070a 0x640038087001a 0x2c314801301d2 0x2182006c0150002)) (q (w 0xdec02a801b8036 0x8c00f85208047 0x21c0068023123e 0x4003800b002a) (w 0xdec179815c801b 0x41bb82690086 0x2a440c28010803f 0xb8c06888cb0f76))) (q (q (w 0x1e4c1ae830105f2 0x3145bf88af1442 0x1edc34d80b5019a 0x162c1dc8a1f156e) (w 0xf4c2ac86150f5a 0x2c0008007003e 0x4c00a800d010e 0xa445280048023)) (q (w 0x160ae837b00aa 0x14409d80a50235 0x10e43a786a70da2 0x2a44045807f0b2e) (w 0x1b6434d8aa716ce 0x66c21a8a1f0f6e 0x26fc25e87ad1362 0x1ed43b98421031a)))) (q (q (q (w 0x228200fc5590c2a 0x7c05a8bd115d6 0x12f40cd800508ae 0x156430a87ad1362) (w 0xe455d807e800b 0x63421a80050b16 0x26c43b98011097a 0x18543d687b5143e)) (q (w 0x2c009800d0ab2 0x21c00a8001000e 0x161b987a08003 0x1e60a830d10c1) (w 0x3082005c4ef0001 0x8e4304857d085e 0xdec20882cb013a 0xdc00383430432))) (q (q (w 0x1e00085210016 0x2e07480191bd5 0x10aa006c6e10035 0x4600085430776) (w 0x32009c3570185 0x17a400586e10022 0xe341fd4007800e 0xfb410d83af078a)) (q (w 0x401b821906f6 0xcb425382f48017 0x3344ff84ab076e 0x1eb4006c9b10002) (w 0x460a5855f0c2a 0x444005c00b1171 0x200ac18d097a 0x19c55140198a7e)))))))) (q (q (q (q (q (w 0xeac23380b507aa 0x66c4fb84a71556 0x22a425c88a102d6 0x26c437386e10026) (w 0x1edc3d687b50d36 0x54005855f0c2a 0x400382010022 0x2e2308138800f)) (q (w 0x2a008c3130305 0x46436f4013819a 0x86411f83a4802b 0x14fc2a1821b0776) (w 0x2afc454401b8002 0x63425e807c803f 0x67c0d640238012 0x103417380258896))) (q (q (w 0x42a1843708ea 0x2401188ee804f 0xa607480268047 0xaa2004c0091145) (w 0xcb4007809b06ea 0xeec00580c706fe 0x3a400d8543078a 0x2600488610002)) (q (w 0x228c14b818b003d 0x4c01483430012 0x17c10d4007800e 0x2610c803707da) (w 0x2d042e880990421 0xa6c49281530082 0x132c22580c08017 0x52007c2e701ee)))) (q (q (q (w 0x6c2a183c50776 0x2400040138002 0x1e00388ba8013 0x56003803500ad) (w 0x400980210a85 0xbb2009c81f004e 0xc442a181cb003a 0x3200dc0010196)) (q (w 0xa8c19a87ad1592 0x22e44508cad14be 0x3645188611152 0x22c422483510405) (w 0x2bac00680af08e6 0x4c00d80cb09de 0x360008007002a 0x86c16e82db074d))) (q (q (w 0x297a00ec2190012 0x218445488b906b6 0x3400e801b1146 0x13c00380150026) (w 0x15040004007800e 0x4e1b18000801b 0x200ac5430001 0x330c000401b8b56)) (q (w 0x7e4888000803b 0x1a000c0ad0001 0xc0c12640219776 0x12013c2d705d2) (w 0x4c0064005818e 0x42006c01d081a 0x9c0118cad0e7e 0x11c4157801c8023))))) (q (q (q (w 0x33402d841b1346 0x35d2007c2d7001e 0x400c4005800a 0x4e17382b68003) (w 0x27fa006c4770019 0x326c12b4023819a 0x91412382a706ce 0x74257830b036a)) (q (w 0x7dc0eb8013002e 0x1b7c0da401785ae 0x4400b82af047e 0x4c0fb800d0012) (w 0x26ac002800305ae 0x64d580008007 0x1b940058023001d 0x1ed43d986fd0dce))) (q (q (w 0x20dc52f81250f6e 0x25cc43e8925005e 0x2400987090002 0xc4d588f105ae) (w 0x72000c0070042 0x6400a801b004a 0xf80010a56 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3926,(R u1 Z3 1),(R u1 Z3 1)⟩,Z970,(R u37 Z1911 37),(R Z2906 u116 116)⟩,⟨⟨(R u7 Z335 7),(R Z4000 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1169 71),(R Z2222 u123 123),Z3318⟩,⟨⟨Z588,Z4089,Z588,Z588⟩,(R u90 Z1421 90),Z2420,Z3524⟩,⟨Z761,(R Z1627 u28 28),Z2755,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1020 u82 82) u116 116),(R u37 (R u7 Z1971 7) 37),(R u121 Z3143 121)⟩,⟨⟨Z387,(R Z4034 u27 27),Z387,Z387⟩,Z1199,(R u101 Z2320 101),Z3353⟩,⟨⟨Z629,(R (R Z4109 u51 51) u100 100),Z629,Z629⟩,(R (R Z1472 u25 25) u61 61),Z2480,Z3616⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2777,Z3829⟩⟩,⟨⟨⟨Z161,Z3964,Z161,Z161⟩,Z1067,Z2053,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,Z1223,Z2347,Z3427⟩,⟨⟨Z678,(R Z4132 u43 43),Z678,Z678⟩,Z1516,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3661⟩,⟨Z807,Z1765,Z2798,Z3875⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3982 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1126 u94 94),(R (R Z2143 u44 44) u58 58),Z3292⟩,⟨⟨Z538,Z4068,Z538,Z538⟩,(R u121 Z1276 121),Z2371,Z3477⟩,⟨⟨(R u7 Z716 7),Z4151,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1589,Z2666,Z3743⟩,⟨Z880,(R u37 Z1883 37),Z2843,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3931,(R u1 Z10 1),(R u1 Z10 1)⟩,Z986,(R u101 Z1932 101),(R Z2910 u116 116)⟩,⟨⟨(R u7 Z342 7),Z4004,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2262,Z3324⟩,⟨⟨Z596,(R Z4094 u51 51),Z596,Z596⟩,Z1426,Z2435,Z3545⟩,⟨Z769,(R (R Z1632 u28 28) u64 64),Z2762,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u101 (R u71 Z1997 71) 101),Z3158⟩,⟨⟨(R u65 Z415 65),(R (R Z4038 u27 27) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1205,Z2330,Z3375⟩,⟨⟨Z641,Z4114,Z641,Z641⟩,(R Z1495 u94 94),Z2485,Z3620⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),Z2783,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z3968 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R Z1075 u69 69),(R u121 Z2093 121),Z3241⟩,⟨⟨(R u90 Z478 90),Z4055,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1227,Z2354,Z3433⟩,⟨⟨Z689,Z4136,Z689,Z689⟩,Z1555,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3668⟩,⟨Z811,Z1830,Z2802,Z3879⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3986,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1137 7),Z2161,Z3299⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2375,Z3488⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1594,(R u37 Z2703 37),Z3754⟩,⟨(R (R Z942 u27 27) u51 51),(R u101 Z1891 101),Z2859,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3937 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z364 71),Z4008,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1187,(R u37 Z2285 37),Z3328⟩,⟨⟨Z602,Z4100,Z602,Z602⟩,(R u90 Z1434 90),(R Z2459 u64 64),Z3604⟩,⟨Z773,Z1651,Z2767,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2025,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4042 u27 27) u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1212,Z2339,Z3385⟩,⟨⟨(R Z651 u69 69),Z4120,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1502,Z2553,Z3641⟩,⟨Z799,Z1729,Z2790,Z3861⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3972 u43 43),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1089,(R u121 Z2106 121),Z3252⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,Z1231,Z2361,Z3443⟩,⟨⟨(R Z701 u94 94),(R Z4141 u43 43),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1580,(R u60 Z2658 60),Z3691⟩,⟨(R (R Z833 u25 25) u49 49),(R Z1842 u44 44),Z2806,Z3897⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3990,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R Z2168 u122 122),Z3306⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4077,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2380,Z3501⟩,⟨⟨(R u71 Z740 71),(R (R Z4161 u51 51) u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1600,(R u101 Z2729 101),Z3760⟩,⟨Z948,(R u101 Z1901 101),(R Z2880 u64 64),(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3941,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1004,(R u101 Z1940 101),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z368 71),(R Z4012 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,(R u101 Z2310 101),Z3337⟩,⟨⟨(R Z621 u5 5),(R Z4105 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1450,Z2465,Z3611⟩,⟨Z777,(R Z1656 u94 94),Z2771,Z3824⟩⟩,⟨⟨⟨Z141,(R Z3959 u63 63),Z141,Z141⟩,Z1054,Z2034,Z3187⟩,⟨⟨Z444,(R Z4046 u27 27),Z444,Z444⟩,Z1219,Z2343,Z3403⟩,⟨⟨Z673,Z4128,Z673,Z673⟩,Z1509,(R (R Z2565 u49 49) u58 58),Z3653⟩,⟨Z803,Z1737,Z2794,Z3866⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3976,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1100,Z2135,(R Z3259 u123 123)⟩,⟨⟨Z525,(R Z4064 u63 63),Z525,Z525⟩,(R u121 (R u90 Z1268 90) 121),Z2367,Z3458⟩,⟨⟨Z705,(R (R Z4146 u43 43) u63 63),Z705,Z705⟩,Z1584,(R u60 Z2662 60),Z3713⟩,⟨Z865,(R u37 Z1875 37),Z2833,Z3901⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3994 u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),Z2211,(R Z3313 u124 124)⟩,⟨⟨Z573,Z4085,Z573,Z573⟩,(R Z1390 u123 123),(R (R Z2408 u43 43) u63 63),Z3510⟩,⟨(R u71 Z748 71),Z1608,(R u101 Z2742 101),Z3776⟩,⟨Z961,(R u37 Z1907 37),(R Z2885 u64 64),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,Z976,(R u37 Z1912 37),(R Z2907 u116 116)⟩,⟨⟨(R u7 Z339 7),Z4001,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2250,Z3319⟩,⟨⟨Z591,Z4090,Z591,Z591⟩,(R u90 Z1422 90),Z2427,Z3528⟩,⟨Z764,(R (R Z1628 u28 28) u64 64),Z2757,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1021 u116 116),(R u37 (R u7 Z1973 7) 37),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z392 1),(R Z4035 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1200,(R u101 Z2322 101),Z3359⟩,⟨⟨Z631,(R Z4110 u100 100),Z631,Z631⟩,(R (R Z1473 u25 25) u61 61),Z2482,Z3617⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2778,Z3830⟩⟩,⟨⟨⟨Z163,Z3965,Z163,Z163⟩,(R Z1070 u69 69),Z2057,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u90 Z469 90),Z4052,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1224,Z2348,Z3428⟩,⟨⟨Z679,Z4133,Z679,Z679⟩,Z1520,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3663⟩,⟨Z808,(R (R Z1791 u43 43) u51 51),Z2799,Z3876⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3983,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1127 u82 82) u94 94),Z2150,Z3293⟩,⟨⟨Z540,Z4069,Z540,Z540⟩,(R u121 Z1277 121),Z2372,Z3479⟩,⟨⟨(R u7 Z719 7),(R Z4152 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1590,(R u60 Z2667 60),Z3746⟩,⟨(R Z889 u26 26),(R u37 Z1885 37),Z2850,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3932,(R u1 Z16 1),(R u1 Z16 1)⟩,Z989,(R u101 Z1933 101),(R Z2911 u116 116)⟩,⟨⟨(R u7 Z343 7),(R Z4005 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R (R Z2273 u100 100) u124 124),Z3325⟩,⟨⟨Z597,Z4095,Z597,Z597⟩,Z1428,Z2450,Z3550⟩,⟨Z770,Z1639,Z2764,Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,(R u101 (R u71 Z1999 71) 101),Z3178⟩,⟨⟨(R u65 Z418 65),(R Z4039 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1206,Z2332,Z3380⟩,⟨⟨Z644,Z4115,Z644,Z644⟩,(R Z1496 u94 94),Z2486,Z3632⟩,⟨Z795,Z1712,Z2784,Z3858⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3969,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1076,(R u121 Z2096 121),Z3246⟩,⟨⟨(R u90 Z482 90),Z4056,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1228,Z2356,Z3434⟩,⟨⟨Z691,Z4138,Z691,Z691⟩,Z1556,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3670⟩,⟨(R u1 Z814 1),Z1831,Z2803,Z3881⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3987 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),(R Z2164 u122 122),Z3300⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2376,Z3491⟩,⟨⟨(R u71 Z733 71),(R Z4157 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,(R u37 Z2710 37),Z3756⟩,⟨(R (R Z943 u27 27) u51 51),(R u101 Z1892 101),Z2872,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3938 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),(R u101 Z1937 101),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),(R Z4009 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,(R u37 Z2291 37),Z3331⟩,⟨⟨Z605,(R Z4101 u63 63),Z605,Z605⟩,Z1437,(R (R Z2460 u44 44) u64 64),Z3608⟩,⟨Z774,(R Z1653 u94 94),Z2768,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3955 u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1050,Z2028,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z436,(R Z4043 u27 27),Z436,Z436⟩,Z1213,Z2340,Z3386⟩,⟨⟨Z652,(R Z4123 u51 51),Z652,Z652⟩,Z1503,Z2560,Z3644⟩,⟨Z800,Z1732,Z2791,Z3862⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,Z1094,(R u121 Z2109 121),Z3253⟩,⟨⟨Z494,(R Z4060 u51 51),Z494,Z494⟩,Z1233,Z2362,Z3452⟩,⟨⟨(R Z702 u94 94),(R (R Z4142 u43 43) u51 51),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1581,Z2659,Z3708⟩,⟨(R u65 Z849 65),(R Z1843 u44 44),Z2810,Z3898⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3991 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),Z2198,Z3310⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4078 u63 63),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1372,Z2381,Z3505⟩,⟨⟨(R u71 Z742 71),Z4163,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1604,(R u101 Z2734 101),Z3762⟩,⟨Z952,(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3943 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1017 u82 82),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z369 71),Z4013,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,(R u101 Z2311 101),Z3339⟩,⟨⟨(R Z625 u5 5),(R (R Z4106 u43 43) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1455,Z2466,Z3612⟩,⟨Z778,Z1657,Z2772,Z3825⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,Z1056,Z2035,Z3198⟩,⟨⟨Z447,(R Z4048 u27 27),Z447,Z447⟩,Z1220,Z2344,Z3422⟩,⟨⟨Z674,Z4129,Z674,Z674⟩,Z1510,(R Z2567 u58 58),Z3654⟩,⟨Z804,Z1755,Z2795,Z3868⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3978,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1102,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3260 u123 123)⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,(R u121 (R u90 Z1270 90) 121),Z2368,Z3469⟩,⟨⟨(R u7 Z707 7),Z4147,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1585,Z2663,Z3715⟩,⟨Z868,(R u37 Z1876 37),Z2834,Z3902⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3995,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1163 71),(R Z2217 u123 123),(R Z3315 u124 124)⟩,⟨⟨Z574,Z4086,Z574,Z574⟩,(R Z1391 u123 123),Z2411,Z3512⟩,⟨(R u71 Z749 71),Z1609,(R Z2748 u113 113),Z3778⟩,⟨Z964,(R u37 Z1908 37),Z2894,(R Z3923 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3928,(R u1 Z7 1),(R u1 Z7 1)⟩,Z980,(R u37 Z1913 37),(R Z2908 u116 116)⟩,⟨⟨(R u7 Z340 7),Z4002,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),Z2253,Z3321⟩,⟨⟨Z593,Z4091,Z593,Z593⟩,(R u90 Z1423 90),Z2430,Z3531⟩,⟨Z765,(R (R Z1629 u28 28) u64 64),Z2758,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3948 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1022 u82 82) u116 116),(R u37 (R u7 Z1974 7) 37),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z398 1),(R Z4036 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1201,Z2325,Z3372⟩,⟨⟨Z632,(R Z4112 u100 100),Z632,Z632⟩,Z1487,Z2483,Z3618⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2780,Z3831⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,(R Z1072 u69 69),(R Z2059 u100 100),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u90 Z472 90),(R Z4053 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1225,Z2351,Z3430⟩,⟨⟨Z683,Z4134,Z683,Z683⟩,(R Z1526 u26 26),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3665⟩,⟨Z809,(R Z1813 u100 100),Z2800,Z3877⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3984,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1128 u82 82) u94 94),Z2152,Z3294⟩,⟨⟨Z541,Z4070,Z541,Z541⟩,(R u121 Z1279 121),Z2373,Z3481⟩,⟨⟨(R u7 Z722 7),(R Z4153 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1591,(R Z2670 u51 51),Z3750⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),Z2855,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z992 u28 28),(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z344 7),Z4006,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1183,Z2276,Z3326⟩,⟨⟨Z598,Z4096,Z598,Z598⟩,(R u90 Z1431 90),(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨Z771,Z1641,Z2765,Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3952 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4040 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1209,Z2333,Z3382⟩,⟨⟨(R Z646 u69 69),(R Z4116 u43 43),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1497 u94 94),Z2487,Z3633⟩,⟨Z797,Z1726,Z2786,Z3859⟩⟩,⟨⟨⟨Z247,Z3970,Z247,Z247⟩,Z1079,(R u121 Z2100 121),Z3247⟩,⟨⟨(R u90 Z485 90),(R Z4057 u43 43),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1229,Z2358,Z3437⟩,⟨⟨Z696,(R Z4139 u63 63),Z696,Z696⟩,(R (R Z1578 u27 27) u63 63),(R (R Z2643 u113 113) u116 116),Z3689⟩,⟨(R u1 Z817 1),Z1834,Z2804,Z3895⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3988,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),(R Z2166 u122 122),Z3304⟩,⟨⟨Z551,(R Z4074 u51 51),Z551,Z551⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2377,Z3495⟩,⟨⟨(R u71 Z736 71),(R Z4158 u51 51),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1597,(R u37 Z2716 37),Z3757⟩,⟨Z945,(R u101 Z1898 101),Z2875,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u101 Z1938 101),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4010,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,(R (R Z2299 u41 41) u61 61),Z3333⟩,⟨⟨Z609,(R Z4102 u63 63),Z609,Z609⟩,(R Z1445 u124 124),(R (R Z2461 u44 44) u64 64),Z3609⟩,⟨Z775,(R Z1654 u94 94),Z2769,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,Z2031,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z440,(R Z4044 u27 27),Z440,Z440⟩,Z1215,Z2341,Z3388⟩,⟨⟨Z664,Z4124,Z664,Z664⟩,Z1504,(R (R Z2562 u49 49) u58 58),Z3645⟩,⟨Z801,Z1734,Z2792,Z3863⟩⟩,⟨⟨⟨Z288,Z3974,Z288,Z288⟩,Z1097,Z2112,Z3257⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4061,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,Z1234,Z2365,Z3454⟩,⟨⟨(R Z703 u94 94),(R Z4143 u43 43),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1582,Z2660,Z3710⟩,⟨(R u65 Z851 65),(R Z1844 u44 44),(R (R Z2831 u51 51) u63 63),Z3899⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3992,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),Z2205,(R Z3311 u124 124)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4080 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1379,Z2382,Z3506⟩,⟨⟨(R u71 Z745 71),(R Z4164 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,(R u101 Z2736 101),Z3763⟩,⟨Z954,Z1905,(R Z2883 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1018 u82 82) u116 116),Z1957,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z370 71),Z4015,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,(R u101 Z2313 101),Z3351⟩,⟨⟨Z626,(R Z4107 u100 100),Z626,Z626⟩,(R (R Z1469 u25 25) u61 61),Z2471,Z3613⟩,⟨Z780,(R Z1658 u94 94),Z2773,Z3827⟩⟩,⟨⟨⟨Z158,Z3961,Z158,Z158⟩,Z1058,Z2051,(R Z3205 u122 122)⟩,⟨⟨Z451,(R (R Z4049 u27 27) u63 63),Z451,Z451⟩,Z1221,Z2345,Z3424⟩,⟨⟨Z675,(R Z4130 u63 63),Z675,Z675⟩,Z1514,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3656⟩,⟨Z805,(R (R Z1760 u66 66) u100 100),Z2796,Z3873⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3979 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1123 u82 82) u94 94),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3262 u123 123)⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,(R u121 (R u90 Z1271 90) 121),Z2369,Z3470⟩,⟨⟨(R u7 Z710 7),(R Z4148 u51 51),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1586,(R u60 Z2664 60),Z3735⟩,⟨Z876,(R u37 Z1879 37),Z2837,(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3997,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),(R Z2219 u123 123),(R Z3316 u124 124)⟩,⟨⟨Z578,(R Z4087 u43 43),Z578,Z578⟩,(R Z1392 u123 123),Z2414,Z3515⟩,⟨(R u71 Z751 71),Z1614,Z2753,Z3780⟩,⟨Z966,(R u37 Z1909 37),Z2895,(R Z3924 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3930 u51 51),(R u1 Z9 1),(R u1 Z9 1)⟩,Z982,(R u37 Z1915 37),Z2909⟩,⟨⟨(R u7 Z341 7),Z4003,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2256,Z3322⟩,⟨⟨Z595,Z4092,Z595,Z595⟩,Z1425,Z2434,Z3534⟩,⟨Z768,(R (R Z1631 u28 28) u64 64),Z2760,Z3801⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,Z1023,(R u101 (R u71 Z1988 71) 101),(R u121 Z3150 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4037 u27 27),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1202,Z2329,Z3373⟩,⟨⟨Z635,(R (R Z4113 u63 63) u100 100),Z635,Z635⟩,(R Z1494 u94 94),Z2484,Z3619⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2781,Z3832⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,(R Z1073 u69 69),(R Z2060 u100 100),Z3239⟩,⟨⟨(R u90 Z476 90),Z4054,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1226,Z2353,Z3432⟩,⟨⟨Z685,(R Z4135 u51 51),Z685,Z685⟩,Z1553,Z2639,Z3666⟩,⟨Z810,(R Z1814 u100 100),Z2801,Z3878⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3985,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,Z2158,Z3298⟩,⟨⟨Z544,(R Z4071 u43 43),Z544,Z544⟩,(R u121 Z1280 121),Z2374,Z3485⟩,⟨⟨(R u7 Z723 7),Z4154,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1592,Z2700,Z3752⟩,⟨Z918,(R u101 Z1890 101),Z2856,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R u101 Z1935 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z362 71),Z4007,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1184,(R u37 Z2278 37),Z3327⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,(R u90 Z1432 90),(R (R Z2458 u44 44) u64 64),Z3598⟩,⟨Z772,Z1642,Z2766,Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4041 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,Z2335,Z3384⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1498 u94 94),Z2541,Z3635⟩,⟨Z798,Z1727,Z2788,Z3860⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3971,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1083,(R u121 Z2102 121),Z3251⟩,⟨⟨(R Z488 u66 66),Z4058,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1230,Z2359,Z3439⟩,⟨⟨(R Z699 u94 94),(R Z4140 u43 43),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1579 u27 27) u63 63),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3690⟩,⟨(R u1 Z823 1),(R Z1839 u44 44),Z2805,Z3896⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3989,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1145 7),(R Z2167 u122 122),Z3305⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2378,Z3496⟩,⟨⟨(R u71 Z739 71),(R Z4160 u51 51),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1598,(R (R Z2722 u49 49) u61 61),Z3759⟩,⟨Z947,(R u101 Z1899 101),Z2878,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R u101 Z1939 101),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z367 71),Z4011,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1193,(R u101 Z2304 101),Z3335⟩,⟨⟨Z618,(R Z4103 u100 100),Z618,Z618⟩,Z1447,Z2463,Z3610⟩,⟨Z776,(R Z1655 u94 94),Z2770,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1053,Z2033,Z3186⟩,⟨⟨Z441,(R (R Z4045 u27 27) u51 51),Z441,Z441⟩,Z1217,Z2342,Z3390⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1508,(R (R Z2563 u49 49) u58 58),Z3651⟩,⟨Z802,Z1735,Z2793,Z3864⟩⟩,⟨⟨⟨Z293,(R Z3975 u51 51),Z293,Z293⟩,Z1098,Z2117,(R Z3258 u123 123)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4063,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u121 (R u90 Z1265 90) 121),Z2366,Z3456⟩,⟨⟨(R Z704 u94 94),(R Z4145 u43 43),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1583,(R u60 Z2661 60),Z3712⟩,⟨(R (R Z859 u82 82) u113 113),(R u37 Z1873 37),(R (R Z2832 u51 51) u63 63),Z3900⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3993,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1158 71),Z2209,(R Z3312 u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4083,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1389 u123 123),Z2386,Z3509⟩,⟨⟨(R u71 Z746 71),(R Z4167 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,(R u101 Z2740 101),Z3775⟩,⟨Z958,(R u37 Z1906 37),(R Z2884 u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1019 u82 82) u116 116),(R u37 (R u7 Z1962 7) 37),(R u121 Z3142 121)⟩,⟨⟨Z386,(R Z4016 u63 63),Z386,Z386⟩,Z1197,(R u101 Z2317 101),Z3352⟩,⟨⟨Z628,(R Z4108 u100 100),Z628,Z628⟩,(R (R Z1470 u25 25) u61 61),Z2476,Z3615⟩,⟨Z782,Z1659,Z2776,Z3828⟩⟩,⟨⟨⟨Z159,(R Z3963 u27 27),Z159,Z159⟩,Z1060,Z2052,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z453,Z4050,Z453,Z453⟩,Z1222,Z2346,Z3425⟩,⟨⟨Z676,(R Z4131 u63 63),Z676,Z676⟩,Z1515,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3658⟩,⟨Z806,(R (R Z1761 u66 66) u100 100),Z2797,Z3874⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3980,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1124 u82 82) u94 94),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3263 u123 123)⟩,⟨⟨Z535,(R Z4067 u100 100),Z535,Z535⟩,(R u121 Z1274 121),Z2370,Z3475⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1588,(R u60 Z2665 60),Z3742⟩,⟨Z877,(R u37 Z1880 37),Z2841,(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z334,(R Z3998 u63 63),Z334,Z334⟩,(R u71 Z1167 71),(R Z2221 u123 123),Z3317⟩,⟨⟨Z581,(R Z4088 u43 43),Z581,Z581⟩,(R Z1393 u123 123),Z2418,Z3521⟩,⟨Z758,Z1620,Z2754,Z3782⟩,⟨Z968,(R u37 Z1910 37),Z2901,Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
