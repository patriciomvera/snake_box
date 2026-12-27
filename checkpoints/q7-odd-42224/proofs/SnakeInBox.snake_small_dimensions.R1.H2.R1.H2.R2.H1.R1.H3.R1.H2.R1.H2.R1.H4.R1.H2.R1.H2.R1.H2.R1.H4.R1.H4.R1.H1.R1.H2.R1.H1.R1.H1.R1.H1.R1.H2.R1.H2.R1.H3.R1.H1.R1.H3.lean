import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880531165192) (lf 12618104419007622332438) (lf 140204511707326)) (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 140202833862815) (lf 3391797)) (node (lf 3825475609) (lf 68723570860077) (lf 7315742763) (lf 3424615)) (node (lf 123705863954585) (lf 180325276237892) (lf 811059) (lf 15435874311))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 6376104027) (lf 3416479)) (node (node (lf 188435) (lf 138553498501216) (lf 188435) (lf 188435)) (lf 12550824083) (lf 123710025179297) (lf 3309887)) (node (lf 102815008792731) (lf 11732696719070564040734) (lf 7315693645) (lf 3359091)) (node (lf 6644129827) (lf 1925339) (lf 13798732086115580952630) (lf 10201194520))) (node (node (node (lf 73733) (lf 1695936) (lf 73733) (lf 73733)) (lf 1062944631225090188) (lf 6510321741) (lf 3211543)) (node (lf 237593) (lf 93696104730989123407855654) (lf 15772475619) (lf 3260747)) (node (lf 120957017759884) (lf 140200551833759) (lf 1957999) (lf 3359103)) (node (lf 3557072901) (lf 647239) (lf 16980599003) (lf 13892812828))) (node (node (node (lf 112711552966797) (lf 15301640259) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 1008927827197264028) (lf 3391779)) (node (lf 84022336846697872777953286) (lf 94905178124558541550665754) (lf 13208400242012121219142) (lf 3277151)) (node (lf 14966579355) (lf 1728707) (lf 8657936465) (lf 12214919222)) (node (lf 3691307043) (lf 1728595) (lf 14020102025498287898684) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 999917878962176150) (lf 70927023841377)) (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 3959873587) (lf 9371954918371161129118) (lf 3359031)) (node (lf 119307280507017) (lf 68723570810909) (lf 15906726115) (lf 3391851)) (node (lf 123705863938201) (lf 647245) (lf 2056403) (lf 16912449543))) (node (node (node (lf 882795696314450053) (lf 12482895930) (lf 882795696314450053) (lf 882795696314450053)) (lf 59926403915789) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 12013723795) (lf 138553766936676) (lf 12013723795) (lf 12013723795)) (lf 4094074931) (lf 1013431976714698912) (lf 3227975)) (node (lf 120409073868947) (lf 140200686117051) (lf 7315497005) (lf 3252619)) (node (lf 12013838499) (lf 6241787981) (lf 2056315) (lf 125354526933016))) (node (node (node (lf 204809) (lf 15436611686) (lf 204809) (lf 204809)) (lf 4228259887) (lf 68725987057693) (lf 3408153)) (node (lf 3557007365) (lf 93696104730988573316399126) (lf 1876069) (lf 3424597)) (node (lf 6375612447) (lf 106115624206496) (lf 7449927727) (lf 3473791)) (node (lf 99517413499043) (lf 1695943) (lf 17114816699) (lf 126454307012636))) (node (node (node (lf 647215) (lf 2031683) (lf 647215) (lf 647215)) (lf 3288719405) (lf 1826911) (lf 3424553)) (node (lf 100615985504407) (lf 102816351084699) (lf 131407277777123) (lf 3440993)) (node (lf 8191210140627843104918) (lf 827461) (lf 1657385143260282928) (lf 1572999)) (node (lf 6912663591) (lf 6107619411) (lf 139105000063196) (lf 138550008840236)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 136904298930391) (lf 3195139)) (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 12282405043) (lf 53332689952801) (lf 3506487)) (node (lf 118757524684936) (lf 34638576148527) (lf 9224444023324234498218) (lf 3285391)) (node (lf 123705863905425) (lf 1695949) (lf 1728691) (lf 85772107743256))) (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 14832853147) (lf 3162383)) (node (node (lf 945853788618670227) (lf 139653412798566) (lf 945853788618670227) (lf 945853788618670227)) (lf 11363464596172608782372) (lf 6913040483) (lf 3408201)) (node (lf 2214830107) (lf 140200686117039) (lf 139104127639781) (lf 3219847)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 8389615675) (lf 139648178307096))) (node (node (node (lf 42334217805837) (lf 647235) (lf 42334217805837) (lf 42334217805837)) (lf 91277957943850287122169894) (lf 139103322218715) (lf 3522841)) (node (lf 1237015) (lf 100617260679318) (lf 1603340847750348836) (lf 3359063)) (node (lf 6375596055) (lf 106115624206496) (lf 110621361574202983892762670) (lf 10201653272)) (node (lf 125906229502117) (lf 6510223437) (lf 70926889607261) (lf 98967589650476))) (node (node (node (lf 1433745) (lf 17046683715) (lf 1433745) (lf 1433745)) (lf 401453) (lf 53332690001951) (lf 3309867)) (node (lf 6715326495144419672198) (lf 1126004372998078618) (lf 1071984270166999206) (lf 3375461)) (node (lf 53328528777241) (lf 112163408068740) (lf 1007735) (lf 1105999)) (node (lf 127005338427555) (lf 981902380672499858) (lf 69826438225983) (lf 12886376500)))) (node (node (node (node (lf 872488965) (lf 125356540198966) (lf 872488965) (lf 872488965)) (lf 129205167038635) (lf 123159866687640) (lf 3285391)) (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 12987084341976450596896) (lf 3440955)) (node (lf 32437673631771) (lf 69823216705567) (lf 7315742765) (lf 3457393)) (node (lf 1335331) (lf 1794255) (lf 8523800631) (lf 102264782405656))) (node (node (node (lf 1368199) (lf 139650460008506) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 1810525) (lf 3293455)) (node (lf 237587) (lf 1482916) (lf 6913024035) (lf 3539273)) (node (lf 121506840682651) (lf 140200551866551) (lf 139104127590573) (lf 3441021)) (node (lf 6778298403) (lf 15906480269) (lf 8255266875) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 123709890863261) (lf 3326235)) (node (lf 47830836387863) (lf 3825655833) (lf 1062977070778040484) (lf 3490135)) (node (lf 12819112095) (lf 680003) (lf 1076488969238724782) (lf 11543830572)) (node (lf 1026919682631049378) (lf 6510223377) (lf 14020102025499227553852) (lf 11543273516))) (node (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3457325)) (node (lf 2214797335) (lf 33539064504365) (lf 136904835916005) (lf 3506533)) (node (lf 10625756950164884652048) (lf 98531217821735768159698950) (lf 1007715) (lf 15033171975)) (node (lf 1035923583015338118) (lf 186923151409220) (lf 115457138711704186097745982) (lf 13893009460))))) (node (node (node (node (node (lf 1106053) (lf 16644472884) (lf 1106053) (lf 1106053)) (lf 1333096278577676296) (lf 12618104422856248573974) (lf 140204511576254)) (node (node (lf 1140957193) (lf 2031695) (lf 1140957193) (lf 1140957193)) (lf 3959857203) (lf 140202699612375) (lf 3424565)) (node (lf 3825410057) (lf 68723570860061) (lf 7449960491) (lf 3457383)) (node (lf 123708011454623) (lf 180324605132808) (lf 679987) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 12886425658) (lf 11074084997) (lf 11074084997)) (lf 59926672416811) (lf 6241869851) (lf 3449251)) (node (node (lf 221203) (lf 139653010145376) (lf 221203) (lf 221203)) (lf 6863008549520194945170) (lf 123709890961569) (lf 3350935)) (node (lf 102814874558611) (lf 106115691405495) (lf 7315693613) (lf 3391859)) (node (lf 87650737709102135901454371) (lf 1053962173398220994) (lf 16712007896) (lf 13892780056))) (node (node (node (lf 1677860873) (lf 14362869846) (lf 1677860873) (lf 1677860873)) (lf 1062946280693858444) (lf 8389402717) (lf 3227927)) (node (lf 3556974597) (lf 93696104730989123407855638) (lf 15504007331) (lf 3342667)) (node (lf 1302559) (lf 9371810785588483047582) (lf 7449960551) (lf 3383707)) (node (lf 6778429477) (lf 778319) (lf 16980598971) (lf 117658213859356))) (node (node (node (lf 139271) (lf 15302418532) (lf 139271) (lf 139271)) (lf 16040583343) (lf 1135030266232520860) (lf 3227943)) (node (lf 84023517438318590189256710) (lf 94905178115550791936065562) (lf 13208400242012121219110) (lf 3318163)) (node (lf 12819095703) (lf 1859779) (lf 8657707057) (lf 12482723847)) (node (lf 6912532515) (lf 712787) (lf 139105000063196) (lf 125355869110316)))) (node (node (node (node (lf 1204359) (lf 12886392886) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 972895731106496662) (lf 8658083937)) (node (node (lf 5436088337) (lf 17046683727) (lf 5436088337) (lf 5436088337)) (lf 3691405347) (lf 9371950412022486253726) (lf 3408183)) (node (lf 87971199107208) (lf 68723570745373) (lf 15906726059) (lf 3441003)) (node (lf 106113677893777) (lf 745551) (lf 2056371) (lf 16912539772))) (node (node (node (lf 1105927) (lf 13893058618) (lf 1105927) (lf 1105927)) (lf 90673421238059478307651620) (lf 14967087323) (lf 3383707)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 1013431976446263456) (lf 3260743)) (node (lf 981871590655615122) (lf 106115691372719) (lf 68726792429645) (lf 3277175)) (node (lf 15235063971) (lf 5167947789) (lf 8523849851) (lf 126454038577176))) (node (node (node (lf 84122371432581) (lf 2031808) (lf 84122371432581) (lf 84122371432581)) (lf 4228243499) (lf 8389369933) (lf 3424537)) (node (lf 237573) (lf 105015642841239) (lf 1603340847750594628) (lf 3473749)) (node (lf 2080595991) (lf 12953567408) (lf 8523735087) (lf 3506559)) (node (lf 125905692565667) (lf 1827023) (lf 16846250171) (lf 16644276252))) (node (node (node (lf 9961593105864873607174) (lf 2031811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719405) (lf 53332690034775) (lf 3457321)) (node (lf 118208171548823) (lf 138001260044443) (lf 131407277777063) (lf 3473761)) (node (lf 1318945) (lf 565253) (lf 13577380159482921353264) (lf 1597575)) (node (lf 56628540137507) (lf 14698602707) (lf 16980476124) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 13893025846) (lf 1597603) (lf 1597603)) (lf 10994736881380318609451) (lf 123709622509721) (lf 3227907)) (node (node (lf 11879456909) (lf 126458199326806) (lf 11879456909) (lf 11879456909)) (lf 12550840499) (lf 12987084341976450695248) (lf 3522871)) (node (lf 972865490711134344) (lf 34638576148511) (lf 1941613) (lf 3375473)) (node (lf 123708011454617) (lf 1679555) (lf 137454121795762) (lf 94568200896536))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 14967070875) (lf 3211535)) (node (node (lf 1946361875) (lf 16913465468) (lf 1946361875) (lf 1946361875)) (lf 12148162724) (lf 7181475939) (lf 3424585)) (node (lf 6241361947) (lf 140200686117023) (lf 130307900350637) (lf 3375485)) (node (lf 1351717) (lf 15906480325) (lf 8523833451) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 1695811) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702695) (lf 123709890977949) (lf 3195163)) (node (lf 30238247673875) (lf 104465886920854) (lf 130307766132963) (lf 3408215)) (node (lf 6375858207) (lf 12953452704) (lf 140203773485287) (lf 10469212167)) (node (lf 125905692565637) (lf 663629) (lf 70926889492573) (lf 100067101294636))) (node (node (node (lf 1695889) (lf 17047249022) (lf 1695889) (lf 1695889)) (lf 3288702993) (lf 69825498701855) (lf 3326251)) (node (lf 7895918115861830975622) (lf 1126004372998013082) (lf 1044962122311188646) (lf 3391845)) (node (lf 53328528777233) (lf 125357547602052) (lf 974947) (lf 1695879)) (node (lf 127005875298467) (lf 761939) (lf 115457138711704186634747998) (lf 12080144436)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 129205167022243) (lf 136354006220952) (lf 3293443)) (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 12987084341976316379168) (lf 3277117)) (node (lf 32437539397651) (lf 69823216672815) (lf 68726792478821) (lf 3482023)) (node (lf 2617548835) (lf 1925327) (lf 7986798679) (lf 12886147096))) (node (node (node (lf 1630343) (lf 1572931) (lf 1630343) (lf 1630343)) (lf 792728653582860428) (lf 6510321755) (lf 3326223)) (node (lf 434195) (lf 1499191) (lf 15504023779) (lf 3162443)) (node (lf 87971467575436) (lf 140200551866543) (lf 130307497500845) (lf 3473789)) (node (lf 3557138469) (lf 8707854109071898083468) (lf 8255135803) (lf 12886179868))) (node (node (node (lf 112711552868493) (lf 14362894422) (lf 112711552868493) (lf 112711552868493)) (lf 12819226795) (lf 139103322218653) (lf 3178785)) (node (lf 47832447000599) (lf 3825639449) (lf 1044961022799544484) (lf 3539287)) (node (lf 14966595743) (lf 811075) (lf 1144045712696787118) (lf 12080021511)) (node (lf 1026915284114751620) (lf 663569) (lf 14020102025499227422780) (lf 13087637548))) (node (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 97318457409680) (lf 105785658228184424664121374) (lf 3522861)) (node (lf 1677910025) (lf 33539064504349) (lf 15638249700) (lf 3539301)) (node (lf 88521357631641) (lf 963883583311200390) (lf 1007699) (lf 15033491552)) (node (lf 3288653833) (lf 1761367) (lf 115457138711701987074490430) (lf 117659824472116))))) (node (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 1333096279248781320) (lf 122610110881943) (lf 140203706269886)) (node (node (lf 5435957261) (lf 2031823) (lf 5435957261) (lf 5435957261)) (lf 3557187619) (lf 140202699579551) (lf 3473717)) (node (lf 10330428900450345598984) (lf 33538661785629) (lf 109412288176133265261609002) (lf 3506535)) (node (lf 88521223381137) (lf 180325276237832) (lf 13651140118577370775602) (lf 2031623))) (node (node (node (lf 11074117765) (lf 12482797626) (lf 11074117765) (lf 11074117765)) (lf 59926403964965) (lf 6376087579) (lf 3482023)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 8302034753247350751392) (lf 3547567)) (node (lf 120409073885339) (lf 106115691405487) (lf 8389501005) (lf 3506547)) (node (lf 11208532131) (lf 1679437) (lf 2040040) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 15033958496) (lf 1677860873) (lf 1677860873)) (lf 1433647) (lf 6510321693) (lf 3277079)) (node (lf 204805) (lf 93696104703966975552176150) (lf 15772442787) (lf 3375445)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 8523735147) (lf 3408255)) (node (lf 6778298373) (lf 909391) (lf 17114816747) (lf 123155772080156))) (node (node (node (lf 647185) (lf 15435874371) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 1135028616763637916) (lf 3375401)) (node (lf 100615582834835) (lf 94905178124557991190806554) (lf 13208400238163494748198) (lf 3375457)) (node (lf 14966579351) (lf 1613893) (lf 1657395038999380048) (lf 12483354682)) (node (lf 3691372583) (lf 745555) (lf 16980590828) (lf 126455380754476)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 999917878962077846) (lf 8658067553)) (node (node (lf 5436219409) (lf 17047347326) (lf 5436219409) (lf 5436219409)) (lf 3691405331) (lf 1843297) (lf 3424567)) (node (lf 972865490711134344) (lf 11658617006051033448476) (lf 16040943843) (lf 3162479)) (node (lf 123708011454621) (lf 876623) (lf 1859795) (lf 17046683655))) (node (node (node (lf 73735) (lf 117660227125306) (lf 73735) (lf 73735)) (lf 90673421238059478307602444) (lf 14832853203) (lf 3178765)) (node (node (lf 12013756563) (lf 16644882534) (lf 12013756563) (lf 12013756563)) (lf 3825639461) (lf 1013430876934635680) (lf 3342663)) (node (lf 981886983952621714) (lf 106115691372703) (lf 68726792429613) (lf 3449251)) (node (lf 11476983971) (lf 14832771277) (lf 8389615723) (lf 16644243480))) (node (node (node (lf 79174032212100) (lf 16913006716) (lf 79174032212100) (lf 79174032212100)) (lf 7449468971) (lf 8389369885) (lf 3473689)) (node (lf 434205) (lf 104465887019174) (lf 1603340847750594596) (lf 3490133)) (node (lf 6375596059) (lf 12953567392) (lf 69826438324327) (lf 3539327)) (node (lf 125906229436579) (lf 1958095) (lf 16846119099) (lf 138548935098396))) (node (node (node (lf 1187975) (lf 16912449603) (lf 1187975) (lf 1187975)) (lf 401455) (lf 69825498701915) (lf 3506473)) (node (lf 118209782161559) (lf 855786745484361882) (lf 128108608413863) (lf 3490145)) (node (lf 53328528793629) (lf 6778560517) (lf 1657395038999150640) (lf 647175)) (node (lf 56628540203047) (lf 14430134419) (lf 2089087) (lf 100067638165556)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 136903762043033) (lf 3252619)) (node (node (lf 10805715081) (lf 16644751446) (lf 10805715081) (lf 10805715081)) (lf 12148170915) (lf 12986944728738600452128) (lf 3359035)) (node (lf 118757994471560) (lf 69823216705591) (lf 7315742821) (lf 3408241)) (node (lf 123708011454609) (lf 1794253) (lf 8523800679) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 16644522042) (lf 1122439) (lf 1122439)) (lf 97318390243469) (lf 14698569883) (lf 3244303)) (node (node (lf 204819) (lf 17047683198) (lf 204819) (lf 204819)) (lf 1482930) (lf 6778806307) (lf 3457353)) (node (lf 6241361933) (lf 105015911309487) (lf 139104127639725) (lf 3391869)) (node (lf 3020202019) (lf 15906611405) (lf 8523833435) (lf 98966515908636))) (node (node (node (lf 95117487743109) (lf 1597519) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 139103053766813) (lf 3244315)) (node (lf 47830433718291) (lf 855784546461073558) (lf 130307766132901) (lf 3424599)) (node (lf 10805829787) (lf 565315) (lf 140203773452463) (lf 10470088732)) (node (lf 125906229436549) (lf 6510223437) (lf 70926889361469) (lf 102266124582956))) (node (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 401425) (lf 69825364451415) (lf 3391789)) (node (lf 7896026205551422750854) (lf 1126002723126591642) (lf 1071984270166769830) (lf 3424613)) (node (lf 53328528744465) (lf 1630279) (lf 974931) (lf 14362001415)) (node (lf 127005875364007) (lf 680005) (lf 115457138711704186634747966) (lf 13087703092)))) (node (node (node (node (lf 303109) (lf 16644489270) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 136354476007576) (lf 3326211)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (lf 12282388627) (lf 123710025212121) (lf 3244351)) (node (lf 50031738724379) (lf 69823216672799) (lf 59930565189677) (lf 3506545)) (node (lf 2885984291) (lf 1794243) (lf 7986798647) (lf 10201096216))) (node (node (node (lf 1122313) (lf 1597632) (lf 1122313) (lf 1122313)) (lf 1062946280693907620) (lf 8389369947) (lf 3375377)) (node (lf 1946361861) (lf 34638441930775) (lf 15772459235) (lf 3195211)) (node (lf 990879889489084556) (lf 140200551866527) (lf 139104127393965) (lf 3506557)) (node (lf 3020201989) (lf 1695823) (lf 17114833147) (lf 10469531676))) (node (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (lf 16040452267) (lf 139103053652125) (lf 3277089)) (node (lf 47832446984211) (lf 1531963) (lf 1062975421309026468) (lf 3359067)) (node (lf 10671579287) (lf 1614019) (lf 8657952877) (lf 12080701492)) (node (lf 1026919682631049348) (lf 6510223377) (lf 114852675792889672121417788) (lf 13892943916))) (node (node (node (lf 1695919) (lf 15301640271) (lf 1695919) (lf 1695919)) (lf 105564995960976) (lf 140202833862875) (lf 3522863)) (node (lf 3825410071) (lf 68723570860085) (lf 16644907238) (lf 3359079)) (node (lf 106113677910173) (lf 1035941177349128326) (lf 1007667) (lf 15301640199)) (node (lf 3825524745) (lf 12618104422856248672326) (lf 115457101795695841518534718) (lf 123157382692916))))) (node (node (node (node (node (lf 1335429) (lf 139650057355316) (lf 1335429) (lf 1335429)) (lf 1333096279248764936) (lf 999917878962176198) (lf 8658083965)) (node (node (lf 2214731785) (lf 16912449615) (lf 2214731785) (lf 2214731785)) (lf 3557187603) (lf 8265145767599913156766) (lf 3522869)) (node (lf 119307817394327) (lf 68723570810925) (lf 16040960235) (lf 3539303)) (node (lf 106113677893785) (lf 180325276221448) (lf 2056419) (lf 2031751))) (node (node (node (lf 13221798021) (lf 13087752250) (lf 13221798021) (lf 13221798021)) (lf 59927477755949) (lf 6107586587) (lf 3514795)) (node (node (lf 10403111059) (lf 16644866148) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 1013431976714764448) (lf 3211591)) (node (lf 102815008776339) (lf 106115691405471) (lf 8389500973) (lf 3539315)) (node (lf 11476967587) (lf 5436448837) (lf 2040024) (lf 123155503644696))) (node (node (node (lf 139273) (lf 15302393956) (lf 139273) (lf 139273)) (lf 3288719403) (lf 68725987057741) (lf 3375385)) (node (lf 434201) (lf 93696104730989123407757334) (lf 8634112179769926238370) (lf 3391829)) (node (lf 4228128799) (lf 106115691323553) (lf 8523735143) (lf 3441023)) (node (lf 55528894341157) (lf 1712335) (lf 17114816731) (lf 125354795368476))) (node (node (node (lf 647199) (lf 15436636262) (lf 647199) (lf 647199)) (lf 1450033) (lf 1135030266232406172) (lf 3408169)) (node (lf 118207768879251) (lf 105015911211163) (lf 13208400242012120989734) (lf 3408225)) (node (lf 14966841503) (lf 630853) (lf 1657395038999380016) (lf 1572871)) (node (lf 6912598055) (lf 679955) (lf 16980590812) (lf 16644407340)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 999917328870719638) (lf 3187075)) (node (node (lf 82209907429036952849055752) (lf 123159664394326) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959840803) (lf 53332690051153) (lf 3473719)) (node (lf 118757994471574) (lf 1564735) (lf 16040943787) (lf 3244399)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 1859763) (lf 17046757502))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 16846135515) (lf 3244301)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 4094074917) (lf 1859683) (lf 3375433)) (node (lf 1286173) (lf 140200686117047) (lf 59930162339885) (lf 3187075)) (node (lf 12013854883) (lf 15906513101) (lf 8389615707) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 17047224446) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 68725718491165) (lf 3490073)) (node (lf 434181) (lf 104465887019158) (lf 1603336999258325028) (lf 3539285)) (node (lf 4228112407) (lf 106115624206496) (lf 69826438291503) (lf 10200743943)) (node (lf 99517413499013) (lf 1712209) (lf 2072701) (lf 139648446742556))) (node (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (lf 3288702993) (lf 69825498701911) (lf 3522857)) (node (lf 118209782210711) (lf 1126004372998078634) (lf 1071984270166999238) (lf 3514795)) (node (lf 53328528793625) (lf 125358017388738) (lf 1657395038864932912) (lf 1695751)) (node (lf 88859811120685952352403462) (lf 14698569875) (lf 70927023726655) (lf 102266661453876)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 136904298930329) (lf 3260675)) (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 12987084341976450695200) (lf 3391803)) (node (lf 1269787) (lf 69823216705583) (lf 8389501035) (lf 3441009)) (node (lf 8264866511433774596240) (lf 1925325) (lf 8523800663) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 138550948364346) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 9224371956933029675162) (lf 3260687)) (node (node (lf 3557007379) (lf 139654889193596) (lf 3557007379) (lf 3557007379)) (lf 12148162724) (lf 7181492323) (lf 3490121)) (node (lf 88521223397517) (lf 105015911309471) (lf 139104127590605) (lf 3416479)) (node (lf 3557072931) (lf 14832738445) (lf 8523833403) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 1695939) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 139103322218701) (lf 3277083)) (node (lf 30238650343447) (lf 3825655861) (lf 1062977070778040516) (lf 3473751)) (node (lf 10805829783) (lf 581699) (lf 1144045712696983758) (lf 11543085063)) (node (lf 810742502000967812) (lf 794705) (lf 14020102025499227553884) (lf 12886310956))) (node (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 69825364418591) (lf 3440941)) (node (lf 1253401) (lf 9224227823600260169882) (lf 1071983720075411622) (lf 3457381)) (node (lf 10625473221738958618640) (lf 6912925767) (lf 974899) (lf 14362402902)) (node (lf 819750800901554310) (lf 761925) (lf 115457138711704186634616894) (lf 12080242740)))) (node (node (node (node (lf 565253) (lf 138550679928886) (lf 565253) (lf 565253)) (lf 1053944579064422562) (lf 1794139) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 16644833376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 123710025212065) (lf 3277119)) (node (lf 10404368998033204142098) (lf 11732696719070832476190) (lf 8389501029) (lf 3539313)) (node (lf 6644097059) (lf 1925315) (lf 7986667575) (lf 13087473688))) (node (node (node (lf 1677795333) (lf 1572943) (lf 1677795333) (lf 1677795333)) (lf 1062946280693907596) (lf 68725718605853) (lf 3457297)) (node (lf 3557007385) (lf 93694038668630720082395158) (lf 15369789603) (lf 3244363)) (node (lf 120957017759898) (lf 140200551833775) (lf 1067481769849749676) (lf 3539325)) (node (lf 6778363941) (lf 663631) (lf 16980599019) (lf 13087506460))) (node (node (node (lf 112710479093893) (lf 15033983072) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 1135030266232520908) (lf 3359011)) (node (lf 47832447049751) (lf 94905178124558541550665770) (lf 1892455) (lf 3211615)) (node (lf 12819095707) (lf 1630403) (lf 7449976913) (lf 12214255623)) (node (lf 1368103) (lf 114912791199888) (lf 14020088513050138345532) (lf 117659287601196))) (node (node (node (lf 927837191354318982) (lf 15302516836) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 140202833862871) (lf 3375413)) (node (lf 18143619768329) (lf 33539064438813) (lf 16644907236) (lf 3408231)) (node (lf 106113677910169) (lf 5436399685) (lf 811091) (lf 15301927012)) (node (lf 1333096279248781348) (lf 12618104422856248672278) (lf 140204511707358) (lf 125356405981236))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e18f869f00d518de388863685e70f7413a856c85db0bcc2c582ec93e70ed422f49f1850225ea49bc43113e204ec02e893693e310bc21882f093df20bc41c846f105927b62d585f68cd719ac0ff43f58afe0fd426749eb81da043a341c5ab0d0527a60c3819308c5279e0b1807e93cb0cb4195807e93c70f341e5881311021814187897a93c30a0446f49df867e0d0403f49dd87c6210a232c39708c9276e2b984cc93b3176c2bd83f893af0f8c20049d58046042a4e9c3a108bd27461eb856e88cf12ec277446388ce0e5423149598eca01fa341c68312b2176a4e7c50f043927361f4846b07f9272e02b8185830a05024e4c3770dab0e041fe86d10d5d188e24b840b8c461b521f5c40b081a0fac24449c79132167c4104409882210224e2c5b10d8711242ed438f8d860e3a4e1c1c3040d25d625889750e4213324e0c28105890f661ec838492430b44167825f124102c61f680b0937f0bf449749bd8b1a13da4ddc651099907ae1b589b709ca13840f589b98a86230a4dbc4b70972230a4d8c03d1361184e140896c816701ac31a86310e521cbc309865b000202cc0bc49b581ae034c467462b86d218aa48fc3d7070d19ae48f866a936710442d349b183be08124d7c5d9135b23e42b749ab81b6167c16149a986ee1392496c27904ee01fa37bc4cb0ca324b437b464b8e5a192a314c6290ca118ce319806a934f0ddc25884e0934b0c3c1a849a384f60d3a0b0c16102591896312866a93430c3c1a6499d8b160aca334c72d0cd126260e882b6927f0f5c24d46bf8d7e0e3a489c66b0e36193245cc4d10e431bcc333462b8962132a247c48f0c43162c15a448f8b7a201c4c4848f05b61ec2247c9a10b7a201c45a85bf10e6223449f841511320f8c24788b10b4a13e44558369109e188436586250dee267429e88b88c430fe40668439131a1f3a247c5bd100e22d44d084151132105c45185bf0b8620e4439888d127e0a0c2d4848f115614dc45c448f8b360ddc1f183690962244c39087230c56188435786c50da60e041fc848f07f926862de85a71169265e076840a931316f44038873111a24fc4cb85130a6e14f44c488ab0fd61a140e386250dee267e1b484d09307029c4c1499d8fd6148c4bc499b8962148c26648b9917203343e7499981da0b3a4cbc5bd10e616fc44689970f9e22e645c85ea932f16f44cac0cd100d264e20a85a69323105c2d349898b8616f441c828310e6223449f85bf0a6e14f44c488ab11ba1faa4c7c267069126360c385eb13170ee40a04989911a21cc17d82f90f9e1fac45c853d0bd51b060de82068c330e3c30c86c0930f0184121498583ca0c44160498382ba04b2327c6ef0c9d260617c828311bd25fe1eb838492fb03b4168497b8b3a07a41604979838613424bbc4cd0af217624bac1e903fd25ce17782ed0b9a0574095497183d2080a4b7c59b0a8e11bc2b683fd0e261b463a186d083bb0a6419182f083b3076400381dc92db0c1c158469f8c6e1c4434f496b82b625a604d807e92cf03a403f49658d121cca35dc09b04ae01fa307c60f0d760e3a4b1c4b109992586398861092bf0f742b7495d8b5617624adc6cd0bb12566396873892af058421984888bf70f8c1ff45f98bf615c42fc49558b6e0b7a4a9c5770afa17da4a8c8c90561253e40181c3114d06260c381891089253639c86c98e5a1b2219ec599062a0b0a19bc33d00fe048419b82f0867b085419e494b8a8e159235ec6bd071d0cf619a82ee82d304840b4433b86760cf403f494988fe180a4a3c21705e925162a3856c864f0c94193494388de17da4a0c339059d24fe2df85c1074524f61a6893b86620ccc03f49098c1a110c24d46fd92121bf249cc323059d24de150829f002924d60e482b2926716f42f146ab8e221aaa17bc5c905ed24c62d5852d0bb124be2d885da923b08b448e85d8925b1c6c39d492b8326105c0894929865e1802193c32700fd249e37b871b0d95249619582d292470954490c15900fd247e3128684923b1cec33cc71b0cf1246e2b784d112331c54379c7370de523ee19482f08c47188c37446538c821cc432946758e6e19d2363c8fb0d8d245e29c85e4922b0a4c159491387c6161237ac72d0de9209e41387650029244627c85a2921f17cc3a086e4921b13741d885ea92170a5c15a49098e861c4a483c3150bed2416035838f0c661cc435e4903859a0b440b180f2920316f42f248ff89f21692376c6ef0dd923f624b87358e6a23ee39b86e691f3235438a48f78e821c4a380c72d0e011a4e314869291eb1bc43a0c7430e8123ce380872d0e8d23c614882ce91df1d1c346c72d0d1923b63a388eb8e5a1b52474c1e909c51a1e314868691cf0cbc30148e58b0a176c39087430e65238e390858491c31674271858105891ab602b82428c771ab430fc06b0c3e18ea46fc1bb056123760e382b091b7060c0ca807e91b3070c15846cd91821ce2313c6270d99235e121823f034e087a46ac7370e69234e3a186fc8d131d0c34448d1800a003c0ed48cf800201ac30887310c65233600086158c2a184a465c4cd11931a14463c71b0ded231639b86c6918700041c786130e521afa232c3a108c923063118682917f16c42ec46818e6e1a02173c2e7047d22f641888bb86d20fe21cfc39f002922e622a845d074507b60f6854909c5) (q (ReplayFast.packedGroup 6 0x2932524c271040d03fe07f8a2d862a28d207fca5d01fe0aec433422980260044004870c81ff297451a80ff108a0a242db85990fae0b6413882291356210c20884ad094e28b41e784690ade23dc2fb42298fae09c42cc868f0d1a1ad43a385f708d212a41e78a490bd503fe51a87d701fe16dc2cc883f10761d9c16c828904e208a207fc5e701fe123a248c01300220024388422989220cf416080d303c201241eb8a571496189435a808f040e08a42b74a4b87ae1bac3a4849b0bea10ec22080c50a8a230a248c68f0d22198452540ff85120b642db8a550b3209c441f883b0ece05bc0ba861f092226ac4bd833d148618ec07f81bd12fe081c52fc66f0d711246138883f10761a3c34686b50e8e17dc2fa846d092215141c785290add297652c8a5b8ff217ac2f38a4f0a6a14f42e0801300221c3252cc5eb0bce162c3948353046e0aca394c5e70b8217ac29e85351082293c009872894af03145214a558b3207942a582c111de17d2529c2bb0f36219c338c7a30ce128f64158a3c94a3148c4cf40ad827e0ad405682950e4928f65278a3c94830dac1c34671949e2902108c503000300043388210949f179c2f585bf0b8214f40044a4b8dda292a526c01100261b72329c0a5023e194c0714a4b80920f5c1c383f709352926289856e948f1a244bd4a458bce17ac2df85c10a7a28ca521c3150b320a2416c833d10de0b02520c5e70bd616fc2e0853d147f004c0088722947b179c2f585bf0b8214f451dc0130022209a51cc01300221c0a517c04912fd21be0f28a2e883b0b6420d841d009212a443782070cde1d3251bc82310ce20da51ac48f0bcd28ce00980110e3528c610488ce945f07844da4a2d8a2617aa515c2710add288e2b78a0b8cd21c5a47dc1e1036a080a31dc3c10c760d5a439c1bf133521be234847f116a16642db85f690d7141c2ad43b389b613641d9837090cf179c1a683530b7a218e12a885f868a216e037827a90af06fc10348558b320b0241ec55309dd203e0ae80a701e91fd602b823a8fb7154c26085108f7f0c8c1a4892d01d228aa3cfc217142e004a3b9c2a11416004221bc5cd086d0bde14c833905ed0a1e150829f07390a16142828711991dae14c83390eab172417747438b9223ea39bc27704f21cc6193807f02420bb2094c4310b9a04a4397c29f05e91cb614082c28e570a0416041298b9a0e7409482a105e904a6094839c8e53004438841eb8b3a07aa393c59f144500563bd80148e4b1e2c39347238ea21c9238dc7870e451c663b0871a8e231da438c470d8eba1c42385c7770e191c263c1870a8e071d5438446ef8efe1c0a371c78f0ddd1b763ac86e287471dcc1d146a38ee21a8a1afc03b06bd0dee1e4837a86fb0f241be43798ee61b721abc3c106ae0de21d1c76b0745004e00983a2801300241d1401180220e8a00ac85f00291c9e43780148e4b1e7c00a472390d6005238dc80f00291c6641e80148e231fd400a470d90b60052385c86700291c263df80148e07218c00a46ef90e60052371c7db00291b7642b80148d47215400a439d873a00521afc35f00290d861b0801487270e4c00a435d86ba00521b1c36300291876351861c8ce71a8c33946598d461962035c6e300d5000637180008c2f1c4430b46638e52198a321c7290c851aa639486a88d7b1cc435e46118e621842318c72f0c611a96397870c84a31a94128466f8d4a19ba33dc6a50cf51ace39686b28c7f1cdc31f463d8e6e18f231cc7370c711a5e39b86968db31bbc36c46b78dde1ada047c71b011d1ad638d87188cfb1c6c38146618e361ad2214c7430851068e3a181a28b431cac2d045858e4a161232fc7270b0918fe39185848a0b1c2c282463d8e121412214c6dd0851094633e82508347197c0d146398cc2068a047c63f011d18d631e808e80d718e403546318c6201aa30dc63500d5000630d80008c2f185c000461d8c3a00020f5c36703d525be305896e926f0e7449b49c98b3627224dac02f13690cde14c8336936f0d6c4db498d88ba2632515c299059d07b62ce81ec867b0a2419e41ef806207ba070c02f01c115461e2855088f30f0c23c447b878611ea1bcc03306f1038e01780e28d770f3435d496b879625aa4e7c29512690dc61ae8370809b00d402643df878e0f7a079c03701e503d601b80f481e300dc07841f9807207e22acc3cd0ab107de01c81f689130f2c24443f186c20fc21b7c35d06dd0dce1ae83728aaf0f342ab455b879a156a263c363098d122e1e5848a890f0f2c243437b86be0dea1bec35f06f9097612e89ce92af0f2c4ab4a298a8e12c42714a27865e0d42512c47f094d288e1f180db07fd18de31b806a92c300044b086408c231844000421f843e08ea510c3690705287e2b2856f0a8a09d44824a1d8e72176234ac7430d29248e04d89229437160426648e38e86238a50cc21705dd285e2e582ee8cab033c30ac11f0002185432a4a1581de0b3a509c58b0c0510be217842b0c0528461da83b7047d283e076840c92b320ac4ac4a0d8532282e2e5821905dd28260e187a8940f0c2417e87b8940b0ca43024a0388ee11d448243f587ea0fe232dc65b00d50dfe249837f07f9280603581770cb718c4397865a93ff01c4037834493fb154c30049fb87960f1c25549f983d2151c27349f78b56176a4fac26d04ea) (ReplayFast.packedGroup 6 0x2cb62f385e508a22c7a595c5070bc9244e103891302092ca633086ea964f16fc2f34b01960217fa592c0ff164716fc2f24b218396074c1cf4b1f905614c429b80fe963b12ec27945dd83aa209a2b5c5dd11f215aa322c2c50582185c0a7864501c52c6e12f82610c01286614f8a1896330a8409182f0962f26ac5758726962b0a441664939853224e24dcc9b713712c4e26f84fa9373139427081e313712c460f4897b09ce2c3e33e868e815302a407a4acf8afa17d24b3c9e5059a0b3c0fa89668a3b14745674b0d81b203544674b0b837e09c4291897485170a2c1468610961306fc4ba46238c461c9a056c5ab08860f5c056846f121d2b761eb80490a3e2b741b485790996295c1c34b078be623dc2b24b0590561d945798acd0fa92c0e4ae88f90acd2c062a084e095ff2bcc2968afd918e1cec2ec4afb8b2e11bc2f94af98bb223e42b24af78a3e070c2ec86cd05612b6e16c8ada95eb1b344df4af38a5a29b2578c4f309de09840fb4aef86d21966265857f07f1029617080a50a030b7c1708501023e19641c74aed8a4e09c44d74aeb8db21a42487c90f09252b9e0e881d5039a2b9a574c2b505720a5c14a81d103aa1b72573c90b0db92b9633086ca95c70b644054ae1852e0a5438d4aa58d9e197c1fc84af15492b7e1ee817512112b7628f804906d22b6256dc3150512299447789aa815b0f5c2eb87390e761cf435986b50dda25fc2b78565092609b413a854701592b6622183d70bae0e1c359873895af09e41a94ad58dea13440d982b895a70a2418a897b11de293a1f7c3ef052e164a568c7390d920fe255cc87915711ab613c86ac959f12cc5364acd869a0d4c13c893a959705140a88496959312cc265498585122612563c28901ae0c4a562c57f09c92b0e35f84b511992a3635e8a9b151a2412560c1b70c212afe17e87f0957b0a244bd4abb862a17d2172c31505c90f961f283f895731de442e8904956f05bc06b8104956b0cbc1674ab382960b82558c04907092abe2258aad8a4a175a555c3bf0786124a38cc2970e310d661ac835507f12aa61df83c50ac92a6625a8a988efb21f4430877d12091b0655488cd007f00fc3604aa9836a07840ff431386260b0a553c291065e0b3251fc5c10b7e1e8c0048a3e954b0d9426e4aa384de081a550c1df09c52a7e2df85c104511ca639487d6953b024c1a94a9b863a0c6c3194a998372133251fc7a30b7e170451f417382e6126a54bca910512203254ac36106c6164a549c3d50882124a32dc147029217da0bcc65b02f12a461ac835b11c529ee2db847314f52a3e2db8317151b152c2fa4a8b8a8213c2544c7490cfa1382543c1cf057102b6239863a809f013c0564a85865e0d324d2c7210401250e0b8844507ae250a331c0c70f5d05960b280f283df2694256408f8cc607ba027c08f009e29e4540ca810f592a0e2a385950be52a06063880294ff145425984cc94fb151428a856694f70c642fb4a79945a207202dc05b11ad29de1e783ba84fb01e4037827c94eb23dc2b3486784c6156a027c08f009e219a307c22d0456014c106860f0c5929ce1a9834d065a24b2027c0c7009d29c6342862514991246420849094b713dc4404a39801228e252cc1bb1499295e37986b090cf023c4338a590fe2296c2d387d10bd6179c1a9834d0b7a170412a827b065a29bc04e87ff14ae122c254841894af06fc2088a570ff9296651688678fda202c52c886694df14dc29882298ff208a2536c1bf099929ae283855894d3204c009800900221c6248cc9190acd250e4a1856c815702ac2c94a6784e21f5a532c5b70c69298e25d84f909b1293e2db84ac94670a4415949a189de13cc130855a809f1e643cb8a33149e1e944d087a914120f8c338879305f209c40274a458176033c461404f8a46267c1b486fb0df219ec313822d07f2013c09a81410f2126863d2879b0ce21e4c2d388ff04e21eac20c8377148a166c1f185b70a8e26841e784a908d229862f98a5d91da0ff2527c79b0ce21e4c2d381bb08221e9c52787a914af0da448dc2710a460f5c48d4a4f8ce21e4c47f87ab04e20f5c4d08a458f62123c19785e30c020d442988a4384ae15624d0c5b70a8e15b43898741134212b251dc369099d28de21d8441071d28ce3cb8795145b0a4415a49438e3a1bb424d48638976198435a856f0ada144c2a084d709de0d941ba83808c6b165c4a144ad8b2a151c2fa408f811e02b63d780c7015910763598716815b201406087cd015a050401282b8875f0d4c431834c811f0aec0478a3d146d03fe0048a3a811f03fc516808f146903ee2e085e6811f1eb407d87e704e2023c44f88850bce17ac2df85c10c3a14dc1d788a7095a06fc20e461d801228ca07dc88501f5023e10580c1011e1f2a105c8850fce03ee5278a4481f311b42398904811f09c414482d90b6e1664441878510d2082c3448741067a0b042fb85f501a607842368545018a03e407d81411486187402783dd071e023c22086eb0935082e138828905b216dc52a859911061e1443480b5018a050409f804f022e18d4345869705ca082c106861d119a295a31ac2d9067a290c07c80fb07ba18d252bc68f0d1a1d1c2fb846d08e60e3c30d83d5008605d40474a5385b229360248206937b26f420740ff94a6031c07f41a3841612e40d14a4b8012))) (q (ReplayFast.packedGroup 6 0x3fc41b85dd1066169427c88310a3e007c41687b91012036c2cf882b0eca050c5c984d1099606fc2bf87d507fe24b423b834b06a620e419888da9727177441985a509f20da441841798bba20cc2d284f91062007c41680490f72202459e82d9172609d40bc8b970d722e425cbc0db0c521a4c5cac105028e26aa5c9c0ff106e177441985a509f220c428f801f009210761b4841c82f32e3c2ee88330b4a13e4418801f105a01243dc880901b6167c59e8763104a20a40bc866117230da41c3417985b21a3c32680bd858a04140f281e1016702cc05e8178919f07940f088ce905b20b44d9882f171f16942ee8833003e03fc41b84f910622b763068adc8bbb1ee4404801f05b207a42c1882d01fe20dc2d38411105e183456e88310bba031c3f74b3d8f72202413f828116792c3e30385f28b07167406d8377171a10042c1857f058a2c3c2724b8d8b3a1b6c36b86930cfa0b142c084e4971711fc203840d0b120fb407881630c052e2614a8297104d146e28d81b911852e1e2ce80db06ee275a53aca750be92e1605a80c50c2110762b7841d070d2e0e14582c4970312b42a38a7496ff1d042564a578996295c1c04b7d8886124a5bcc5af0bb52bc646283f8803f1e6400f8993105922f62eb88f91295007e3dc876507f60dec00f883309e6169c41880ff106e105c41783e3117913ce27c84bb09e62bc400381a5076523ce2a388f283d70da436a401f8b4e105c41783e301fe20dc3dc88090b3e0ddc22181eb07f20d9c5bc86d70dd61004068801f07ae25fc484803d02d6042a5bcc82f06ee1ee440481e90b3e03fc41b8763104a20a4330867d09ca139c25b8b7896f723543694b7986ee18341eb897f0a92011c5bb840b8816124a5bbc47108d624120f5c3e3105e0ddc3dc88090b3e1d8c41288290d8a1b2c36888d30cc210044e680dd07ae07ac1c04b0188d22c0259fc3d7089226b23dcc7b9167d2dd613889ac9437286c1584b738a3e2d3a5aec9b906961aec49486050b8e121a4dcc15702b626e24f7c18b02fa27945ae47b98b4e2dcc2d38b75105a2ddc41885a701fe20dc41784190886183447f883306ee2de44f787b9104526b64d685e08f73166c07f883710561d943dc832f01a203a408389d706a21b4c49688d50faa149c2f04b7981fe20dc4158765140e0c1c411818714e61f525bbc5a716ee2dce20a8b7296ef03fc41b85a7105a0f8c45e882f16eb105c5b9c0c70f3122f61b4851f0992110c30688bd0d961b24463873909962dc62bc85d696df15042fe495d8c0e25725b6c1c303fd0fa61f484750b2e151c1bb8a6096d715242b64b698a2e16b42ec4b678a9615144824ae587ae252a56ccae5070d040e28f836902062b625b2c04707b62d8c20e856c91e712b447984e68dfb0ddc2a486fc81c302840704b6386ee0e124f7c82d07c620bc221883913de16ac2cb85db0e661ce439e86d10d922d86376837f07f11cd62eb87350925102e20583fc934f165c2a389a69387270c102883103d213e441947b9932620b42cd80ff106e20ac3b2837716c205ac0bf8193031e061c417892100fe1ee430683d70522249422487ef03be126c50386e50dce234c46a84e50af2176a5b0c993105a0ddc2d38417105e0f5c00f8385142700f408549b994260b3a00fc0ff106e110c1f183770b361d8c41288290d5e1ac436888d3118a275c4e683f901420d9c00f89b896bf2a14197817d16bb24b41a54b5b87ae126207fc0ff10452d36256857909c11a36348868d0db21d1c5a64b578376081a531ca6316932d2426b46318c6218b40294a9388820d9c54986c78d8e0fe22d9c5b316ad2d661f183fc96af16d44824b558afe13825a9c5b50be52d4606d89ab0b060ffa5a7c1c312c52d361ff857b0c692d2e21d844114892d2601383708dfb1bf42b64b3587ae15b2599c5230acd28f614088d892df28f43ea491381b60b64489820702d61994333834d0d121bcc18784cd0b0226aa37ec6fd09c103fe4b78b3301fe2c7a592c27f05692c7e20c85a692df03fc4178b3510620f5c599882d11fe20cc1bb83e3164a14e458f85310faa170413885e712de10ac41c85ff0c062d1e1988558964b03fc4178b3510622c943dc844507ae2ccc41688ff1066166c2f289010b52123c4f7860b0a8e243a59acb3301fe20bc1eb8b350d961b2446386e9168e267c28985230faa28f421c85e51202123c30589ef09252d1e0d981c316730ae43f74b3589922ccc41680ff105e2cd421c84450f72263459c85ea968b2c4c2d24b438a8217fa5a0c4e10e0a1c0436c874707fa15ec57d4b339666264c3cc4b3396660b6416d8b3f1011252e305894a967f28b43f74b25964a179c2f585c1163d2c96415845508ba2c7c5924b33818e1fbc02485dd056a0ae4418858b052e0a540d983690bca209c28981cf09a21f5437d866f14912cb61bb83fc81ff2cfc07f87d5165a20c44d9882d166606fc4cf86f90bce189c21c8b349667144c59940ff905628f422b845101fe179259fc58b0b4e105c3cc80c7167b0ad43f74b3b84e22932493c92707f12ce651e85e70b7e14fa07fc53501fd2cde37d866f14992cd61f188bc966720ac2f285eb0b8216fc22b80fe96630a540e682b2965f1b6438245dd856a0a5c14a85dd057123be47784ac965b20ac59685c10b7e2c7c07f84570bd5) (q (ReplayFast.packedGroup 6 0x172c3974bdf842a08ea50bc50b142d0dbe2e08bdc80530dbc0144bdd88aa179a4f3c03506a60d3412a809713cd2f6e0e081b711991c86390899e97b31a4c37d4a8b83be2a2a21bc125086d2e762c684d696cb09d45b2491b837e246a0bcc5c702f128f616b8a3c86ff110c30485ab0bb61ccc36883e30b2e11bc39c86c907f21cf4376837e943f2aa450f46c185b21b02562c59f15892e6e3068b9c82f30e840bc4b67878a2d9a5bbc3c316ed233e01888ce96a3167c5a846fd8b361bf2586c02f16192c462ce8b1094070f0c5014b038c0e2c0a530c59714c103e61e180f895b3166c56c43e98b6a0fa23cfc29f0f3d24865d2892096d7181c5cd49c586062712147c26d16d5068e14781a28c7700cc31d47db8b8a1f6a41ec4c11079292e3ee8a4a8c3b221430e4b8985262e221bec03b06f92f5e0a0813f00ba048c3714bc3911a00245e14bd5835a07e25e9c9ab0cbf1a4c32f4bd192e2297c1c24bcf8cde07fa5e6c6f1099d2bc657886b09797086417a4bc98a6a17925e2c60d0bc12e361eb8380958b0b145c6868f080219f4562458385b207a42c14bc3911a004c00886e297832a343fd43bb8a6a17aa013c055000a009c011822f04660bc404f83bb027204aa5aac46f162d2b6636888d316aa1002056c0ad15b12e4614e871a96ff0c8c14c82cc91af018446b4ad985b6200a531c323069928562df89a18a621792481c4fb0b4913be5468848814f0c8c2e180a686f72e944814171897613bc4d083970a0e298a081c03b06f504064f28a1500fd02b62d28171020605c416d804909f22004080827504da02b20eecad907f102b62d5875b0fe61fdc1eb860b0b2a151c22180ad121e145c29280f8820305c416d83d70c16040c27c88010a8e2cd438e86ed02022422081c2db02061ffa0b8c2db0fe201245df880502e2200447f87ff16fe162c2df8a9f0b862e440ee82cd03ea2f0429e834b069a026c13d4bc1978e10720eec7f90eba0cac19689e503ba144c29187d1125a016a5c8c7f90eba099c1388bc30fa20cac4f2853d00b52dfe16d8bbf0fe220140b8880111fe1ffc3fc875d00922ea40ee82710fa229cc4f7841d81821ed20eec3d70c161072053c29903ba029c1674aa18e2e1acc5c841718c16137c2ca854709f605c42d485790b6e2f0400f871306460a644698aa1059905c62a383d70c162f142e08a9f14de2f1c3da8171088a250c24d8bc30dca0c3c5bf4bc788ba17aa5e2c5470c162f043898741095a0c3c5e189430f6a179c2f2845514dd2f0e133834a97830f5c5d485649337071c4cd4bbf85b60b643f641038c1616ac0814bbd8ffe0b5c40c4a8d8a8e182c5464bbb888a126a4d4c4b113512ee62e483390c012ede30688448a0b150c1068504976b0d4c1a583310e992ece2468418965716f430185ff04c62caa5cbc397172d2cae5958558976300dc5d7c03905a52eb614e80f28cb3177c39c86c90dea1962156c6f5055a267a5d5c6010bfe059c2434ba98a2617924ecc8c511aa27625d3c00b000600343884ba5806e00e41684ba3814e0bda5d0c59b0af215ec2728b2f08012e7e562840081fb182407e4b0585fa0c043e840a7814e2c125cec51f0886159c47cc8f90bad2e6e2d5851f17011d1e221846f0b561ce437487470bae124c2af8afa81fb165c23780fc97330c545324b97874211825cac4390bcd03f60808443092e1b9436880fd0bf52e4e1a482650e992e3e18a8a4e96f30c8c1a54b478a3e258a5a0c59708de1b443a085fb057a18d259ec59514512ce61e683cb0bfd195e22183f8823f18dc32b8905023e16e41704b0582ba03ca561c2db0f352a5616b880a9473228c30388a08d8716ac36147c18f8228e2363c6c709252a361bb859708de2d042bc857f14c125a644285310a6e18720aac15512d1096e12d825f0361270e03d807d068926e629c890091b70bfc17042a38026004400483a305462a5241bc3d7092520d62598ac2905b151c27147b981d20b4a3b2c43f16f11d8e2aa83310c011d360c5817d00fd193e0c383528bbb0cbc1a6834b13721aea0bcc42b085e2d1c2ff40ff803e20d205ecac507f902ce0c68352803f007c3dc880905b217744198b3d105a169427c8831009202f43a686b9016603fc0bc8563172103fe06d86650cda1a243278b94816703fc41b85dd1066169405e86071072208c5c7882f003e012427c8831105a2cf43dc880905b220ac3b28763105202cc323864d0d1218944d5830f13ea081c0df87d5159a0d2c0c1892c8167177441985a509f220c407f88370a3e1d3437d8a990e3e1b6c05e86071072208c5c7801f105a01243dc880901b6167c59e82d90ec62094414810502d62c142bf83ff08d2236c347862502f209d413680b282f3007c2d280490f72202416c817891b7036c2cf82d913560b1418789f503ca181434f8541011615a23a6c0ff106e169405e8607003e20b402487b910122cf416c876310521a4c3378b97135627d40bcc207138606cc59c40bd971e007c41680490f72202406d859f167a0b643b18825105205e41ed874d0c521a4c5cb80bc8e9b177441985a502f20f6c1e98b8f01fe20dc27c8831003e20b43dc880901b61d8c41288290db61bec39f874d11b62e4c28f859f09962b242bc857f0bae0ffc21086bd151a1b7c23d48db8df61b6c4118b8f105e) (ReplayFast.packedGroup 6 0xb8443f80a303660b1c5ed888113c61a4c1de85df087204cc12043bd8b3a214c1de85130a4a145c2e986bf084e2a92211c841111a08e44158b390b7a222417e84c310260a0416b85a907960f34302830f10a61dbc1de8af710fe0b1c4f1868b0d021a5c46a82b105c217642ed8b69003a028c0db85250846230a163c4f9058d155e20b855688070344201472f83d206c2390c58707920f340ef81e914b5193e144885486f307240e7837889870f2c1e684c28aaf064c4fd451185ae27c2261c32f0c09119e05082c4858f0f241e68466857f2ce44e1425b85ae2782120c7c1031a12a211cc3cb079a28120f8c28d01a60b120e5c18d08b612a20c2c99f0dea1c5c1eb8564800f001c0c281f10fe20a7c49a400784b6001c0e48a32800f193c10b825b0ed6003411c8241072e155c2618bfd057e099c003894703960b1a271c91912c5131606387a8858f211c424884f0e421fc215fc2170472096c15f830f053e08ec0d282cc857f08e410b825b0ed609041cb864f001a001c4a381cb0aae130c15f81c9098a08ea15fc2c7057d1316133884710922dac42744c38646131215fc4c31091096e1208397001a085c14f825b0e6e1d542ab82bf098b085c11c800d0e6e08ec0d28b9284b70a7c49a800d000e251c10b823903960b1c0068007128e085c11c81cb0c9e131411f8513108e2124405825b12c612c40f4859d061e1bc450c88d30b92138c2a3884e898b2ffc0068007128e085c11c81cb0c9e099c2628511143217245fe88471092213c390c51f169d1446187825b97fe096a262c7ff10021fb428f897484830a7c49a8239042e0034003894703960904163c1b304761cdc42381c30fe109060068007128e1e7c187864f042e08e40e582c70fe2061442484c30ed62ffc12044c397fa1312163c00d000e251c10b879f0e6e0afe193818b06a509f60e2836d117106c61638577057d06160f8800d000e251c10b8239039606140e1884683331a1446088c70e7225da0c2c1f1001a001c4a382170472072c423819904ce061411d4199801a001c4a382170472072c0f888470c9e147c0cc8a9509860a7c0c281b103be1c845b64185834a07c40c24199842e003413e829f098607cc0d88237000e251c11c81cb03e20664423427d8472085c14f84c303e606c40e4827d047d0cd60f982cc84cb0b5c40e41f183e2003410b873706a507c60068007128e085c39b8239047607240e581f1053e1d54327818d030e1d34192826514321e7c2a085a9074a06ac19a86110ff90cd611d81b3047e144c19a874f0f521ec43ce84431736175c39987390e821bd453f872f17da15cc2f94335818e2b743ff41ab8b9e183451c41858472193c0d981ab039200340038947042e066411b85130b9e0a7c19a85c905de0cec288818517b21fc2288ca1108be004c28385ff09ee11fc08143358fe22f645fe884f0b56267c37a87390bae10e42218189028109f610b829f0ed62dfc3f88bd912fa0b34081833510d613da0ccc00d000e251c10b82390c9e08fc39b827d03310dce2cb87fa84fb085c3b581b3035607240e5823f04ce173c14f827d04ae13dc081897d06d21fd213ec76b17fa147c2e58a0d0a220c3c2a0884f0ace16ac38a8a750de6276a0ccc217047208fc006873704fa066410b8239047e0034003894700261e7c3ed8bf8833329dc10b800d047208fc39b8267000e251c0e581b30c9e06641d28c01180617241b94c0383320a7c10b864f0366003411c823f0e6e0e94600851f05de248c4cf851f0dea1ce40a0843908b22edc2eb4c018b5e16b43b3883f1076291253bc1c9042e003411c823f0e6e1fc21b9c37314ed2ffe54a87f094ef29dc5fec607109d29de28f899f0dea1ce438b85d70ade10e453b464f801a001c4a3821704722ffc5fe8c01047607244028c030c9e198a601c00d000e251c5ff8bfd10992d3e48c8b4e9803001c0068947042e2ffc5fe873710992ffe0068217047208fc39b8bfb1099095e12b855a97f7170c2f24bd9818e1e6a308c0c70f4d0d661ac80bb0c21258606387ac81c3033c05d896101c108e60068007128e018411c879e8e5f08fc11d851303661332262c84f0b5612b43a286f3168e211a1a1c2d70f2d096e42482418fe2211c4058bd916e5072e0e5825b04810cde2d5863484b714cc5fd4239842e00340038947053e018402b8013064e0cec262872f0b96057c19b834304b6098c11c851089df210c42284ef109d2ff629e853500252fee29d801297f309545fc4bd985022f644bd4bf98e6e0d0a45cc51f09a11fd63cd87f1109a211c561851f117229320f8c1a5035a07c43fa873097ef10540814bf58b7a2fce2f283b50bcd2fc602383d890ab0c5442a49d3872e274a5f7c293056903260648284928f04942e68287128d2fb613a826d01f1157e2af854b0936124c0ba80f897d70f5c5764347868e0ad23aac3290ea92fa619282ec9347182c5f349198a8e24621a3c90b05720a4c38c81cf004a0d1c40b818d028204ec229812d00f201bc0af89a2868f0ae438c81cf0fa6075440c8be712160ae438c81d5004a073c149858b0ec2204c306860b103e20842f285e7176a0ed422a853f0a0e18041a38333025a04ea5f3c36912352f9629681bf12391c6614a8718849f17dc12785f297c705d4021810497c314b41b486588e5f)))) (q (q (ReplayFast.packedGroup 6 0xa4039810910aa033443f81ab830e2a12084c0c7005229c455280731246169a039c8cb13dd00a61dd899303560eec47f85750b4a169c20b8029021221ec1b4844f0df2189c1fc844300e5042620b832f021224a427582d3006e1772084c58b0b8e28ec166806f09d6121c30240298776169c20b8029084606aa014c3bb035623fc15285750b9e16942d38417005221ec1b481c3141e1be431383f9087222f2014c5bd0ec60cbc494860309d60b4c166803701ca042408380e905361f741a8807f090e0764049839500520e721ddc8ff0356031c3d483bb1412283c1b486f90c4e16243d785751366195c3d345898aea16f451e43bb818e06ac53b85a7124210620d5c0c711fe06ac2d38411082a1e9c3d483bb0f5e110c45d86cb118e282450743bb818e23fc0d585a7082a1ea41b487b108221e9c2ba8a09141e182c48d86f90f26189c1fc84390ce106ae0638a0d0776169c20b88ff15b62bdc0d589330b2e16221ddc0c7141a23fc2d3841715ee2ce42cb860b07752ce62b988ab091e0da40e184cf0df2189c5ca88ba877715cc448836903862f9c26787df0df2189c45d80cd08721f0c1dd85e7131a17044b345898b12224258ec0ed12712bde4518597111d2b6e45b8597112d277e4ef87ca959b1ac41c04ac18a7614cc30e4aa58f2e16743d54a7f80221c8a53bc7970b3e1e92539c531149524de004801100261bba21bc937086d29b627c8b1c940b16f430048859096221406389910f3522160638a0514da2212538c7a50b361eaa536c9930f35296e2bb82b1003a02ec5604a05940a169427c8845108e296c426860d0b11296e0e185750b7a0da450786f90c4e28f65ca83f894772e943b782cd059e07d4074807e917715d445d4a29909e166440549c7938e16642cb881494331ec42cc8796940b28144254a0f8ae628ea506c7b10b2e1e92502cbd9132627ea465c993119527ee4218597109d232e46585950b2e224a4f7c7b10b2a1eaa4f3c78713c1279608184f693c7154c26084f68ba70a942e949e18b7a17724efc45508ba18724edc8950b3622b24e1c3ed0b25251e2e2894692ef0984166405980b205024bac2fb0f99259e004801100261c2a4b1c0110012004c00a494d8022004c0048708928f154c494444f8ae6113a4a0c299128106660cc82b0927b07cc1bd493b8b920a642c9493585362e42499c8b71156228c0d585888bbb17744944921865e2a1425086030c0a162c490492d85362c6c0fc4923865e2a141a5809b1246162c5d282cd04a60402491c32f1252180c2ee8405175d20ae41587dc92432e942ee44238f162134211832f16ba2a12444c439111124660a781049197232c45848f581a223be0ef830f05a5232e2cd8898917b21dc211488d8b3a205a444c5131265023e047862e90ef16f42f3485590aa21da442c8430b362122440c513120121fe3e1859b0f9121ee40c859f112121562ce885490ef206c2cf889290d71f7c2cd87e490ab166c40a4073911e167c40b400780e6001a429c07313cd21060398bb482ab01cc0aa42a380e60a8a080c073020120ae03989ee902701cc5af474d80e61d323fcc07315991fd603989668fbb01cc539400980e60022008c07300211dce03987728fb701cc496473780e61cda398c0730e61004e03980128f7f01cc3df47a380e627923cfc07312451dbe03989de867701cc19d476b80e624ea390c07312410fae03983ea8d1b01cc49e432780e60c9a03fc07300fd1a0e46582b08ba703fc55f884c8b1315d42b8855788860902266c7eb060e22da261c13b028210c4096444f8386147c266442780c228440a04423903e167c44b4409918e132a1e6c68305610f2e17e8af6879316fc2e0861c878f15cc2918a6c877b0b6c0dd8a7113010ea603980070e36000c496439b892e0ea424c439988de1a321c8c377171905ce1ee817286f30f5c22185ab0c1a22f2163c41508190afe29285e080e701cc44241cb8a4a113c2f041338a4e176205fc1e9145101f6477851080f710545074073908202fc3fc839900fa01cc1cd8391026601ec0e587c1031a02cc485834d04f60de415989150b160afa0e5c1cb01821e8a03dc1cb0f4604cc40980bf0ff221ec1de807b058e21da03dc1cb026602fc3fc83c900f60f2c48580f1081e164415a43bd817e1fe4446862116710b1e3058adb04732fbc07f41cb8aae21ec1eb899310ee02fc3fc83e30396223411c8b391056162c2d485bd11121834221824110fe26243ee830115d909061b4851f07f225342eb41cb8c162a3444082c710fe2f9c3ee890b06f20ae2099c0bf145a1fe205fc13310820e641cd8391017e0c3c06387a30aae264c43d88770c1611bc1f183d7151a2204163887f06d21b1c22287c1030e0d3205fc0bf1326072a05fc0bf026621dc120887b08de0f8c1eb8a8d11020b1c43f83690d8e10e422188890bd6179c28985a912f223d431a42419082155c0e5c0c70f4502fe1c8839907362104099860711120f2c1e3860b10f6072c3e08557017e1e8a099c84107960f34446860509862ce418788130b1216f439082d705022224211860d10f604cc34582c10362167c068840910ed04ce4468b390b7a2224211860d10f6210411c882b05fa130c409828105ae16a41e583cd0c0a0c3c429876f07320e6c1e383910d021a5c46a8a3d0562) (q (ReplayFast.packedGroup 6 0x48c5e580108d0707a4327436d959e0b020e2c1c506d90ea60e681d50e350dce0e681d50e110cde0f489a881172114045837310161eec42584151086033419b87f087372cbc27243378736182c19b439b862a2fbc41141c983921c4219bc46f088a108c5328823019a2fbc3f8408b908a04bc1b980f71096105419b8a95107e1d9c40588430fe211bc341884d0c1216ac2218b4108461b94045433790962fdc20a812f06e603dc41f883b0ece202c42183e308de0ea442686090b56110c19b842301160e6c3738849118a13cc1fc8369108d0ea64258373082a210c4058bf701ee0ea43f8868392160ad415c858b05260a544118711062a0754423860b0d050ea64218767107620fc09783a910920e6c35343a98752210a355c43915dd15362f285e70a2610e449389788a0313542f2439b86360c7423781e906ee140436b86d10cc219f43728bf109ce280454d85ef0a9a0e6a353c37713e22bac280433788de110c21183368d070da41f1846f0bce179421c851308460fe431a84098d9615e4204408d811202321b6c36d099d19c61b487e28b432fc45bb44ef80120dc224cc4b71405125e2be85790d05100e3688403092d0dce42583730b4d10d654687c887e32a343ef417b886a0fc2088c12102f5032605b80c881db12c4579409581da044408780950e4102360468498892f1d0436888d307fa15ec2bf85f711de13921b9c37310961054277425985320bbc166824f84b22f52045c24f092e124c32d808b140105ee0bd813a8b1311745e145778986057c09d456b83aa1c42294c1cf002903265ed80c88737125c1cd843b0d7914062378b58806700bc01989d70ee9032606482b089db0da437981c3099e0fd425984b516950fd61b486f3118a0fd21b9ca2d06e51216037815902160eee011804c86e70dcc1dd884a889f182c41b43bb909e21143f88bf710860f8c1d4884d0c1216ac22183ba88470f8c3a2874b118a1b645b043bb82e2090442343a987c611bc3b3883b0c160f5c5498171108e070c1b486c7087210ec2f58513030a267c2a586f10df21bd436886ed0e2e17ec5ad8145143d05c627c817086e7105442540a595660292123c7a917ce1e4a0ecc00f127905a60148373100d047e211860282130cbc5d889e081cf00240098a7e809701cc0fa89248053031c44280290f5a012c4ed88ad0b2a167445a881d065e03b416782d30b1624b2025c0c700521eb43c3888501ce22cc02588b50212063c0c3819300e61dac3e5889f0aaa1d8c30285c901fe11a4224816b0c1a23f44e24109875200a402588b501ce22cc06387ad0f0e1e144348883110a15d42b8857702120c3c194876b01fe020417e81690826227c221860d07ae176c06680bb0e661ce439e86950d921bb416f82e107f2242424983670292109408f8501048e09342b541698052221402588b502121e1c3b580c70f5a05a404b811482d30d4c4424109910a0d441d48029009622d407388b3018e1eb40ec8413113e110c306816901d604220ecc029009622d41d4888501ce22cc0ec8351018e1eb43c385710aee162408780eb0fb61f9c293826511be230439c85df0872110c512889e875300a402588b5110a22542cf8a85103907661a7878705fa0c1c07f87e70b921f6c2428602822f17144fe41098f0e099c3ed87e7060e18341eb80b18a4e26b2025c02901ce22cc06387ad0f0e22142b885770b32165c40e889501da2c7408480ff05fa113c209889f0c12110c4df87330d2a042c0ec830f0f460b840258117126a0b440f980b10e350766084834c81cf031c01487ad0f0e22140ec85bd0ec601cc1dd881d0b3e2254276833306521dac06683a90f96039c54e84c289db00a44428787018e1eb40ec85bd0ec601cc1a64423890a01fa028c52900a208b21ddc029110a279c0ecc0c700521eb43c38885116a16642cb881d112a03b408483bb089e104c44f842303b1113e44280c700521eb42cc881d0b2e2254076810f02131e1c0c787a309da04221ddc8850052031c3d688b50b2e166440e8895089e104c44f860b110a00a406387ad116a166440e8597112a113c07687870776108e3d183a98752042a1ddc029018e1eb445a8597112a104c44f888508460eea227c0ed0f0e042408987a30753025c1a941698b420fec22180c700521eb4442857102d2176c39f87390d0e1acc08584df007a19c20b4c2fd061203fc3e58329089e0ea424281688b430fec22185ed09be031c01487ad110a0aec0768b1d0b4203fc35589bf06ae1ce4359810b007a25fa338c0290f0a21a4132897f14b61a9c1ab43a985fa0c1c184834901fe1f9c1d487ca8caf26ec2ec4589865e03b408444ed831e05fc083807f03ea0b4a19ac935066a1c6a227c5c91631074e0e984dc884700a406387ad116a166440e8597112a03b44428787059e0b4c2c8893503ea13b4207895700e6031c01487ad0b3220742cb889501da033408587cb004204ea0ecc029114e031c3d68599103a165c44a80ed110a0a941678935129e283c37c8627117603340ec81870f950eee2cc881d0b2e2254076878705a607d40398599103a165c44a80ed059e24d425d83d703b20eec365898f10c50eee2ba83f906ca275426d41d9887211143e581410042042a084c78705a607d40878073831e05fc03f4029910a04242d38415018e) (ReplayFast.packedGroup 6 0x1364c685cd0bcd0086010881b109222b402684430c1a0dcc400878306fa0f5c4fd87e5067620cc497873d019a1bb43e48493102611a4458837f00f6224a19dcb7f12720c8c14c87bf049e03940c38972804321241b98801009a0b5c010404d86e620043c1830905fa0c1c3e488330fca061c4e5813f064e04843ed834880430dcc40082810886183442488ad019a1f240c3833b14620dfc449868b030e105408780d1022a0dcc400872b061e0d240a0809700420132518c783116228c43f285270bc21cfc343837311be2002518c18713961a3219dc4430c1a23544fb892f178a050445888330a4e0cea497c443125d09265b382490acd28ae1a9834d04f20c9a514c60b146927ee18389ef8a4e2dd24d0c7ab06e60b6c400499785060bf4158411f8ed6047a265c05700ba0184193870909962c62499c74d124e085409b823e86771f943c1805d00ae01844f7833b126525d62938a2a807f09c401f41e5863607924b2c023013d241e2db890682670c04099475585261d524aac5cd13422532481c993112517362e085bf12990dce45683730992240a1b9c8a50572242c1b944cb8b9a172c4a644338a3e132a0b0c43302c118de13682750c6d23b6224860d11d917d61a9834b031e0c9a0cec19d0bfa15fc52e45038b6e0b844aa8119023628c2108c51112ca26fa05ec68f0d2219f436c80bc833b2a242fe40e3858a0b040a780e28147093400e895505c217d4281819d014600020cdc24d003a0c5419e864f12aa17d4050819b042114be2978a0712e914be40283030f690eae297822d075613420ccc199092e160432b497d882a25f42c8899693bb15240f384e693b3011c48cc27504091bde2db8aba8cb306ec0ff463d86ee2b1225ac3e30a3e00a41b4899f0de21964471844b087a12cc25a8a4482eb18240ba443b818a1bcc1fa80b50875188e4c989dc833f05642bb4175888616642d5846f07c618f406d86230e4e0c7418d81750db61b4c3198693018a067a328c65101d915ae37b85d68117022c4858b310ad60ae20e4c9d91599025613a826d1209022e423899106d22114045884d0886169c20a884307c60fe436487390a3e29fa045c08b06d216f42d3841510860f8c0e48b9507f2246452a86c48117022c4fd8a29082a0a4404a4a7f932229fa0e4c90b0572073c0e44a7f908a2edc5f788230b6229de22185d691db149c18585e08cd706ec14082d703d219ac4b6414d86320b840a685f68a87150c4764a718506071c17c82b094b7086439b823e924f1d3410a8be892331f5c47f884712320da44938a5094ab1b44424872d08d22caa10dc21b05dd093618b82df049a17d22fcc9910b7a022a2f9c395074214fa0dac271036916ce46986890a8e07a447042498be617e412485b29233211c0df87d6839b07540e6836091e3054439544cf828e2462220c455045110ee220843b07ee133a442c6af07050cfe2f281b31109069614888f105a20cfc0fc81a514651dbe03f876f0aaa1802507c7e1113620260e3899e8dbf0a04141880888f7172419c8a0e8067167c01941a186720b32019c5b107c60fec06d828905862c5c4c7868b0d220d6c34b86d905be0b840198425029a068423d8b850dbd0bde05782f69293179c4a48bf3085e11820dac1bf03fd068e0da81e30345143e1e18a1e8a1b143c28682f7015e24ea0cfcb850516067c31f485990ea216251ec411171528ee07681bf179e1bea512cac10fcd287e1e08b5910e9283e4788603080a169a42cc8590eea2412506ca2d102d067e2b9819f05890afe22582be92ff16bc4bf44cf906a133a28dc3e5106a133c28d84ca93fb2d2426c43e5887a0f924f8c00b00061c8a31ec0db08de18f24f7c7e5000e1a9c384463d873226ac31e8b5091df1f0c3db85830f9123b625b84e08cbf1664476465b808223ba2afc4b10cbe25ea2aec52b099505ee41285b7152d02be057817a86db147c120844b13dd05160a2865b0afa0b0a0f2c7410d12152c0f2836c89c715742af4027872a009a1acc0cf06b100b613884e2803300b400c45058a3214122afc5450abd009e0378026931f167c5e948f38b2a23ca05ec59b0179254e18d8a549197166c4a940838b2a232a00cc083003120d61ad8834890b058c24245b9800e2f5a282c5b90a091b0e30486c2866f167c19b41d98536076205fc595017d1d1e30387468e5b166c4c7472b80521cb238cc0290e5514ce1488718876713641d9853b0a6600224f7c369099602d4062883493c3170c4f049e78a6e292a4f0c5011229276e2f5853d153d27562e68b189377012410246a78d4e172c0084135826a0fe24d4cb7b080122e61b4851f15fa22e24c7c3e3165925fe21e85da92df149c4abc5471605254e1bb89d7165e139a271c1bf0a46138a476c6890e82193c54585f48c7b23b44a94529939e14a2107c20f0c79006600c8630927b179c2e1896e92671734092828705e124b62e185e6924b199c526492188ba115407345e988ba14f42f44285850a0ac22dac5b508da17da045c08b109d23f60ea82b891df011c46748cb8a8e234c3a08b4c886b10d43e148bd887221ea45dc6b50ad914a6485852905712216289899e817b0ddc05e487b88de113a42ac7330bb504ae177812b05e9022e425808b0b4d20de1b48af1070104ae0af812a8e43040c27946a78542))) (q (ReplayFast.packedGroup 6 0x1d645f3877e89f72b743bf4395801a000c005801507ae084403a878705560aec01d85370a761e2c3ac860d09e60b64138897500421c7c0f4866f13750b1e3c382ab057600ec2c184f30f0508460068003001600541ca878705560aec01d8751174e0f8420a877709f61dfc10884f3058d13ee1f18075076a144c204878b0a7a1d645148be688130da4306844304820fae20483f8858f0b1c01041dd8b4a1e1a03ac00d0006002c388878703ba0fac3a882110efe0f8420a8787006e00d4495839500ea121c3bb800d0006002c00a85ed0996180c194882709ea2fd43c544f587c6183422185b10481132e1f185a9091e1e2c306855684230034001800b0f0e00dc01a892b002a17b41cb8395055601dc03a88ff0b4e00842ac84151756121c2c585a9091e17241eb86050f16209c187860d088608443ae837313121c0c3ac830315d90fae07b878703ba0aac15d803b001a000c00583eb0efe132c51e801515ba24043c544cb87d60f8407b800d0006002c20c80c70eba03043818459031a0ae40598141046a076a1f5c78705560aec1f587770b061c843c143eb85560b6407b878703ba0e5c15d807700760034001800b147a005427983d700421564099882705120fac4bd830f140a1804302878b0b1616a4234860d08861cd406385270eba262436e43eb855607a416c839700ee0034001800b0d1e18944dd80c104ce09c438188d70db904ce194813283bb0e5c1ca80770ab613d43c381dd0f06003427c877f07d627c401d803909ee163c06382b50eb90fae3c3878f00ea00d40068003006e002c49580150912182c1eb84cb0eee11bc1b483e30d8e10e422185eb0f150f862d3878683bb0774163875083bb1e3c3c382ab00ee01d4036803b001a000c01b800b05b213ec3bf858300921ddc1f58411002a122430583d7081e2b4c2c683e112b22fec3c5844303ba0d9426e81b305de031c334875d0e2e25d457343eb8f0e0aac2c1877700ea00ec01b89b307d513d603b83970ab61e3c1ca8787055600ec01c800d09ea008416389f105b213ec3bf85a30f0e0aac2c1877700920b6403a803b001a000c01b800b0822005424483d7081e16345ce84d906ca06cc1c38a5f05dd0b1e3c7878700ea00ec01a800d000600dc005892b002a122454682c70eed13ee15581e9167a1bfc37987070d2601dc03a806d0006193c4ac8bfb0f162d1c5b981b30eba2e2415944cb807600e401b89bc86e7061c01a803702150bbe024897085571d84006800300162e9c15584fa85ab162c2f485e7179211541d142ab80721d8401b84cb174e0b543ae82ab05a2162c2db837305de1d442e687868bbb033408581870e05173601b803905a60c3c014803b006a0034001800b125625f400a877708de18d45ca842289970034001800b0e220034001800b0ec2132c27dc6e3065e2ec2265c00d0016000c265860b0029132e0068035006e1da43c382d51256132c3ae437385561e2c3b482d50eba0bf41b987770ec200e401a800d006e0b4c197878f0f0e0dfc3bd892b0997031c4f843738ec200ec01c82ef0ea225f43c342ef85aa031c3ae42d58ec2000c2998ba485571d8403b807500da00e40068003006e002c4ac829905aa0c8c388424f8a86280a051c6950e821a1c05182b08043008445641338b921802088c163021d008626580211322227204fc5b102650136183852712b9008602689a106e62004026802105ae206a010c021115901ee2de88e68043008421c87830b4e1054449807b115e027c36486e910f622c4424848f0bb9027e1f1802108720dcc40083f9019a0da43e485cd114901ee424848d0042169c2e789d30c1a0f5c20a8893087227a403d86e7092621ec23488b1065e0d44521860480f700843068373009a10e440088d5137e0aac41985db05322dfc19185a9049e0bba026c07b0f5622b4026881b09f6169c42489390646041c1a6404d90920dcc400828109f622b403d87ab004201342e18bfb12060ed41fd894c809b01ec3d584fb013e008421c8783115e183402688c10e72178429387e513d228aa026c09f06e6200446f82b10fca06cc27d807b0f560084246878308c627a4026813b022210c43ed89f3048513ee04f807b0f56008421c848d06e6200401488650f061e04419828309f622bc30689bf0b621ccc39f86890d2a1d0434388df05621f940d98709033622c4424817908c627a44f986ad0d191c2640d807b0f5622b404f8373100213ec45788330506008421c860d137e1cfc34388df0fca12343c18463109227a440988b106fe224c20a89ea89f70dcc40088ad0042169406684fb0f92173622a845d12a90bee1a482670fb603a408589b105a508fe15885b70145027e03d87ab06e6200417d8849115e008418487c9030e0bf441983070fca013409d8431091a044400381230e1227cc3c187db009a0084246823f0486117c10a8023075a027c03f42fb80f61eac456802105f625cc42442fb86e620042e185cd1066117417d87c892e7240c1fd85e517e625364b988b106e62004481846f0c16008421c83e307ae1b1c1b488a5019a14c43e48455129925ce010848d02f22eac283894c8adf0c8c14c82ee87bb0f7413a856e89971eac03dc373018e2002026c0070f06132a010c3731002008406387aa80430dcc4008021115e212402680cd0f91) (q (ReplayFast.packedGroup 6 0x5415a406d80da1e9c0ab81d5039e009415a889b0fc20a4c296801f0b620c041b48be115aa10e422687390f8a10640a0454f8aaa2fdc27945298b56149c13885470c0e29d220cc1570bbe11340c487c480db01b42a7889a82ab149c138830b12ad01b603685290fc101b60aa815700da17b42e780ed0dea1ce420c8a391261157e16c8682883317b40ab85ab08321754016441982ae03b437a87390a5a173c51c85d680db055c42288a304ba05543bc885d10f2069c00f806d061e0cbc40b888d05b20a242af897b07ce1a2c46286f3018a0da4315852b0a3501b60ab8a0d06960d3416c81e904ce28ec3f0827700da180c30285c50ec1069e48a83290eaa17240d3425d8b5216c407f891506521d540d3c34b0c02069c117825c82ab21140ab84190b5216ac2d888a301fe168c14983290e860d2c0aa834c883321140ab851f057206cc07b85a708320da4024899f0df61be433786b7070e1cdc45c82b505260054364801e8e6f055c2e78a390ac6248c10382d9102d1cc62268be08dbb0ae40d989128d93055c1808a870fc1005614a82970029193e0df8a5082af227c2d286c90c9e2e5c0ab87fd11420ad415c858b052a0a5c2f28bf3002a13540e7853e8d93055c3fe86bb1141193e0ab87fd1142193c35dc6210bcd1a3616c8659966e267a327c64f102e228422e845512c6227c0ab87fd0b7e1794298889b0a2614a43f0827108720ae40d985a706d2267c37d86f90cde189c1fc83e3111e105452987a68c9f055c51687fc8a9f242c59888fd0029055e2a7889e81e303c40b18157069d17f601c82f08beb09c432c45e191361f842918a0e8bbb0f6c31d454f8a9e22822b5c3690a99153e422854f0c2215ac2f385c10b7e258c066898d0f8915ae44d8993111e0f8c1b4854d0b8216fc4b1845d0a05156e16b8b0a8a9f153c4228611019a1f144c68455142a258a2a7c5e70b8216fc4b18537178e140e06687c489eb02ec067883489bf26cc3fe44db927e2ca451743d98b6e0c5c2a7819c808b01141ec44cb86121b0a21bc6d111a62e7a213c32316f210261a6825302ae026c01b42fb87c20dcc0bf82e88257003c10b80070255000e00182fa8677000c19d43e1800628aa1d1c0031055047e001811e873f000c499439d8006296a0e6c00303990e4e001892686e7000c2fa437180061d621b1c003086d01ce00180728097000c0254361800621020aac00302a90406001810086bb000c3a6433f80062c8219bc0030ff10c9e001855a85d7000c3ee428780060a1a174c0030fb50b9e001835c85ab000c1b142c780060e72160c003073d04a600181288557000c39b41dd80060e4a0e8c0030e6102ce00187be8163000c3d1407f80061e7a03bc0030ed501d600186ba80db000c4b5403b80061a3201cc003064d00de001807e806b0bfc281402b897613e426d402780060eb41da805d024204e43ed842704860b9c10a82eb05d2009c03f4021800616dc18a828906c20d8c1af86890e82193c19e897b1356077c06884f70e16103c2a084690bf90036221860d06d2147c204857b001715fc2b54003974e0034001800b00561c8c3c38035006e00e4377802113261c2c01d85dd0e1900ee0068003001602cc00a81dd07ae2a34371800b001a000c059801506e61c0c22282b517122ba415c827105fe135448087250c1a02c201cc00d0006002c1f0803b00721c3201dc035001a000c01b800b0bb900e63c3800d0016000c20a870b07c60da4059801500ea0aac01d803906e61c0c22283f90d8a1b2c36488d3118e1ad4374833707ae21ec37184cb0bc20e8c0368353069a099c19480ff09ea1c942f285e70a2610ac5a1856880db0034001800b016600541eb816b12120ae419f87248057000c006800b0056031c386402b8006003400582c70e161e1c015804904220aac0f4859d00da01dc38882d903a21b7413d8271040a1994344834b061e2c9416041d1801a000c00580b3002a0f5c03a8371007600dc0e889890b1e162c2c88b8909ba245c20785130e4a11a4221860d0b621cd2015c00d0016000c377800300160034059801501821c0c063870d06d201243b8802b07ae2b741c387250d6210ec0d981bf05660b5436e42c787f603dc0598b1f0f0d02ce3c3800d0006002c1f08411082e1c2c3918711058e031c38680c10e060ae40c681db056a02cc1a68293046a15da1cac2710cd500863bf839500410cee26f833a8ec3137c521475d89be29aa0d2c4df03491d663b780208ea3137c477465f8cbe008221ac4df0869096626f82588e431c84010417182e20082279c4f3004107660ec80208e13137c435463589be21fa025c04b0041045e08b80208bd3251c0104335866a00822f0c9e3004117364f280208b471d8c010417989be05e22adc7f50041156641e80208aaf218c0104555922200820fac1f5004107ce0f9802089d713ac01045538aaa008229dc553004113e627c802083f3137c0fc44fd89be156227bc4f7004113c6278802089d313a401044c789be131a260c4c1004112ee25d802086fb137c1be44fb89be13f2108c8ff004101d61f0800d04221e1c20b89f10016000c3b4807507720ed40608703031a05021cac787007600e4536421184220034001800b002a01d41da839509f61e2c5148075001a000c005801504220e5427d878b0a7a) (ReplayFast.packedGroup 6 0x10ec358838680cb01944414067830600da032c1770492055c44383c1077e01942218aab0dca1ba436886b30952143a032c38d07160e24034806700ca07ac1ec8177071a0e2c1c4806900ce01942d3822f079621620f5c38d07160e24034806700ca07ac1cf885882ef0e341c5838900d2019c03281770b4e0f2c43a859b03d60f620bbc5750b4a09240bb87f702ae221c1c6838b071201a4033806507860efc22186c706d21df427c859d145a2042124c157110e0e341c5838900d2019c03285a7049221f40f5828510b107ae0ab888707820efc0f583690ae6147c52b42498b4a13e41e288750b3609221e2c157110e169c142c60d07950926117821103d621f2117c157110e08bc14287a082af055c1248883073f0f2c2d3423b880617aa0abc157049208ec1e08883107e16944c987a1162628bc35786b30e821c5c1e2860b1116123c1cf43c584760f0c1e283bf15061594440888a8957123c2f24157910608ec2bc857102ae1c1435b824907820efc254c99315621e82124c8750476166c124887d0962055c38286d909510926124887504762a34445848f107e0e7e48085e717e614c40bc839e89530f0c1e08b588493220c43a824905561e82124c23b0b3608ba0f5c3c307820efc0f5423b910608ec44585bd071a0e2c1c4806900ce019443b84390bca144c12483d984221df2124c36907820efc41b857f14ad08ee254824904761fdc1e183c5077e220c1598a33122a169c2c58811105217942cc85b707b2144c3058b06895309240d988830b4e0f6430583c507820efc1b481850702144c2f586b108720fd21ecc3c307820efc1e5887507c60da42cb86d484930e34032806907120e2c033877d0422220a0bacaa9049100862cc802081fb03f40ba424d8b360f620a6c5b70499051e2db814c828b051c0a244a7847613b20f2c59903c90e662cb8398894b165429444a38b362cb2250c5231011127e2cc86f6893b1664483448d85ba14ba0cbc48d032d1186246846088bf123422f4489891a1222243c48d090d118e2468462800712ac0014495894a000a240c4a9000511fe2538002832306440014195832a000a0c0c1810005060e0c1800288a7114c001445188a2000a23ec4a30005064e0c9800288b7128400144138826000a22cc49f0005115e2408002883311f4001441788fe000a208c4590005100e22b80028803116c00143fd893a000a1fbc41700050f2e2088002831b063400141d180f201bc0e8439f8026004400486a28477220c0bbc23b02ee0f0c1e083bf0052169427c887d132607ac43a438589d60b32192c6850d6a15a20f5c3e303d50aae4c88002850b169c1e183c1077e105420b887500060f8c221860d081505de441885100ce01943b683c3078a0f041df8029050a21d450f83e30dae1b4433e86e5045e1b5427387a106d6078c06680bb07ee264430b80030cba05dc24a42859106264c11dc0c70f4108be1e183c1077e01241c286af0da2234c1fe857f02ad07ce183895a835f0c1446e415787820f142704151862a197a051cbdb019e0a1201dc2ab047500560be835d05d22f7a001c003105e0544422801500761f12036c06d073e0d22036c22f0555005644f8015019a1ff201dc3e102fa0d7417483250695000e44f84010f4e00ec451884502ae173c51c85b1035e0544110885d0ef200543fe828305fa0f2c066889b0f8a061c03681f315a61cfc05188170cde0c3c00141f390ba21e40ab80150ffa0bf42e7803b147225fc2d88aaf16d21de44518029050606bc35f84030cfe1a543a0814d012a2a3c55c86850d6a0f2c44d84010f4e01b41ed8944807707cc3fe80cd080200ec3d34403932e02ec5ed403b8f8a0544422818915ae1f144228189007510060f980c70ff906be44f80150ffa0b6c3d381af0312140a0d7c84506a6227c00a87fd05ae205c42282db0f4e05440ab82e904ee05fc074832d01660b4c167882f0b1606bc2d882fd03f2043c5fb84010b4a13ac3004401802a1ff40ab85cf147205c444d81c311710bde3658579118e10ca051c283005216c439980a30e7d09ae28f895c83370a0c17e85b1005226fc1e687330d121a543a0819a82a305443fe81f3802a227a0d5c6c1040a010c30d41a183f20b320ccc18f064d054644f86110baa205c0ab87e1060e00a442e87790332226c0a885ed0c0e06845fb841502e209ac44741a182ae149c183855504e2255a0a8c8a302ae18442ea881702a22edc06681ab0f89054630889931146066444d81570fc2149c30885d5102e03dc183802910ba1de444783e30342176439986d104220ddc396840101a205444a0882f0506238c25c80e08343040c44781570b6220bc14c8941034203440ef8403097613e42ac81f503e624ec10e82f688070ddc5d0419983322112153c299034106660cc87e10baa205c30881c702ae0c1c45c85a90b6216ac41788a317722dfc58e850d0b4a13ac58d84fc83331f843088199038e13240ab830710f221743bc85e106d21be43138993111e0a9c1f184b50ba20fe20ccc7e1038e13240ab85270c22175440b83070b9e066424b8a39176e178437a873908322a12135c3770a4e16ac4ae854712ae1ccc57c826b04e6234c20183d3049d175644f81570fc20c1c12d82710d0a231c2f081570cd60842036c55517ee05c200ac2b900da))))) (q (q (q (ReplayFast.packedGroup 6 0xaa280c0090bca179c22a85d0875f00242808a3284771f9c2ba82110fce17841e587df0476144c3eb802b00920ebc3f1423b8b721fa411d85b90bca1fa211dc5bf0b8208ec5254575805615d43f385e107961f7c2c1802a8ba314c44f345b98bc21f9c01583cb0fbe16e410885830aeb1f4c06385748b731f8c28f87e707961f7c3eb802b00920ebe06383af0fa615d651687d0875f1f4406087b3031a0d4c13386dc82cf0fec2c18720805700ac3eb410982ce0642015c7930fce16e44c987df07c600ac3f585a5091e17e4084867116260d8c1d783f190ee2fd42ba8900875f1f8c2a6834d0fa20ca42e841098422042443b8bf51202115453941098bce2fd40bc8460805700ac2fc87e70b721e4c3eb899302120fc410841098bda04243e983af13261f7c23785990c1618443ea8423173118464968bfb076a15d21d7c7e313261f7c1f185ed030e0d341a98255075e07ac1a28bef0fa219c42a643af830e0d341a982550bda170c42f41098872111449687b3030e0eba015c5f90fce16e43c989930fbe0f8c30882110ce20f5c084860b08de1f5c3638439088a1ecc2f385eb0b1616fc015853e821304242dc461193260fc4084c7eb02121f5a2fcc5f90f2513262648b128bf30aac3f345b98f261f9c15587e70bf21f8c2dc83d709f21fa4221860d0f261f643ab89930fbe0fc438483e306ee1fac205846908e21f5c2fe87d303d20f441b5836709ca2ba435786e50e261f445f880cd09360a3c276460f86ee110c0e4836b06ce139442a45fd865e180c302858b0b8a25dc27e45f9801a1fa2272c59f0da2234c21b89cd09ca03740ab43d186ee07a42cf83e307f21b1436586d111a610dc33089cd09ca03741c08383097212dc1e880410a1917862d387e68bb31b345e245b98b4a1f9a2acc88914ad006e180826b0e661cfc39c867b0dea006a294cba31281019e294806706a114a60ca8350833b0ddc2a3819c899b0ddc0418884823b21cc0df89a48233047408c83c288f316042bc82e0865b0cb43dc44358e8a29921dfc4350f9d06462158486830306440c08036873b098c3ae439785122b1c18a849d093e26ac23c8545077e1b821c9c7ed068f0d1c3db436380e605fc2a985a30662171c294860485430d4c1a68077065209e458280fe83a30f8c1bb8836827318344e841278b9e0bf418484cd1072001c3e7403b852e270a013cb31121623f43714015854217f40938036800f001c01383970742086435381d10dc601741ce803b0a6a008c00a813906c61ec422f855886c7001c013839707421a9c371821900ba0d8c01d413982720e4a09bc0c70f61009e0138015800e16e40c38393026e1ec409180150dc60d8e0e7806d818e201a013c027072601b41da8bc3085a10ac2f0836280db009c1c9806d0d5a00e42ec82ed046204ea036c027072601b42f0c03900ae04ea013c1251786001c09180270dc517660038987048608f402e82190dc627545e144f189f212ec27845d5805227022c4c0431231159622a8588844f15b411385648a3b0034155443f86ee1ccc39c86d10d66275c5b180d114250dc61b880370b1607d416640838a8e234c56c808311ea139a214c32f04a60984513845b0c090f1e18088be810b11fc1d68002806b182c4a588f7149d006e3a08695060216ac3038523037e09c45768aff17ca0f1c28e8a990756134458185810afe0214547801b028e2d9c2548035023610fc2f884288237046c08e850c8ba3061c15c8361069a01dc04988d10aed026e04d81968aeb14fc1d08460843f060c0ca82e900ee0d2a02dc39706960cac02d80b080ff0cdc198807f043d15ce0c18195006d1566085811508260d3419180f48aab07a402482ef137623ec0de826904de0162294c993090d135e1e58102884f2dfc213893887631144201849080131884004401385b22b4a004c0090bd6161c00984d7076227f2009c555002600242f5848f0b8216fc27c80c70ae215644c989210a5115c620182ab147d1566066843508ba2a344b34555802600242f5848f0b0e2a7c5e383b108061ed426b84f91782264c06087948a73182c4a1452f8c162cd2294c0cd0f2106ae01480c70bf21e6a032c065035513d603284f481fb019407e451b80ca18da04ac065012900d603280348877019421d450f80ca146a286c06511850db6032836c8a07019432d401980ca0062277c065106913b60328a0089bb019451b44b580ca233a254c0650c61029603280a487b3019434f43c980ca2c321e2c06515350f0e03289048783019430743bf80ca18621c7c0650d790e36032838e8717019430f438980ca18ca035c06500d50b9e032886e850b019435f41d780ca186a0bbc06513e9055e03289b680b301944da402b864e061c02c4013879218844018009019a05da008c195016100262df85c10056135429b8011001229bc2d283a8801300ac2e085bf0a6e00240098539054a075a015c48f0b8216fc1428389071614dc008801300120b9c01580c7147e264c2d3815712cd0e2e2e085bf0b0e13742f583b109dd0cd62d3843507ed039616780e506690e261e485870b8225a448642858b8216fc2c3899d14de24341144249951e29ec1eb8381070e011c31d422f87ae151c57282270ad907ae03c885a82ef2f1c3e54157951a0fda034c0650fc61d5c338804907ae) (q (ReplayFast.packedGroup 6 0x1c5456f8ae5051e063a046c60b08860f5c2ca8547121e11b423988d5016a175c28b80950a1a078c04640d3888616dc30586af0d621acc3a088d50dd22a3c55785d715be063a05ec4430c1628bc26d86b10d6605bc46a86e90e2e2abc2eb844f0a2e138c23680950a5d028606087b5100a02843ff8a15001208ec5f98440814301240388807008a16dc06087b5015a182c1eb87f10fe61d6c1b48be7070e00ac35786b90d620e8c34486950e8218a421d80c50fda127c0998ab70372127414481e50a8a034c000846d0c2a0b92022c0c10f6a01c4403860b01fe01144028bfb125a170c22e8455045229bc5e485f90ffd011607f8071100e02b405e87ed0c160f5c3f9875b001a1ffc050808d03d213e42ab868f0dd6011456f80c505cd028622180ff00e2201c05680bd0fda0284060860b0fe61d6c138827504da06c402280d70a36075c34d86a9061a27dc39987390d6628bc06283570a8e120a0d8c4430b56182c345869111aa1bb455785d7089e063e28b80f8817b109c3f8408d888616ac024860b040a199c336866911aa1bb438b8aaf0bae138c2974045817a01c440387f30eb60124099864d0cc201141b4891e808b1d6c3f98071100e02f4099864b0dd2193433086250c8e234c3ff818f057601141ba84f30e5e07a447089bb0be217bc046418f8ffe1d6c3f98071100e02f409986470e82166406280b5031e0b0c0d8872f0afa077c25a84f108e62dba0c7c599063a0f1425a8b82826701242cc8be3156e031405a84b503620a2c16240bd81fe02f406dc4df0ff502f605080bd170e03043da80db100a03f6200892c81b71fc41fd81030576036a05ec071100e1fc4050859905761fcc3ad86d3118a02f440280c10f6a063402481670ffe031405a850e817b24b4200841c814301c440387f30eb611bc07e8727100a1b4449686e51179002e1b485ab0c0e147c005824080ef0da446286f3018a119c1fc40718fe201c43ca875b026608442d3899307ee1fec1eb83e306ee166c03b85a90b9216f43f788050c1a110c20584690bfa1fb40f4860f091a061c150407780e21e54099821113261fec2cd837707c6169c1fb83d7014220143068443081611a430180770652063c3f782a1087e24ba050c0710f2a04cc10889930ff6169c1fb89b9172a00ac0e8836706d628540ec80a109fa0cc430d40a18b021fec2cd875b125218042ff85750fda0c3c234841f03d202f40ab80a105910766138859b06ee1fcc3ad81d90d5e1c4c5f8821d125217fc3f6846903d20e6c396421d8b360ddc1eb854109fa15a427082450a321c145bb86d90e5907662cd83770da2234c580872c83a30ddc1f18af1171904ce03887950ffe169c15584150ff600341b483d707c620142de81d106c62e541fc86cb118e193c082c337005501c62d387f1026604143f68071042217f422d8a8480e31fc408287ed065e04cc1e587fb0eb61ffc26884210d620124510837700e2181430185a50b160e12038c7f1020a1fb407b813307961fec3ad87ff09a21084358832f009228841bb81d90bd20da41c383d307b6147c3f9845b08ae289c150837104ce0ba4038802b043a193c0df85290df61be406280c10fde19ec31383e50781041609983cb0ff61d6c15d83ff0ffe1344210868b177e0412210c36907c6231437983f907ca10cc06280b5089613ba1ffc2bb02cd041609983cb0ff6160c3f8813307961fec15d84d701b713cc3ff83690b3e036c1f187f30eb6012406280b501821ed40c6850f0d8a1b3c36586d10c52198446383ff020a0e1c219814907b61604210450f86d20f8c1fc84390896143c37886f90da21adc1ff838708d20f3c240461b90ee2fd4217822882671fc4099826701820d843da448383d2167434488d311d2238425c80588267120c09987ff00920f5c30c88050b7a2ea41b483870d62179c46286f30d55186628f8138890704cc3ff804907ae2a82099c2110c321c7437687130d121fc41eb81330906201430684431212124c0b584690c36180c2e28761069d186e187832f06521fb45df8abd0fdd120e38b86b3145e0ddc3fd85bd120229bc3ae84830662180a30cc3d70266150459a85690c1a144c4808804826708443f880f7176604cc3f783d70c321fb45df828903d226ec332866d0d121bb44bd830f140a181440284690c1a2df230cc9290bfa162c2028ab489a31fc440285a707961fec1f183690c3210e4228840307f22a7c11486cb17522f2446384d1037e00aa30cc5a707ee1e5440280c10f6a06340a085e70bd60ee454f45dd809228842ee838685ef0f8c1b483f905ee0902145c28b078901962a381e90b3a149c13884a50ace0c6c18e87130e3e1a2433781f100c9185e3058afa8bf32f9c0154559869a0d4c4ff816304aa00da258c193069907461bb84b106d215640e845e1919a037c0eb45d588da2d4a2e8c27312bd16e65118a4c8b5f1ad457241518b6e054210dc5cb053e086a2bac5ff0c020ccc2434421896a0b121cbc49d08420e5a0e6c1cd056d15762d685af0509119e2bf83e708131574287428d851a119a11dc0090bcd072e204834a8193072c184876501922da41424069922a03fa015c02b047601a43f4800d15d21f8a015c02b018e1f42280c1e90ba901a6015823b0aea1f4428082b9036601a22bac0c70055140628087b30182) (ReplayFast.packedGroup 6 0x85c01541c18442076a0dec22104f50186030802a835b14f401541a7847a00aa0cbc243005505e60e7802a82d709e4015404380862a8a0b2c1e900920bbc2aa89bb11f606f4397826f04d2233426781d682a7098c27e4127895e161208fc0bb0ca9045e1fb800308fe0eb41ef40db81b600aa080c215005503260a988f08113049c427408789da021c044820480ff0c042d8828903d225ec345868f0d2e235431282df0bbe089411181fe80f30a0403f81b70561019e03c833303d6019a03fc2810562070403f409191aa032203fc28d0c8900d63d6809b17e6179c2d2803500fe13e450a817901cd01fe01a81a70b4e07445d9809b0f5207cc2d1811f020204a41f889490742273c0b28337012201fa080c09b0b46179c485892106c20d7408b80930aed00d604d85e50bce07443d8860b006a24842988bc9048d00d62d2809b03a204a401a89e1020100d602d87970f621e6418a81d10136179428983d7006a08442f982b902cb273c2d2805b0136179c2158bdd0bca0e840e881cf046e1c8c1a5835307de056426384e9032e17fc4ff41298bce2fcc2304101922a18445fd892d039e14f4119812908c1026e00487a9013600ac2de87b11346074204dc0090f52162c02d87970202026c0d981c305661e52080c1d10b7a1ec43058a3f0a7a170c3cc87a517321d2c2f586ed1179026e00485bd0f6228fc29e85c30f32016c50c809b0b4a1eb204dc3fb0f5207443058b130bd610e41fa83690d621d14124405b83a21eb404d879b0b4e169410887a903ba01ec3d8860b02d6162c2e18a3f17662f9c0b2802b0a26016c13b8279020105ae0e887ad01361e6c2d385a500f61ec4305821103ba1ea45d4816583a20f5c4cf8be70df200ac37683a305d61e440b58bba80f716f403d832f125213ac16682d3053a10140b2409b86fa07dc04d87a881df0a9c5dc852904c206b40fc409b8f5a169400485a703a208ec50a8bf30bca2ecc49080e709a610b4215840f0b261e6c07782cb0696026c1a641f78f5a07ce26485a483cb09c459941dd83662824519879483b302c41a541d18f5a07443cd41d38942232453841d183a2074c3d441d183a2179c2c58a3f03b20ad43ca41d9819a1e445e3818d131507462d3836907961e941f1843903a215c41fc8bc90d9600ac463864e83a708ec50a81d188a2100c07341b9939e00aa0d8c211108d067e4908790833b1144201861c831f149c0f9896c82eb242c1d482b882e3149c18385d90c2505be57a899682d3080c10381df04ce13dc433834a82bf282c297415784e225ba099c3a30055036e004891681b3022c3cd40d381a60364231847d0b4d03664e7818d12160ae40e780d481a70d341a982e902be034c06d846281ab0774163845e81a70bac06989cf06a609dc0fb834d05d2057c18783e1066e0a941cf80d501b2036e15c8235027503662328257003e0a2406087c30f9a1f3c16c83e30b62181c4c78ad301b10356060839281a70d341a983e1066e156406d846301a603543cb40db85d2242c0cf8235057103561a6835305d20f8419b8559139e034c06a84530822242c0cf80e700ba0b0206ac3e1066e15641a980d30f5e1ec4303839f0f4a0f8c00f85b1138e0a244e7827703ee10e4232879104ae03541818ad311ca036625785cc81ab0d4c1f083370ab204bc232846304ae034c06a87af05b2207a06ac3e1066e15641a9834d01a60e7c4e389cf04ee07dc187801f087203042d883030f2e1e943d8828907c6181c4fb88e50e6612bc3a084ad0b99034e1fb810e817b12dc28240a1808a200a046c447155901c625c81e310590116046821100e2201c3f880450fe61d6c3ff82ab09a21e54303851f0092169c1e587fb02d20bdc0608369084210e4225843d0f6a1b4c35887150e8a06341c383cf07b6120423485fb01b205d2046c04500e2201c3ad808d0f2a02843ff84d10b4e0f2c3fd89a708421bfa050c071100e036c09987fb08ee02343ca80d5100a181c1f483770b56151c2ca87f10fe61d6c024858301422d943f680d1099a24e405e836506ce0dac3f788f309ce1bfc38080d28267011426f40db81aa201403888070c0e16ac0228a830e961b6439680da81ab02343ca8071100e151c2ca80450fe21fcc3ad85a707961fec1bb83e30092160c3f680a70fde16dc06a84a3033a093436b83190cc219f45b184e707b6078c5c2838881ab02343ca80450b4e0f2c3fd85830fda01c440387f1014e1fbc02483770a8e16543f9875b08ea11dc05080bd09ce1c1c37f87050cfa1adc5b18383074e0f6c1b2836b0e02034c3a4813281a702343ca80d50eb6055c0688071100e16dc2a387f3061e0c5c16783c301a6163c14e829b0a0a144c38681d3005504ce06a81570b6e151c52785610ac6034c12282510ae6082406bc2eb0055034e1e1820f079102f606887f303be078c0f382d105a60a7414d80b10e1a020400b83c8814301241bb85470b2a2b644eb88cb0d5e1b5c0f38b63070619f41d383db049d02361558045808a1e540388807011a264c5e0408d811a084400687fe811b01c440380450f2a182c1eb880513261fec5e0846f04221ffc1b48be707c600ac363843913b62e52022c071100e01142db80ad0c160f5c3f9875b00920284221800d0ffe02f41ba81710b2a151c48780d3070e0d9c1b5808d0dce))) (q (ReplayFast.packedGroup 6 0x201c03687b10112029c066805913f6003445582bb005221c43c680070a9e20e40f485b1125e183c03cc7330e7e1a243438078826f01b43d888b7116a009c4038993113204dc1f1848f004e201c2f38565142a059a069c70f03ae154417940a7814e034a099c133026f033402c40a7916a01b43d88137014e016401388070c1a22dc24785e51326179c44c856507c614c40b3c56b115501b6013806c826f009c4038137055622d20b2c2830b62063a0aec8d50145034e45a80a71042009c40380d3026d04e65ed899681a7016442780d3026503be39a849b029213b2069c0d301de22da094c2710a4e04e2077c027100e02242d383f708860f5c4f740d3909e04cc24785e517e60dbc2f38bc3080214c45f388aa81230c243408090814f009c4ca405184e206ec028408b831a0162013c8b5004e1ec4053808a804f22d401380d311560e7c1088899145a06e2069c8b5004209c40df864f0df619bc5268a2d05b22082013c8b5004e22ac01081bf04e228b411c82b51042162c16c80d3116e179c21c83f51249034e30681690b622faa059c1eb0691029e01082ab014e01644858bef030e0ae401382b50352070401280230276130c0ae810a814f04bc01080a7116e169424785e50252090426a82b8814f0084138852711da1cec35a813880b301643e540a3817625fc15f8b6901460a12039c8d50de62bcc2968b7080cf064c059406581ae01cc19582030695016603285a5162601643e685a70b4a019c3e780a70c1601942a387bd0ea6036c1df8271166a1054389871f0f221a24314866f016a1edc1d78045015a296205ac2d9016a0592053c2ab0f2201643e687bb073e01942d28b1302ce036c1d780a704e201141de801e80cf019402c87cd0b4a169c03383f707962c4c3c88167075e01ee063804480cf01643e685a500ca2c4c2de80d301b5019602c87cd04221f1c033804500ca123c1b480c70f22264c3e183e30a99019e02c87cd00ca123c3e7802100ce034c155406784221f1c01081bf00b21f342d28a510df619bc13882a500ca1f3c2d38791149a1eec16c807b0725019610887c70f760194022802104e206fc29189a3073e0aac3e18791145a012448987b680cb01643e682110f8e0da42d380c70f22264c1fb87c307ae182c1f1846f12361b1c21c80650a99016611087c70422083c022802100b2183430387bb0f9e0e7c03385a70556059c0d28aa7065e03cc214800e80b3083c022802104e2149c02c824d02721c5446a87cf0f76097453b4059841e011401080590556169c1e581670f8618d41f1837701de069400f80d11352027a02cc20f008a008429382710f7a1d4c3e785950a8e1eec2b3839f0e261f0c122879100b20e4c1bb8082849b083c0228021048f149c1bc402d8c0e00b2110c20f008a00840df82710f7a1d4c28e879100920884100885703be1eec16c8393084e2a9c00f801b0f9d088610780450042199c379864e841f0884107851d0f8d083e110820f13261f0a107c211041e1f3c110824587f60cd2107c22105560f5c306821100521d4c4c987c306ee110c1f189fb081611a43dd820f047a17f400f87b70b6207a43074221818e1e42061ca0b03fd01962e085eb03ba06b43e040598a8e16642d581e905b2159c5c080650e261c7c18d802111a616cc337804500e2030c2c48058843f147c32b419981660a640cc420f860e08f450341f3862a03fa0dcc5831041068602d87ae82d30bf41808021008903be23d80ee801f003c14e81a0820b179c5f98a1508a21242078c28915960c4a015c30f148d008615c8179056a0a5c0dc81690e4600840608702804304140f9802b05720084107821702fa0502010c10503720ad414b82b902f214cc0b4872305b20d7c163859104fe28b4010835306960d84078817d061e091c2448b55081e1c2a0f9c105056a0a5c15c8179037205a4391835f058e14cc2c5858f17de03fc01081290bca07cc1a9834b06c20d74123825f04c6182c00984f682d304140dc82b902f22ba415a82970dde0b1c2c5802102d204a42f2818703e60d4a0b4c00d0e49031640f80c50f5d059e3a88790818b160c44b407786d2199c46286f300ee03141f28a991592112c05a850c80430084082c1b9057205e448587108043008410f81048043169c1fb84d7048e08840b3839f03720ae415a8bef036605e42c7829701fe0b04391870b05b2160c02480210cca05a2110c2b5057205e4299416782ce28b44054167849a213c122884d057608842cc8bfd0ece20ec06c85a70796059c421844b084208e43458745072d09360dc82b515d20ae414b81790ddd09263038ad2848f06e415a82b9052e05e43714167909e181c40583cb10860bdc0b38846848b1ca41d882378b7e08da121c3690bb9088657180d881a721dc5fa85e508c20904215842f04220e742ff40678442019a015c0d30055090611085f2843f087c0154007800e00aa0f5c22103d508f617d802a84772a1c015412b825600aa11bcbc9005508d619d802a84670f84015423184422342114c3b30055089619f802a84472624015421d8442299a10cc7730055085e174802a842b284401540b3816600aa02bc0570055015602a802a841f08d40154205846200aa101c277005507de10c802a83e708dc01541dd8a6a00aa0edc2210a7d017602e802a839f) (q (ReplayFast.packedGroup 6 0x3460d58847010e12f42c385a509a6178c16082ca813303643f88bd90556026404385870356211c06c87f107ae034442685a509a61792068c3070c1a110c4f74099810e12bc0d880d90fe200a441d876701322134174879b0556183422183d71326210c1f1837705ee04ec2058abf118a11c423582eb0176033c15782a906ce18fc2ae85ad119a02540f1838c810f06ac4238087020a021c0d5884701b606ac42380f9101603643f880d11586264c4218767107600a40d8813b019a19d41bb8a8d07c60f5c0438009043a06ec08684690e5a272436b836706d6198433e8b6317e207f42738541054209bc13d8823090e064417c841f0bc6144c1e0410d801228540a940d181f2202c0d880d90356211c04380090fe200a441d876701a208740dd810d149a1e6c4c98843151a04e409dc6d30d621cb41c8836705e504e63408981022f0bbc411410d81b21fc406880f9101606c404381ab108e002433286670da21a044c08823018e1e6c4c98843151a1cb413782e681f303643f880870356211c0d882d703d203e42fa80da81f303e430581b101b21fc404381ab108e002433286890da2144418782a708d21cb4109884281f306c40f480d90fe20a0416b83d7010e06ac423800901a217d433286670cd21a2434087170a22237c113830f031e150415040d1810e02660d580db108d021e0d880d90fe200a441d8767109a07244058bff050207a404c860d08860f5c043851104a2053c07180d110860ddc1e882f706ce0dac55f84e502ee199415781fe81c70f5c22181e906f2151c2d589530a4a145c48780f917da057c4ec40d187f603643f881c9101606c43b3883b109a2ffc0f480990c1a0f5c043825101a2110c1be80e30dce124c234840d018e10543cd40e384a214440a781e9050200a446288d502ba02ec4df80c7055e038c0bb86410c8607fc1ac869d0cca12e418f88d303d9021e221868b0d1e1a4404886250d6a1bb4063828f092624240a48086813303640e48bff10162134168829911aa03643f88281036200a441d876707c60ddc04c85470b56181c4a98b6514c22abc24c863e813303643f88281019a06c42c1879b02c607a41bb8ac501be037406882990d0200a441d8767013204ec36d86d70d2619bc33e851113b227740eb813907b102661fb8003022e02640864299836207a41be80d90fe200a434586ff0da61d142888251061e034414c884306ee1cb412e84e708d2150414e42998796103423482210a8e16ac58741c981b21fc40e482ab17b1072642681b101b21fc430681c90427264c5ec41c987ae2134221802910761d9c42183e3151a0ddc14c840b039211a41b382f311aa176c4df85a905ca208a0f1c6fd0ce6078c109863885e70ddc37f82f285ef0ddc1eb844303920d9c01483e30816028c0ae88d305e71ac42a189dd0b410a662e98261053209bc057c0af0b250bae1f183f8836306ac0d840af815e0bc20d5c2eb05d21e6c06c87f1001a0da442681ab0c4615320d5c0d903561fc2177c26f04b1040e260828d000e13dc110810285d70ba4155879a85d3036406387f085cf11a415342e584de0a9a168c39f1085036615c80d9145a2b8c01081b3043a242c15a82950e22075442385230cb1054e0038153054d0b2e0d48490827711a4110872d108504be097846080b304ec02c413d827a0162163c40100b10b1620880588587114c02c417d82fa016202bc05700b1017602e80588317062c02c4187830e0162030c06100b1017e02f80588583117402c4125824a0162090c12100b1048e0918058856717b41a242b18bda122a003c5ff000d0a9e301800685431804003429d8c0a001a146c53b000d0a2e199800684ff0cc4003427b8682001a13cc553000d09de194800684eb0cbc003426f8672001a136c5c7000d09a62e2800684c31724003411985fe046203cc2d700f1020e2cb8082823f033408f422f86161cc2070c02f01c1063e305822e82cf181c0c74105801204120acc59b02cd0476138811c822305640884051860a0142038c59500e10236306808c84bf167447441cd8b22073212ec59513f1095e16c82ee84a30b5c280412b853e04aa055c021041d02a607a80a90155093e06680a080f300a403c415d8d020572126c1f705d9091620c800683970a4458a81cb059d08fe3a0869505060bf4014823e8297052c329423b805216c41418a908443105c0034001851211e417183110001083e11d8ae1056905060a0805883f701243d641b9922a242c1d4413f827e01620c7c5ab0376063a0d7c30101fd06a622a8058834b0c1c12d418d889614ac2ef40fb88a203ea08cc2df11b6082408c418988a2100c4b3418596ae20120b3c377086d05162218bc481fb193c0e986fb01fe1a1c0d780fd00b1032625386b106d20f5c1c3804707021d14373868b05ae059c2a5854501920e2c31d84dd10f503263058029019205145ad416785ae129c358836907ae0e1c3a287150d16070c3058029030a2cd42ea85150a4207ec04a831d0e31058e0c48058821f0454429810e826f16dc23780cd00b2061c1a9834d03d60c3c12a85f7006e108c04984390281028e33f87330145029e54688968113203c17a82ed02c602a2036c30703760f32013c5af0e75001e0538027100e0b5c03687b1116a0aac4278137088622d430683d7004e) (ReplayFast.packedGroup 6 0x6541a98093041a05ac0b0808104ea0c3c01980ff05fe21a43c280a10dbe0142106c2c702810586031848f0bce05840f1c5e517e6141c0ed41cf97e60a8a0c1c34d0696060c03a40e981d20cb40fc818d85360b3a08cc08b069d014629181bf0356125c34c867705be0144106811882c709a414682a081eb09d41a6406380c603d4459824f01821134043803301561eb40df852d0616064c0e780ff0b62177c39c86f5133d03d6031803301ea0084155810f0182040a088c2ab018e040a07ac0a1019a018a03bc26102c5018e043807700c60a940e5839280c7078c05080f500c622ca07ac0a1018e02840f180630556040a031c0870066081407f85b1050609c42968307038e00a432786f10df61bd411d867b0e7206342ef80cf07e610f41e088e300c613d203bc1e3010e00cc15d8215022203d43d682d9006622cc29681bf0f0a21a40248077149103d604582b902be0d341188485042603d2088c08b05560e7c0af8205069a06fc291827101fe05240498111045f1a34081411184e2148c0df83010d1a1e940e48110842b02840f1808700660b5c10281d301fd03661b480d883c7021c0e2c08b03c5000e44a878501ee106c024836908421b4c3588727070e11a4001418183b21e5a0a2cad10bbd043e226830b045e15ec08741358a4606fc32786fb0df21bd433d86270e2e08b409a88950442104c0c782a70a82098c2b4818100070f3c001413586d20f8c09a411187c6043e296836907d62f82081c1d10f5d035613481028133098404c403b8de623142bf83e7038a1022019c0330ffe033401d404b8e82099c0f7403b80661ffc02588a900760c1c29380d503da051206ac0d500661ffc45382db04f50356087803b009622a406a81ed0221043e01d80330ffe06ec423808b01aa043c01d80330ffe012c454860702ca298c41840d5807600cc3ff81bb042a0354087804b1152110c063816f0f5220c41378087030e0d3210ac8a7108e00ec01987ff03760814138883113021a1431282ab149a1ea2088c0330ffe012c02688a8821f00cc5de810f0221081604581cf84ee0d32087c819114e00cc3ff804b115200ec087844302e306ec0b8410f908e061c1fb810e822b016417883b700ba0a1c22f4101824a048422f80370202085202bc05700aa016404b81150216105440740d580961834454403b8076229a02ac05702820164092812308be085402a80d4820b061c1a4821702420bb4102805881ab073c06a403b809622a401d825b00661ffc13c883105fa0dfc082889084f3211c13c818b02fa00e414cc217069509e6119884684b7211c01987ff098a09060c381e386a60d34145821682231ea401980c70ffd03e609080f88077229c423803b011600cc3ff84c507ee0d4c08882168297022c119404b8096211a09bc5b50295026614f8098820f09dc150404b80661ffc02584c4811315a42a081968097229c04488190b4e16945898137020e012a09bc8a7011220644c988910556078c01987ff0052298c1a6883104ea182c09b408983c6229c1388033132622443ff81bb0112218412d82d7019a19fc34281870d1218941a6830f0e321cac06e80df0a06081a044c8a700661ffc044810593261312044c10500661ffc0f1811704820c1449685c3058224dc285856f011213140c38373069a09540de80970215078e08280330ffe08dc0d689370b8203340f14227858e17aa082cb2304f224dc113810484f70aac3d442798b821792113c033019a1ffa09dc2450275004606b8011007508760c38141021601640d489828427025c1dd40338066229a0e5c2750395076606b817d0316085c0ec403b86960d341018572806728b4423821305561ea440c82d9073e224401d88a90042087401980c101160d32019c30f04ee20c41808032843b211c10982ab0f520084060815f011607ac1a6825517de0aca109c03b115207f6221860d00420f5c4f78169047107b639d86b50251013e2f385e517e60904097403b8076013c01081fd04820ad42c581ec83fb18842f241ed8bce2fcc097403b809e00ec4238021056a162c1488297052a179440c86ef0a260ae40d98023004a09c40f687a91326061c085880f00b107b616c83d70b71013e01d88470b9e0aac0f6808b058e24b402741ed855603043d4403b8d76169c423803b01f6100c49b85bf0bca141c0b0802108fa0d341a98bef03d6095451682b282c3001c1fe85a68077211c010860b091e179c2f28bf3048224dc09781770a12141c00382a102920a2c0c5819106a600ec049816100b1078e2f285e717e607740d48936839310e40a0419784ea0a8208dc50d023616ec46d405580aa0ed41d68965032d06c645981e30556072430581b117ce084445441e3864e0a44066880483930c9c0c380b10b160724150835104f206f20e4c18701ad06c606b8327052220140668186835f09d41a841ab91821bd450d418f8442001a0bbc29304ee285a0b1c277054d057e045835282930a2c13f803681eb0454085841301e904ee13a82a6827306bc459411781fe0be4050410d84ca0282082c2c10bd503e609e820505d9021e043884a81b3070c4a8897881a30f5c4fd4099839e04ac09282f4810f021c2c381b101b21fc4014883b0ece02645618bff0556264c4218a8d0276235406680d1109a183422189bf022d)))) (q (q (ReplayFast.packedGroup 6 0x3402e82dd00060d541ad817b1799000e01680190036021c01b800d00ba000c3058021008a00cc3cb875f030e264c1a68815061e129c21a402d803600dc01080450032021c006805d05060b7411b80030c1600a401982d715a60c54030809b132603240178031005a1dd2030c5e70352073a02ec23701fe24f411e819e802306a4073400d803600dc0108045001a1e244368011103d00de00d80370156028201bc0c700361eb40438065003602ac0508869103a1e14008c003003200cc25380c90dfe02fa006c033001a000e01b801b00220084022808700060b5c16d80cd030100de1558011806e1eb4001808700360b64008881c806f000c043801b032602ac05080d704c9000e00182ab0036000c0438037032608ca01bc01b003202ac07f894f014200cc02e88b305fa00dc4cb405d803603640764003810e006c06c814b000500ee045803b0231000e00d8019010e036400181d90042011404b803301fe1b7c0b4803711b100ee07c82168007000c40e808700360042001c08701b2022c00d82330005002e0a0813f00c2017409181250c3a01cc38d400381fe0a2400c80970b56181c4a98ad3006616643c288690f5a021c06c808b09fe000c1b483fb001610f407e8243158e1a2c379803b06d903f600c860715a600cc14485990b561abc35886b702a200ec09340ed858e082a06cc24f003602aa04bc1030036031c047c0a1004222cc11b819d041502260bc82b680e7172c095405181ba178201bc6cd04d500b61cc82c8803700cc00c8087003606fc01685ab0c0e00dc1cf810f0116057c1a681eb04aa06f4049809d1172002c180843901fe04f42408125056100b60198271037e006c01b805100e602841cf82ab0206012432786fb0cde08040ef802d103e0a441bd8231146500b600d80370556040c060802c80e7006c01b811080a3006c01b8271006606fc29182ab045d00de00c89a3006500b6043808b058e089c2f385bf00a2076a00dc78510d2006404380330a4601cc2d58607001a00b40df82710c9e006c45c86f10df21bd407f830b0e821adc39c871701162abc2eb897503ca29f421c843d079e0f6c5b38285071e050c3548089011e20745bf832303ea0d2401b80930281023e2cc83c513d9022600c803308d211dc24a889506ae104c0fd8a2080e701cc0508a7904e200cc00c89a3037e021c29182bb00b21a343d6405997de0162039c0330032268c45980c70206033401980191346021c0c98073103a0d341a980b101260832039c0330032268c16b828101f901be20989ea80b3064c258835303d60954159405187720832021c043069a05f414c40438516085c0ad401582d6085c1018121002a042402c4023847a03fa00cc08900460064055403d8856054a011c24f0032021c05080230482198a011c0a10032123c01184ab035a07742f381a9018e039a011c0190482021a00cc2710066148c02880190c1a008c1858b3e8047014400c860d006609c429181bf007a021c22180730e2a25d42e881e5012e0f5401f80ff060216c404f821f17ca1cfc39c84b30cf61bd4115827d0412014c2a886a50c59006600c80230226009606087ae8033021c00c81cb068e008c13880330a4606fc012868d0f5d0096043801903960d1c01182710066148c0df868d0069008e00c80330a4606fc0438051004604344598993112e267c22283690df2189c1754023830e0ad45f782b9052a070401180250216050402c8431130500fe1308106803302840668087023a00cc028803d0142036403782f90a4609c407682710a460be40e380290f5e0b6c53881ab0cfe1a1433b86890c4a231c54c822d04560eac0c281b5007e010c104801900a62b1c047406f81b200cc050803d010e014402780ff022e148c138806f01db18342d880ec80df09c429181d3055a0f5c16b87170ad2207c2a082750362065c14e806f0b1609b44cc848681db0f5c4d740d98142021c0288033091e03b425585e703c6144c0cb8107000e0a8408b828b0322264c06c82db0685036636f80d881db021c01980a1009e03fc4b0818703a60d3413a8264811301440068032807b00cc0288135007a05dc32888ec807b00cc0288087007a022409a827103960d1c0f480ed05b228ec0bbcb45116503b63d785230c1a03b402786f501fe1ce41e34161817a1c042a1415b86960d4c0c58148826b021c04481cb091e1794289803d006600d41388b45103a0b64584411d81fe013e1308277020e0a9c1a6834b02b601d201ec03300a200f45a288b301da1bd438b8128807b021c04480510066123c2f285e7076a04740ed8177009e00f208ec48f0bce01440f180a88113014401980a10112266c1388b130dea1c5c2d2811c811300cc050808700a2123c5a28523133609c42ad83d70dea207438b8088823b1864459403d839620740f48187069a0d4c08e8149012600f410e411380a20436247804e8213017438d40a98542001c4c98108812f15040f24063859a2eb41694051810e018c247810d00a205240ca835302d6078c0c785e517e6076c2848161012e099c2f382c7051609d413b830f006603fc40e889505fe0a2405482d9026a0742054c48f031e179c00380a908d20ff458b811300690436247834d03060a7422c85e680a3021c13a8149032a0d4c0b58161021a021c03182770292) (q (ReplayFast.packedGroup 6 0x182c2a388d30e8201c42ea850c800300740058a81032603d4540801d0142002c066881d01a622cc0008015872a0012000c00501a622cc40e819310d21e1400a801709f603fc0258895000a0a041bb80a303d218f406e80df0b620bf406780010cca19fc4ec8997036e0142000c005019e0f8c14080290d2a1b4446988e316b2150c25c80d70001012e002837d0442104c2038101010a163406c80728017028400e8a810016012c052805f1165012e06d8067116603fc17e80050c0e16ac2a388690f0a012c44a837707c629845b2808307d211dc3998b69057e0f0c18b81e711e5012e0c9806e8017007454080a1049e00140c980d3116616ac2a386070016013418385270e66012c581400b81a6002c459405f800a0c1c0ab405581fa2012020c00506ee06ec14182d703d22f4405185f50c7a010402386650346014200ec01d049e018200eca810142025400288b300aa1124184801d0c1a0f5c3c2826505ae017c07f8283138a16c4399873b0e7a1a5435a86ed051e126c0b9816d00d61a84190813105c1015600288b3003a005c29383070c1a0f5c04e80ff013e16c439e8097135e1bb42a4827301ee1e1422180ee802f099413a8016803b22cc1eb88690f0a015403c881d003a017c07f407980aa0014459860d07ae21a43c281e901221a2c333871504a214444ec828f029e00741ec40559166183402a8275002e017c0724055800a22cc40e8395000a2074459860d10d21e1402a80ff05fa0bdc03c40a3800a0c442a48b1080f3001417e81e901ee21a43c28079088626fa04ec1870c1a0f5c13b834904ce110c4d64037807a00da04cc18701e9005e0028187002d02560508095019a018204ac0050b2a1e1443488b3014216ac30484430a8e0f5c1bc8097121e149428b847308da0264084873b012a22ea04cc0050c1221a43c28595103a0a0413280e2812f149c1838af8811305fc059403d800a0e8401e4081800a151c0404013800a004c11c408187ae09c42b6405f800a09d41308258805b00142a385ab0052203440a84430e8e11bc30b88eb0e021d2c2fd80710dda2b2c0704023800a16ac16b802300fa03fc1878104802b022c13b809904c2005408c400b800a181c2d5808b103a0994011807d01fe0c3c00582c50586187406c82190b96086c0fb80f9020d008e124800480372e3c00240178692080c0748216800f03242c7802d01120b52002c097000e28b405080cd00c2212c05080cd014222cc0118307000e06ec0148785000a0c3c19180b104ea03fc04085ab0506149c138860712ba2bb453a891d0e660f4c2a580cf0d2a1d040a384a8800b027405088b3004625840c98007060e06ec01488690f0a02dc002801700de2254051801b035e08140b181eb0c3a04b4162805f0279028e13885270b56181c4ae891d15da2c0c39983d307b6152c2a286d10e8212a450189ed029e17ea04ec0a11166008c221860d01a1008e425800702660282003c023014a212c00c800680a7022c136824505860a9c2408149013a057a003c8b301420334003881d0142028c01188690f0a0b5c0788527060e06ec13881a50d0a189433c85f5015e081c11681df0082011c06a861d074a014c31780bb1199001e0118a8103260284051881d04da09141618007090215041e781c50a4e09c419281a482030914161847e81e3028c01181c48147008c05180a5801203ec01b85e48147006445985ab103a21a43c280a105020b5c07880ff05fa0c543038167014603340cd86890d2a08fc21e80a481e3008c42580a1103a0b5c14080cd0116059c11940a588960cf446080a51439035e212811e81a7002416385e68067242c02e803281930a5c06b40af83c206dc0ff40238032008a04dc0c10f59018600485e7017e277a011c0a1019a008a018c009017e0182011c0230062040442540318032182c40e859901420a0404d803101fe045c18a85b7150203dc16b89810cfe033434486950e820cf41708b99026d00c6050802315020334425818717f600c401b81a9164e1874092813e8137036c011c84b1166110c01180d30156183403685b101fe026c130829304ee164c05783ed0191034e01188b3015616ac304844300db04a429388f8804722cc221881d01420b5c0b880231502207405080cd1166183416b8029088621a43c2805501fe0bf40b780a302ba02ec34486e70e2a2f6c4c280f101a6075c28b83dc80ab061c13082770132005400580550229008e40e80a105ae0a0445984430c122a04036881d1166182416b844310d21e140114033857200cc3924101801202fc027806080ab0154080410d80660ae2072c0ff0376059205bc93501c9007617e85b10506183422489c5012205bc39986e7003a06dc05b869502e6126c466813102da0b8c170824b03ad042e11d88248213132c0ec40238336008a083c015034d03f60dd8b3a800706e400140f9844a000a076cae70005036e06d800281b3289400140d78446000a064c1cd000502fe50a800280130024001409b8976000a04bc211000501ce4fe800280cb08a4001405d9662000a01bc969000500ce0ea8002806314dc001402f89b2000a016c4bf0005006e136813a803305d4001400d846a0662001c01b006e008402280cd0036021c0ec801b006e008402280c70066006c01b8021008a070c0148019010e) (ReplayFast.packedGroup 5 0x3e002844300061834008812900da1c4c2bc85b111a6097c07f8541007d000e0028003000202ac00c810d00b2242c02e8a8d13261c2a001c0050a8e000c000800f103a0d1c3cb881f0042002405f8bf314d209c429c80fa801f00140018001054a07a40078103011e0b6413889bb0cca1a242af823880270014459839f0189003e00285470002182c007802104e22cd43898741003608e2007c0010c16004c3d64003800a000400780170556083c001881d03e6129200bc0050002005c40e834702aa008200bc0050c0e151c0078001002e06cc076852704e2159c389871f11a619bc12e825706ee00ec3d64017800202ac0028001094a0c54034401585560062008c0ab0001003e0028247000a000401080ed000e13ec017851306f10036002868b0c92199c05a400b800a011c1ed89d914be2d8a000c001008a03340028001001a004406980170556002c00a80c48017001400080110556005c045800d001609d40d781eb00c6094c00781f901e6063200ac045002a031c3cb401780220e7c00040118016004404c800100160044027801f1326005c1eb800d008a00c43c4886d103e010444b4011802e00040228011018e0682008c017003a1ebc0048031125a02fc5f98010803b0034000800b008a0b6c07e86670d02013c0068001008a260400f401780021834006800b009e007c0f6809e801b010c005c001008a0334002800b0002264c00682ab008a017c0138009151a179c05f8bf30352259a006c0050002002c15580450052036c305801d1326003400f82830b6e009c0b480230d861124399873b0e7a151c34a874102161ad437681470baa2bec0a681730eea0e2c00b8ae50a2e0e32013c0a70009008e0ec801d8002011406680050002002c15580db0c1601140c3801d103e0b5c569801f020a015c01c401d800a16ac2a3800b030e000402282ab0c1603dc014837d004600b43af880d08860de420a83d7002e243c28b846917da103429780eb0e26085c3a081ee80170004022800b004e007402f8102804f000402280cd004d00ee1cf87a4804f0014000800b008a076400e81030f2e16ac30382d700fa2b4c187801f023200ec10b82c50586048412680e68017001400080450a8e182c1eb800b004e012c3d7805b0f2e09c40dd81e905ae030c297404b801602b400080450c160f5c013804b00aa19a438b8080809700140568001008a00242f2851315ca1c7c33780fc804f00142a385ab012d002e00283d70c16151c00080450052036c00e879d0e9e1ebc2d5801708860de4487851717da14bc38980bb019e002a00ec07b0001005e00285ab011a1494013400b800a))) (q (ReplayFast.packedGroup 3 0x46c4ee82bd0016014200bcbef0001003604d80078006003c000808b000e0084485815b009e01741a680ff061e0524049800d021a1c8a006c00505b2072403f4007800a003c0f480030116173c2ce87ad0f0a21a416c80490b062254110807701fe16c427d800702720034293827111aa177c4dd8439087a112c332866d0cd2120434481a30d6e02f41e781f114821432003c00101da001c0298064801f000c0078017004a00242f38bf3007a04ba008c0030021005e0028017000207a4001827102b6013c07f82890066002401a80bf05b226ec3b0866500560a8200bc0010042036c4594011916600242f280370bcd) (q (ReplayFast.packedGroup 2 0xd3400480750541002e00581fd0001002e00c8000800f0004003834701821e5a003c005001e001c081801100260e7c2c180090bce02fc0c44007800a003c2ce8001000e0034010839f0616149c0f4844d01821e743a787a506ee0f8c06580b9002e03fc14485b102c2177c0a2873306ce1a5446981a302b2) (ReplayFast.packedGroup 1 0x21c0018a2d0001000e0008007002a00040058033000a000c006827f0016004400380090bca179c3ae80a8801b002c00080070156000c04480330696))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h20 h32 h36 h42 h44 h56 h58 h60 h84 h92 h94 h100 h122 h123 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u52 := (R u56 (R u36 (R u20 Z2666 20) 36) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u20 Z993 20) u52 52),(R Z2194 u44 44),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,(R u57 Z1239 57),Z2418,Z3564⟩,⟨(R u10 Z558 10),Z1509,(R u37 Z2710 37),Z3787⟩,⟨Z791,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2927 57),Z3929⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u37 Z2278 37),Z3331⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4151,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,(R u121 Z1280 121),Z2468,Z3611⟩,⟨Z628,(R Z1578 u32 32),(R u56 Z2765 56),Z3833⟩,⟨(R u1 Z830 1),(R u101 Z1901 101),(R Z3024 u60 60),Z3949⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),(R Z4069 u32 32),(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R Z1127 u94 94),(R u42 Z2340 42),Z3424⟩,⟨(R u42 (R u10 Z453 10) 42),Z1363,(R u121 Z2525 121),Z3666⟩,⟨(R (R Z704 u74 74) u94 94),Z1598,Z2806,Z3880⟩,⟨(R u20 Z878 20),(R u37 (R u7 Z1971 7) 37),(R u121 Z3137 121),Z3970⟩⟩,⟨⟨⟨Z293,Z4091,Z293,Z293⟩,(R u71 Z1174 71),(R Z2377 u106 106),Z3479⟩,⟨Z514,Z1470,(R Z2615 u52 52),Z3754⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1703 65) 101),(R u56 Z2873 56),Z3906⟩,⟨(R u20 Z919 20),Z2064,(R Z3184 u58 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R Z2219 u123 123),Z3267⟩,⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1248 57),Z2432,Z3572⟩,⟨Z581,Z1519,(R u101 Z2732 101),Z3803⟩,⟨Z797,(R u37 Z1873 37),(R u121 Z2940 121),Z3935⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4054,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1095,Z2299,Z3339⟩,⟨⟨(R u65 Z427 65),Z4156,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u10 Z1294 10),(R Z2485 u128 128),Z3645⟩,⟨Z644,Z1583,(R u56 Z2769 56),Z3854⟩,⟨(R u65 Z845 65),(R u37 Z1907 37),Z3105,Z3954⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z4074 u32 32),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u7 Z1137 7),Z2345,Z3433⟩,⟨(R u10 Z457 10),Z1367,Z2541,Z3710⟩,⟨(R u7 Z714 7),(R (R Z1653 u92 92) u94 94),(R u56 Z2813 56),Z3884⟩,⟨Z895,(R u101 (R u71 Z1997 71) 101),(R u121 Z3144 121),Z3975⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4097 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u20 Z1183 20),Z2382,Z3510⟩,⟨Z525,Z1490,Z2621,Z3760⟩,⟨Z754,(R u42 (R u36 Z1726 36) 42),(R u56 (R Z2882 u52 52) 56),(R Z3910 u32 32)⟩,⟨(R u20 Z926 20),(R u57 Z2076 57),(R (R Z3209 u94 94) u122 122),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1046 u5 5),Z2255,Z3319⟩,⟨⟨(R u71 Z362 71),Z4141,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1265 121),Z2444,Z3578⟩,⟨(R (R Z596 u74 74) u92 92),Z1564,Z2748,Z3823⟩,⟨Z802,(R u101 Z1889 101),(R u121 Z2944 121),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R u101 Z2311 101),Z3382⟩,⟨⟨(R Z436 u74 74),Z4161,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1310 u58 58),(R u57 Z2490 57),Z3653⟩,⟨(R u10 Z653 10),Z1588,Z2784,Z3868⟩,⟨Z859,(R u101 Z1936 101),(R u57 Z3112 57),Z3959⟩⟩,⟨⟨⟨Z267,Z4081,Z267,Z267⟩,Z1151,Z2358,Z3439⟩,⟨Z493,(R (R Z1391 u92 92) u123 123),(R (R Z2567 u52 52) u58 58),Z3716⟩,⟨(R u7 Z723 7),(R (R Z1657 u92 92) u128 128),Z2832,Z3896⟩,⟨Z908,(R u36 Z2022 36),Z3161,Z3999⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4101,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 (R u20 Z1195 20) 56),Z2389,Z3524⟩,⟨Z540,(R Z1496 u94 94),(R Z2642 u123 123),Z3775⟩,⟨Z771,(R (R Z1760 u100 100) u106 106),(R u57 Z2919 57),Z3919⟩,⟨Z956,(R Z2112 u106 106),Z3231,(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1058,(R (R Z2271 u100 100) u106 106),Z3324⟩,⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),(R Z2460 u44 44),Z3593⟩,⟨Z602,Z1569,(R u56 Z2757 56),Z3829⟩,⟨Z811,(R u101 Z1895 101),(R u57 Z3012 57),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2329,Z3388⟩,⟨(R u42 (R u10 Z447 10) 42),(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),(R u57 Z2503 57),Z3660⟩,⟨Z682,Z1592,Z2797,Z3876⟩,⟨(R u20 Z868 20),(R u101 Z1941 101),(R u57 Z3123 57),Z3964⟩⟩,⟨⟨⟨Z288,Z4087,Z288,Z288⟩,(R u71 Z1167 71),Z2370,Z3449⟩,⟨Z500,(R u20 Z1402 20),(R Z2589 u122 122),Z3722⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),Z3902⟩,⟨(R Z912 u84 84),(R u36 Z2029 36),(R Z3180 u58 58),Z4003⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,Z2404,Z3531⟩,⟨(R u10 Z547 10),Z1505,Z2675,Z3782⟩,⟨(R Z782 u32 32),Z1791,(R u57 Z2923 57),Z3925⟩,⟨(R Z966 u84 84),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3235,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u20 Z994 20) u52 52),(R Z2195 u44 44),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z4126 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1242 57),Z2420,Z3566⟩,⟨(R u10 Z560 10),Z1510,(R u37 Z2716 37),Z3789⟩,⟨Z794,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2928 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4050 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1080,(R u37 Z2285 37),Z3333⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4152,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1282,Z2474,Z3613⟩,⟨Z631,Z1580,(R u56 Z2766 56),Z3835⟩,⟨Z833,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3950⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4071 u32 32),(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z1128 u94 94),(R u42 Z2341 42),Z3425⟩,⟨(R u10 Z454 10),Z1364,(R u121 Z2529 121),Z3670⟩,⟨Z705,Z1604,(R u56 Z2807 56),Z3881⟩,⟨(R u20 Z879 20),(R u37 (R u7 Z1973 7) 37),(R u121 Z3138 121),Z3972⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4092,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1175 71),(R Z2378 u106 106),Z3501⟩,⟨Z515,Z1472,(R Z2616 u52 52),Z3756⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),(R u56 Z2879 56),Z3907⟩,⟨(R u20 Z921 20),(R u57 (R u42 Z2067 42) 57),(R (R Z3205 u122 122) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4035 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R Z2220 u123 123),(R u56 Z3272 56)⟩,⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1250 57),Z2434,Z3574⟩,⟨(R (R Z593 u74 74) u92 92),Z1520,(R u101 Z2736 101),Z3805⟩,⟨Z798,(R u37 Z1879 37),(R u121 Z2941 121),Z3936⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z1098,(R u101 Z2304 101),Z3341⟩,⟨⟨(R u65 Z428 65),Z4157,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u10 Z1300 10),(R Z2486 u128 128),Z3647⟩,⟨(R Z647 u69 69),Z1584,Z2770,Z3855⟩,⟨(R u65 Z847 65),(R u37 Z1912 37),(R u57 Z3106 57),Z3955⟩⟩,⟨⟨⟨Z178,(R (R Z4076 u32 32) u60 60),Z178,Z178⟩,(R u7 Z1143 7),(R u42 Z2346 42),Z3434⟩,⟨(R u42 (R u10 Z458 10) 42),Z1379,(R (R Z2562 u52 52) u58 58),Z3712⟩,⟨(R u7 Z716 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u56 Z2815 56),Z3885⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),(R u121 Z3149 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4098 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1186 56),Z2383,Z3512⟩,⟨Z526,Z1493,Z2627,Z3761⟩,⟨Z758,(R u42 (R u36 Z1727 36) 42),(R u56 Z2883 56),Z3914⟩,⟨Z932,(R u121 Z2102 121),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1047 u5 5),Z2256,Z3321⟩,⟨⟨(R u71 Z363 71),Z4142,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1268 121),(R Z2456 u44 44),Z3579⟩,⟨(R Z597 u92 92),Z1565,Z2753,Z3826⟩,⟨Z803,(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,(R u101 Z2317 101),Z3384⟩,⟨⟨(R u10 Z441 10),(R Z4165 u60 60),(R u10 Z441 10),(R u10 Z441 10)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2493 57),Z3654⟩,⟨(R u10 Z659 10),Z1589,Z2786,Z3873⟩,⟨Z864,(R u101 Z1937 101),(R u57 Z3116 57),Z3961⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4082,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1161 71),Z2359,Z3443⟩,⟨Z496,(R (R Z1392 u92 92) u123 123),Z2568,Z3718⟩,⟨(R u7 Z725 7),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2843,Z3897⟩,⟨Z909,(R u56 (R u36 Z2023 36) 56),Z3172,Z4000⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4102,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1198 56),Z2392,Z3525⟩,⟨Z541,(R Z1497 u94 94),(R Z2644 u123 123),Z3776⟩,⟨Z773,(R (R Z1762 u100 100) u106 106),(R u57 Z2920 57),Z3920⟩,⟨Z958,(R u42 (R u10 Z2124 10) 42),Z3232,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1067,(R (R Z2273 u100 100) u106 106),Z3325⟩,⟨⟨(R u71 Z368 71),Z4147,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),(R Z2461 u44 44),Z3602⟩,⟨Z605,Z1571,Z2758,Z3830⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R u57 Z3013 57),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4065 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1123 u94 94),(R u42 Z2330 42),Z3390⟩,⟨(R u42 (R u10 Z450 10) 42),Z1341,(R u121 Z2516 121),Z3661⟩,⟨(R (R Z699 u74 74) u94 94),Z1594,Z2798,Z3877⟩,⟨(R u20 Z875 20),Z1957,(R u57 Z3124 57),(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z289,Z4088,Z289,Z289⟩,(R u71 Z1169 71),Z2371,Z3469⟩,⟨Z503,(R u20 Z1408 20),(R Z2591 u122 122),Z3724⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),Z3903⟩,⟨(R Z913 u84 84),(R u56 (R u36 Z2030 36) 56),(R Z3181 u58 58),Z4004⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1231 u84 84) u120 120),Z2406,Z3534⟩,⟨(R u10 Z548 10),Z1506,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3783⟩,⟨Z785,(R Z1813 u100 100),(R u57 Z2924 57),Z3926⟩,⟨(R u20 Z976 20),Z2170,Z3236,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u20 Z995 20) u52 52),Z2203,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4127 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1244 57),Z2427,Z3568⟩,⟨(R Z571 u44 44),Z1517,Z2722,Z3791⟩,⟨Z795,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u57 Z2929 57) u58 58),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4051,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1083,(R u37 Z2291 37),Z3335⟩,⟨⟨(R u1 Z398 1),Z4153,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1288,Z2483,Z3620⟩,⟨Z635,Z1581,(R u56 Z2767 56),Z3840⟩,⟨(R u65 Z840 65),Z1905,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3952⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4072 u32 32),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1129,(R u42 Z2342 42),Z3427⟩,⟨(R u42 (R u10 Z455 10) 42),Z1365,(R u121 Z2532 121),Z3707⟩,⟨(R u7 Z710 7),Z1605,(R u56 Z2808 56),Z3882⟩,⟨(R u20 Z880 20),(R u37 (R u7 Z1974 7) 37),(R u121 Z3142 121),Z3973⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4093,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,(R Z2380 u106 106),Z3508⟩,⟨Z522,Z1473,(R Z2618 u52 52),Z3758⟩,⟨(R u71 Z749 71),Z1712,(R u56 (R Z2880 u52 52) 56),Z3908⟩,⟨(R u20 Z922 20),(R u57 (R u42 Z2070 42) 57),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R Z2221 u123 123),(R u56 Z3278 56)⟩,⟨⟨(R u7 Z344 7),Z4131,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1251 57),Z2435,Z3575⟩,⟨(R Z594 u74 74),(R Z1521 u32 32),(R u101 Z2738 101),Z3818⟩,⟨Z800,(R u37 Z1880 37),(R u121 Z2942 121),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1102,(R u101 Z2307 101),Z3372⟩,⟨⟨(R u65 Z430 65),(R Z4159 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u10 Z1302 10),(R Z2487 u128 128),Z3651⟩,⟨(R Z651 u69 69),Z1585,Z2771,Z3861⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u57 Z3110 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4077 u32 32),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u7 Z1145 7),(R u42 Z2348 42),Z3436⟩,⟨(R u42 (R u10 Z459 10) 42),(R (R Z1389 u92 92) u123 123),(R (R Z2563 u52 52) u58 58),Z3713⟩,⟨(R u7 Z720 7),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2817,Z3886⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z3978⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4099,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 (R u20 Z1189 20) 56),Z2385,Z3514⟩,⟨Z529,(R Z1494 u94 94),Z2630,Z3762⟩,⟨Z762,(R u42 Z1732 42),(R u56 (R Z2884 u52 52) 56),Z3917⟩,⟨Z935,(R u121 Z2106 121),Z3211,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1051,Z2259,Z3322⟩,⟨⟨(R u71 Z365 71),(R Z4144 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1270 121),(R Z2457 u44 44),Z3589⟩,⟨(R (R Z598 u74 74) u92 92),Z1566,(R u56 Z2754 56),Z3827⟩,⟨Z804,(R u101 Z1891 101),(R u57 Z3010 57),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4062 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1114,(R u101 Z2320 101),Z3385⟩,⟨⟨(R u42 (R u10 Z444 10) 42),(R Z4166 u60 60),(R u42 (R u10 Z444 10) 42),(R u42 (R u10 Z444 10) 42)⟩,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),(R u57 Z2497 57),Z3656⟩,⟨(R u10 Z670 10),Z1590,Z2788,Z3874⟩,⟨(R u20 Z865 20),(R u101 Z1939 101),(R u57 Z3117 57),Z3962⟩⟩,⟨⟨⟨Z285,Z4083,Z285,Z285⟩,(R u71 Z1163 71),Z2365,Z3445⟩,⟨Z497,(R Z1393 u123 123),Z2580,Z3719⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),Z2850,Z3898⟩,⟨Z910,(R u56 Z2025 56),Z3174,Z4001⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 (R u20 Z1201 20) 56),Z2394,Z3528⟩,⟨Z545,(R Z1498 u94 94),(R Z2645 u123 123),Z3778⟩,⟨Z776,Z1765,(R u57 Z2921 57),Z3923⟩,⟨Z961,(R u42 (R u10 Z2126 10) 42),Z3233,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4047 u60 60),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1072 u69 69),(R (R Z2275 u100 100) u106 106),Z3327⟩,⟨⟨(R u71 Z370 71),Z4148,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1277 121),Z2462,Z3609⟩,⟨Z609,Z1572,Z2760,Z3831⟩,⟨(R u1 Z817 1),(R u101 Z1898 101),(R u57 Z3014 57),Z3946⟩⟩,⟨⟨⟨Z141,(R Z4066 u32 32),Z141,Z141⟩,(R Z1124 u94 94),(R u42 Z2335 42),Z3392⟩,⟨(R u10 Z451 10),Z1347,(R u121 Z2519 121),Z3663⟩,⟨(R Z700 u74 74),Z1595,Z2799,Z3878⟩,⟨(R u20 Z876 20),Z1958,(R u121 Z3132 121),Z3966⟩⟩,⟨⟨⟨Z290,Z4089,Z290,Z290⟩,(R u71 Z1171 71),Z2375,Z3472⟩,⟨Z509,Z1447,(R Z2592 u122 122),Z3733⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2861 56),Z3904⟩,⟨(R Z916 u84 84),(R u56 Z2031 56),Z3182,Z4007⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4120,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1233 u84 84) u120 120),Z2411,Z3543⟩,⟨(R u10 Z549 10),Z1507,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3784⟩,⟨Z787,(R Z1814 u100 100),(R u57 Z2925 57),Z3927⟩,⟨(R u20 Z978 20),(R Z2191 u44 44),Z3237,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u20 Z996 20) u52 52),(R Z2217 u123 123),(R u56 Z3266 56)⟩,⟨⟨(R u7 Z339 7),Z4128,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1245 57),Z2430,Z3570⟩,⟨Z579,Z1518,(R u101 Z2729 101),Z3792⟩,⟨Z796,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2939 121),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1091,(R u37 Z2294 37),Z3337⟩,⟨⟨(R u65 Z424 65),(R Z4155 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u10 Z1291 10),(R Z2484 u128 128),Z3644⟩,⟨Z637,Z1582,(R u56 Z2768 56),Z3841⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3953⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R Z4073 u32 32),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u7 Z1132 7),Z2343,Z3432⟩,⟨(R u42 (R u10 Z456 10) 42),Z1366,Z2537,Z3708⟩,⟨(R u7 Z713 7),Z1640,(R u56 Z2811 56),Z3883⟩,⟨Z882,(R u101 (R u71 Z1988 71) 101),(R u121 Z3143 121),Z3974⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4094,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,(R Z2381 u106 106),Z3509⟩,⟨Z523,Z1487,(R Z2619 u52 52),Z3759⟩,⟨(R u71 Z751 71),(R u42 (R u36 Z1723 36) 42),(R u56 (R Z2881 u52 52) 56),(R Z3909 u32 32)⟩,⟨(R u20 Z924 20),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R Z2222 u123 123),Z3318⟩,⟨⟨Z360,Z4140,Z360,Z360⟩,(R u57 Z1253 57),Z2437,Z3577⟩,⟨(R (R Z595 u74 74) u92 92),Z1553,(R u101 Z2742 101),Z3821⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,(R u101 Z2310 101),Z3375⟩,⟨⟨(R u65 Z431 65),Z4160,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u10 Z1305 10),Z2488,Z3652⟩,⟨Z652,Z1586,Z2772,Z3866⟩,⟨(R u65 Z851 65),(R u101 Z1934 101),(R u57 Z3111 57),Z3958⟩⟩,⟨⟨⟨Z247,(R Z4078 u32 32),Z247,Z247⟩,(R u7 Z1149 7),Z2349,Z3437⟩,⟨(R u42 (R u10 Z460 10) 42),(R (R Z1390 u92 92) u123 123),(R (R Z2565 u52 52) u58 58),Z3715⟩,⟨(R u7 Z722 7),(R (R Z1656 u94 94) u128 128),Z2824,Z3895⟩,⟨Z907,Z2011,Z3158,Z3979⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4100,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u20 Z1194 20),Z2388,Z3515⟩,⟨Z538,(R Z1495 u94 94),(R Z2641 u123 123),Z3763⟩,⟨Z765,(R (R Z1759 u100 100) u106 106),(R u56 (R Z2885 u52 52) 56),Z3918⟩,⟨Z943,(R u121 Z2109 121),Z3220,Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z1054,Z2268,Z3323⟩,⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1271 121),(R Z2458 u44 44),Z3591⟩,⟨Z599,Z1568,(R u56 Z2755 56),Z3828⟩,⟨Z806,(R u101 Z1892 101),(R u57 Z3011 57),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4063,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1115,Z2325,Z3386⟩,⟨⟨(R u10 Z446 10),Z4167,(R u10 Z446 10),(R u10 Z446 10)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u57 Z2499 57),Z3658⟩,⟨Z680,Z1591,Z2796,Z3875⟩,⟨(R u20 Z866 20),(R u101 Z1940 101),(R u57 Z3118 57),Z3963⟩⟩,⟨⟨⟨Z287,Z4084,Z287,Z287⟩,(R u71 Z1165 71),Z2369,Z3446⟩,⟨Z499,(R u20 Z1396 20),(R Z2588 u122 122),Z3721⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),(R Z2853 u120 120),Z3901⟩,⟨(R Z911 u84 84),(R u56 (R u36 Z2028 36) 56),(R Z3179 u58 58),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1210,Z2401,Z3530⟩,⟨Z546,Z1499,(R Z2646 u123 123),Z3780⟩,⟨(R Z779 u32 32),(R u36 Z1773 36),(R u57 Z2922 57),Z3924⟩,⟨(R Z964 u84 84),(R u42 (R u10 Z2135 10) 42),Z3234,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4048,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1075 u69 69),Z2276,Z3328⟩,⟨⟨Z386,(R Z4150 u60 60),Z386,Z386⟩,(R u121 Z1279 121),Z2465,Z3610⟩,⟨(R Z621 u5 5),(R Z1577 u32 32),(R u56 Z2764 56),Z3832⟩,⟨(R u1 Z827 1),(R u101 Z1899 101),(R u57 Z3015 57),Z3947⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4068 u32 32),(R u20 Z155 20),(R u20 Z155 20)⟩,(R Z1126 u94 94),Z2339,Z3395⟩,⟨(R u10 Z452 10),Z1362,(R u121 Z2523 121),Z3665⟩,⟨(R (R Z701 u74 74) u94 94),Z1597,(R Z2802 u120 120),Z3879⟩,⟨(R u20 Z877 20),(R u37 (R u7 Z1962 7) 37),(R u121 Z3136 121),Z3967⟩⟩,⟨⟨⟨Z291,Z4090,Z291,Z291⟩,(R u71 Z1172 71),(R Z2376 u106 106),Z3477⟩,⟨Z512,Z1469,Z2594,Z3752⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),(R u56 Z2862 56),Z3905⟩,⟨Z917,(R (R Z2060 u100 100) u120 120),(R Z3183 u58 58),Z4009⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4121,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1235,Z2414,Z3563⟩,⟨Z551,Z1508,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3786⟩,⟨Z790,(R u36 Z1819 36),(R u57 Z2926 57),Z3928⟩,⟨(R (R u20 Z992 20) u52 52),(R Z2193 u44 44),(R (R Z3258 u123 123) u128 128),Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
