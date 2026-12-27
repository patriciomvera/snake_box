import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2289809 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94568200896536) (lf 286725) (lf 286725)) (lf 88859811120685952352403462) (lf 876621) (lf 139104396091565)) (node (node (lf 112711552966797) (lf 12214288438) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 1744981) (lf 2007219)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 105015642841239) (lf 16980222109) (lf 140204578693311)) (node (lf 12819112095) (lf 4362592289) (lf 9076870068535266394310) (lf 3195211))) (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 57177356419080) (lf 7315529805) (lf 132507192090855)) (node (node (lf 1695919) (lf 1597498) (lf 1695919) (lf 1695919)) (lf 62125695672337) (lf 122610110881991) (lf 974951)) (node (node (lf 7895918115861830975622) (lf 17047347326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341803) (lf 140202833862875) (lf 3293443)) (node (lf 53328528744465) (lf 1630403) (lf 57731273269289) (lf 3309933))) (node (node (node (lf 319495) (lf 139648446742556) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 1958095) (lf 62129856946225)) (node (node (lf 14027071633) (lf 116561118134336) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 119311307448473) (lf 2056315)) (node (node (lf 101715631349897) (lf 138553901154406) (lf 101715631349897) (lf 101715631349897)) (lf 368669) (lf 53332622835744) (lf 3227927)) (node (lf 123708011454617) (lf 1630279) (lf 131957033582760) (lf 11275395112))) (node (node (node (lf 79791760605869319544422404) (lf 139649252048936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7315267629) (lf 132506252353681) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 12282388643) (lf 14967070875) (lf 2072701)) (node (lf 2214830101) (lf 69823216705567) (lf 15772442787) (lf 3244349)) (node (lf 95119098552453) (lf 468414498119122952) (lf 7584194667) (lf 14227767303)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 12175328519692063703106) (lf 1135037413930401964)) (node (node (lf 647185) (lf 109963377180726) (lf 647185) (lf 647185)) (lf 16040452267) (lf 46734747664404) (lf 2023603)) (node (node (lf 84022336846697872777953286) (lf 14228774996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7010591510958326464662) (lf 1135026967093543068) (lf 1148555360443678910)) (node (lf 14966579355) (lf 106115691389089) (lf 9076870068535266164902) (lf 3342667))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 15906513101) (lf 140203907735727)) (node (node (lf 3288473609) (lf 14227767354) (lf 3288473609) (lf 3288473609)) (lf 91880723694654925561987088) (lf 9076798002144061571222) (lf 8523800663)) (node (node (lf 144128933447761928) (lf 131955623329876) (lf 144128933447761928) (lf 144128933447761928)) (lf 532539) (lf 140202699612375) (lf 3211529)) (node (lf 88521357631641) (lf 46734412161093) (lf 860233) (lf 3285391))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 53331750395921) (lf 508967238012370992)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 977398781112287384) (lf 8389615675)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11658900736126495326236) (lf 15101321377) (lf 3244315)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 7449976939) (lf 12214919222))) (node (node (node (lf 110512261111941) (lf 11543273516) (lf 110512261111941) (lf 110512261111941)) (lf 1062946280693907620) (lf 8855446076609906966672) (lf 974899)) (node (node (lf 5704491029) (lf 16107044931) (lf 5704491029) (lf 5704491029)) (lf 409620) (lf 16980336853) (lf 16980549869)) (node (lf 720662262378037388) (lf 106115691372719) (lf 6980124740) (lf 3277119)) (node (lf 94569275629700) (lf 114912455614601) (lf 7584194637) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 13892780056) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 1925325) (lf 69826572574823)) (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (lf 8781505959783715651750) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651826838) (lf 69825498701915) (lf 9408965512754617893054)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 860263) (lf 3227987))) (node (node (node (lf 11074117765) (lf 10469629980) (lf 11074117765) (lf 11074117765)) (lf 128104984289445) (lf 1679501) (lf 140203773452463)) (node (node (lf 5436219409) (lf 16107044922) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 123709622509781) (lf 7986667575)) (node (node (lf 17593863929864) (lf 131955757547606) (lf 17593863929864) (lf 17593863929864)) (lf 3959791645) (lf 8265145767599913156766) (lf 3162383)) (node (lf 123708011454623) (lf 5704884293) (lf 7584161833) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 11274936360) (lf 40134925950981) (lf 40134925950981)) (lf 129204227498147) (lf 62128917192721) (lf 132507192107185)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 8255168603) (lf 8255266875)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 1859683) (lf 3211559)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 16040960235) (lf 12886007872))) (node (node (node (lf 110512261243017) (lf 13892943916) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 5704933395) (lf 811091)) (node (node (lf 117108257235091) (lf 17046683715) (lf 117108257235091) (lf 117108257235091)) (lf 279253416822489110) (lf 16980386005) (lf 69827243663423)) (node (lf 6375612447) (lf 140200686117023) (lf 61029808136231) (lf 3227973)) (node (lf 56627600613411) (lf 119311039013001) (lf 8389501005) (lf 16107044871)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 1925315) (lf 69826438291503)) (node (node (lf 1302663) (lf 138550679928886) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 531476438915366982) (lf 16980549845)) (node (node (lf 100615985488019) (lf 16107823216) (lf 100615985488019) (lf 100615985488019)) (lf 101717107875993) (lf 69825498701855) (lf 3227907)) (node (lf 18143888220177) (lf 581699) (lf 62129454243913) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521225897) (lf 909391) (lf 9372026984762097385646)) (node (node (lf 10805715081) (lf 13087801408) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 123709622509721) (lf 16577781975)) (node (node (lf 88520954929289) (lf 131956428636256) (lf 88520954929289) (lf 88520954929289)) (lf 1024065) (lf 53332689952801) (lf 3293455)) (node (lf 106113677893777) (lf 112713432342661) (lf 132506789404841) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 128654404575394) (lf 132505178579089) (lf 1085498367919587504)) (node (node (lf 46730922074131) (lf 14227767363) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 1794259) (lf 16980599019)) (node (lf 87421711769747) (lf 34638576148527) (lf 7181492323) (lf 3195179)) (node (lf 11476983971) (lf 44535120453641) (lf 16846282987) (lf 13422878792))) (node (node (node (lf 9887797121271134789636) (lf 126455380754476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243495) (lf 102157552558725185994768402) (lf 2023669)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 531458844581478422) (lf 16980385949) (lf 572024230804963390)) (node (lf 6375596055) (lf 1144019871287591070) (lf 4353927054535982366758) (lf 3260743)) (node (lf 30239724199971) (lf 8560262138234951729288) (lf 139104396091627) (lf 17046683655))))) (node (node (node (node (node (lf 286727) (lf 100065759117336) (lf 286727) (lf 286727)) (lf 100616656707747) (lf 745551) (lf 132507057627309)) (node (node (lf 918820095555379332) (lf 105565330604086) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 46734814781461) (lf 2056439)) (node (node (lf 30238650327059) (lf 138551887888456) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 1135030266031145164) (lf 140204310257855)) (node (lf 14966595743) (lf 4362477601) (lf 9076870068535266394278) (lf 3244363))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (lf 468400752277372936) (lf 7315497029) (lf 140203907735787)) (node (node (lf 927837191354318982) (lf 13422362682) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416572945) (lf 122609976533143) (lf 974935)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 8254906427) (lf 140202833862871) (lf 3326211)) (node (lf 53330676293657) (lf 1728707) (lf 925801) (lf 3162479))) (node (node (node (lf 581639) (lf 94569274638376) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 1712209) (lf 62129722499121)) (node (node (lf 14027202705) (lf 117660629778496) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 123709622395033) (lf 8523849851)) (node (node (lf 119309428072601) (lf 139653412798566) (lf 119309428072601) (lf 119309428072601)) (lf 1024045) (lf 53332622835744) (lf 3277079)) (node (lf 123708011454609) (lf 56630687899719) (lf 128108541313192) (lf 11543085063))) (node (node (node (lf 92918464454789) (lf 100067101294636) (lf 92918464454789) (lf 92918464454789)) (lf 97318390243469) (lf 8855446076609906966728) (lf 1007735)) (node (node (lf 1677893637) (lf 15033983072) (lf 1677893637) (lf 1677893637)) (lf 12282388627) (lf 15101288661) (lf 8389615725)) (node (lf 10537361549) (lf 69823216672815) (lf 7315677253) (lf 3277117)) (node (lf 94569275629730) (lf 468418346611163144) (lf 8389501035) (lf 14228185172)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1695949) (lf 1957999)) (node (node (lf 647199) (lf 12214460470) (lf 647199) (lf 647199)) (lf 12819226791) (lf 5704810516) (lf 2056419)) (node (node (lf 84023517438318590189256710) (lf 14362001487) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9076653869361651925158) (lf 1135030265628426396) (lf 1148555360443547838)) (node (lf 12819095703) (lf 869299194036617376) (lf 9076870067985174806694) (lf 3178833))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (lf 101716705222823) (lf 1679557) (lf 140203773485287)) (node (node (lf 5435957257) (lf 14362001466) (lf 5435957257) (lf 5435957257)) (lf 91882494649641645491191824) (lf 9076770979996205891734) (lf 8523800631)) (node (node (lf 17593863946260) (lf 138552693194836) (lf 17593863946260) (lf 17593863946260)) (lf 483373) (lf 122610245099679) (lf 3227913)) (node (lf 106113677910173) (lf 5167980613) (lf 860201) (lf 3309935))) (node (node (node (lf 1630343) (lf 11274838056) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 62128917192777) (lf 508966138500743216)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 1008925627771322520) (lf 8523833451)) (node (lf 7969822190145161576596) (lf 1564735) (lf 15101272273) (lf 3277083)) (node (lf 2886000675) (lf 127008023060679) (lf 8255283307) (lf 475143))) (node (node (node (lf 92919001391241) (lf 13087637548) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907596) (lf 1728595) (lf 1007715)) (node (node (lf 5704425477) (lf 16107724912) (lf 5704425477) (lf 5704425477)) (lf 1499191) (lf 14698586269) (lf 139105000128748)) (node (lf 1302559) (lf 106115691372703) (lf 7248609348) (lf 3350935)) (node (lf 1368103) (lf 128107668906183) (lf 7584194605) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 1794255) (lf 62129856897071)) (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 1761367) (lf 1859763)) (node (node (lf 100615985504407) (lf 15435874383) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 53332690034719) (lf 3162371)) (node (lf 1318945) (lf 869299194036617376) (lf 7047274569) (lf 3277139))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 101716168319113) (lf 663631) (lf 9372026984762366017742)) (node (node (lf 2951695242168969035784) (lf 16912449594) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751783081) (lf 119311441764553) (lf 17114783975)) (node (node (lf 88520954929301) (lf 138552827412566) (lf 88520954929301) (lf 88520954929301)) (lf 8389091357) (lf 9371954918371161129118) (lf 3211535)) (node (lf 88521223381137) (lf 5704818693) (lf 62129453998121) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 95669055742114) (lf 101553310987325458780586000) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 1695811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 417827) (lf 6376087579) (lf 8255135803)) (node (lf 50031738740763) (lf 69823350956087) (lf 843875) (lf 3227943)) (node (lf 11476967587) (lf 1646665) (lf 15906726115) (lf 1105987))) (node (node (node (lf 6198790635083801870468) (lf 116559775957036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 6107619411) (lf 811059)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 531458844581576742) (lf 15101239453) (lf 69826438225983)) (node (lf 2080595991) (lf 140200551833775) (lf 4353927054535982596166) (lf 3293509)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 8389500973) (lf 16107233392)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 1925339) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 531476438915366934) (lf 16913440980)) (node (node (lf 118209782145171) (lf 16912449615) (lf 118209782145171) (lf 118209782145171)) (lf 106115288604825) (lf 69825364451415) (lf 3252619)) (node (lf 53328528777241) (lf 680003) (lf 62129454243881) (lf 3178861))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 1712335) (lf 9372022478413690945710)) (node (node (lf 11879456905) (lf 109964048269376) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 119311441666201) (lf 16577781943)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 4362444829) (lf 6510329936) (lf 3326223)) (node (lf 123708011454621) (lf 117111478853765) (lf 128108608430249) (lf 10469212167))) (node (node (node (lf 79790579942186610048679940) (lf 126455112319016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128654538793122) (lf 132506252353737) (lf 8892402629997261095088)) (node (node (lf 5704425491) (lf 14228676692) (lf 5704425491) (lf 5704425491)) (lf 3691405331) (lf 2056411) (lf 16980599003)) (node (lf 119857371898002) (lf 34638576148511) (lf 6913024035) (lf 3244331)) (node (lf 15235080355) (lf 44535120437257) (lf 16040943787) (lf 1695751))) (node (node (node (lf 86321394720901) (lf 131952938975276) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 14430150867) (lf 2056437)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091763) (lf 16980287693) (lf 572024230268092478)) (node (lf 6375858207) (lf 1144019320927797406) (lf 127008828350631) (lf 3293511)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 132507057873069) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 10201022488) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 876623) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 12214362166) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 5704925252) (lf 2023651)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 1008926177527169180) (lf 140203773386943)) (node (lf 10671579287) (lf 35738289045536) (lf 8781695141208057757862) (lf 3260747))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (lf 57177826205704) (lf 14027432133) (lf 140203907735783)) (node (node (lf 1187857) (lf 647226) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 9076798002144061571270) (lf 974903)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 8254873643) (lf 123710025162911) (lf 3350935)) (node (lf 53330676293649) (lf 1859779) (lf 7584161865) (lf 3211631))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 53331750395977) (lf 508967238281003088)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 1008925627905638600) (lf 8389615723)) (node (node (lf 119309428007049) (lf 138554572243056) (lf 119309428007049) (lf 119309428007049)) (lf 1024029) (lf 6510215200) (lf 3326231)) (node (lf 8264866511433774596240) (lf 98530627489893313900199942) (lf 131957033337000) (lf 11543830572))) (node (node (node (lf 92919001325701) (lf 11543199788) (lf 92919001325701) (lf 92919001325701)) (lf 130303739076749) (lf 8265082710607389065360) (lf 974947)) (node (node (lf 46730922074117) (lf 15435874371) (lf 46730922074117) (lf 46730922074117)) (lf 100067571941522) (lf 16980386011) (lf 8389607532)) (node (lf 10805813389) (lf 69823216672799) (lf 59380608024644) (lf 3309885)) (node (lf 92370051022980) (lf 468418346611146760) (lf 7315742765) (lf 14362001415)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 1679555) (lf 62129856929895)) (node (node (lf 647215) (lf 13893025846) (lf 647215) (lf 647215)) (lf 16040452263) (lf 14564368595) (lf 2056403)) (node (node (lf 87421443301523) (lf 14362992726) (lf 87421443301523) (lf 87421443301523)) (lf 9076653869361651925142) (lf 1826911) (lf 1148555359906676926)) (node (lf 14966579351) (lf 106115624272048) (lf 1908841) (lf 3244369))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 13758931085) (lf 131407411994799)) (node (node (lf 3288604689) (lf 15033172026) (lf 3288604689) (lf 3288604689)) (lf 97318524526761) (lf 9076798002144061472918) (lf 7986798679)) (node (node (lf 13745371906056) (lf 139652204838996) (lf 13745371906056) (lf 13745371906056)) (lf 483357) (lf 140202699612319) (lf 3326217)) (node (lf 106113677910169) (lf 5704851525) (lf 7047028777) (lf 3342703))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 10994736881380318609451) (lf 53331750363153) (lf 132507192107241)) (node (node (lf 3422740499) (lf 139650862661696) (lf 3422740499) (lf 3422740499)) (lf 7084346957107568115856) (lf 1794139) (lf 8523833435)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 15101272225) (lf 3178785)) (node (lf 6644097059) (lf 7896134315035445444742) (lf 7449960547) (lf 1105978))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (lf 1062944631225090188) (lf 5839167571) (lf 1007699)) (node (node (lf 83418980732527781374738436) (lf 16912449603) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307680279) (lf 16980336797) (lf 2089087)) (node (lf 2214846487) (lf 140200686117047) (lf 1892455) (lf 3178821)) (node (lf 25841275035683) (lf 128106595147913) (lf 68727060930637) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 1925327) (lf 69826572574767)) (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 26941189365801) (lf 47834326425623) (lf 1728691)) (node (node (lf 118208171548823) (lf 15436734566) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719529) (lf 69825498701911) (lf 3187075)) (node (lf 53328528793625) (lf 106115221553312) (lf 7047274537) (lf 3342675))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 128105521160357) (lf 647239) (lf 8855513644349823500462)) (node (node (lf 10805715085) (lf 17046683706) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 119311441764505) (lf 17114783959)) (node (node (lf 84122774184073) (lf 139652339056726) (lf 84122774184073) (lf 84122774184073)) (lf 532525) (lf 9371950412022486253726) (lf 3244303)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 7047028777) (lf 3244411))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 132507057856689)) (node (node (lf 1220629) (lf 1597519) (lf 1220629) (lf 1220629)) (lf 417811) (lf 549490837693284378) (lf 114248139091603012690067514)) (node (lf 10404224882845128286226) (lf 69823350956079) (lf 876643) (lf 3309863)) (node (lf 12013838499) (lf 44535120453701) (lf 16846266603) (lf 1597575))) (node (node (node (lf 7379454313395251101828) (lf 117659287601196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 5839151123) (lf 679987)) (node (node (lf 117108525703317) (lf 13422420040) (lf 117108525703317) (lf 117108525703317)) (lf 531458844581576726) (lf 16980385997) (lf 572024230805094494)) (node (lf 6375596059) (lf 140200551833759) (lf 4353927054535982596134) (lf 3211591)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 7315497005) (lf 16912449543)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 1053962173398220994) (lf 110621361578709332567638062)) (node (node (lf 1433759) (lf 12885426234) (lf 1433759) (lf 1433759)) (lf 26941055115281) (lf 531472590289027094) (lf 2023543)) (node (node (lf 118209782210711) (lf 16913129596) (lf 118209782210711) (lf 118209782210711)) (lf 101717040758936) (lf 105785658228184424664121374) (lf 3260675)) (node (lf 53328528777233) (lf 811075) (lf 7047274569) (lf 3195245))) (node (node (node (lf 73735) (lf 131951865233436) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 1695943) (lf 1974385)) (node (node (lf 14026940553) (lf 12885549120) (lf 14026940553) (lf 14026940553)) (lf 132503030833321) (lf 123709622493385) (lf 16577650871)) (node (node (lf 119307280507017) (lf 139653010145376) (lf 119307280507017) (lf 119307280507017)) (lf 8389140525) (lf 53332622835744) (lf 3178773)) (node (lf 106113677861009) (lf 918844288368394372) (lf 132506789159081) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 131952670539816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 123709085524113) (lf 1085498367919390896)) (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 3959840803) (lf 1794203) (lf 17114816747)) (node (lf 1286173) (lf 69823216705591) (lf 15772475619) (lf 3309867)) (node (lf 8338730055520019054755) (lf 468418346611163204) (lf 9224444023324234498218) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 138550008840236) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 14698602707) (lf 2007267)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091751) (lf 14295867549) (lf 572022031244836926)) (node (lf 3468267126628559306774) (lf 1581121) (lf 131407143297191) (lf 3342663)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 139104127639725) (lf 85772107743256))))) (node (node (node (node (node (lf 548899) (lf 105563317338136) (lf 548899) (lf 548899)) (lf 100617059377319) (lf 876635) (lf 1135039063399416012)) (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226795) (lf 5704925204) (lf 2023635)) (node (node (lf 47832447049751) (lf 14227767375) (lf 47832447049751) (lf 47832447049751)) (lf 135802505322663) (lf 1135030266031145116) (lf 1148555360443678942)) (node (lf 12819095707) (lf 106115691389105) (lf 9076843046387410583718) (lf 3293515))) (node (node (node (lf 306255770582843397) (lf 10469457948) (lf 306255770582843397) (lf 306255770582843397)) (lf 92919941079177) (lf 1712333) (lf 132507192058031)) (node (node (lf 2214731785) (lf 1695802) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 8191327264458147414166) (lf 8523800679)) (node (node (lf 13745439023113) (lf 126458065109076) (lf 13745439023113) (lf 13745439023113)) (lf 4501284809600976371738) (lf 140202833862815) (lf 3178761)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 7584161833) (lf 3244399))) (node (node (node (lf 1237127) (lf 11274764328) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 62128917192781) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 1008925627905638552) (lf 8389615707)) (node (node (lf 6789122479188201341064) (lf 139654083887216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8388976669) (lf 15101321425) (lf 3195163)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 1925227) (lf 12214255623))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (lf 792728653582860428) (lf 8855378520966094717072) (lf 974931)) (node (node (lf 5704458261) (lf 15436636262) (lf 5704458261) (lf 5704458261)) (lf 417813) (lf 15101288605) (lf 16980599021)) (node (lf 10537312397) (lf 96111964126363120197550110) (lf 7248609378) (lf 3326269)) (node (lf 94569074278532) (lf 119311039013063) (lf 8389533805) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 10201194520) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 1794253) (lf 69826572574827)) (node (node (lf 9961593105864873607174) (lf 116560447045686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 14295916693) (lf 2056371)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 9076626847213796245654) (lf 53332690034775) (lf 1148553160883421374)) (node (lf 14966841503) (lf 106115624272032) (lf 7584161895) (lf 3342673))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 1941709) (lf 140203773485231)) (node (node (lf 5436088337) (lf 15435874362) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 9076798001593970114710) (lf 7986798647)) (node (node (lf 17593863946248) (lf 126458199326806) (lf 17593863946248) (lf 17593863946248)) (lf 1024059) (lf 140202699579551) (lf 3326221)) (node (lf 123705863954585) (lf 4899512325) (lf 7584161865) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 109962437656616) (lf 22541666164741) (lf 22541666164741)) (lf 129204361732267) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 5570224147) (lf 13422362691) (lf 5570224147) (lf 5570224147)) (lf 450611) (lf 6376087635) (lf 8523833403)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 1013431976446263456) (lf 3211553)) (node (lf 441380254091886627) (lf 8486430125394151096454) (lf 7449960491) (lf 12885426183))) (node (node (node (lf 110512261177481) (lf 11543371820) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693858444) (lf 6107603027) (lf 1007667)) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (lf 34638307581975) (lf 15101239501) (lf 69827243663455)) (node (lf 4228128799) (lf 140200686117039) (lf 61029808365639) (lf 3195205)) (node (lf 30239321546787) (lf 128107668971721) (lf 68727060930605) (lf 15436144742)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (lf 8486322024707362447494) (lf 1794243) (lf 69826438324327)) (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (lf 62125695688745) (lf 52232641372183) (lf 9224480056518695862450)) (node (node (lf 118209782161559) (lf 16107044943) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719513) (lf 53332690001951) (lf 3195139)) (node (lf 53330676293663) (lf 565315) (lf 7584161895) (lf 3318163))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 778319) (lf 9372026984762365821102)) (node (node (lf 14026940557) (lf 12885450816) (lf 14026940557) (lf 14026940557)) (lf 132504104607919) (lf 123709622509769) (lf 17114783927)) (node (node (lf 101715094462613) (lf 126458870415456) (lf 101715094462613) (lf 101715094462613)) (lf 532509) (lf 1843297) (lf 3260687)) (node (lf 123705863938201) (lf 117111747322053) (lf 132506789404873) (lf 10200743943))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 128654538801323) (lf 132505178579145) (lf 1085498367919587536)) (node (node (lf 1677893651) (lf 1695939) (lf 1677893651) (lf 1677893651)) (lf 3959873587) (lf 1827035) (lf 17114833147)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 811043) (lf 3326247)) (node (lf 15235063971) (lf 40136939708425) (lf 15906726059) (lf 13422362631))) (node (node (node (lf 24740957888517) (lf 123156845821996) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 6107586579) (lf 549504032302579762)) (node (node (lf 117108257235077) (lf 13893173320) (lf 117108257235077) (lf 117108257235077)) (lf 531454995955236886) (lf 15101173917) (lf 572024230805094462)) (node (lf 4228112407) (lf 864796144030826654) (lf 4353900032388126785574) (lf 3227975)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 110016824881924623630434348) (lf 16912539772)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 57177826205734) (lf 5436448837) (lf 110621361574202983892762670)) (node (node (lf 1695903) (lf 548922) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 531476438915268630) (lf 1040503)) (node (node (lf 6715326495144419672198) (lf 17046683727) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105565532782744) (lf 123710025195735) (lf 3285391)) (node (lf 53330676293661) (lf 1614019) (lf 7047274537) (lf 3244397))) (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 1827023) (lf 62129856946257)) (node (node (lf 11879587985) (lf 13893107776) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 123709622493337) (lf 1144050110474928310)) (node (node (lf 119309428007061) (lf 131956831289446) (lf 119309428007061) (lf 119309428007061)) (lf 8389140509) (lf 6510329888) (lf 3211543)) (node (lf 123705863905425) (lf 954875284410613892) (lf 131957033582792) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 138549740404776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234859) (lf 132505178546321) (lf 1085498367650955440)) (node (node (lf 1946361877) (lf 14362894422) (lf 1946361877) (lf 1946361877)) (lf 3959840787) (lf 14967070931) (lf 17114816731)) (node (lf 18143888236565) (lf 69823216705583) (lf 15504007331) (lf 3178801)) (node (lf 95119098552483) (lf 360328107062231048) (lf 1941613) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 14430134419) (lf 2007251)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841255) (lf 16980287645) (lf 140204578824415)) (node (lf 10805829783) (lf 4362592305) (lf 135805189808295) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 647245) (lf 139104396091597) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2289809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198421785d108392bfe0da81c10a0d2bf630586f695bf062c0514a9789761ae41e58afb0a06136626c84d7094929b634f8a6c8c5b130c35c83cb14862bec1fd8a97083a151c22e862d15be12b257dc42b084e0fca57cc695095126de1c78395031626da57bc36b06d2028a578c441087e223442989150e1a0d2c4b94a498b6e18943598af11492102c21d84150c12195a578c04900961622524c625149211842a38af095eb1a34383497d92fa16d42ce885a95e70e7c1d083f292fb25f44274af193ce1c32577ca2f13ce149c3864aed81d22a12575c32b10092ba607487fc95cf0b144db45d98d6e1c3438584410d1e1764185820b0c692b961b9837501452b8e22e854e95c3045c0a74adf822a028a387c32f114d1c3638786830e192b7633c870695b70cbc4234ad9888210ec32f4ad7865e201256ac46d09392b4e19588ac8a1701c426245078a16103c2834ad18f9a028a4adc8a112b52b3e197889c959b03e428684a884ab176c12a4acb875a16bc53b4ac98cf219f410486270b052b1e164806f048528d633c867d14692b16239850f09312b0e36186f88e271ec43898008958319c424c47718f5e1dc255fc0e701d2069a55ec07104851cae3d7872a957729543724ab98d6618942c049c5862a271255bc4ab095a11f42994ab585720e32559c43101052ac619c88cc8f131e242044aaf8b4e0892556c2cf05ed2aae22683e2937b0c3c186828b13792aa6348858a954f037c0984aa581ce04c2551c0f902552a86341830a953f11b454ec3ad09112a6e03883f8953315642ad8960952f0f2c52185810aba107254ac0fd01f625ba549c44b07c92a461748675090d2a3e08086b105e92a361e1857692bb0afc15780a285530aa44ae808e8e671ccc0474a8b8aa615ca544c0df05d12a1e105830a950b11b42434a8388961512540c11b061d29fe352889a8f071e0c2044a7d822e12aa53dc3ad0b4a15aa52cc1eb043d03460688a5894f303a453a4a778ad219c4244453d8a1a14f253ac3ad091529ce08b830c94e3066c537c059026129b6350894294d703541744a69865222d2533c0e70911299619688b494c7039c17449518dae22d436c895094c30b1c3304a5f827208ea52ec5bd0cc1254649088f3065a2544420478584060c2a38fc4090e3e1e1252dc1f306b20bca52cc18502b5295e02c812c94ab19ac2b3497f835e25fa4c4c117061e052c0a7802b1311294e2d9844b07c5294608b830e92e71abc4b94a4f807e010417b45a18b2a07dc10f41e983ee168411041e383c6003c0f44a4d837a0b143b4c31b07251cf639b87a90ed103b600480ed0e261ec439e4a4b822a12a2524c6250d66197c51783710a4e1c3a523c5f90cad2916310855d0b01290e28f8a4188fa129251fc113014528f616782f49477079c11f4a3986a61be215ac2b5014528de36186e4946b082c2c34a3381ee1242518c06707760fe24ecc6d713b128be16582b7014528b622f80a28eff02fc14180a28e2b1c543bf84089457045c1e584aa9453184428a86fa944f0bd4179810503fa07ec4b74a258f661c5a511c4510c9528861e885bb0799287e1e589d70d22161a50ec0a9014e0e1250dc5c90b9a159250cc18909c214ca37ec46d09351bee37e86630df5285e334866f0df106de0da81b711892856355835d05e9284e29280a294232124507c329108d2836196884694170a2c1214a098c221912503c2d105d12816196880494070f2c2574a018f0210224ffc329100927f62dd88c693f71adc18649f991020cac43149f7865622724fac5230d6a1c2a4c4c2e1131127ce28a86f893e30cdc4f7c329104d27b619a89eb865221924f4c38f13cf0dbc1b880a293cb090c0e8824493c7081c05149e1866a0ce443e49df8d421a8c42d83cb10ad277615e86010cc1276e105824093b3189438447798f521de24ebc3cb0d7212aa4eac57d0e21274e10182e1061d27461b686b70e11273e1b5838a939b00744e5c39f07420fe24e4c6a5138f0b3c17949c5840e26ee4dd836913871a2418849c184060b8418449bf850226f60c080a293770da418449b98566081c12149b78566028a4dac5eb0c9526ce30086ea93630fec1fc8425077d26be0e08148935b1ad425449ab8796161a4d4c73f0e8f1ecc3a349a78bd6168c2b549a58b4615a24d1c9a305720af446449a390ce0b1c43d49a184961d643a8499f898203c40a647598f661d624cec31b057208ea46dc8db0039266e2a985910ad126663f189090145265e45087cd00392656163865e93270d7437c4991811e102439987b30f01263e36b86ea931b11ec255498b8a2a14fa4c4c2e30039261e23d84a8930b177c375498389ee139c20e498188f612924bfc1bf014525f62cf88fe92f701f4137473b8efa1c9604787250e7525e603e80c492ef0b041c849758362070c051497383ee0bca4a9c6af12a525c6137826b03a6096a4b7c009011e1c5c3d987328e37002438cc71b0e3125b645d896b8652228a4b4c47d095d259e16782e892cb177c4b1c5530acd258600484090e321ebc3c1495f88c20b2432f472380121c94391495d8e621ec43af495b8dba1b7c20e49598b72082c1214957914622a44aac3ad0909106620c801c92a707dc2ba867305e5254627685010839253e0fe86130ae92536083851706a2252e24d867505e9) (q (ReplayFast.packedGroup 6 0x1ece46f801c8f63239c00e47af905a00723d4c8f300391e8e426801c8f3b21ac00e479791a200723cac8d700391dae46a801c882f105c00e43a1874200721d1c3a300391036206801c873f0e7c00e43a5874a00723b3c76b0ecd1d5e3b587568e8b1dac3a2472f8ed61cba396c76b0e5910263cb8408811f1e5c04740098f2e00223b9c7970ee51dee3cb877a8e3b1ea438e44798f5e11e23a9c7af0ea51d063d787408eef1ebc3bb47938f66280238bc7b30e2d1e463d9879c8edf1ecc3b747318f621cc23c3c7b10f451b563da86d488f31e4423c47398f2a11e239ac79308f110263c38408811f1ce404747318e62023a390c735011d002639080088e3b1c740044a278d5a289a4dbc047136d262618c898893072b644c14a95807e2a524a6c6b112992a660738aca8f0310e43c049cb873a2a624d8c9cb13612dd62ca8962943f1ae450f494f8d5e253a563c5bd158d228645388a0946313045184b738b22258a510c3a11441285616b8a1493730c544dc420180820802084c03f021107fe02081fe88f30e6c23c461d8872187222ac43308a9186e21c861a8c3f10e430f451d886e14721dac3970769017e01e805e80bb00f402e4061807a018202dc03d00b50f2602183c8878f010c1e343c580860f12229c43308a5042e01f810a959316e4564477f88821dfa03ac04500e901ce022807288cf10ec233446588761192234c43b08d1118e21d84628243011c090411f808e047a10bc049042d085602482148c6b110431a42138092084a10cc049043114ce21f8532877b0e7c1de4633888218ca31bc4410c6d18e622086388a6b10fc29a4531887e14c21e8c3a107a10f361d083cc8c77110431d43cf87420f3a12ac28904a9286621f8a1896e30db41c94b6f8c222db62a9857496d722bc2ce88a296d31ae41e5858096cf11b4080849a95370f2c54d47378e6e023a512c009144a1cfa5b2c69f16891cf6238867686cf1cf41b34b6382020bda38bc71700112d86031823a87c30eb41f04b5f8c221bda5aec39d0ced2d6e06a896696b309441344b57875a0f724dfc3ad0ad502fe05f89be96ab1a2c2c14b538ce6159a5a8c11b061927564ea8312969f159c54bc67305d10ac616182b1014525e603689788e9309440ee471982ae002438c87488f03102430d87810f661e92281c343152e140c58a4b4d8d7a04741864b4b8d1e1c2a5a4c42f086209aa2ecc5d90e16081c57fc68f061514260f0823a8a0714242818acf065e2bfa591c117094d2bfe57f831716912bfe0dd8aff055e0afc1c7836b16030cbc568c8a715a12bfe1978b4903760c5c1ca45038a122b3c2818b23057e0abc37084811602028c57b81ab15fe0e3a281cb230a052bfe18b8b4115ad140e2848acf0dc21204281832f16922bfc18b838a96932d044024b47884e10bc32e4b45865e22d25a1c0e70255140e37084811602140c57b4b4181ce2a4259fc46f0ced2cf60738a7496332c6417a4b2996520892371ca1309091426284832f11461b8c4404b3b8a760f5424c46e38b521b8a59cc1ef039d1d36305858a834f023c0d387310f621d3259bc09501260dea59aca8f115512b63158708894f129c34384ac96670cbc4584b318d720f2c2564b2f8d86179c3724b2d887e10ec2a74b1981f2052a284c5091631141e07384868a071b842408507012a06e415f807d14fe05a426e8503082210bc4b845098686142454b4b2b81f22ca60268148963f1a94593450986862b3c2848b1e8e7b1cf404747378f521cda593c32f11012c9624b8576964311441538648963f2c8415c8b1e96470cbc3e64b218dc2120457f839506362c7e19788b1108e22042d886e2963b0c741c54b1b863a0e52284c50916330cbc4028965110129fe06a8a9092cb039c4b3462d8d3e29fa284ca970a12259403680710c5a1b842408aff12ed25964b28a97865e21924b2c4810a12259437084810a0e2bfc1608979072218b609186e109020d2c3168b190b6e2a5a58cc32f1102211c4578b17859e25ca316c4810dc22c04197862c9603102c209850294931a8c35288908c5b18b43e689e68c5b1b843168a4915e722b445a8515115525e622f897892cb1b8457f8525858e2c3a284c48112ca14942848af3063a2c040dd8b15868a0cbc4134b0185820e52579c2c108b61b840918aff098618b42a7850d065e0e44524c34b158622d24c1caf316011426370848108b60b0428485bd0cc217ec4c143bf873e0efa292c96510fe218c167869f0d8621c43e2845b068a208c0dd86e5149221d425b854f0a1a149437c8a2f06960e42524c46d16062c1a4b2c6e1162a292443c8965068a208a58ac4810dc2142422d82c11622260e1978345114322844c1882695df16dc312865e92cb116c43887c510d6139c4c1862312ca0b2c577496590e221ac580865d0b1a2592589c193072114262058413162605742844b1388b60b0421f8ad9106616f40dd83950a9e130c18e4b118c4617ec32e4b0f86360e52586c9e701460abc1c84b0b81ce2a12584c3cb09492c1e2368484960b062c06946e38d4a0b3c4b38a13157612143718b038ac619da509c671090615a24f1c0f90df92626186830b0226278a316c69d0d3e1a8c3528a6d124223cc3fd881f126a226c2db8aff09762a5c1e581170c5a0c5c4c484ad00da08445094b018cbe) (ReplayFast.packedGroup 6 0x12aa652c523094a129c346847f023e062c3854ca3988e1cca06cc12d01b2039438b4ca186a61aac4e34c9f8c2222c264ec34b03260e2a64dc193028d258e2f38962969705fc0c18b4a990b06e40d58af7190932661d68a96992f169c10f4c958c2a183c4c84c93805600d41204c9183c201fc137825b84ce175c12d4c8f818e0422646c58f0d4e18445454b6f8b1e2dba645c6910d0a29f2644c0f90326053a5a5cb4b0619321e17086bb041e0c4a642c95d0719320e2258542990314e43244c7f870a1bec4f981970c2a183c3668b7f0a7531f625384ab156e1a540c78b4c98ef1b2c63b4c7b88da12625e0c5e1178131e63088b5f0df61b2c5c74c778d9a264263ac3ab07b931ce2ae869698e303dc248802f029931be36686f494670eec5194b7f88a22dfa631c5eb0c8d317663185f918b931b63368c3e98d71a343754c698372319e1628394952f039c54b4c6598c617f462e4c638dd61b6462ec8a709d23172630c2a50b65317e07c850d11a1317627d8aca98b72204364889898b31d0c085428d85160a343844c578eea0f1262ac6ab18a90ad616482b498ab0b3c1a982f498a718fc1ee4a97952e15a2628c3c5189f1ddc3c1473b8aea15cc0fa873b0789037602780dd0261313633786f6947f0c5c57b830b061a084451f4bb58bca2ed2625c2e105c60e7a624c29f0b41311e16c82db0e2d311629189809887145429d4c418c5e1c2261fc6a90a2a1bd25d4c6a909322ea437a4c3d89162ecc1d48990987717cc2b34c398aca19c42424c37823611fc4eb4c358b9a19da619c2d706ba25ca618c35b06b21c82617c34310c925ee15f897a985b05b40bc853e8e7b1d643d2861a85bf0b7c39e4c2b84f609d410f4a5b85ae296a614c2d701fa2fe2613c6710aed309631186dd0e0d308e3c185570e3530863dd882b1321307e35d855f041e160a60ec3b314ed306616b8c1898370d7437b4c1986ba0c9a60bc60f0ded27ee1b689fa982b01641f145ed8bda1b92609c433086e14ea608c1270441303e1cd8397090930360bb8173064d302e52787c6981310cc21c8644980f155c2b34a038d72280a602c60d0ae5300e0f7821e91d70bcc47582f498030cac43e4bff865222ca5fec04f04492fee0cd812a97f30d6c17a4bc5976e2f142f4879297ef1e9430f4bf58c1617723f1c91d0036004400c87e297e70cac439482d921220b256cc6db0db220440088ad897e3177c5f7c0e7169d2fb6300860517d7246400d8011003200725f4c6a30df92f9e0738a0697cb0d941b1873295b3204436c86db15b12f8e228864897c30164110488596ba0b5c44245138a2614fa5efc433087219225eec41f09152f6e152838497b30e8c1d2869697af00243b24bd58f121c8c5e9c2dd10992f4621984370a852f3e223853a8e331c5c3a8448987360e5c24444d388de144426a40cb89a6032a1b0c6cf02f20d820b8c16f02e21be2065c0cb0e312f3621c84370de92d761cd8b5c97930b745e44bcb8d9e14641b04bc98aae284c33b4bc78d9e0d7c30a86f6978b2edc2b583b10f251e8e42987a29787182c2c1474d83d61d325e0c5e90f052efe1a686f88f47004400d80190f452ef61a68b9c9777184435386f49773110c2a14bb78bc22ed62aa8566976711bc2434bb18c1e1784323436186c21be2416c01110592ebe1ca838f06d625725d6c1eb01f20c4a5c3c8bf170d28860088a20975700fc01e812c97432e842554ba98782182c2c0435586aa0d5c3904ba78bd2192a5d2c6cf069a27ca5d1c0f902591f7e446801b002200643ef4ba1823a14cc2524b9f8d9e27ca5cec6cf16bd2e6e1d3856897330a0c31a4b97875a15a25cac60b0c8d11162268445171d27ce35489f296bf1a9c5af4b938e421ddc1e34b918d5e07dc2ca85530aed2b2e0088aca971f144428c89908b6701642d9822495532aa425742498492156c0e74b8d809e08825c5c87110f617fc5bbc01116ed2e262388486970f006c00c80110f692e1635581f305e52e0e2f58a7a9703023c3d5861a96ff111c4c84b7d894e12a4025847d08fe006c1d143e18b5a0f825bdc5cf16f300243ae824a96ef006400d879c9353032c0ab89a902152d9e34884a495b3006c00c87b89597006c00c89969443006c00c87ae94030164529482d803620b2475c1f311d523ce547880b0696143438548ef89a61c62475c1ef1529239e21a873b0791238e2ef856691bf1aac17948db8d6618ac2c048d78b562162116c1eb05ee03e40a4822d02952356315855d0bb91da615c876891a3129c25486b9079d22e6036845f0189221e16982d50e35018e03180c490d7155433b471f8a2214543c4871f0e6a1c8c426c5570ced16162c286850b1120b600c87bc90171ac45b3401d8fe600723f5c7eb10d51f8e3fb884c8f731ee440547df8f9220b23dac7d10f691ef63f188da8f671f9c3d947b18fde1ec23d7c7bd0f5d1ea63fd87a88f471f043d1479d8f8a1e723cbc7d90f2d1f5621e8a20883b1f7c20e476b8fba1daa1d0c04b07410f4621e83d0879b10f41e643cf887a0f3a3cac7df0f290f2621a83c8878f10d41e343c5886a0f121e4c39907910f1e1cc83c6878b0e641e2441d8faa107200dc01b08390046008841c8033006420e401d91d60072435c8e300392136477801c9017202c00e482d910e00723dac8b90039))) (q (ReplayFast.packedGroup 6 0x2ee0228395071e0a0405d8ade9877165461d4d478a2a126465a83c700ba3516396877c9a870c5c1864d41942e25ca69fc5ad044934f616786af03ee0bda5e1c1eb178534ee30185fb0fc534e62d186489a6f0c6c03581468e3f2d7438f4d3580a632a2628c39918a128ae35e8a2a9a671b7436f8aca9a630124025858498ff10f422085848e3f10dc38f4c3d8a2a31fa5eac39717a912262448c3c994700f46514445886e111268ec6a91a39325621c8c9496ff10cc5bf494b8d62252a4b7c04112dd2e3e21b8b8e8d0b0c543424c51886e3142670c31519c133361cb8ccc9923003c6484c21906230825d0c6bd174126f668889bc945712ec515424985ba09224d5c2bb1355343e35b8d0e99731ad465c4a7d8d7a29f2269c6cd09a5239e02188e697172fb45c54a818d7a2a02691c6bd1a452d2e2db8b4a97db17f45f648d58dba235246dc55d11b52dde4388b769597229c56547d580961f521e8c04b07a10f3e02583ce9a0324840088d00980b11bc2388723180934be0ec8214980b1df43c483c51809328e029804f194534b626b85348b27154c2c98b969a5717f43754bfb82022fea694c4e309de006a692c3af0ad13406490801b00321ea226fc18f09be14ca5b0c2c516c126ae0f08b608d0b16ec35d820b07961a142c382c5056634921f5c4af07d612a2284c0690a111a1610585bb0d0a26aa628c5150a223142342c6930d0a082c2dd8d0099c333846348af69a4f0d2c5cf4d258d262d321e6c04b07992d3657b8b4d014533861c6838f056630ba2ccc5990c223382691c47f023612ba690c44d0a852a362c985531519347e22683e49a3b14544f9866d0931346e187818b061534660c784ae9a2f207419c88069a2b03e456a458f8bd6163a689c2e302410ef6248842b077934460238049061d343e10383730615343611e802d0485342e0f082448f0b0b843c24c27984e1272600c32f18013406680830b048601bc57b4d098d862d7a683c60b0b0934161e583f89a070d745ce4d01808a01241214cff86de18a43844cfd8d562f9439985190df1163e2a9858f0acd33ee3538b6e99f3110421f870699ef174431d4cf58aa633ce2c7857499e3068c5374cef8a421b7c3854ced8aba18842c54ceb85c2083c187402b829600ac0a74ce9801e0852017c02f077d339e17083a0993316b464c4ce5801a005c0f24ce381d2037c4094a8185c62a02510c90514f224b24e1c83314410c264e1830899c30f0c35485150ae619ac37a4a398d3e28e22c4c6b90b760f2c2c44cdf850e0a2c0ee4af5887a10fc22086b515ea12ba172c01b0032004420e82e517b12d662fd8b5899bb0b54174802519990b5616a80d705d1336e3c187350d9619da66cc0e912cd335e225853a98471554611431186360b141598af70146044c1884cd5821e267a669c1170d7a12d44c64cc98d66332251fc6bb147d28b631189d093b31b5c65b86b313b228bc1b78a2c99a30d144598ccf11520d046328864999f03a45484ccd8e261db41da4ccb8bd62192664c63106de1c224edc31913b531161e58c44825301340944cc58632044c0a74cc386322562660c7530e4132be18786951359317635989d8953f03a454f4c2f837230ba5a5c6210aba2da2295c6210aba160a1f8c58d07e21a8435186a50d3e22bc4558881116a168c45886250b5216ac45188470796082c2c243f18b1a14ac45983f10b4616442d588b1115e211c19b89ed104e180415e895b15df188432c49dd878231ea4adc8a709da2d2a1f8c5ab108e0fc42c888ae87e314ac1f881eb041622044e3834b113a22cc2d188b1058e0e3418d880512ca22a43e6c69918b90fc644e852b11660fc44328341104e16342d488a30b4622c416389dd0f9a197c577862715a206e45638391062a2cda3e6c8a70f9a115c22d845f0146189c564858512b631741e083cb115222ac5798c7a93bb32f440281ab072a0e4418a834b0316220451e89670202039c45588a90966287a1f8c89d0a5622cc2c688a705720fc40f085a30b5222c4451860113ba115c22f86590c42189c565897109da020a1f8c89d057214ac459858d047a08fc18a831b009a220440282cf07e20bd4097834b16250fc62c682b9047a0c6c4028315110208fc07c81011156168c45889dd0b52228c1f88a1e8a5714ac6604c2f8356028a295c52b12d30ce444e452b998616342c885ab115e211c61782c706fa229c3e68969198a22b44ca844308ae117c4ad88b5195e22ac35c83cb16d21614348855d04122b2c051852b094a12cc28188a892b71acc4ad89e70e1132be3618515195e064c2a14caf93e60d2c1c58769062a2014657888092d30b1c3058625116a1b0c37a86f7069625a445a8661198f177c51b49698a1a18943138621114e1f3422b845b08be0e445658af3014605fc35c83cb12d102160b484310109331622d865e998716a44514a2d95de32dc5164cc18b4622c265fc0a90156192a65ec1b5161d319634c8c6496971404565477f86da1adc1c7838d16961dfa4b1c59712c532ee2ef8b729973148c3834cb78c4a1acc383818f0e1132d605580a70a8532ce6138498995f04046574cb1857a1962657c6ab0936127c61f86750782182c17b81eb0ae216144574cad832a04ba655c3c3093d32a60d0812e92df07cc0f7896e994f0bdc2bb80f90782) (q (ReplayFast.packedGroup 6 0x24844868515005210f4220853f03260e3c1c88315047208ac2c286be96472a7c490870f123a13e441980df1b19234e54f892110a600a418d88d30d7a1aec486891516460a5430885971222145461f866b0cda15d424d81eb01f20c22591c02906362c8a54fc43f08821c32469c88d0e1e24740148295114e105446986cf142a2e740f586f901f224543738c7f0b76243447b8515122213e45968833097e2a7c484485390a6229a578caed121121c6391877c90a72bc4429888d052a10f421f844105ae10544388811151e0bd448680f9095e1b9c34689150e222e74490487180520cb4195883310e2300e0da876895e3214c44681eb114e234e16b841505e5214e387891d00520a546c583151242214c48a861111a61a3c578830a91a70a54387891d1b162484014831510a6245430888d315e307ac67a4aa989f22966196883291a70a54387891d1b162484014831510a62454308859706161a0414a870f123a234c14989850c8d234e01483150719214e014843d0882082c18586930b1500a601488528f2b00a4429820b18fd00a638780288e2725bc17b46e7887a10fc2208aa8882b10fc220834b06ba1c344904029882610542058029159505860b0853e841f300c32582250e26112c228872700b900a6014888d059e1a9448e8413082a102c107892106ba1b3c46986f9121a145448884f91b31083e014888d059e247410d8af08053229c6be88bf123a104c20a840b00521a3c34686830dae24846ca83170f2a243452c8911173e0d2c186830b021e07ac6cd832b122a21c410786e71b330cb44e14a599b2a366448e4795887a10fc52c46e7882a028414a85b10f2a01fc10f82930dce25c2014c0291b3a36566ca88109b3b1adc49086bb122a1af448688a71afa22fc18b8d9a9b33104c20a840b09f236644e14d9b852a18443678b9d187e0d2c4888b2383820e3a014c8a71afa22fc48e821b082610542058cf912421b3c6ca8811062e366c4e184f9036a244450380d5005224345918d4789fe2422591c2950b6230fc30880eb0d3e14542368b0705362cec1498d47044900a621e8413013e025c21f8d23022e2c8c0ad8147097605a401480749b370cb44534d999afa22fc59684bf09722424576890c9b2f03a42434d95914e2474209841508160cb44e184ff168224226c9c3171b2306d41c54d8f8ec20d226c6ca85121213c44888515033614fa660ccc104012c8e21e843f1645362e21f84410dae1adc3884af18dae2bc26c4c66d1775361e2ab81ce9b0b07641094aa783362a9a6c1c0f9093d3606087830e9aff19ac2ba4a738d7a29ca14ac40b082610546bc82949afb104c20a840b1af30ca45654c9d80ba1cac3904af19af22bc25b3cb670b152bd60fb82f094b3045c2574495892a15da48ccd2501d9234e21e843f088225cc17982f5122a07ac07c8aa8852b0a5445f443b84e2088214ac91908760a54220865d058221c4209841508160cac56547db8cf21baa14dc51513e6327429f429594b2360c48c8295117e1f6c14d88708fb70a5445f89190826362214ec43d087e110434e869f0d421a943518921122a2234486870d1afe2bd434583050b150a6e2c685df087a1054205844104ba0a6c3048b73122a087c2b381eb0aa2162c35986bb1b190a5648c8a590b1a360c2ef8413082a361c5c58d7d1b0a24845ba89150b6e23dc4df890909e223dc34f89bf12121aec46987db087a11044888bb50ace15ac2a886710756162c0f5821f04420a5414e805907ae2e3c408849919a624326bec58d043622346c089211b1a362c6c788f70b6e35f26c7c9bf09e224226c5c6a50b1a10f421f844112222dcc48a85b70ace15ac47b85510ce619ac33883ad0b16362c48481eb121a0bdc23d80f9095d3636490888d0d4a16346be85b70d7223dc48685670ad619ac33883ad121213c44888d8b8a2a27cc24d849905de0f5c1104d819b021acc6c54ca58d6a32926c3c5df1b0e24726c5c88d15e20b5c4534d85887e11046c24d879b0e1b9252ccd831232177c21d84410cbe0a4c6be85ab14b136265f683391a75296652c8c7e965b07045964d878826105420586c9159536161b6870c9b0724642098d8317da34ec2058415065e2b2a6c1c853123210ec2208d85117e0b1c32f85b91b05361619a88709b0732ec48a4d818dae33e26bfc6b719f135f65b989149af70b6c07d82f69af31acc67c4aa98d722aa246fc2d711bd35de28084ed003535d627f8507121135ce147863885f316ac42e42f185f219a41784d718a0623026b7cbb70f1135b61d689029ad719cc33282f2959b2b3437c4283850618da6b4cc0f01b61c5a512c0eb01b628946474d678672220a471c8e304d52ac655889489acb18142fe801a9ac716542d3893e9ac310bc3754d5f80ae2aaa46fc35d11bd357627484fb0fbd03960728c1c9ab70a9c14b8b8e9ab31b3428886f50c7e14ea6abc7170ea208024fcc25d13f135563478cfe8853197c21486589aa71be413e86f49aa3014c0974d4f872a0e3c16589e69a9b2c9c44c84ff111e35340da8d4a9a9b226427c889309fe223c27685010fbe171c3e4888d11161f1c6a5888113f20b441608977197a0d2c42285ab05d203ac06d8a13090a0ec41d6888912f2279c44d862d0d9e1be42888bd49a972d044014d49846a196256fcb271131) (ReplayFast.packedGroup 6 0x223c53889290b622c34495850113a213b4315882c98ff24ac63ec32f11510a76350829d18fe31f41a2883a98fb0a7463f8c7d08161a941a28cdd104931fe14e86a115120a7420586a5012e31fc66e8ce19a9a225a66ec09714e22cca642c4550a7531fe14e8c7d8b622c32630c32d11592a9600c801b073d2a2619788ae93d30cbc455429d88161a94350809713d224ec44c894114e2251414e841501be20fa538c62513a10a760ae85ab0d4624cc35288990d422504332863d082a035414e85690ace21f42118a711206171450083c111b60282538c66902ba11ec3fb87f511da1a741e984b3079633744eb8981186e072428685290142106429f807f032603440b449e98cd213fc54484ff0d4a1a845528c6113d2025c63e8a710c4a2744196888094e3037c538890098fb20f4412836d18b931862d886990cca159c2ef898e954b13fc3508aa5188a20ea5d7c019003600443d84aa589fe1a74630847b09660f2c4eb89810b5603e4294809709fe31843528aa5033613ec5d74c618d4620dc622c0df082930be41f8bff865a22ca4f4c83b033627a25d7c9c3104a2e8631589d088171a7c496869f08162df65a28948961b1994285440b8d3e1a8c49a893d14da18b4205890500b22a9c52bc4ff1081102e23d84b3079613a45d043038c4a32e204bca110606025c2058b0d14ae230435188c30a461a84463869d0dae1c1c3158b7d193222ea5cdc32d09f220a25bec3cb096e290c27a8b8694af1a8c46185230d42231c34e847b096226044d683cb01f222ec52b80df09e620a2584c4b7161125ae19488b08b670cdc41d440b88260ce42d986a30d420c0c04b8b7d0816250449989450c4a32e419b86dd0141102e350869d0dae25ac35184f108152df635186a10d3a2df44958941126612f46224b7d8d421a7436b8b7d12d7148c38384f112d52df63518b7c92d7249c31289288b670a945cd85b312d52e6e19b86a30d420c0c04b869d15622df45cd892709e620ea5cdc4b70a4614dc1e58981153d2df62788922969b23145a1c32911590c0e1818b43082623025a1c3290606104c4544b2d8b6e2ae2181c30316472ac4586cacf11952bc600d879695630ce45ff430394220c0c35088c7066e13fc41d43038606231419b84ff10710c0e04b8303156222ec02c84ff154e20a2558c6d70d3a068c558862515ee1c1a558cab119e2037c63084ff10792ac619b84ff105d277e2da85b112010c0e04b869d0606212442c86a10d46277c0d1885b10ae11ec25984ab094a03e42948aa50b1a168c46d885d0f46189418fc5ff08ae195a181c6a10606105427f80df10750c0e3528097063e12cc23d86690d3a0f2c4eb898101f214a42d58303156213fc544ca8910710c0e34c86d70d3a220c27d8b870c5615742c583030d2d2ac60d18aa588f61a64332812b01aa2e6c248431f8d46105406f84ff106d025e091831f0d3e2184552869f012e13c45584ae781aa105204bc69f119a048c49e809715e224142658cf101be2b9a57bc50d0a7d2bc634f86a3126a12cc552c4131259025e34f88cd127a068c04b890500b233c455280df125a2b9e42084ff1561025e34f88cd127a068c351893514da18b434e83cb12ba03e404b8b431259025e34f86a3126a29b41e5862d0d3a11ec04b4ae5808e012c2554ab791ee1c2c384852f0c52028a554c85f1552240a3bfc77f13a12aa664c892a9547011c0248308953f249427c8834953324f427c884094df13b42fe87a294b305dc0974a3f83d60d2c1844a358c4a160a517c4fb170d27a647f883b01be29ba4f3c1f1039d00a60148d76817700a405d468580521a124f0c02915cd27660148d64937b00a46a749b7805234a2188c02906210b9601482e4931300a45a6497f805233824bac029190925760148c7c92ab00a461749218052276248ec029147d0ad601482b4922b00a45d740118052004200cc02900312446014895c921b00a45be401b8052006a484c02915ed02fe01480be91ef00a457248d380522c3245fc02913cd229e01489b6911b00a44c442b180520ac2429c029137920ce0148ab6902300a45174795805225fa387c02912e91b9e01489e8814700a405146bf8cce2552034c069077234122a6cd67113113760b484dd02b5142e2f3856688832864254443f93c2232c1a18866887b16ec1e58a34882b19a417444138cd2298a205c8fb1932248a14ec6650bd60a562d385668473106c27480a1925620fc27e84eb0fc5027e27f84e909f6270a04bc98109ae2e82014c29d114e00a419488be80531c3c48e80290826102c04b834b013e248436b836d19f2229c44686b505ae243454788110636105451e80f9014224242368505090e06d406a81470a16052a050c8a70e1e247427f8a58813f025c1a5870f123a00a414a80a1013e1bb411c890d114e0dec5ce89150f2a082c37385bb022e23dc408832d1532351c41942398472229c3878aa912391056387891d09f220cc59684bf15e108e604b834b12222e7c453409790a6234c04b422b8ece0d2204bc811052a2a7c49086830cf21c3c48e86eb0bbe08ac35c86bd122a22342cb86110c8e0a4c1c88811153e2484387891d052a027c04b8239038a35d43368b5f082a229a11cc19310221c3c48e843d087e13e4278854d1066338c55184a6845724345918911153e)))) (q (q (ReplayFast.packedGroup 6 0x358434c841519c614043fe4b9b8022006c6cc477f8c5a190c36b86a300d2292440a836d062e2a8c3bf46439736142c3218069100e12ec45d84b5082623025cdc50b0c86262425d84b5065236b421e46438c86322c5cd4cef8a4632e43158cee973722745cd8b229917322c5914cef8a4626b423e84f500222432645c643114318b436b869d0652322c29187070c560ca419b88a099171a8c4554643964633bc2d58da91182190c45d8b29875a3632321ccef118a16ac4dd86a311861a9444181170c5a19941e58b311916143459688c9082a03542b3853f0a76064c3218b289b5313fc60f4cef9b5233bc4dd86a519f20ca445683291b5636b620988a29b57045c59885ab0a1a105406a853f03260e0c5944da99646369e4f884ff0879369619c8932998301046604d3799ce230a5b2c4ff13e12b9e4ff8806937701a4403898980d227fa316c62d0d3e01a440f87fb0d4624d408b898916ca084618b8d9b042226ea4c4c69f00d2207c35189350c5a045c3fd869d16ca0c5c573886104160c446d08a81061e2424170806b1a6e26243d44ae78d3e01a440f86a3126a2b9c25d8905096a104c4964ae78d3e01a440f862d16ca0c5c3518935022e2b9c0a54da3866e21026d0c31904160c22188c20b0621025e36f8096895b1b74256452f8a5e028a6cfc2cb0cc1367610583110485366e0de81ad014532c62dc8cb09b3300643dc4d958296054408a806b01453636332856894df208453788429b170ad44ac4d7d84160c646b380a30d2635de31887d48f2b1e545714979858606cc4bc4d758cae030e06186589acf344447b888c838f02540e34d4f80da028a689c81f0d56200a649c0650632082c184830f0dfe324c683c0bf028d3266032802b029a02fc4c4c0350475104e33284128b5b07ac1e08d0688270eb42d68568812f14a438540698d3a025c0348d4f0d421a9464c8d13023a2254291836d062a1c2c3c2868f08262622689cd4f00d23264352809702461a74689852315fe2b7c2918aff110213e419688249a271a746898a489313343c4c4870f058a2dc2652c4b71949344e105836d062a2bfc184830b0a4e344a57fc20b06da0c5457f870a99731b5c3834b558c4a16e45aa47d58b161f542c144ef89c613ba5aacb5519713596315855d0b1535763508d469a9f353c5914969865e25a26a7c069186f13e460fc9f1183d01a604b869d19321a843528c3700d222541b683150f0a104c5448d4d8dae1dfa209c01300161ec2034c0690d4a1a7404b8c99186e3534209888e9a9b082c1b6831506120c2c023868f0efd27a64f489329a8f231c699c329115d34c6009800b002a1ed4694c329132d34164418cf98652220267ac4ed0a021f7a61bc069082610f260fc89d065a20a2285c6a319de230a21ec8c103470ca445440699932068c03486a11512025c35286a1112a0c541b684ff156a20ec1a08878823b1a84351892e80d31a9421e81a31932047459380970d3a082c1b68069062a0c2c3478a7119e21994197850b116104763528c99023a226436b8ae589fe209434c83410dd6218c2fe8d5c823b025c64c81a3087a082c1b683150612011c08e89e1071928ee18a820b06da0c24023811d13c20c2c347878509fe2ad45d0870b0726071429480b9047613ec00881e68dff1a4c10585871a1a19a221ec1a31932025c091869d1492082c1b6831506160c2434782e30242063438541a383462b3c19c81a280d3082c23d84b3087a30dc1e585bb0b122b94252858711b614a437f86930abe2f64034801083471a9435186a11932025c34e81a3118e230c44188cb04161b5c67a88c90b7218942958d31183e28ea67ac1a3012e326446588c50d3a1a8446386a3118633d445d84ff1506066c4144cf58d321b5c23d84b3079616ec25288db0a5235845c341a3812e33d40d14a3b956e1c1c16485290cbe196421480bd0c02004451d4cf58d4a1a8434e833706522204457820b0b7214ac0504cf18b4616a448041a3865222b464c8cef19e20ca40d188b11506228a678c337012e33c41e585bb11b60286240809f014133c619486a1115d33be3518ce7865222aa66ec2070145326634f87fb0c5a025c5b288b5065a25fc4204b658d3e2aa653488cc8cd30b8c673429d95b6217a04bc29d15b60a7434f8861012e1a94422836d0d46215c350885b0cd21a7442f86d717421c2c29487a31552298c42a4aa98dae1a646b049b7865a334214ec09706fa1a7414e8aa916ca1a843528503136e0db45248895111e148c27184ef0dba18ac38349b786fa140c34e8cef1932148c4fa86dd18fa13be27784b1136e004400c83a11301326635189230d461a8434e8cef149224bc5d084ef16192e8636e8ba096cb2d94554c29d012e1a7466e86a10d461a9464c8899128224cc1b6852313ea33bc34686dd0fc613bc5848aa899331a9436b8cf10a4613c44fa836d06e20dbc44787c919321c3c051888908ba12dc2a74cf18d4619a42788a63124532961e58ca499bb0a7434f8669129213c4531892c961b004400c801b0f65102e00c801100361faa14ec41308160a7436b8c7f161a2c54205829d0dae2c346174c61865a20fa622cc6110712c36205829d161a0cbc27e8d32961b0574205829d0dba1b5c0504a899512250214ec40b053a2c346228834961b025c35089270d4a) (q (ReplayFast.packedGroup 6 0x10c24f46e3866e20d21abc43508da145437d861906ad1a5e19b8836805313fc01480cd05d6048c2e9834d11561f2c09f88a88ba7339c28a8ba513e61bec45788a50f9622a4336861917d20d5e29f8197034a0d5639b84870e86323a132c0451a9d050e1528c3c827f304c1ab8515150a2fa429f8c8f034a1d041aa4029819a1af425a84bb079e00a409f869505c212bc4f881430612085404e81db89da14ca0a1c50d06961be43678989115104fe35e8029061e0334186828b042a076c25d83cf13da0de40c784af0cfe1a343714029819a12ec1e786bd027e050c014869505c60b8425789ed13e228644ed8168805327c44508143027e033425d83cf096a1af44f6879504ca19f433f84af0a1a00a437482510bba182c37d86f5069a19b44ab42658d7a1e54132831303b61b8a132c50b0d7a0d2c17e81870f2a09942e98379031e12bc01486910e91174e143828119be09a42e9802884cb075c0e982650d2e11ac01489570bba1b3c57e48a193e204fc06684bb079e142c0a1813f0d7a22844f689db80fe34a2450c18709ba0c4c04e8214830f13740c38168833b14545f440cd819a0c640ce88cd118a228441489db13b1292e367889c93b712d425d88c114f222ea450c19d118a2334066831911422766461889d0d9e0a0a450c31904161aec08b84b509762a046d088a1118222ec3da800b01e6019464981470b7202fc464823b03c22e0c433419d9686067460f49ab818e03b2141c51504161aec4f986f50696182c18586930fa9067619488b5019a0ca40ce8283087a2c8c63289ec85070c6410586bb0ada0bac0918481098a0f4c03885bb13b2276c12181e1057a0ab415d8283009619a468d80a2833b0c6410581171502368445089ed132e078400580f300ca341c11d4109833a3482066cc1f135623144668849019a230425a84c1118622ec28a85b50a7e231446688c30a2a05743e788bd024622743678d5302122f2c0d34109815a015c11240cd935623144668849019a042425d898b118504264d58a491091033646288cd0ada0bac0918a4907a612ec461851514762fa41e3816d0efa1d146478109019a0ba2524c8bb148316d435f49ab93562d0a3bdc77b0ea928ee28a8c7a93ab10d45c949ab93560ca426088a9065212ec1e9856d05d6048c4558af313a928d61cc8d1d11b9277e28a89f31a3a2c1c29d86cb0d9a0f1c20f8c4e93b30cd443a851513ab11b45f4849913770f1c3be87450a7e11b40cb8c8f090d26b641b8ba5104d26ae5918da71313283c19485ab0d7e228a46ac533095d228635d8cea8f2b1b6401446e38d2e11f44ec86ea8d7f0eb43718a748507161c2c2855d050518b609d862c8c8703bc07987bc8c5b06cc429450b88fe046c0698a191a451106171847f02361104069428d8db231ca08ec02d006e0fda04bc833094e06240c1816880d3148c08b84b909521a34253804b197227d4147879511ed016e02d811d0d421a9444a80691032045c536869d012e0db418b8d4315461a3c14689c513110a36350805b0d4a22540348819023a045c04b869d14da0db46a1831705c21a3c184828d04290a761978940812f357402dc6a500d21a74316809700b60a745248803108a1f2429184b90c860c0c285831b0382153c2138c6708cd0c0e25c85230c4a16e41818b5512be1c34346828b1496028a285c6a5053a220c02d88a10a990a7602d862d0d3a0a74105850b0a461afc08b8319097232ba35fc69d0c5a016c14e850b0a462bfc4dd450b853a18b435180690d3a205418c850b06da36845268aa3022635f214ec05b012e18b435180690d3a1ffc42b81170a4612e425389ad0d2a1a344ea8cef06da2c8a02dc6a5053a016c56f429d91aa016c3168069053a082c35f836d062a0c2408b84128d7f0a7410588d50d3a28d408b83191b422a0418786810d2a0b8451589df135622ec35f88c0946b016c0348d16853b016c04b829c91ab016c35189e880b71a9402d869d0c5a29240348803012e21143e486d711aa220c664831b1b3626241b889e107292626526852f8a5e1c2a46ac05b0d4a1a743168a49012e211403488030c8622242d486a511aa2ca444748d589fe0cdc412464389760f2c03885bb1536236c1fd84250fbe14a4520405b8c5a190c6458643012e18b435186a100d21a74285811711aa0dd44c4831904162a0418786930d021a541708a2b13be28d44d588c1118a1ed445d800b003e01941d688f71b160294464844b00b526ae10583190c5a0dcc1ba89aa946b163451a8cf093570cd4194886515a226ac4cb49df822e12d46698c710741262604b8a1091ab190c2858117012e368450846438c5a1b5c04b86a300d21a7440a87ff1312201c1b68a71062a206c5518ab50d0a200451d880d0bd629ec409441589f62e6a02dc3dd07ca0f246a2805a812f025c3528415163e226220ac62d0c860db420a80970d461a744f481171a861a3c20a86a30c86025c316836d062e2a8c4f4869d022e350c34a8a2b04220e2c149830903d629c44ef821e8eff045c25a8cd3005619a220ac09700d2104e56b881c812f1dfc31686430dae332410d86a50cca1a7404b8c8b0b562b94447841501d2209420985671112177c1e58cf511aa36146b24c8b86da0c5c5518d4c812f1dfc31686430dae1a94034869d10060db45d080971736) (ReplayFast.packedGroup 6 0x12a621e83ed81ea307a09bcb23026e36a421e41418162150a09bc14101aa04dc1f4ca07113904de0a081370052048c4f880f301de34a417dc2e101aa0bac19c8329116604fc67386bd05f60d2c18981eb03a207644f683e916de22c21f4c60102ce09b217dc28b0df21434254846b090d0a2e33782e88283050414580f9022e0674461428b8282227436782d1183e15b40148123118a230c12bc6bd04ae1434254846b0aa619da12bc15d0f9e22f44d6414182820bac091813f947614545f48749027e0d5a0a0c14119cd076e288853e828327c401483ed0c8600a42b6807503b6019c17e865b00da050414586bd0882045c12b82fa85fb1a543348a7c85f71af408b831303d60b362a985910aed095e04e80450d7a0bec17e818f0952129c34883a307d2077412b8251121a02040c34257859a095c2ed87148cb700a42b6807503b61af4220879a841b135c29941db851600a42b680750d7a110408b84810292064c0d481b31066012c05181db139a19a4106831319be1a44254850d0a66103c1df8bb907f9076e35e883300960ca459188470b3e0cd40ed8865116201fc158860104dd0a2e014856d00ea1af422081170516013402280670f361e7c1f4866907420744189818f095211f419c8329108e22cc2cf833503b608944328bed11620a4c32d860b15151e7e08b86bd14fa129c34a83a309be0744189479b80ce045c35e8029106609941f48669074208341898281051e1c5619c8329108e22cc2cf833503b6219445886010cb50a2e2b680750d7a110408b8149032606a40d988330096028c19486bd0e2a19a41d0820d06260d2c1c2884707e20cd4152828a8e2b00dc1fe84430a89190e08b86bd078229f441984a70d2a06a426f8149062601340f583290e2a165442343ed805215b403a86bd022e190c02683ed14fa129c34a84df062607ac2c6871586520884423464380521af408b8149032606a441983c10b1a0cd40ed828b851612261d9899a8517154c19c8b730ae615dc4cd8bd10c2e01041cb83b10bee1e7c3cd88870e2a1b3459f41db8c221af42b985790cd607ac5af86f50696143457c831280eb045c35e83cf14fa20cc2538695013a024c0d484df02920c4c6748074805300a455441c783be08ec15682bb0145067e4a3858f10fd04260c081c706f10336005806514960ab40f08207047500a65a68029063203340cf87d10212143428a88c30d7a045c25a84bb13a623041e784af1a461a5423583a303b60a2a084c19f019a231c08480f9022e230c24488c1098232ac45d448997d2230a084c19f019a231c0148319091220a408488c30c86230426088bb0b3a0f0c51fc4990cda19c437c8a3f0aed190e57688c2821312d408488c08913067c06688c700520c6424488c1096a130446188bb113a16741e18b9f06960c240f58cb28913067c01483190902042446184c500e20c341a589c10612081c3e88a4b0f6a03bc321430d973e2272084c0cd118e1f3c45e802906321af425d89d3117618b41a58aa306120c3444e820705c61b3c5e5835f0f6a1bd430b8a4b105203a408484889497019407986438a16051c0d480a28c5b292c37c428b9b2e20a20cfcb23033e033414580f9022e18b43218a6d14e21be41a688a3195622aa538c66d0d9e126c455428b833e0a2c25d862d89820d564918ba511510a2e0cf835505161454316869685170d5428680cd079e067c014828b0c870ca4579428b86321af425a84af13a61a54321828a86ab0d544f8462d896a1b8a1aac19f06aa13fc262450b80d606cc0a34355896a142c45442ff86721fda0edc0f30515067e59181db033e12ec07c82ff0a2a339a17fcbe90a1622aa0cfc1db09760334175812305fe1a5c2d9819f07020c1e4c58696833f11b428a898b032e06940cf87bb1062126c37d861906a90bfe01481db00e212ec18c82ff069a22ac579846d090e14fc06a8c9a85ff076c25d83d3019a0bfc472891313be24ba17fc02903b601c425d831905fe051c07780f314ea34a4101824103be27b217fc2ff0052076c03884bb063206cc0d48afd060e29d457242ff83b612ec014862d0f960b84171802900e20c6417f8a71028d0bfe014807109760c6406681b303522bf417f8d33069629d62de8a750a2a2bcc5de893095fb2a8c66e830885ff0bfc572c3790502090a53ac5bd0df21bec3678c9e8c5b12ec0388319061e080c3e5862d028e03bc538c0f31a51076e066802903b627c2377c66b0dde15d20edc481098a045c18c81db01de03cc53882e11a5129c635e830f040634a20edc481098a0f3c0ed4a6d915e142e3678bbe8517045c35e83191a220c34187862d0a16080c145814700ca01ac1d18d190145076e08b86bd063229b434a82e305c212bc6948065028e06a40ed4a6d822e1af418c830f0c5a142c101814700ca34a250cc553172d276e1428d2e935b354c29f853b02e202bc0d34957996a08921ccc3990736237428a849880532c8c60f802910920334463859f12ae230c46284ff1181231646288cd118e11b451d889d0d9e0b4461f856f0ced255e25a84bb1182174e35f88ba80532d0c2e98da30052045c3e585d394d200a408b80f909fe033417581230ba60d344558af317d222a2014c029168522862808d00805329a401489f08f970cdc4d6479590760f0c4174749807e))) (q (q (ReplayFast.packedGroup 6 0x11b4238810a869b036c5c4430d83de26aa178c9c7147616b437d42a383ee2db20a1c1430052220c14188490e2a230401488830b5618b4286851511860bc446382a30ba50c1e62682f285e3154c2ca81f715ea03e425383c10aed0b6e4d8803707f10a8e1e58b3104af03e4178414389be0d4c01482db0286215442b8515069a095c220414385b6137c014812305460d4c1668a35120e248c28a894d061a050c25442a389be0b6c09183070b561afc151430786a600a409183d30d2e196c183892e85b7283c26f849306a60a0c091830705b634cc35c83cb05e203e459889d70a1a1a4450b86fb0e9a0bca178c6b905e20bd40f5866f142e1bdc286860b16cd0a8e1a982cd119e23d44e3896706ae036c07582a3070625bc28c853e89bf00a467c44a9942e1e5417942838506307a166c03f00820bc2141cb4d00520a0c1668849098222ec25a88c31106048c2da87cf116e12040ae89670e2a14544a589f3138e041433581ef12310b3614184b500520b3426f884510ae217c28a84a889bf15343e584b506a60b3c527851514721b0c51a84df12361e7a3e5c4b51b490b3627f8283969a284416682830052220c38ac35d11390b361418029059912a63618a38850700a414188bd116e220c4608b170e2a0f4c25d88c314760f1c3ba87770f4e12a238aca4911810a0e01482830ada0b6c25d8715111e1f8446c8907124614543cfc143138e25343cac53f03e606941f6471589761a5a371c871078d1a5e1e9856d0882339a16dc98908790a0e014812305060f4c25d82db0cb60c34493465b861a110216dc2db125d0a0e4be802919f213142498123050634ca2d9c3b1160d137e0fb859f1a822bd46b58b24828302b40a044a98a2a27cc50b86fb0d961b34179879303e62f3c30d4441892628d451d843513bd0fb651c8a170df61b2c605843917010de61d9856886af16ac1c2821f044a065c0d281f30e421cac02e802118390d5633b86f10ae90d3628a884510aa0d4c51c866f05e628ec2b886fa861b14543a489f31a3a285c336897309360d5c44742db82460b6c25d889110ae0c1e2cf835305050b6e444884f06a625f414142cd86a60d34440428383ee25cc57a895305b6285c01f84390c32146408587430e6e0a8c10f41b3877a00dc248402980522aa2084c5750cd62eea07bcd89093500a65a68029164501d64cf80f7074100a603a831900520a0c3e8810909522762084c7d100ea0c6401488c702120f4446185150dfa22ec0d98829059a19e43438aed118228cc18380710fa20c640a7899f0f6a27041a581811452110446442cd8632145437e88bb0fa22bb446082cd060f03e40878113093611043368bbb11910b36038831913a605344cf80f70f6906ce28a84ff1182278c18c85150dfa22ec038814f036606a457e834b06190426463831900521af41f68355079e0c6435e8117005201c40a7810903d60fb41e082cc850700a403a830706320de4254820b0d760c64673851505062e94336849b01f236844e9830f19320b8c4cb44a984161aec18c811707da2a046d089d319320e821aac31906aa03bc3ca444180e21a5a183c79f0cb61af403a8029060e137c1e885b30a2a0c642c8844107860cdc4178071095203e4023810f0226126c3368bbb107a1a5e2de82b514621c52254c071063212a40a744df8f3e1f2c32d43078f3e1b8c32d86bd0f3e01d418c84df00e21a5c28a8029060e32245f447cb8d7a1a5a26fc4df0d2d1e7e32d84ff00ea1f2c038831900521e7c28a8ba511522fa407c814d1067035454247cb9a6601d418c85910f3e14545d284410786228a3cfc6bd19cd196e32d89f08e2b27944e6410982120c2232dc0750cb601c418c80290e2a1e5427f831900e21c546738515174a22a45f480f913a6053407989968f37163c439465b80ea0c6401483cf07da0c646738515174a29b44518b6b0cb5137e19b84de8f2b0c6408b835507da274c07983a086f3026404d837915451c5608780ef02991bf62ce865b878611022ccc5990f2d137e41a8795147511066c18a3e87db045c4ae407580ea2d3209bc4e9145d01d632d8074812f05dc24d4075812e212403a8c1f113a1b3c46387cf117a048c0ae81370517230c28a89ac826f00a408b828b0a1a04da145c8c11662292209bc15d113a1b3c3e788bd024626b204bc28b012e01d4091813701ea1f2a145c09707da045c04b80d500ea00a44f880f301de34a46998c87069610f414586f90a1a2cc44c4425788da2cec5834097812e057460f409793de2c8c04b8075024613fc09bc2eb087a0ca457988ab0dfa28ec4c483d31375025e59184ff087a27c4014811700ea1af4220832913da22bc4c489d707962cc404b84df00fe321c6944075969a15b403a813704ae230c44e832d105203d446288c084af01d444e86cf022e00a409182d104ae307a09bc075026e15b4014835511861c5428a8be901f2052c254c1930a7d0d5635e811712ba1e6c0a6879f079d01d65918da900e90bee2a98c3a827f177c2b5407580ea04dc17d835505d6048c09f42fb895200a408b86bd12ba045c09189f101e603bc17d83a080eb04dc21e856d00520bac09189f100ea04fe09f8ce680eb1af408b807512ba1e6c0a6879f80ce19a23cdc6bd022e05340a580b910a51c56460865b9b522c8a321c5150935) (ReplayFast.packedGroup 6 0x1f412d897a8e7b07bc39e824a96db12ec1e84aef84c21532521c1a100a61514058822488fb16dc5774241822a05220a6c0710b76090203ac071096a0c6435e811719a6274c03a814c8053016c23e84a5148614a4014442d806610b41df4b6b80b60b443678676954b16e434488c0852f0a5c1538736822311fc08884aa87770bdc179817702150ede1dd83b715491f4636e8c4085ff0bfc3e84b67962a31820f1c1e303a21f525b2c82316ab0cb44324b5190922dd446346a9876a1dcc3aa40f78d5203da2bcc61303ea15e25a3c35d04ad2d0e3678c1a967f14346554b2980aa32a24edc0df17f5202e33d867d03d6276c5fa857481b30404236849d10160bdc54781ef03ee07cc0bd89d5078e014c06c87748e270b5c61487128f1b1bc433b46c58d8a178c37247718ee21e32592c45f0cbd1056274841480f7003445f807b030d2c7e32085a08a3711b4371851b0f0625843bb8105078e1272371c46d17d2126408286e29613126c24c810713a92bfe14f8c9695fb1bd437d827318ed071e10181c695f308246bb4af58702069a1adc35b02f305e44e34a5982de2962277c5230d6a30942774af384162304349858695e3320c4814ae58d1e1c42571c2e316a12b3607c89c68d2f07342b3451d8d2e147255bcbed171617e443d4aad8cfe19e45844aab88be2972551c2cf05a222024e5c9cb0aea173c0e74a9b80de0fda296c52d0e152a561f48a68946b11442a245db9ac21bac2e88a348513176c1448634946b107400c8a34951b20fc27b893a95171b5c45947e592161f92543c43518f6242a538c2b514e123763518c7a8fcb23743f28990849b09346c34a75979a1b0c48d4a7180de0312537c5f9138529b61be83e90879299e2de865e8f73004c00587b894a30bcc17a81fd03f62a52525c2d7151d29260f882208f1f1aac3c742578d9e095c50a4a3f8b7a0ad44f24a3d806e0e7a220c05108810ef60388065077928ee02180410aed28e605382248eaf1d5c3d649a5872e0e744d24a358022006c5ec43e98d3e0fa2519c26507e928be0b681710cde0bd2183c61503e60c1a0bac17502e6285c17a43e995620fa41be8c368ccf11b43334a2781d635a24f1c6bb144d26fe2d489be8ddf1aec37742a38d5e0a8a4efc6b713c51d362dd89de88ab304c22a46678cce301226fc74d09bd0a0e02d8282889310e422440bf863202fa513c3151b39287e07f8cac943b0d8c5c241098d4e042250dc39d184527f635b8ab686071ad418146ef8016324a331c00b1495165633186ee8547165415149ef8d5228ea0e3c015038d278e18c8d6686231aec18840698d6e01a237fc42f14dd1a2634486fe93bf12ec54d49d980b62ab2069c2e301a524660df891893ab010c4ea46ad8d5a2a324e3c05b147912b635984ac8473120411c49c18c0234ea4ddc2851b0926b62d887fe935701ac11d4223807a01043df82a50b62088a4cfcc4705e904be5d6812e93131af4528487180ba21c4229497d80320044578495d8db21b6c4e149538c0a1f7a4a6c1cb03fd18ee1cb839d0ac9046632f86610bf218ea069c11902b2034a05fcda1017e053a497c06b02a124662618ae2921b0ec424248c5842a0c22460c6bb150d1e3e46f8bc30ded0fa6376837d09020fa22a6c0591a7d0f7e5a48431168e0a244b8413187be0f942ce83c880bf122c098802300bd11563928b8f0f1e321213cc2790ae90fa62a688c10052201c055c0e707d1017e2458545026202ac5ee83db08aa017c438c72d0f1d214e1d988868f3f32d40974799910e11e433b47818762122a39cc4470a891c5628084ed17351a5e39187988c5b1b3428886f88ba70e6c1cb88d914ce20222a6c32900522014254cb410879110602b896e80532aa40148b4c87db16a450d41438e461ce2014cb231b5210f4014854d0d2e1c540a142f18b222a2a0a1c14307da28ec31682f11176163435f43ed947a03e44e381430246230c1f682cf0f9e22dc3ca878101b6259a1f6c1eb03f61de446388bb0b76287a014c54d06a600a4650879f146a339c1a9874d059a14542e98441129a28ec37d81a5078609ec25483ec8f3f124c2a681230f3e0d4c3a68ca118aa0b34607834d185a042c3c0874303f21cdc3e5c1a5070a02c42a2479f81d6259a3cac0eb05d111061a98515088228ec37d8a170ae20bca34bc43d0a9a050c34b8795098a230c51d87150c591e5625d877911751e0638e8743185a042a3bcc5a90d7d1a5e34b84c50a9a259c1a9874d146a0f4c1678a4f01d6339c2e98441129a069451346978a9a0d4c3a68ca118aa12ec24982cf06520ba407580db0d2e228a3a6c439086e1bea34bc12307e21a5c1cb839d0ad11a5e1a982cd185a042c39f87430e821c5c3bc81f903f60f243908a1d1555196e19a89f68c5b14544e386fb05e215c44fe42f18a2a271c37d82f10ae2231a2d6c9eb10cd15360148d048287050c5a6428b8a2a335a141cacd1479095e62f86f88287307c014854d0f9e22f40a182830246057427f88cb0d860a2c424888308f6232c38a82cf0fa216b458b8257118d174e28a8353147219bc33686cb0d9a0bcc4a684990df6150c13d857108932dfc30d87810f5a112439245ad85ea317c561425793ae0f2c12b454d96462d940a141098c22042226fcc9518ee1bda254c6fb0df218545e78c7686af)) (q (ReplayFast.packedGroup 6 0x14ac00b458598ba005a2c1ccb7002d160649080168aff2ea400b457d923a005a2bdc8db002d158656480168abf2ae400b455d93ae005a104c209002d141e2be8016840b081400b43cb8796005a26ec627002d1076318801687a318ac00b43cf8c42005a1d4c55f002d082e105801685ff15fc00b429d8d66005a136c6b9002d098e2dc801684b716ec00b42198ada170a10ac6bb002d08362db801683cb15b410a41598ada18d20abc56d043104c62c58016823b161400b410d8b06005a068c587002d029e2c08016813715b431940998c4a005a048c57b002d012e2ae8016809315b41e840478ada16fa01dc56d079d00564ac801680270e441c782b90639002e00a800b0026265c0ac803b002a002c0098997065e13e43fb4045875204c201dc0150026002c08687bd007604740688aed0fce12ec53c87d88077026c04c8091041a34c40058013002a1ebc08687bd023a034401d87e709761f64022831b14821f02022c11d014e06d4022804716b6051a01dc11d0016004c00a87af036a029c02280470076259c06a81470636079201dc26304ba029c35282cf021a034424984c507a6002c00980150f5e0df437087bd023a048c3f587dd00761e5402487c10b56259c2d980db04da1d841a4825b0f5225440ab867d0096272414b8c3080970f4c05386a500961f4c3ee803b03ee07bc3f786e30e462cb42878d6f0fe50a5e10f80a9044109b605387d300761cac38d81ef043e0884054805c80930124022899c84c71f1404d809901220cac568425b8a2a264a08ec0a7002a1ee40058013021a25943de410d821a005400580130136026404884ff0239085e1e3877b03fd07760d0879e81a3005406887b90132012c02382170fce129c0ee804b002a002c0238013131a12ac3de846b0a0d085e048809b0132085c4cc801501a21ee4053800b00261fac4ed87af09fe0432128c0e305d1085e00a80d116161ee2106cb010fed0346022804701a205245ad80a681a30054009800b01a21ef43f5804b008a011c0c9853f0a8a143422184a70fce2c1c1d383f5075a1f62068c20d0fce005400580130fd6085c3fd85150132024404d80a70d4a034210bc0150016004c12887af065a0d141a087f715161e7427d84e90d32085a128c045008e03d40a481b509fe0bfa10bcd2b0839083604c804b008e263425381dd8d6a083208ec7af065a2b42068c99315a1029e08681dd014e1f2408e86b70ff61b3c35e87e70d3a1a0c33c80150016004c3758d6109f213b43f5841d0a2a17e406887f283bb029c00a800b002605620c8c6830cf226ca0acc32d0f5d04760538d3105a204343e48049002a002c023801306560cb43ce87af023a0c3c340868f02af140469584ed0839047600a8013001613fc3de831714c61ee2086c0a7065e1fda068c04b0092011c5dd86f90dea1fbc1a5860b0d76162c3498312814f0264048809b15a1005e5448017126e13e45c9407b8eae187a016c071022e231c4e28d9a803f1adc36b836d0e15005e5448bad1716351c5d28819171220ec0da84ed175e22bc1958879003e005c18d82b90729005e41d84ff124e0a7449f8017069617f4457834d0b8e2e9440c81b5122623943f787ed10b616c4016807b0bba091c0538943191622fc1b8889500fa25ec5ad8ce509b9029e168805b0d9e2f2c5e386f9064e14440ab8b7f0e96151439b8297147101ee2a8867d131e250c2b48a9109062daa016cba5103206d414e87ef1ae60a3c645837104b622540f28b5b00f5005e2fe8ba5103206d414e87ef002e158412881590bba061c6b9807d117d007e41d88af065621e45d288191a8e06d43f7801f112a0c5c48a401f97120a7449f8ba51032351c41d84ed175e13fc493805b115e0cac43c81dd1806216c2d885fd036a0df429b89130fda296c0c8809302d611a4086815902d2034400f8a910b82290447f802d0f6207242b08251144e177413587330c160a4c5f1402d805a04745b68148803f0a7449f85b10bfa0d3448988e504da09bc12882930f62007c10f822512de1144053854482b313fc53f8926821b056408641918fde06420eecba5103220ec601885b036a0df414e893f00b6244c3f787ed02c601fc0ee87b1042e225452d810d032324441c8410d82d604340c8850d0a7e14ec22881a6842f300c18b8d93021e0abc46241dd980617f40da856104a217740ee88951916364c157863883bb182c12885610bfa016c1758b431286263c31783910d02085c13181dc97132eb45c44ba5974a2a2427f8b92975b14045c94b9788a20a9c3254ae1836a0c6c03884bb02a125065db89908277366c09d89c4918f12ec570429d915e2e5c457829d1282216c2d588af05a234cc463805b12261fbc3f684ff124e1de447f832b10f20ba43ca80e701b6284c2768501103212145d781b512f20ec42e38977121222fc44a89430d9e2f542888992928322bc69988c7058e0cb4197883b128232f440c84ff174b2d04493452f8d6a22fc2974aab88be02542de865f19ee2aaa5cbc32d10752dc618a82c716e21adc5268d9b1aaa277a5c9c83b17170cb4457479980b61e62363c6c70dc90c1e1b1830693271b3c4c94199833235425c4c6db0db22eba5c2c6b50e112e061ca838f06d627824d5c31905c2080c4d589de96df0c6408782e30a16277a12dc9110146) (ReplayFast.packedGroup 6 0x6da25bc4b7036d130e26181b68a97152c0db446188c206da22ec45d036d116e22d81b68a9315240db45478a8e06da293c527036d148629081b68a47148c0db44f789ee06da27ac4f5036d13ce27981b689f313e40db44bf897e06da278c4f1036d06ee0dd81b6897b12f40db469d879e291a2bdc57b120d160e1528d388af713fc418455f80360064008876a80d301a460981b680d3016c452806889df09b41e580d080d313c44838437086a13bc03488dd121501a618188f509e2241c5a0880f00e2130c48f86d711a20a7412d83cb0c62148c03480290af626c41dc872b05c913be18188f509e2241c48f86d711a210dc02d85b709de2a1c2e0869c89df1b9c2788907123e1b5c18d84c300e21f240a8883312150c0e1818937120d0c0e18185af182606dc60485e709e2246a181cc13036e1dc442883d311a2245c1318939123e02644af8303079a157c08e868b0412160c0514303860613bc497880e9273016c4524937886a10cc2d48b568ee30f4c21a84330b6a24dc40783e307ba01343b883ad120d22965e686cf11491dc602d8437086a24e448f8c13036e12fc3b884f10932127c48d867501f20ba419c80d5135e22f249cc4370866016c53a84f10a7606da3b8c8d1121611ec13685230fd603e408b888b138e0d2c3b8891717be0a4c15288bd03820e423b8c5230ee124de2da8c14925f2d0448348d18aa6016c2c888d0924f246c19788a4921f0b1c4874831914a0cb441848d1886a10e42b946ef86ba1bba456c99b03d307a41eb8b9085770c5c46842ad85760ab40514893911a081c52f89c4802b224c00a452d8dbe14b20dbc8ad065e06da0c3c00d01e601fc0c3492585c636023b8c4a50e1a00ec04c4453883e0ed43b884529243182c098491d837a24ba48cc1bd0fa9245612d80710c4d244e3478d428e9b082c18a82c7158e1f9c3a6491186363642487c31b157906b646881ad0e1d04461e581109213026438348fd85320d3c1c248e584c60472470c4b30ab914b63ea852d0145235e36c804b079e1772247c263058e17e41e78658891b0c6c34a8687091a123c46b815100d61f4e3f387d291af1a1c34a888d037a0da43e94839911a053a0dbc93b107206da42cc8df142a07fc07d871880eb01d401d8cd2907313fc6224281841a026414041b7836e2d32140c7090e0e19646ba818f05021f741bb41b7836e24940738838902f082c10a8689002a0c3c0268ba28817047c0c5817f072106de40b81b710b2102c15c88e491a321dc1c683691119224e3a6806b0fcd1fa63f38392881732f4622435b86da23420dbc817124a24ec3f4890f043606dc49c840b11ae0d6c1e9858111c2322c44948e1859e1e540544877862e0e3c1ca82cb0fcd102e10d88d7127a102c492483985d20b44456440b86b61fa4470890f199e20e443b85df0bf217fc603856b0ace2d3c20580250762155406d84cd12c121de28084ed1522102c50988ad06562dac43b85530582005a1adc6bf11f906de49d835b127a205c492837d115a0b4419582e910ee03540748839191606dc2808893121213b42054909843617f440587d500fa25ec672818690170e4425682930b410d6e40b88ad124a0b44195835b05d221dc44980e9062e20e440587f286b70cac02d8bc70d9e1fa447088df16860d744c981ef0c1e0d6c4b388ef85a203ac07480db16f223bc19348ff82260c2247bc05b1685113e22788e691cb2b4c43b48db86321aca0a6c3190416053246ac1130145170e4b2896710ba170c50c80eb10ba170c48b87f1015307dc167805b05ee2c5c0bb85a1044209cc0548c9c91a70854189400b80162e02016c00b005904ee005813a8a5f002c29748d180162dc21dbc00b076d23160058b469183002c51e42578016095a45fc00b14e102fe00580be915f002c51f489580163532188c00b062122360058d9a90f3002c6ca4639801618e2108c00b0421216e00589fc8607002c18146278016189a2e0c00b0b8120ee00589e09033002c4de4811801625fa405c00b12e91fee00589548b03002c2c047f78016312a2bec00b0af90ad600582b48fe7002c48a47ef801624421cfc00b073d0e9600583a4882f002c20b47ed8016273220cc00b08310e8e00583a2881b002c20647eb801623423f3c00b12111f7600588f68fb3002c46947d5801622fa3e9c00b11190ac600582b08e1f002c40846e780161c3a17ec00b0dcd028e00580a284ff09fc109402b85fa045c18b802a8f93002c29189f5123222fa3e2c88319c220920b8c51902e214fa3e0c4b309491ee614f86468f631af453e8117097223523cfc5bd08be2a6a3cec263042a082c068456d8ada2aaa23ec56d17310a262b68288802f11f400b478f95f2005a0f1c1e3002d1dee2b6880a8eaf15b45a8414d829a005a3a6caa5002d1d2e57980168e572ab400b46ef8f1e005a35dccc3002d1ae65228016817f02fc00b41198ada0462359c8c1002d0a36146801686230c4400b469d994a005a344c689002d1a1665880168c73362c00b46359b42005a108c211002d12b625680168c672e8400b43038606005a318c74d002d18ae37780168c4f278c00b46258faa005a310cb31002d170e2b68d628b831a1400b45bf9406005a2ddca2b002d16262c480168b7333b400b45b79992005a2c5cb69002d161e5a580168a57))))) (q (q (q (ReplayFast.packedGroup 6 0x12560f785570f1a0bca220c6a507b2146a200c6cb18690f661d68b0687ab13c41cccb15107d0d4e23a810509350bb6057895283bb07741e38c3f0eea1b2c39241dd8de219dc24a85cd078e05863bb8436820f23741ea8b0680a30acc4464027820e0d740138847020e0d4c1ae889d020e0d2c1a9835d03ba009c028880506360582155c0af08da121459d889280a31a94488810706c60d9428a8050850319dc082888a82c3211c44e8281116102be057853e804f16ac3528911020e0d8c1b28515004e014602884510a75014628a874909260e6414589d511262b14636860f16fe14ea013c6a50a2a041c176874912220d8c1b280770f0610e4047878b0f56009c17b8221020a0144449866d187e186c2008c8480a314543a4808f0f56124c1cc80510e2e058424c866d0ce230fc0e785cf0c35058628a83d90a75009e083836306ca1454352874900ee124c1cc81dd12220bbc24d849f08ea009c4ea40778a2a15944ab4027820e0d8c1b283530a2a1104112856508721f4c3af82ab12a601dc0b0802707ab0f5429d4953834e14fa0eec51502021a9424f83c1020e0bb417b81eb1222126c3368c3f0c1604741b183650e92077404787ab13aa19c466b858d0c3617242b34911820e1454352891102020bb424d849f05ee19b42b88c3e9223041c28a86a5122207dc2cf849506aa0bb633a82ed09350d561aa82f6892b1454338895309310d5624a835492a719ac2b78c3e9223041c1ae83530696145448880f70b2e0bbc0844911908e201444e88b1058e24446688826889301c42608150820f145424986a5059a0e644a589f30df6285c083866d0d9a1b2c179849904f615c4224853a815f02bc29d46198c1604722b2c515028102e630580a5062a1eec415800b018202e432e89950c72177c2de85530c32185c417856507562e3a26fc6cf0d3e27cc41b86f90a221bdc3058bcb0f7620ac5af820b178e183c26f88e70892162463a882e88a70c540058453036220ec1c64943862a0b1c229838c9283038c4b3493f988e267c17980fb03de1c5a49ec71b11160b6459c49378762234248ec2cf04422cac17b42bb857613fc3bc892c85772aa449b82c109fe24b445a82d10f2a0aec4308cbd14c6207a15dc9050a1617e400b85910ff22474034881f0576226a49bc87f11430cac45a450b89da2282069c10f01de142c06980a29033177c494892d18fa24ac4a8821b111e1bac33c88a9087a0cb41958cff106a21cc3fd8977103224dc3ea831d1aea25e410c456d859215b249dc0a51149203e21381b68dfb145437e46ad83ee1ab23b9cc49053e168c2f583db0c96191c1128c2b176a15ac22584470046187c1da87730f551dbe14f85a30bd60f6c183864b044a159c2b5844b088e1144011866b076a1dbc40744538fce070c00543db8b4617ac14f82250ad6192c65f802307b6114a493c2bd14b902d61378269016a06060c0892685630ac432e49398362070c05142958bce1b943358294926f182c151492f8c0617ec4164927850e028a48fc2b50cbd1f063d3861a8057045c18b81c1029e00ac03687e714e513862708532811b116c10684b7079602341fd8afb005d022e23d826d07961f04106808a923b2d0448dc92d122f299452b4909853a2422044c26d08f60222487cadd0dd502a62fe895280d301a4054490b80d22502483c0691981146e034851a91eb01a45e0483380d220ca389c0690e2523ae0348afc917f01a445f48d180d22582452c069114911060348440917b01a463b488b80d2286a1b3c06906cd069e03481a68ccf01a4333486f80d2328a154c069055121460348cda901f01a467e47e580d231e23e9c06912dd1cee034873a8f2701a4618478980d223aa3c1c06917c91cde03489908e6701a45ea473180d22f12204c06908111c9603487928e4301a43c4458380d21c922bdc0690e6d157e0348732811f01a4047443980d21cc221bc0690f0510d6034872088672fcc4544405865621ea201c6830d1e1f4a1ffcd79170d0ede195882686070cb445441ad835a21da140c2c7071902361e584b707e501a603489268117116c25e851f0796161c1db83f281130f2c3e0406991a201a418188f480d3157c45e857b090229b42af88bd00d221442bd8b41101e1014044808d01160ffc20184350fca247c4a884bb04da0f2c014843908660cd4437858317da0a0448b442587f60fe42128010886b10dc21a88dc8abf222c48b820d182613d422d84e50d3a157a445c06910a215ec202840307fe02340458089087210cc2d886490526304c5a084f9101e30840e080e9072a259c18b888a917f00144e546e38d621b8a40bc263102d22963578a5084af1aac12b46fd8d4e1bf2449c6b1161120ce0b78af490630df428147c982de28ba183c6ab060d05d635581748ee30c6c4494015863600520d6c317035915e62cd85788ed7024c45f472b8b7a243a373c31b1239044625d81108a9f1aac4c9402d862e00b2005c315001514de2788a9e898b14dc26244cb8a6e132a263c537098d071629b81c48a0b14dc28244658a6e1192234c53708d1118e29b84628a6714dc29945318a6e14c20dbc54f036d06fe0df81b68387070c0db41af835e06da0d8c1b1036d147e28f81b689cf139c0db44e589ca06da271c4e3036d07060e081b6896312c40db44b98972) (q (ReplayFast.packedGroup 6 0x4f41e1849115aa014203ac20b042a00dc249831913be1f7434983090f1e2352028c015087900de0288075002a227403a83190d7a045c4e980150656307c4338037019a1ed203ac32906321af408b89d313da27c401b80cd132d018e12e81e680a3005469b403785c60c644c4847f040e034a01ac01512d900b60328d0a802b014400a822f0632089c09c823a802b014400a831900ea03c401b802d022e1af44c48a8100761234292830913a61a54257803509720db420b8532806f01d418c80f1107600dc02880630a4a03e408780f70266026c01a84170f6606742be87a88137018c18c8151036a04cc01b80f70a4a043c07c8075002a014404d872b06b6078c0f0813b106e0d0443a409b80c61b9c18c828d00a214940878133118203dc00a804900ea03c441d8243008e0fd4234840f082210340f0857d06d2026c12c8290826703dc0318015009201d418c80f11076090c01b848100a2003c0e981d502b216f4099828d0dce0da46878291013610441df846907e904ce03a831901e220ec12181590b7a01440ef803701ee018c29280f90b1a0054099838b06960db40cf8405033a24c20acc075063203c441d856f048504ee2c9819d120903de0e0800a80c7018c03a8037090203dc39584c5128503de02881df027601d418c80f11076090c00a804709860e2c1a5836d046e067c5cf8a291161018e09d8075063203c441d8243006e120400a805101ee1fa403183ef098a118402340f782760c6402887f303cd018e018806280eb081c446800a806f00dc07b807502b21ef4087848d01de0c0c41a4159806e26e40288319006a1234089883b0146090c1828a4c80eb03dc4dc888d00a20c6403a8035091a044c41d8301048503de028831903a2279441d80f186d623fa03ac229097e03dc078801500ea10643d98159058e0b1423e801d080627441ec415981ee08a425f89b9111a0c6412181eb139e03c400a80750f66105c20c8797063214c418780f9091a08441ad836d0d6e27ec0ac8ae4845303dc078801500ea26e444683190a4a331407c883b13ca090c3cb87b303d60c3a07bc01500ea012407889b9111a0c642608a31198a1fb441d89e4806f005402883190b1a08c4114856f005a16f402480370aca130466a859d07ea149407c83110b3e109c14587b3003a03dc3d4428b8dce03d4028801503be0a2c1a58b730b9a17ac202887e8b9b22c422ec32d10791016350861108090a2e0de828a86230054016804909820fd40e0845d0fce0c42292c3190a49167e18c836d0d6e0c243c28113082e15f22cec3a7133600522ccc6cf187d159618c801500a215bc01685bd006e08a449189290aca014400a831916e6258c2f5892b10e6077c45487bd1916043c4968d270611159618c801500a215bc01685bd006e0704231810f0f7a077c2cc4037809200dc01a81e10b3213042b286e707ea109e21384688b331e6c494457d8d6e0db41ad83190bb20e4c29881c08adf00540d680468acb070425f815081e3043c078848c8a4b271441c448d863227144468146844f014418c822700d61f9c184446380e2130c0a7405180a2002a1ecc5990f510146028877086230c641c98cc510750c3e1e1859d0d42309a180c30507150a3644683190dce23540a5423b80d61fa207bc51501ed08de4988935173a22aa108c03b19a603c40f1c7b30f2e1bf43d441d789ae14c200ac319122a082c188801504760194035857d0fce1a0434a82e305c218d420c8797082e103408b8135027a2c341de83d90f7900561888319002a01ac11b86890af9005610880950c4e163418880150416085418c830111b626241a5836d061e077c1d481e30c1618dc231828d00b6189c2c681d7080a2df2146c2150d3212341464463922a075c02d8525080b1bdc52a86cf19950c3e10583190602262446d836d042a0c3c0878211037a02541888015080a00d4018846300c51496482892d170621fa231c1bd063205441888015122a109c231854a880b10641d286370c490c0610881bd01260c6434a82e305c20c0408b8635028e0db401a8669082e1ec2180c2e105c61a4c10881bd012a0c4400a820b042a0c64312840506da0c0431b8147006a1062202c211037a0c44145c319071508461888215063215f43f386930d021a5417182e10c6a2304089811701461e3c108838a83af0c4400a891503ad084608b80f90622005448a81c1036a04cc09d849103ae084451088408423084447c828b124508460ce883714f223ea0ebc90100b60c6410a820b062222c41088931080a236c2be830f06960db4035810f128e08ec3678b9f0dee182c16886250aa2075c33b83a508da00d449484bf0dcd1016458831104160c6417182e1003a019411d81e10809084610583191312045c540821105c22714494801d0cc629e441e42119312045c108877e837f108c21083dc835f06fc0d780a2893712045368950892b06fc22e81b6840b0ea410284ee86ab0d543fe8101142a209a200c22b0e410d561cc83551042009c200883d183e11060e085248803009c29b83550f7620ac352846d104e340c50a88df16d62f1c08281cd090e07fc075871887ab27c4414435586aa23dc4134355859e1a941ea859f03ee25cc37983550ce215bc24c43d5859e1eec41580270d4a0f5441a846d0f2a100424a890d0881) (ReplayFast.packedGroup 6 0xb5c33b43c3859e168c3ca805b176e16cc5b985670aae146a1dfc4f9140a1ff2178c20d0b1506be1ac81f9139105f635082f08277116c0d741098b3618442258451088e0c3c09d81090df61bd40fa866b0cda1b2c45e85730e4a025c62b413b8b3618442258451088e145428c873b0ab22e3c628857880af0f24473877500ae04ec39241758a320d9461681750f9205f21d7c4e706110e9637586790a550dde00d801100320e821adc3a907490d463578ca682af27940ab4309861213d454643098fc613e44e142fd8bde191a159c6a11afd025e28b8096835f06bc0db429b8cf619f42fe85dd050e0dda0a0c451028234e20eec515187e0c3c37d866f0cda077424c416f8bd2178434f854d0c82356c1538c830df605bc47542559ab21b1a11ecd53015e157a0f3c7f3017505fe16080ba823701642d283e1089e0f9208cc0af1aa61152023c31b008e22341b782b3071901be12a8253050a043200ec01d16cd011e1c7839506e220ea00ec01d104a011c420806f0ffa1b5c16b832b0176046c04fc6991a56027a037c31b065602ec15c8ab512320e52023c047003a20941aa883706ba1bb416b86a50c7a153c5ce88f70a1a182c03787fd05e607ac2c481190237298c41a411988f60bf205ccbd30e3501be18d81c109720e3c0db84f5166e119c4538620808f0074412835d06aa1b3c16b86a50436011c6818a151392153c5e58bc711ee0cac288860f13520c9c0e589a11299011e1aa883706ba1b3c16b86a510561eec5af80fd142a0bcc2a788f701f607ac305860f0b1220bc0f383ad075e0eac38f401d862a0cac05d82b9112a114c42086cf00de0e2c05c801d008d02e618a80150416085435983090f0a0b8c0bf87af038a07845b0406f8b460d2c3f380a509bd011e67d8611191a2eec0f58c3f0782143411e8d0d106e348c0ef87ae803b02e402383d30b1a0b4422983110d4e1b3c5ae831506fa086c2a9832b16d602ec23582b9023220f400e829b1261007615c83150d7a0d441a5836906d61f9c37c8c9100de14340e383eb023600721a8c6bd05720c541c5878515c61fec00e82070a110466353855314762f2c3678611178e32341878c3f01620f143bb88f481730c443538453062a2254163800b10220e341a5836906d61f9c06081190b1a26dc41386cf0df202e437b4311862a2254188881110810c4618a889514c90c3e2888c6e834b065c0d2855e860b09845b9430390be208427f885486031214238846f11a109e613e827883ab188c0ea8c2485fb12c446240c381861192150c76f0ee50a364448015109d08be1958846844f0a8451141e3903e009c40a419f89fe10ca0cac6110b31053e14f89b482670cac45840f78d9e1bba05dc0bb16ca08bc439877910d902ee09980bb10ea03dc431814f10e60654013819e832b065405d8875029e21cc0cfc4f915da208a0cac9eb10ce053c43980f710c602ec43a887f033e065457688230d4a254433c82cf11e620040da846d0f2a0f4c3e185010dd213b45428b7701aa078c2a980690cee210c038831b01ee218c43283230461078e25683d106e2075c487419f90fe053c43980bb10ea03dc43182cf07a621a43e1898f0bbe1e540ca8a85160e036c1d8856716e6222c2ab81898a1e1b8a0a7c4ff16c904f63e982f6817702ec2598873097604f440040bb82662d9427680ba827b039c0cf40bb8176200407b8863027a259443940bb93d6219c0da80bb03120c6c0a78462831327ac43381b501ee218c1e98843044e14040a48b7700da13e40c4887f0faa202a05dc9eb10ce03dc431828d01f2045405d831b108614045bb82fd0696078c37584f90cf219fc69e83cb095a14cc25241e3869603dc43185d1170a078c43f42fd81ee271c43140bb93d6219c0da80bb044e0542146c0f710c61a3434186c112a221941ae8282832b27ac146886681fb06541b280fc8557130c0e08150855313a406642918c7a268c2de8658851b16442d1858110f5033613680cc83a31c5c0e8428b88f60996136828284b3289c4b3424d985a0d4417a4177859e27644e481770abe1d6412687168477069451a40fd81fa05d428c817c846f0d5c29c82ab090e031c0854231959a051a117c4ff026506260da80f710c621b4013887509760624114cb5b02910626436806700da06d40c48085044f03540cf418981ee218c013887509761bb41138b170c420624270422781ee078c431414f836a03dc431831b00e2053c25d8875004e21fc63482fc8423065428942058ea610d20f3c27b0b520fb422283e507ba01542b888e683c70d7443241db86961c2a0eac709031e14c20e9c021044102c632380b10c8907463c18788833f03dc4b38862833b16d45f0415984ca231a015c1c1098600ac1c7836d06d61f9c696849481ef16b407b8873027b2194600832d09fe208a066c47b0966033209dc42308420f92058c0b1055104e636e8a2c82673004432410f84b6081207bc37d0a0621f402d88690f862d5441184ed0a0213e45bb85c7069a2d0440080151916210c43f8a9101d6034c2d58a13090a0ec4390888b0ece2dac1a440d38a221b340ed8d53015e05c40d340cd879615744c0818d0a65026e23685150afd01d6067810108f1014622f876a806b01ac032807100b600dc18c89df0fba01d434086950fee0c2401a80f9026a))) (q (q (ReplayFast.packedGroup 6 0x20dc136851b0b62287417a854f06c218b414380f90a1a015c41785bf0d22109a00fc13909020a7436b85190b6e263c6b0883d07d61414266852d09ae029400f882509ca146e00e882089cb1a9441587bb0a350fae370830989ca0c2419583ea8a3716c452d84710e62157a28cc9090dd6358426b8a6e827304e460f440583f6073a1b3c50f0a7d0bde5f488368273209c5b38367107a209c09c804717ce1ff205ac825104e0b5c531404790420b1c413801506360cac1258433008e0e5459b8181016a09ac0f08ab28273209c1b3883d0b221a84202884112a204e441281f705460b5c305897305ee0d2c5c288370d5a04040e94139904e0cac09c801f0176135c4e144058436209c1b3883d090230cc412832b043a2f9c20242498aa60de45e98bc9180e0b740f8846f14ee108c12488bf081317dc20487a086cf0d9c4108513803a209a1b3c367104a14261518b1f16e50d9e5a087fd0b1e087618b81e7111a0da4157838c82131644350861119f6042418781f51a722824153821d0bc217a43f28a590e6d09f64a082d503de1c8c3be8059155e294c15383c9143e1f4a047c05b02e214243168511061e09f411e80af011e1c5c1b387ab02ee07ec30d4509886e221c02d81710e4a08f45a0871e89c318b42888d5306cd137e0218b9089a70b1c18a8816898b0df416787c489830f8440e44ad83f607c4422447988f210da248c81d168224aa0abc1570485075620d86dd03a912363db87c70f9e00543df447f808a2172238c2d7185a2fe2231c1a10f050c065db856b0ad217a42ab830085830fac09b429b8db2118a08dc3ad023502ee16080ba84bb0a6c05d402d805a02ea037c25d00dd067e12e819e813f027c05d43df87be02ea054c0a901750ac615880ba88d724bc05d4467924e02ea05ac0b501750ab615680ba830f061c05d44639a5602ea0c8c1910175117634280ba8027004c05d41c7838e02ea22ac9b3017510fe12e843e889f270405d444591c602ea21dcb59017510ce55a80ba88631da405d44158fde02ea1f7c7d901750fb658880ba80fb01f405d424f849e02ea161c2c301750abe15780ba810f097404343eb8bfa02ea1f4c25d0c1101fe03f80ba85730ae405d425384ba094a1f3c971017509ae13580ba8103020405d42bf8c0a02ea134c269017509be13780ba857b17ec05d42658c0602ea125c601017507860f080ba83bf077c05d4235857a02ea0e5c2bf0175019623d84b504c90116458845d008a206c0328185968224a2032c48100ca067c34c825d0309043611a810c830b13b455b83e6808b011418d808592d62322022c04512d6232400a8b5b112d01965998944808b02144a284f9026625ac4648015112e1a940328047128e009c4988ae1120212d449482cf036a048c0ae88e90fe202ec601834b0462271c4e4862d009a22c436788f71796153c13d89a9064e072c2e7844504961d6c3ae8777008a1022042c96b11920d0c4d18cbc80cb25ac46481b50dce052c0a8806512d6232400a889701f206d44e3834b18060e2c042818510750f9e28086eb0db21b6c5f5435784f609f44e4417982f605e20e9c2cf00b6293c0fb81d312cd099e13380ba866300dc423415f910600dc424415588a219240568540819311bc28886cd0d3e1bd430a84d302e208f45d98485015e14fc21a8747004a057c064871b17a6055205cc3e908de1444366869f0dea1854269862d02e22ecc24280af06ce10d401280c901710a1e3658c1683c7078c05d428388de0d5c3a2872083c71fbc1c841d383a601a20e2c1b5185d027610a83e080af112c1f6844b1abe0a9c02b864a812b025419580bb013a1a641f7409d865602ec1f083bf013a206c40186ab06ba1b3c37b860f0c162f2c5e3854f16be204c37681e30f6e20244e389c901f207ac0e2869108d604c45e983cb11de2a7440641c58a9e14341ae86cf16be0a0c2df84ca813b0f84401835d0d9e0efc37681e3012a1804375867f0506153c28683bf09960f84401835d0d9e1bb40f186ab142a1bdc07c860b07d616fc2578c3307ce26543ff4095812a02ec40283310a022b6204acad90db20b0440d84150ffe0ae456c86050db20efc38a8431169225c404a809d050e07141c842c18c0a0b041ef4415886610544064433877e1b5c1f0880303c61b5c40f880507c2344c360868b1006109e1ae8c330796105e46f86f703d6248220ac6d7103e20141f086c10d16200c20a8c330ddd10561e9863d043617121f7cd2b08290f864ff880707c20fba207c29f18c5100e0758c1c87eb1ca402e855f08762aba1f7c80507ea204c1f7881b00b60efc4d68bb713fe201c3db82d106560cb4174879501761ff406d8a13090a0ec4201881f12a2274420785d10e29103e4ff880706da007c1f7881b135a016c37587150d0218cc3e885530ef61fec1898391031a1fba201c4850d9e034c39943ef87ea27fc1f783bf100e10143db88130ef220342c0881f00b61ffc2d588091522100c07480db01d6284c2ab855501a624dc24244059026101440f813915221c5457444058aa6100e3ff85ab10262a445098b6b10090fbe4ff880707ea204c18a82c7112a0e343f383ef0ef220321fac3f510090cc619887fc87eb0cb427f87fc87df15b43a643ed91ce160c63a872087c32014408832d0ff90f763f3838c87b3) (ReplayFast.packedGroup 6 0xc0428c2512b5000e0d18b41152a000435b83e100b6001c19a8002800f00fc02185370445000e0d180030cea0b9c243400383460ca424d8a9500022d0435b83e1000e111c29c85a3069a08ec44f850d0f2a011c001829903b60e12023c1a316822a5400086b707c2145c0bd803717b6283a001c05b1216101c00140078b46016c11d8337003a227c35b850d0a8a064c0cb83831a72192c30585c90bd21c440c380070e6e11bc5d984d1090a0b9c58140078d6e09ec3098c97141e0c6411a820b124a265a001c55f0e6e1c5c23784d1109900060d18a9506720ca402d837d0002000c0428881059e302c0d181790b46001c11d82590abd001e1ab80468007068c54a80010a1a016c19b817702f20b3c0038c0b13920d3c00141778346126c00e83350496243c3118cf4800f010424d8a950a1a24240bc81fd00070b3c24d82e9066a115433c870b144e0d2c3e5855e80030b4c0d1849b0652143419b801d06fa0cd42a0808500020734174888102f207e41f882d3000e000c02d81dd176e284c1d8823b0cee134439b400186fa068c19b801d0a1a126c19a8541010a0ca444083350dda0b4c00280070346126c194850d00b62d040bc89c913b20e041bf834f0e72000414e85970ab615642bb860d092e0a0c08586770e82134436a400193920d2c388860b000a000400380030b4634e45db845102ed15662ad8cf28a83092c22a8909121e19e4311870b19ea0d2c0fd89c88a6f2b5401b4421950623e211ac6b70632077c17082031356346c156402d846a098c016403983c200e20b9c1731351107e20f84210ad514be2a98a3a807b00f402082208a47148c066452d8d1e2a82061c0c30cad147e25b851f036d149622f8d9e8a3726ec2ee4519865622ca289c345125513b6276801c875f0ebc00e44eb89d6007220bc6870d221b3c20b44f389e62c5212bc35d04ad142e06f816e89eb09b41e644f18bf2235c4dd85b889cb152c261865d0cc208641e744d389f226dc00e44cd87620ecc399447383822c3a1fac2cf07e9109612585df16a60fd6531819e87df0cb444e43d589e210f21d7c15d075d0ede12d858a873335c446543558686217a17bc33d10bd02e63188890805312ec03885bd0b0e09b41e580b90052109215dcd530f810aa61958343116509e615c8394822b09e40bd80b081eb03d400e40cd819a0b3c08a881f14c6246c5be41e383de259c60889d883771e9c21a861f164104565a2894911420d54554829b0cfe0df42e381bb10c20bdc154892d02460334167805b11e21fe44b380eb01d2036c00e8a99057606d43bc8947116a0c0448281d308e2050452d83b105da0c2402b850d11de24d42df834b022a078a1aac2a9125a0d5400e80e912ce03321aacb450a16252217bc1bb0b562182154cb45122e25220ddca690376233213ec4bb017309b405c406b80d608c20eec2cf0f2a168c18041bb916a0cac15c8cbd065a00720cfc341033e00720b7c4f30039033653480cc81ff1c5c1fa40cd91360334450821d11990336532801d168a252427f892d103e2f9c45a407b8376007203bc5eb15fe30ac5da8c0700f60802032c81d1266292c459401d876e007441a8b15107e01dc2698065108101de00e84f11069019637680650ffa007441a84cd10420bdc41e85a310561eec0848077106e033441785c5033a2804225816f03d60f0430c8644819b022426b80cc80ef1eec41584cd10420bdc41e80650ffa042402d85a300ee09f433686cd14aa190c2f4816f01fe32540ee427d85ee20f42d184cd104201dc03287fd176e20ac3dd882700b614546a982d505a22f2c12884350e36301c5e985e908e61cda032c3d507de0e64032801d106a134c00e88350ffa133441082f7107a142441587bb10820d5441b8537055220bc13e819c80cb209c00e883516ce019442084d38dae027a032c2f7107a13344108509003a20d41aa86cf06ba019441b44cd85ee20f428983d4884f0d5c323827104e6272217bc827065e20fc00e88350d320bdc37585f901410bde41f801d106a1b6405041898b7a2c9209cc69f178d044623d88e08173096c038810f02221fb200ec01d073102d661687d280af062446840478532320447e401f874e18c200ecc1f104e007c33d86790272015c410801d107a011c3fe80e709a602d202bc2d10f2a0cac02d882b0f76298c17487fd01b602e438d805705ee210450a83ef843a209217bcc8b05ee209205cc5ab1792050436788251916210202bc05b05a216ac1748a1307d6036c5318795065620ac3dd80b900ae0d8451240b98ffa16ac42080b91916296c41243eb8da221aa05cc82b0f760c2405c42f7827216dc3dd82f506961e4c38580a50a1a14bc17b40b990561eec5bc8c0d01710c2633586d3126e15a20a0cbc903de0c946c340b98ffa04e442085b7111a20ac3dd871b0f4e10d430f80a50faa0fbc2c2870b107a14340a0852680af016c52d85ab05a20ba450980db14c61e54195882b0f761b3c5b58355142a2f242aa8b790e3a303462c401f93e220a400f883d076e0a6c0bf824b07be2574375401f93e220a4413801f00ae13d44ae4057803e1b8418486ea803f146c00f805710821a7c2d88bcb178e1b3c41587bb01721cc409c87bb0ea2157c14b820117920b74174405790821b3c34f813910561eec1ae82d706aa)) (q (ReplayFast.packedGroup 6 0x138c0538345089d029e0b784d3085e0fa42ea85d1068e177c269885f16e601ba033c54900ce24e204ac237069d024e42f82a31131024616682c9014501ce2de845b132901be1318237019a0d3c2a3818f123d019e1268338807f07b4066402f83da0a0c1a9401b846e1a2c11a822306ee029a008c00d013208dc4a880cd09ae003404c823712a20d3c166870f0592028c0178283007e00441bb801900360d6c053813104c6084a01fc4d3001a08dc4a88099069e0b34066853105061c3c16480a3005e00fc31e837d091e17e4278865d02ba128425180bd01821f141ca8229063900fe34c84e90dd617e4172402f8bfe116432e400d82b6003200bc3f3005e0fea007c09510090036049820d001e019c0068017007e006422b85ff063e149423784dd08560fdc03981ad042601bc375868b0d060342037c67d0cf2034201fc6d90bf21f6c35c4017801e024c10680f70a0e0bfc048831f06ee17e401f801700de05fa07bc00f00ce024c106827f05e20062007c093041a003c094827f01ed04a610681d90a0e00fc18f801a801f003c1d48093041a04a408e80a703b219e401f8d61003504a6049820d079e03de00d84570509003e1d4800f01260834347867b0d061b0436c801b08ae17fc1ba852503b611bc3308657056e182c07b83f307ee01cc4468145071e0d2c02d86f681ef182c049820d09a60f2c28380f680cf1194049820d0306019c129827f05e2004207bc129187e224407b88aa85e3024c22b820d050b17fc330817f06820dd2094c09308ca083426981ad0fce0f8446984c70336037c07c812907f909fe36c85f90749094e106827f08ae00441e785f9007e1964142825302fd09fe10684d30d3a00442ff83b908de198432b827f0a0e06b426383f280cf024c10684d304da161c1e5801108ae17fc1ba83b90cae0fdc23784dd009a019c17884ef04262a9c04e42f18cfa1a2c34985da83071194049820d074610641ad83a1073e10341fc826d05e213bc26e842504261e7c163827d0146102c257818f03060e42212c4dd041a134c0d6879d17361e8c2d584250a4a1f9c03980a302ba0fdc0d5865307210fe62328093041a134c58680270fbe06b43ce84c707e60fe422f807287e304441f8808888cb121c1bf409381261a64370846505360284243c32d0f9911960498481033d091e16380b68127024c0adc9b709d902ee5a0880c816f0c6c0da83948127134c31e837d017610442e3848f079e17e401f80c3048e163404987d7119e23e4427805b16822a44406840301d2036c50980d3090a06b41d887c5127a10da049c0bb0bf2134c20883cf091e1de424380d5033e05fc0ae865d08ca02dc0608093003b00741378ce502b5121e17482d1115111be1318a60817702ec4be846f11f102ee3bc882d06ea0d0405d446f999e0dd2193c20d1649032e367832701961be20e3c4d3119504d60898135038d077623d84b103f2148c0ee87ea88ab12ec02444398a1a03e42df4021804a00840bd441d8bae09ba1b8c11101120634274837085830b04375440f89560fc60c6837081e70dd407940698f9e220c167879500d10fb602582f9019a04c429183cc83bf077c0f087b487bf020413740f389da2e1a077c0f301de1ed215ac2b514cd0f4615e82b082d309341a7415d82ba1412043c15d010d020e0ae8082803b05a400e438589f200721c1c4f700390e06273801c835306a400e41ab8356007203ec07d003905960b2801c82cf059c00e407f80fe0072079c0f3003906e60dc801c836b06d400e437f89fe0072077c0ef00390206040801c86f713f400e43758a0200720b1c16300390dce376837a86e31bb4299436f8dda18da1b6c6ed0a69033638380cc86a71c2c066434f8e12033219cc70d01990ca629380cc85f30f4406642dd8c5e0332166c37101990b261b780cc85870dcc06642a586ea033214ec52901990a6620e80cc85070db4066427b8e06033213bc7010199093631480cc847b188c06640998132033211dc705019908de14e80cc846b1b7c06642238dba03320fcc6b5019907b635b80cc83bb12cc4c341db8dd6136c36c842b0032004400d839e82830b740a041d582e208f20e6c6710ccd05d6355817481b31ac406c41a594761cea0d1c2cd127d065e34f86f4831310441ef41878b621ee2046c6a119e5022e045808c82f716bc549414f8b4e053a0bcc5a7081d04ee261813a80570c5c015417782fe22c20a3c0450b85042e10a874a820f0b240c440bb882202ea078c6b106a50176261849480870c5c078403f8bf2235a01bc04505f100d613b8b7a800f1484066400195620cdc00e84ff000213e2001c03f008227643e340018006000402d832911020b3c4b38c0b113e068c06d80eb059e016c5a0853f015e14ec12683811392271c00382590e7e069408581fd020e1b8a003c1f903f610d43a082368007068c5588a950936000402d8337003a2d041be86b707c20cd40018329113e14fc057853b069a2a440c9844301aa03ac01a8847000e0214021895a800f2d04003844b0b620a9410f822500ba1ca4393871703da10e201ac319006e08d45f480f902ee051c103803482ef0c645b78663132d011e5d982e914ee214c21b40438d6e0fb40ea82c310b5000e0cb853e80030ce419488b3065214340d18337003a0df454a80010d6e) (ReplayFast.packedGroup 6 0x34633786c9166a316a003c00701270ccc668400783f20174141827704f6001c04881c3059a20ec1a1807d0a8e0e0c0b780c50d3608cc09d82e480bb01740ae851880bb01740ae81f9012603440178235044622cc3f182d114c624ac196837a81a307e40498283065210540e0409380ba057442f85ab024607e444c86a501ba066419c860b012608dc036829906a624e43458235163a22cc3f18293082a0b5c0b58a5b17fa203c0c586a502ba217c02e823711da1fd44a2811b0202060c0f581ef04fe0f0406885c507a612f406c892a823724cc25b84b11206046c49541998d4a16ac476834b012222cc05282d7151e24cc3c482f501ca03c607c81dd1255037644c86a510be23b4091850d0652148c20a89330202252c078834b05462c740cc81931166037438941c1936e0a8a0aec05d068a0cbc5a0816f115101760fc805d040e0d0c02e81f903820574103c20f025304a444c41e58226010c0f282e11a85070642287ff03da0a0c18b81c10509057602e815d100607e41418207055f0d14151c07b0721081e2d58293082a05fc194881b0672179c5ca415d868a07e41be820702ba0c5c0b78503111d081e1418b2680bb017428c834300bb0abc10789b700b901b611b822305f20d3a02ec85f03f207040b7892b00ba0e4420a83290672182c15182f9075d01760e082cd0122105403e83af00da017448183ad0b260be4103406d8a46151c49980c500da35b458342af868a07e40b7837d0a0631fa155c31705060e3a142c0f7082a0ca40898913005d09fe24e849f099e11d428e426b83f62342129c09904c6197a11dc05b059e2a3c0c18101069607ac19c8b3f11c908a635186a502bd088604c845c8427173c30e41f984260cdc0fc4213842607e205ec223047a02f2109c3451196333c1ea408785ba021a107c3bf1039081e1d78b07044602f4499413180960f2c09841f992d207de00083851195076e30580bc83630834193801b8852006a090c283062a00540f681b11272081c4e2830b0a5a0b8c017852302410766347822308fa1aca035c34b00d602420e2c38f059a10520d1c2bf07bd059e14f820e82c705fc33f8681087609a4137824f02ca059c0b1807d00fe028c1c88b05083104f6093813c83431b0c28881188317182c1518098827b014c437813c806b00d406541838d4a2d8a0bcc1e7035606e420a83dc82bb0e341c782af1271056e0e18c6681870b1404840838002030c0418acf1186083446584d30d3a110c62140c38b0e0004041c3cf082222ec56788cb09a617e406182631092290401f843c806309ac1348031010505460e081b6823305c408c414b88be197208fc283047a07b41a7401b846e0264048801b023d051608080f911da0bbc0fb81a30eea24cc08883c91abe240a09dc41d04cd04c611b82f90446146c098407780ee05e2094cbff0a32037a08fc099069d037e0da80de81ef0a0c1c940df862e079a053cbff036a029c28c8430814f016c0458903002a22644b380d5059e0c6c1a582f501f2052c459854f11ee029c3bc8027125612d449940a7897e12e4220892b126625141d68a7b092e314a045c0151132259c06a831b00e20aac0138933097607140a8407385a222ca02ac0df00aa1e0c0b781a1089a151202ac493059e154c69288a500aa142c02d862d1a3e0eac428406f8ce6349201fc6990dd613a436c84fb07fd00ce00b81b70cba135c1b6823a8033134c28c401789a60064019803f089e005c4658a6d067605ba00bc06f08b6134c2178033007e1f8c2e880190d3e177c039885f014e05bc03d80f7103a130c0db850d09a624ac22d8b75041a022c00b89dd126503de01f84d3014e05bc4958033085e1f8c2e8806f00e6217c2d58bf0814f00fc0198341089d01be2698033007e113c2ef80f7068205ba033c26311ca13d4295403f998e0062019c0190bbe28dc1c084d317fd0066269806f0032093401984d709c60e0409d803f067e124201fc019049a01bc01984d702760e0427184d308b60e64033851f0a26140c4998b0b103900ce00c86510ba21934037845b085e134c3f18983097a20b46bc8502803310bc01980bd0d1a08d41118018806700cc2718381014e00fc576843c807f01bc01984db09ae0ce401f807300ce0b34048870f00ba2c6a053c4d31266248c28184d3067e24ca019c06f08b6029c019865f023e0b2c387809106520ce208fc2bd09a610fa019c0a7057a134c03785df041a16f4019875716ea0bda043c1ed05860d3a019c06f041a01242de8655014e0af42ea842f00ce047c261815b06520e44261806708b6024416488b9146610b4019808702dd019e49c82c900cd047e08f82831635047e1c9834f03da0c72053c4d300de10bc1f480a7041a16f43d185df16e9029e22d865f02fe0ffa00cc01906ee148c0fc84a5095e12e419c818b07fe0a0c08f406f885e029c2c685910b5216ac04c801b00de213a053c4d30bbe029c07b814511f204a415e833d0a0504a626980a7028a10bc2ef80f7025225f20adc1c102b5051626985df014e051407b415b836e193c23080910671051609f83ad068611ac094c345070103de48189bf1255029e269842f0bbe138c05385ab09e6240c3f185d50ba202f449986a316ea08dc1f680cd03d6143411085670ad60f5c56040bd8a4607e406640a782de)))) (q (q (ReplayFast.packedGroup 6 0x174c083810f0bd601dc4d38b53169e1dcc527802501b62d040b3410f830a206a083c0bd003e0044019847f0bd6159c339832b033e298c4024105803e02f40088033000e048c055822f020a17ac03b82eb059e259c3b980030f2a036c4d28166820b007c05e80110265040e16681d7019903c604881ab071d03be16385bd020e197c04884430a7a0ce2068c38d072a06e404840bd855202f408d8aea818725441648168817b02f400f80c30b1e034417d8903133607a444c81ad1289034623f83550682091a061c58f01de0d0410d801f036a034400f821b024606b40618593033d03be00f80bd068202ac42780e98ef2067a06cc3bd03660912060c2cd01221c3c0a540bd8682163c00f81b5017a0304068c2ab112e03640a3837f1251030600f80bd036a048c06881ed05060c5c06040d996e617cc130885f0b422262068c3d30187007c1be87c50b22074c11740c187261c3c15b81e4817b086c05e858f08fd02f600f80710636005416385bd02ae093465d8658816703d422440ab836a0c6c1c780c3016d01fe1fe845507ed01165058156803f007c02289f680d3080c1708d1b115d011619a801e807304bc45d401f80022c8c0348007003e00e408b8806807301144a8821b0072220c0af81ed092601fc57680d1087901fe0f6895101e613b406c4039808a0bac1f7895101ba19e4079823d01e1007e591801f087a254405e401f8156001c59180690436201c00f888302be07b42368aed0ef222ec0388057113a01fc2d1803880ff0c64077813513a500e61688795043608a42a9867707d60c6445b87cf064a02cc18481c9039e266c0f583a7124a1ed403f80388167036c17440578632082c49281df0299007e66c8b5b003e201c10d82290ef222ec038889d0aa6168c1678795116e1f3c03c805708da0fac33b832305ea041418440578b46154c4a788bb100e22dc3e788c30976015c0c9814901f20bd419188330cee11440568ba7039901e62a982cf03f6073c19082f280af1ce42a9894f039a0fac33b86d30646234417a810316fe151200fc8070ef222ec02b8aed01d2122c00f88c280af201c3bc88bb00ae0354077810f150a230a030c3b11871015e403889d04361f3c45b85a304520b3c3ca87791176096c0388061032602cc02b823f05260ab40b58079118611b41f580c106ae06bc32485390dc503062d181a708a234e4325860b0c3e17a408e87a507822b14392405784361f3c45b85a3100e08a416787950ef222ec0f08967176e284c13e80db118611c42d9805717a606bc36981a716fe1cc40568bf71a7102ce0c9821b0f9e22dc2d1880704520b3c3ca8779117607ac11689d905e612ec0b683590646230c0d3846d020a114405683eb17a6192c2f4805680c3086c3e788b70b46201c11482cf0f2a1de445d873900c203040f08967176e09f406d88c308e215141b38057035e2dfa030c807043608a41678779117601c414982ad02d606a403082f513b20d641918079118611b456a8bd3042d01e625d824080c3201c11487390f9e22dc16787950ef222ec07c81490976230c2368367020a0fac02b8721035e1cbc396858316fe01e403080b28183086c114873904b601c416787950c7a1f3c0d1823f03d6276417980f906460304461846d06ce0a02060c4bb07960fec0608148825f00a4461406980d22842090c6ff0dd5046e5a0819e822f25445a080bd087901a65918069136e0dfa034c4a900d103060608468820307b41f04069800201a207bc147112d03c61a780cd031e097206ec6eb09da2ada06cc23d069e0334152853081a304dc11e834f019a0a940eb4069936e01a205ec699058101a64fb8b23000e01a404ac37f087901a6034889d0f9e16ac201805b05a20ba450983eb01b622dc4038095090a158c33b8309064a361c0f8877907621b4c21b8777078e1c843a282eb1176034433f85bb118602f456a40d192a2201c4c28094817b30b464740958b56100c3e787791176016c45b86e116e6301c2b58567169e0ec4241866b0aaa036c51388d100121dd43a78765078e0d2456288c3022e12ec1e584a70a1a13540a9853f015e2afa034c6e100d216ac20187cf1106259c06d8a13090a0b3c02d88b70ac619dc2e5889d02820c22034c5ab08061f3c441896701b6284c24283b1059e1de403488bb00b622dc603856704b2002438d85510aaa1cfc3b2805707760d2446181eb03e611c427781bb041a2322049c059025e067202ec50f11e9014614c8094800f134c003403785360b92019c5a3006d001e0fc805d000e0a0c18a812101ee0b1c41d832906720764017400783f20174003803301260d040284093806607e402e82b9038100ce0fc805d0066056c048403383f201740038899006626dc028c51905720a8a019c1f90696001c02e82cf063620743528a8f12660bd453180f0800f01740198045000e07e416382ae8067001c02e81f90126168c1518293057220ec19483390c160bf2003c093068607e4048805d059a20ec164828300fa00cc00380bd002e0f9a003c1f900ba0a0c1668091000e00cc0ad81c3107601142d185e700a2152c03e80c5070608cc13782670bae181a028c1b708861b9432286c103b500ce41d847300fa070c1a580d108c20144019816f0991034602285e715ae0344372400783f2024402e800702b5) (q (ReplayFast.packedGroup 6 0x1c009801d003e01dc00d80498bce168c55d401b8246006c10d831d065e01240c981ab0372028c4588283049a2bdc19c404982ee0a0c1c8401b88fe0cbc0278193035606e41c480a3049a0ce428685430886006c18a8846803706e40d580a3049a05fc32e826507a20e2419c812306fa1f1418e8acb00360ad414e8049114608ec455404f82fe0e441a582830122211c44f8881154602944e38251114a094c22180aa8037098c00d401d802601dc00f801d068a0cbc027880480a305fc068401d80262b5c00983450026014414a8051002616ac00f8317098a06d455d801300a20ba406a832f00ee007c10d85df003a05dc1c8401d80ee007c04882c9070e007403e841b07cd01962d5809880bb0d14009405180260d1403b801f00a2004c56b8013003e0c6c56d4051809e034415c87fe809f03440da81c4805f2d4c2b386651816222a009c02f00ba2ffc017805d00ee007c035801300a2013c44c828300d9013e0288899103a0a0c0f68481009e15341498391032606ac0dc809301461a3c04380a0809f20745b9805b1336108c2a982d50b561fd4032804f01c60b9c1da8ccd0eda07c43c3821f0aea361c13a86410425013e174812d05a6013c6664065903a0b543fa807304a20ba466681271491014640e82d50b56086c175896712820c7402d88ed01a20a4c20a88b3044a05ac52d813c8027007c03b802f00ba217c15c806b000e034418a8081046e02344a28013032606ac0dc83890146014414c82090d160ce4312850d0b122bc2009c81d1132004c1a58065138e03e40888903089602ae4b381250a89023642f82210472113a040c2b901a20c5444c82cf103a23b43fa848104a202340098193116602044a28a83059e094402d8b731336259c03c85e901ae3332040c2b9103a034418a8899059e23b4128808d002606e40d580a30326093419c80ef120600ec11d8933053a02042278d48813f272418689c680d700bc02e801f00ee03d4035885f0b5606d409188ed0fea120406f8899013e259c036834b1392271c0f780c701da08e4012813f003901b603680a0813f037c44c85ab0246026645681d280d706d400a831b086201ac44c405d80ee25444db809e805f26dc03b801f000e00bc49588ed0fea0df402e881d013216ac54b8a63076602a616888871b1d026642f82b901a20c5444c82cf1256298c40e408d869624ec0484081889e09bc134807d010202443f18013049e06ac051405d91da1fd409181b5006e217c06f85ab0ef22264481896703a6100c06d8a13090a01744a2809902fe06c202ec5ab03a608dc167805b00ba02ac1c886c10526105433b8aaf02d6155c2b18cbf01fd01761a580911392271c05280b4806f0ae405b402f80ee007c02e821b006e00bc046831d050601b4276809d16820dd4416408d81a2072c0788414805f001c01b805d0b56086c4a8801f00ee154c350808d021e1a0433c8b730bbe0dd4276882d0ef602a4284888f050600bc189850d031a14fc20a8b12815324a408f8818811b16ac5a085930202074c401403780ba086c00f8077036a0874046823701520304447896701aa00dc276837500da20b2060c01f00ee08740da8007046e16ac10d8951003e01dc2018a91134a035406d84ed06ea00dc03680ab0fbd00de03b837509da254400e86e9006d02ae1a783530722182c2868293082a055464b816b0fa502a600f808d002206d402e821b12a201dc49480dd1522035437484ed06ea2fac00e806c811b007c03b821d00b606d4091805d0b56086c4a8837d000e154c05480ab147614244478b751522177c4c280d509da19e400e834f06a60e44305850d082a02340aa853f02d607d40d3401d80ee007c1668091082a01f400e40ab81ee24a2054c01f00ee08740da821b06fa18f4125817f0f8a0e440c580c10cb1017600f8077000e017405580a910aa1ffc4b28845050601b427680c386ea1e8a054c23712a20ae418880d10152223c087867d0dd213b41ba882d00da0be41a58091139201f40f5810d04dd02a61888d4b06220dd42768951015219f44b2823712a22e6c03682f90ef20b34066880d076e075a054c6eb09da030c05440ab800e017400f807701562154057cb410ffd02ae2c8895106220ae4055863d018a204c44788d9059e0944087867902061434057853f114a064c1a58012821f0a6c6b0810789da20b2062c3111a960c44055863d0b220ae40688951018619e437481030a1a14ec29f84430326004c048807d018a08cc13741038aa6254406683530512024403e844481870a6c6b084ed12ca2e6a055c2b912a211fc06e824b0322030c05583e700fa0594048801281570ae408380d080bb254400f8077000e02ac10e88550242016c33c805d0ef2213c37f84ed06ea040c3d1405d803e02ac03b821d108a25440908679000e1efc091837d0aa61644087847f129e1de402e80cd108e143423882ec80bb0d342a9884508fe253c16787950f7e212c1be860b011a05f4256884704b211c438d877501620bb402e83c4821f007c05581b500ee092c0bf837509da0e4408787a2820704c403682f90205043e048823d1aea03060608218820f058c11e8d48803702640d581b90e1e006a03bc077055104161a1824710bd01de1a08076817b215400a888e80ef02f400f80110066016c003837f020a) (ReplayFast.packedGroup 6 0x179c36180090aa618446848115177500b60048007031e151c1b9828f056100ae4db816e803b0b3c00386c30d3e154c33b8a370d8a17c40d08119086e314403a817d0de60bd2007c00f18fa002a007c00f1062002a007c969001711fc0038009001e24ac21e885504960644006801d001600ec265802b004a248c013898b111e064c18a81e6804b1364012402b8cfe31aa012c40f0949002e21e80090496001c536829108ce182c22188a90a8a23dc0c9800b111d00760bf831b04960072007c47f000e29b4007885f015e00943bc884e804b001c424800d091200241a68123043a211401382cf10ae12ec5068007108a009c42b869f109200342c88553001206443df884b004a0dd427680d30cfe1e8c1a885c7095a23441d8899a801f001c53680090056003c53c802d00722cf4573402d94f20eb401680150f8900b6583815e801f00ac004800714da268c23f802f005a003c02f80398f8a00d618a81788063002400386cb0d9e1002017c009000e00bc18d801511322224006843300e216f4022402f800e002446588bb1106057c12580710b7a0c6428a82910d76090c305859103d60acc0cb402b88fe1de401582cf005a298c007c009000e20740c8800e805b2d04573402b800e009c5368009005600e418d8011005a24cc13e890280570b3c003879505d6000c013800914da268c34f8553005600bc367832d11be23dc1ae888505be28545e581fb006900be18d82eb0012268c45180710b7a01141c6402b8b22154c003869f14da002446588bb1186092c03885bd09760a44305817d0aea0f040f582db047d009614d81210db6030a011c375020d00760c48037086609e40de8181006100261a180088033096c277858900960a3c1b74009801200645c180548013007400c863d006617ac004829f07b62fbc0a7841f155e269c65f802310e1002602a801d0012000400c863d006617ac5f7820f004a0a3445d4025803217ac31e803317de083c00089f9004a00ac00c863d006617ac0178bef15cd00be424825b04161204003869f02be0534261807106320b6c12183c11a2a02fa012c58f003100261a08009033e05bc4954009803218f401985eb000e1a7c2b3855712ce269c01284270c760b3c527858f01ce036c1e180090e3a1d543a181ff077500760178019000e163c14f863d006617ac0c3814f0c2a111c64b8aaf180e18ec4d3804100462d3c00e8d570402036c354401d80320a7c64b8041003a0a82017c05d005e013c481884f1112005405d819e809f00bc02e8019000e17ac5b9804f00da01cc0cf885f0b8224ca039c899111e0dc4448406d803217ac0038b730c7a00cc34f851514aa065c30a89f30ace089c3388499012e2752027c0190bd62dcc000863d006618ec2b38bb70ce601b4027821514c61302027c7c7009e200a036c0190c7a00cc2f58007134e0e9c31d8b730246123406487310eea0f1c4f7832b066202e4422402f80aa007600c85eb0c7a00cc003863b003a0bac167896700061e5406d80c9005d01760038001003218f401985eb119622dc3e788bb00ba212414f819f003a100c0648a911762301c06d88d080bb00642f58b730002232c12d805d11060854105819f0032001c31e80330bd629542b38551013613bc461405d803217ac0038b730002009c02e88c30c620e9c4d3406b8d561e0c561406981f6050a031c6cf07b1017e070819b00bd01861e5835d0a9e285420b843880330d0400c401f9af603ec0ff8b29040900762fa806080330d0c00e801f0031013e0738781009d00fe34f82cf03c625040e8401f865622c4003803f003e018a028c4eb07e100fe00f800700022324465808301e5007e000803f003e1f14003899b0d3e2dd4028819f103a2bbc16a8b750bea16ac2a98a3b060a087c5fe81f1199900fe19580010246019401f87c5035a22c2021c1eb008500fe003899b072e1a7c5ba85f50bbe16ac2a98a3b176a0004465803f087a0de454880d3069a234412f82e713cd007600e847f000e196c031c00d0a31017600088cb07ea2b9a00ec019003a001c000869f003e1f140288055833e1462028c5910aa612045b985df0bea179451d85d300522074027c0e7008d00a61ba8b4115b21f6c1f0401f800e16442a9800105d60b3c0138b7312ce266c2fa8025072e000c12f801f033e2074499892b01ae101466687170e3a1c6c02a401f859e298c00f401d88fe000400e84d3020a232a00ec01d08fe001c0008029036a013c00687c510be009c163831b04c624cc028892b01ea02cc23d84b510f2158406c4051800e1de404589028053001c00088cb1092098c014888302be0c64249889d00a20f34693810a80a30c6410a8263029a01c403480630c72044c3154029800e009c461802901d222ea00ec47f0002007402787c500a2134c08240518b22048c0038001003e0c0c0cf80a6809f06d443b401f800e1a7c2c8899b072e12242a98a3b16e617942fa82cf12ce036c12f80d3080a234200ec0011196025400384d3109222dc3e7812316e617d42f2899b0b260e9c45d85bd00e201fc221801d1886057a00ec0070d3e16442448553059e259c06d8a130cee14ec069826b0b29006e00385550aae222c38f871b05760c3a009c57b0e69001e02e801300ee007c003801b065e0a5402888b080370144024847e800f))) (q (q (ReplayFast.packedGroup 6 0xb445e98b6b04a21c5c021801a803b005c0048003006a217a00bc0070d86003c000869f00060bac1be80170b560b54197803d00921b9436281711486007c2f884e10e6e2ff41388b8c803301bc128401780062b6c002c0090069000e0078001000e1a7c01680030fea22641678251000a16ac16a803f1a6a051414b4005801e000c44c800700020b3c12880270fea1a7c00288b30aa60034000800706ba285403180790c5a01a2002c00f005a000c44c800700020b3c1288027126611ec3fa869f001a09b445986cf06ba23dc50a854f00c218b41ab80f901f614344818859095e16a42ab83c10ace1e640df85c9086d000e00b800f06fa000c00280490f890016002802f059e001c361869f0002154c33b800d003a094407e8a370d8a007c2f880fb1af611dc59481fd0e6d0016024800700020b3c12880fd0d3e0064002801f800e000419786c3001228dc36285f1011d00160008007000a03ec00f8363138d00660038001059e094419786c30d3e002451b86c50be2023c0d080d701f61c940958463138d005e003800f000216ac1be82d5000601243e28015948600fa007c0090002001c00a800f002e00641f081910d7a013c40d401985d6001c00681b5062e06b41bf8929017a22a43678b5f069600ac1c5401788260064007c015002e0004003800d06fe223c032800f1a0622a200bc413002a005c00386a7001200040da80f5004200a40138025059e217c499831b086212d41a58b188053002401b4025800e1b0c3538553059e19dc19780090002001c01381b5001a28dc36285f1108e10c41a582f50c5a033c23c4021802a00840328898804300541be8b7300ca179c3e24017801a204c4478065005100561be800d0002001c00b8215004200441f081b5062e00541bf88a910aa1f84494805b17962f1c015838b06960da43f3836b173e029449181a702b21082010c0170826006600480de802f005c1bf8017002200cc00080070d3e00240068813111e24a40da802712460b3c0108855063610c41a582870c5a27240f5801911f200940268a6b04610096000844b07c605ec1e483ab02c10086006888f0002001c00b801112520c1c01389230fc200cc34f8967004a23e42258021013e151441980ad14710096006800700c222a200bc4130012005c0128037806e2112012c009001a009401b8302804b001c0008027005227a40da80f506f6000400384b508f609b402884eb004a0cbc1bb804908fe0f3c42380670636082443c4029801a002401b8854802f16ac01e8413002e16ac00080070d3e00241be800d036a00a44958899126603d425a847b04da014412b8903004a24740ba83c1069207cc6af857b0ec500a600b837d000e00a459787c48053001c00085ab005a0cbc361837d005222ac25a847b04da0a2c372802506ca0d8c2f185f107820bb46af8b8e8053001c34f80010b5600a419786c30dca178c2f881190a1a228c04488aa805b003463f4029800e1b0c00085e7060e2edc2f68255172e2e3c01c40178002001c0138ade801b333c2408041001a005c0038a6d116e000400580450012005c003848114da00344658041010a1f3c45b869f0002002c2d58403069a2a4450980f301a612142e38083076223443908031049208aa006cc0f199e001c34f80010902005c020800b0b5600a43fa87f10a5e0032014c02d000e000424080170082002c5368047008a00a400386cf0d3e000424080170082002c2d58a6d05a20d341748a1301a612141f584cc8053000424080170082002c0258b750bbe22c40d6802880970104003800d1161011e00380010902005c020800b14da011c022881c808f00240208017128a05fc01680010902002c0da831707161f9c03e88b91482240a016cccf000e000424080170082002c53687c5005a1fd43f884df001900b60008481002e0104005800714da1f1402280010902005c020800b000e009c34f80470d9e296c47b835d142a30cc3168173005a173c60c404792ce001c00080270d3e120400b8041001616ac53680090806036c1a487610e82012c38d404196820102021c55f00a60a9c1124041999e010c17580070002120453680090082011c4248ae702be1de445d889d032a085402b40478086000400b8007008e207404e83e10d7a013e40281951029011e00480df008501062d18403134a00f40238040809707bc16c83ba808f281c00085a3000e0324367869f01b603ac5db8a13099a0c02021c0070d3e00042d18403000626945db80c9069a0c0402083b10d9e011c5e488d08083000400385a3134a03245db8017090229b4004830107621002015c009052610540218c96802f001c2408a6d0a050006015800109a631fa000c0010dc2005c591402d8012001c46f88f70e7a3062000c001002f20c4269804f009601042d5821b136e00244a2817f0546037c1d78017005a13940a8845b0d7e240a027cb41041d012e4db8385000e00ac53689b700822694022820f0b562edc004869f0fea22cc36782d1178e1e5417480db17922de40948a1506ba0d8406540458b56002407280e714c62eac0544041808225a44db81f7008320c44db8041070a217a020c453136e01ec0048041041e26dc1c289651131010618d82788077002400385530c22253c05840018002071a01cc72500d500be003869f0b46) (ReplayFast.packedGroup 4 0x56006801d0006004449480050b56003c3f0801511510016006801d0016001442a40158bc217a4003869f000204e45e580431ab21c92005c00f001a0004003800b0b5600743f0888f05aa0052005c00f0002001c001837d001a002c2d1801d0fc2223c07e82cf04a2007c01d8427002e237c34b8858802f003c001800b0b46003400e888f003e0df43f086e1002d007e007800d000e1a7c00082cf04a21f842f485e111521b3c2a78a1501f61c7a00ec37f0005006e1be801780122d4c5a7856704a20d2406b855717ad002e370800106fe002a001c00f06fa000400480070d3e005c3fa801d0b56290c001810916ea266c2118013080e006636685110bee1e440ea401396ea154c16a80010012001c01881710812185c2ba8c3f03ea07c40d2843500321c6a001c001003a16ac00780170006001c52187f50d3e0bac1be801f0026101c3668511061e08446a9853b09c2160c00d87ad0ce2186c31f8566803f16ac006892b0002001c20f853b188614344998089120601641d583e48027000400e85ab001e005c006800714860b543fa869f06fa00c40b8801f0aaa159c2e486f7187e22cc5b5835f0025007e39280010b56001c52187f5001a24ac34f817103aa1cdc2868515185624cc37b808904e61534481401b85aa003400080071796)) (q (ReplayFast.packedGroup 2 0x1c5b5889e8003000c370800f06fa00340008009000e1a7c00e87e1000a16ac005810900462dd452185c71336108c00c80128017001c34f800f000200142d5800d003a1f8400582eb000600444948015180e2e5c00b8bcb0272241c21a8b8d05aa1c6a00bc015000a16ac006801d0fc2000c370801b001d) (ReplayFast.packedGroup 0 0x9b7001a000421e837f16460006000839d0736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289809 : (runProg 6 (evenMask 217) (s2289809,get4 s2289809 0) p2289809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h44 h50 h58 h60 h64 h90 h93 h110 h128 h188
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2289809 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3941,(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,(R u37 Z1876 37),Z2794⟩,⟨⟨Z293,(R Z4034 u93 93),Z293,Z293⟩,(R u71 Z1163 71),Z2117,(R u121 Z2934 121)⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,Z1379,(R u110 Z2375 110),Z3253⟩,⟨(R u71 Z739 71),(R u30 Z1609 30),Z2641,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 Z1908 37),Z2833⟩,⟨⟨(R u71 Z332 71),(R Z4052 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1198,Z2201,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,(R u30 Z1449 30),Z2411,Z3325⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2657,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,(R u101 (R u71 Z2000 71) 101),Z2863⟩,⟨⟨(R u71 Z369 71),Z4070,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,Z2264,Z3105⟩,⟨⟨Z589,Z4160,Z589,Z589⟩,(R u30 (R u26 Z1517 26) 30),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3425⟩,⟨Z803,Z1765,(R (R Z2695 u114 114) u124 124),Z3900⟩⟩,⟨⟨⟨Z165,Z3998,Z165,Z165⟩,(R u30 Z1091 30),Z2057,(R Z2911 u128 128)⟩,⟨⟨Z453,Z4089,Z453,Z453⟩,(R u121 Z1276 121),(R u101 Z2317 101),Z3158⟩,⟨(R u30 Z664 30),Z1569,(R u121 Z2532 121),Z3601⟩,⟨Z902,(R (R Z1842 u44 44) u164 164),(R u50 Z2754 50),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z306 7),Z4038,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z514,Z4115,Z514,Z514⟩,Z1388,(R u110 Z2380 110),(R Z3259 u128 128)⟩,⟨(R u71 Z746 71),Z1638,Z2645,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1000,(R u101 Z1934 101),Z2841⟩,⟨⟨(R u7 Z340 7),(R Z4056 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1203,Z2219,(R u57 Z3011 57)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4136,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u30 (R u26 Z1501 26) 30),Z2420,Z3352⟩,⟨Z785,Z1723,(R u60 (R u50 Z2661 50) 60),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,Z2026,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),Z4075,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1227,(R Z2273 u124 124),(R u57 Z3112 57)⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,(R u30 Z1524 30),(R u110 Z2465 110),Z3445⟩,⟨Z811,Z1791,(R u37 Z2703 37),Z3906⟩⟩,⟨⟨⟨Z183,Z4003,Z183,Z183⟩,(R Z1124 u94 94),Z2061,(R u57 Z2922 57)⟩,⟨⟨(R u26 Z459 26),Z4095,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58) u154 154),(R u110 Z2361 110),(R u110 Z3201 110)⟩,⟨(R Z699 u94 94),Z1584,(R (R (R u50 (R Z2565 u18 18) 50) u58 58) u178 178),Z3610⟩,⟨(R (R Z916 u90 90) u114 114),Z1851,(R u50 Z2765 50),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u101 Z1892 101),Z2811⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1177,Z2167,(R u121 Z2942 121)⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,Z1392,Z2385,Z3263⟩,⟨Z754,(R (R Z1656 u94 94) u128 128),(R u60 (R u50 Z2649 50) 60),Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3969,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1009,(R u110 (R u101 Z1940 101) 110),Z2850⟩,⟨⟨(R u7 Z344 7),(R Z4061 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,Z2250,(R u57 Z3015 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4143,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u30 Z1508 30),Z2430,Z3382⟩,⟨Z794,(R u50 Z1729 50),(R u60 Z2665 60),Z3866⟩⟩,⟨⟨⟨Z157,Z3988,Z157,Z157⟩,Z1056,Z2031,Z2889⟩,⟨⟨(R u65 Z424 65),Z4080,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨Z598,Z1559,Z2488,Z3500⟩,⟨(R u65 Z840 65),Z1817,(R u101 Z2729 101),Z3910⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,(R (R Z1362 u28 28) u155 155),(R u110 Z2367 110),Z3226⟩,⟨(R u7 Z714 7),Z1589,Z2613,Z3635⟩,⟨Z921,Z1862,(R u50 Z2770 50),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u101 Z1899 101),Z2824⟩,⟨⟨(R u71 Z327 71),Z4048,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1191,(R (R Z2191 u44 44) u171 171),(R u121 Z2978 121)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1428,Z2392,Z3321⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),Z2653,Z3757⟩⟩,⟨⟨⟨Z87,Z3973,Z87,Z87⟩,Z1014,(R u37 (R u7 Z1974 7) 37),Z2857⟩,⟨⟨(R u71 Z365 71),Z4066,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,Z2256,(R u121 Z3039 121)⟩,⟨⟨Z577,Z4149,Z577,Z577⟩,(R u30 (R u26 Z1513 26) 30),Z2444,Z3388⟩,⟨Z798,Z1751,Z2680,Z3896⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,(R (R Z1074 u69 69) u93 93),Z2053,(R Z2907 u128 128)⟩,⟨⟨Z444,Z4085,Z444,Z444⟩,(R u57 Z1250 57),(R u110 (R u101 Z2307 101) 110),(R u121 Z3136 121)⟩,⟨Z626,Z1564,(R u57 Z2499 57),Z3519⟩,⟨(R u65 Z849 65),Z1825,(R u101 Z2740 101),Z3916⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4012,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1146 7),Z2086,(R u121 Z2930 121)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R (R Z1366 u28 28) u155 155),(R u110 Z2371 110),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R Z1603 u93 93),(R Z2619 u179 179),Z3647⟩,⟨Z928,Z1868,Z2781,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,Z945,(R u37 Z1879 37),Z2795⟩,⟨⟨(R Z295 u69 69),Z4035,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),Z2126,(R u121 Z2935 121)⟩,⟨⟨Z505,Z4112,Z505,Z505⟩,Z1381,(R u110 Z2376 110),Z3256⟩,⟨(R u71 Z740 71),(R u30 Z1620 30),Z2642,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3961,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1911 37),Z2834⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4053 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1199,Z2214,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,(R u30 Z1451 30),Z2414,Z3327⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u60 (R u50 Z2658 50) 60),Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,Z2011,Z2875⟩,⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,Z2267,(R u57 Z3106 57)⟩,⟨⟨Z591,Z4161,Z591,Z591⟩,(R u30 (R u26 Z1518 26) 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨Z804,Z1773,(R (R Z2697 u114 114) u124 124),Z3901⟩⟩,⟨⟨⟨Z179,Z4000,Z179,Z179⟩,Z1114,Z2058,(R u57 Z2919 57)⟩,⟨⟨(R u26 Z454 26),Z4090,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u121 Z1277 121),(R u110 Z2356 110),(R u30 Z3167 30)⟩,⟨(R u110 Z687 110),Z1571,(R u50 Z2547 50),Z3602⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z1843 u44 44) u164 164),(R u50 Z2758 50),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u101 Z1889 101),Z2806⟩,⟨⟨(R u7 Z315 7),Z4039,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,Z1389,(R u110 Z2381 110),(R Z3260 u128 128)⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),Z2646,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u110 (R u101 Z1936 101) 110),Z2843⟩,⟨⟨(R u7 Z341 7),(R Z4057 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1206,Z2220,(R u57 Z3012 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4138,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u30 (R u26 Z1505 26) 30),Z2421,Z3353⟩,⟨Z787,(R u50 Z1724 50),(R u60 (R u50 Z2662 50) 60),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),Z2028,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4077,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1228,(R Z2275 u124 124),(R u57 Z3116 57)⟩,⟨Z595,Z1553,(R u110 Z2472 110),Z3446⟩,⟨(R u1 Z823 1),Z1799,(R u37 Z2708 37),(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,(R Z1126 u94 94),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R u26 Z460 26),Z4096,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1341,(R u110 Z2362 110),(R (R Z3206 u94 94) u128 128)⟩,⟨Z705,Z1585,(R (R (R u50 (R Z2567 u18 18) 50) u58 58) u178 178),Z3613⟩,⟨Z917,Z1852,(R u50 Z2766 50),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u101 Z1895 101),Z2813⟩,⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2170,(R u121 Z2943 121)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1393,Z2386,Z3317⟩,⟨Z758,(R Z1657 u128 128),(R u50 Z2650 50),Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1010,(R u37 (R u7 Z1962 7) 37),Z2853⟩,⟨⟨(R Z360 u136 136),(R Z4063 u93 93),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1213,Z2251,(R u121 Z3036 121)⟩,⟨⟨Z573,Z4145,Z573,Z573⟩,(R u30 Z1510 30),Z2432,Z3384⟩,⟨Z795,(R u50 Z1732 50),Z2666,Z3868⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,(R (R Z1070 u69 69) u93 93),Z2033,Z2895⟩,⟨⟨Z436,Z4082,Z436,Z436⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨Z615,Z1560,(R u57 (R u50 Z2490 50) 57),Z3501⟩,⟨(R u65 Z843 65),Z1818,(R u101 Z2732 101),Z3913⟩⟩,⟨⟨⟨Z188,Z4008,Z188,Z188⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z477,Z4102,Z477,Z477⟩,(R (R Z1363 u28 28) u155 155),(R u110 Z2368 110),Z3231⟩,⟨(R u7 Z716 7),Z1597,(R Z2615 u179 179),Z3639⟩,⟨Z922,Z1865,(R u50 Z2771 50),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3956,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u101 Z1901 101),Z2829⟩,⟨⟨(R u71 Z328 71),Z4049,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1193,(R (R Z2193 u44 44) u171 171),(R (R (R Z2998 u90 90) u114 114) u124 124)⟩,⟨⟨Z535,Z4128,Z535,Z535⟩,Z1437,Z2394,Z3322⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2654,Z3810⟩⟩,⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z1017,(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨⟨(R u71 Z366 71),Z4067,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2258,(R u121 Z3040 121)⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,(R u30 Z1514 30),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3390⟩,⟨Z800,Z1753,Z2683,Z3897⟩⟩,⟨⟨⟨Z162,Z3994,Z162,Z162⟩,(R (R Z1075 u69 69) u93 93),Z2054,Z2908⟩,⟨⟨(R u26 Z450 26),Z4086,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1251 57),(R u110 (R u101 Z2310 101) 110),(R u121 Z3137 121)⟩,⟨(R (R Z651 u69 69) u93 93),Z1565,(R u57 Z2503 57),Z3521⟩,⟨(R u65 Z853 65),Z1831,(R u101 Z2742 101),Z3918⟩⟩,⟨⟨⟨Z284,Z4013,Z284,Z284⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R u121 Z2931 121)⟩,⟨⟨Z496,Z4106,Z496,Z496⟩,Z1368,(R u110 Z2372 110),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z725 7),(R Z1605 u93 93),Z2636,Z3649⟩,⟨Z932,Z1869,Z2783,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3944 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,(R u37 Z1880 37),Z2799⟩,⟨⟨(R Z296 u69 69),Z4036,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z509,Z4113,Z509,Z509⟩,Z1384,(R u110 Z2377 110),Z3257⟩,⟨(R u71 Z742 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2643,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z996 u18 18) u28 28) u148 148),(R u101 Z1932 101),Z2837⟩,⟨⟨Z334,(R Z4054 u93 93),Z334,Z334⟩,Z1200,Z2217,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R u30 Z1456 30),Z2415,Z3328⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),(R u50 Z2659 50),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,Z2022,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,Z1225,(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨⟨Z592,Z4163,Z592,Z592⟩,(R u30 (R u26 Z1519 26) 30),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3430⟩,⟨Z806,Z1787,(R (R Z2699 u114 114) u124 124),Z3902⟩⟩,⟨⟨⟨Z181,(R Z4001 u93 93),Z181,Z181⟩,Z1121,Z2059,(R u57 Z2920 57)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,(R (R Z1282 u90 90) u93 93),(R u110 Z2358 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u110 Z693 110),Z1572,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3603⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z1844 u44 44) u164 164),(R u50 Z2760 50),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u101 Z1890 101),Z2807⟩,⟨⟨(R u7 Z316 7),Z4040,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),(R u110 Z2144 110),(R u121 Z2940 121)⟩,⟨⟨Z520,Z4117,Z520,Z520⟩,Z1390,Z2382,(R Z3261 u128 128)⟩,⟨(R u71 Z749 71),(R (R Z1654 u94 94) u128 128),Z2647,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1004,(R u101 Z1938 101),Z2845⟩,⟨⟨(R u7 Z342 7),(R Z4058 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1209,Z2221,(R u57 Z3013 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4139,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u30 (R u26 Z1506 26) 30),Z2424,Z3359⟩,⟨Z790,(R u50 Z1726 50),(R u50 Z2663 50),Z3825⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R Z1047 u5 5),Z2029,Z2886⟩,⟨⟨(R u1 Z401 1),Z4078,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1229,Z2276,(R u57 Z3117 57)⟩,⟨Z596,Z1557,(R u110 Z2474 110),Z3469⟩,⟨(R u1 Z827 1),Z1813,(R u37 Z2712 37),(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z185,Z4005,Z185,Z185⟩,(R Z1127 u94 94),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z462,Z4099,Z462,Z462⟩,Z1353,(R u110 Z2365 110),Z3211⟩,⟨(R u7 Z710 7),Z1586,Z2594,Z3632⟩,⟨Z918,Z1854,Z2767,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u101 Z1896 101),Z2815⟩,⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1183,Z2185,(R u121 Z2944 121)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1425,Z2388,Z3318⟩,⟨Z765,(R (R Z1658 u94 94) u128 128),(R u50 Z2651 50),Z3706⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1011,(R u37 (R u7 Z1971 7) 37),Z2855⟩,⟨⟨(R u71 Z362 71),(R Z4064 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,Z2253,(R u121 Z3037 121)⟩,⟨⟨Z574,Z4146,Z574,Z574⟩,(R u30 (R u26 Z1511 26) 30),Z2434,Z3385⟩,⟨Z796,Z1734,(R u60 Z2667 60),Z3869⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,(R Z1072 u69 69),Z2034,Z2898⟩,⟨⟨Z440,Z4083,Z440,Z440⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2299 u46 46) u173 173),Z3129⟩,⟨(R Z620 u5 5),Z1562,(R u57 (R u50 Z2493 50) 57),Z3505⟩,⟨(R u65 Z845 65),Z1819,(R u101 Z2734 101),Z3914⟩⟩,⟨⟨⟨Z190,Z4009,Z190,Z190⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,(R (R Z1364 u28 28) u155 155),(R u110 Z2369 110),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z720 7),Z1598,(R Z2616 u179 179),Z3644⟩,⟨Z924,Z1866,(R u50 Z2772 50),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3958,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z976,(R u101 (R Z1904 u69 69) 101),Z2830⟩,⟨⟨(R u71 Z330 71),(R Z4050 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1194,(R (R Z2194 u44 44) u171 171),Z2999⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,(R (R Z1444 u90 90) u124 124),Z2406,Z3323⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),(R u60 Z2655 60),Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1018,(R u101 (R u71 Z1997 71) 101),Z2859⟩,⟨⟨(R u71 Z367 71),Z4068,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1221,Z2260,(R u121 Z3041 121)⟩,⟨⟨Z581,Z4152,Z581,Z581⟩,(R u30 Z1515 30),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3412⟩,⟨Z801,(R Z1761 u114 114),Z2692,Z3898⟩⟩,⟨⟨⟨Z163,Z3995,Z163,Z163⟩,Z1076,Z2055,(R Z2909 u128 128)⟩,⟨⟨Z451,Z4087,Z451,Z451⟩,(R u57 Z1253 57),(R u110 (R u101 Z2311 101) 110),(R u121 Z3142 121)⟩,⟨Z652,Z1566,(R u121 Z2525 121),Z3524⟩,⟨Z859,(R (R Z1839 u44 44) u164 164),Z2748,Z3919⟩⟩,⟨⟨⟨Z287,Z4015,Z287,Z287⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,Z1372,(R u110 Z2373 110),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z728 u143 143),Z1606,Z2639,Z3651⟩,⟨Z935,Z1870,Z2788,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3945,(R u1 Z17 1),(R u1 Z17 1)⟩,Z948,(R u37 Z1885 37),(R Z2800 u114 114)⟩,⟨⟨(R Z298 u69 69),Z4037,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1169 71),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1385,(R u110 Z2378 110),(R Z3258 u128 128)⟩,⟨(R u71 Z745 71),Z1637,Z2644,Z3668⟩⟩,⟨⟨⟨(R (R Z61 u18 18) u130 130),(R Z3964 u93 93),(R (R Z61 u18 18) u130 130),(R (R Z61 u18 18) u130 130)⟩,Z999,(R u110 (R u101 Z1933 101) 110),Z2839⟩,⟨⟨(R u7 Z339 7),(R Z4055 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,Z2218,(R u57 Z3010 57)⟩,⟨⟨Z548,Z4135,Z548,Z548⟩,(R Z1473 u157 157),Z2418,Z3351⟩,⟨Z779,Z1712,(R u50 Z2660 50),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3983 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,Z2025,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4074,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1226,(R Z2272 u124 124),(R u57 Z3111 57)⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,(R u30 Z1520 30),(R u110 Z2463 110),Z3443⟩,⟨Z808,Z1788,Z2700,Z3905⟩⟩,⟨⟨⟨Z182,Z4002,Z182,Z182⟩,(R Z1123 u94 94),Z2060,(R u57 Z2921 57)⟩,⟨⟨(R u26 Z456 26),Z4094,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u30 (R u26 Z1294 26) 30),(R u110 Z2359 110),(R u110 Z3192 110)⟩,⟨(R u110 Z696 110),Z1574,(R (R (R u50 (R Z2563 u18 18) 50) u58 58) u178 178),Z3604⟩,⟨(R (R Z915 u90 90) u114 114),Z1849,(R u50 Z2764 50),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u101 Z1891 101),Z2808⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4041,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),(R u110 Z2150 110),(R u121 Z2941 121)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1391,Z2383,(R Z3262 u128 128)⟩,⟨(R u71 Z751 71),(R (R Z1655 u94 94) u128 128),(R u50 Z2648 50),Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1008,(R u110 (R u101 Z1939 101) 110),Z2847⟩,⟨⟨(R u7 Z343 7),(R Z4060 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,Z2222,(R u57 Z3014 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4142,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 (R u26 Z1507 26) 30),Z2427,Z3380⟩,⟨Z791,(R u50 Z1728 50),(R u60 Z2664 60),Z3854⟩⟩,⟨⟨⟨Z155,Z3987,Z155,Z155⟩,Z1053,Z2030,Z2888⟩,⟨⟨(R u1 Z402 1),Z4079,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨Z597,Z1558,(R Z2486 u128 128),Z3470⟩,⟨(R (R Z833 u18 18) u145 145),Z1814,(R u37 Z2716 37),Z3909⟩⟩,⟨⟨⟨Z186,Z4006,Z186,Z186⟩,(R Z1128 u94 94),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z467,Z4100,Z467,Z467⟩,Z1358,(R u110 Z2366 110),Z3225⟩,⟨(R u7 Z713 7),Z1588,Z2606,Z3633⟩,⟨Z919,Z1861,Z2768,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,Z968,(R u101 Z1898 101),Z2817⟩,⟨⟨(R u71 Z322 71),Z4046,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1189,Z2188,(R u121 Z2945 121)⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1426,Z2389,Z3319⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),(R u60 Z2652 60),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1012,(R u37 (R u7 Z1973 7) 37),Z2856⟩,⟨⟨(R u71 Z364 71),Z4065,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1217,Z2254,(R u121 Z3038 121)⟩,⟨⟨Z575,Z4148,Z575,Z575⟩,(R u30 (R u26 Z1512 26) 30),Z2435,Z3386⟩,⟨Z797,Z1749,Z2679,Z3895⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,(R (R Z1073 u69 69) u93 93),Z2049,(R Z2906 u128 128)⟩,⟨⟨(R u26 Z443 26),Z4084,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1248 57),(R u110 (R u101 Z2304 101) 110),(R u121 Z3132 121)⟩,⟨(R Z621 u5 5),Z1563,(R u57 (R u50 Z2497 50) 57),Z3506⟩,⟨(R u65 Z847 65),Z1822,(R u101 Z2736 101),Z3915⟩⟩,⟨⟨⟨Z264,Z4010,Z264,Z264⟩,(R u7 Z1145 7),(R u57 Z2083 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,(R (R Z1365 u28 28) u155 155),(R u110 Z2370 110),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z722 7),(R Z1600 u93 93),(R Z2618 u179 179),Z3645⟩,⟨Z926,Z1867,Z2777,Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,(R (R (R Z992 u18 18) u28 28) u148 148),(R u37 Z1906 37),Z2832⟩,⟨⟨(R u71 Z331 71),(R Z4051 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1195,(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z540,Z4130,Z540,Z540⟩,(R (R Z1446 u90 90) u124 124),Z2409,Z3324⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u101 (R u71 Z1999 71) 101),Z2862⟩,⟨⟨(R u71 Z368 71),Z4069,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,Z2262,(R Z3050 u124 124)⟩,⟨⟨Z588,Z4158,Z588,Z588⟩,(R u30 Z1516 30),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3424⟩,⟨Z802,(R Z1763 u114 114),(R (R Z2694 u114 114) u124 124),Z3899⟩⟩,⟨⟨⟨Z164,Z3997,Z164,Z164⟩,(R u30 Z1085 30),Z2056,(R Z2910 u128 128)⟩,⟨⟨(R u26 Z452 26),Z4088,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u57 Z1254 57),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨Z653,Z1568,(R u121 Z2529 121),Z3545⟩,⟨Z891,(R (R Z1840 u44 44) u164 164),Z2753,Z3920⟩⟩,⟨⟨⟨Z290,Z4016,Z290,Z290⟩,(R u71 Z1161 71),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨Z500,Z4109,Z500,Z500⟩,Z1378,(R u110 Z2374 110),Z3251⟩,⟨(R u71 Z736 71),(R u30 Z1608 30),Z2640,Z3661⟩,⟨Z940,(R u37 Z1873 37),Z2793,Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289809 ok2289809)
