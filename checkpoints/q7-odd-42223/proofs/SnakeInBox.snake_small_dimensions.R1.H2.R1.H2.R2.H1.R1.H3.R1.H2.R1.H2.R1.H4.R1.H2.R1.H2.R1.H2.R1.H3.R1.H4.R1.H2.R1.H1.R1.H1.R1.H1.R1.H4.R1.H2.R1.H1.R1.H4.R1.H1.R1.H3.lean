import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (lf 10773132750418740527108) (lf 1728707) (lf 9076870067985174806694)) (node (node (lf 1187975) (lf 13893107776) (lf 1187975) (lf 1187975)) (lf 59926672416811) (lf 7315529805) (lf 17248936113)) (node (lf 819742003734659206) (lf 1482931) (lf 53332287348761) (lf 999516)) (node (lf 10671579287) (lf 1126004372394033306) (lf 436900847076114464) (lf 3309863))) (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 8412634141899923931268) (lf 1925227)) (node (node (lf 5436088337) (lf 13422477384) (lf 5436088337) (lf 5436088337)) (lf 8707709974640019669132) (lf 663631) (lf 974899)) (node (lf 119309428007049) (lf 846777897163571364) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 53328528777233) (lf 69823350956079) (lf 9445746397716005191840) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 109962706092076) (lf 40133852209157) (lf 40133852209157)) (lf 8486322024707295297670) (lf 119310502125765) (lf 7315693613)) (node (node (lf 5570207763) (lf 15301640278) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 14027432081) (lf 1859763)) (node (lf 120407194820755) (lf 135802505339063) (lf 6510321693) (lf 3260675)) (node (lf 106113677893785) (lf 12819292335) (lf 1876069) (lf 3342685))) (node (node (node (lf 95117487743109) (lf 125356405981236) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881714614408) (lf 876623) (lf 16040943847)) (node (lf 30238247673875) (lf 11879686289) (lf 120960776290500) (lf 16577781943)) (node (lf 990895282651873420) (lf 12416639129) (lf 69825498701855) (lf 3178773)) (node (lf 3422871587) (lf 106115691389105) (lf 1892455) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 15369281699) (lf 55530236715013) (lf 7047274569)) (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 7315628109) (lf 17248919729)) (node (lf 48930482233367) (lf 12282388643) (lf 6510288969) (lf 69827243663423)) (node (lf 14966841503) (lf 12685058221) (lf 141302345490653) (lf 3244337))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (lf 56628540137507) (lf 1468229558850879559) (lf 7449960547)) (node (node (lf 14026940557) (lf 139651399532616) (lf 14026940557) (lf 14026940557)) (lf 4228259887) (lf 1712335) (lf 811091)) (node (lf 972878684850667656) (lf 103366442524836) (lf 16846135515) (lf 9445881518900173848766)) (node (lf 53330676293657) (lf 11732417495893667069982) (lf 1859683) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 123156845821996) (lf 84122371432581) (lf 84122371432581)) (lf 15637733541) (lf 119311039013061) (lf 15906726061)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 15101206673) (lf 1040503)) (node (lf 1286173) (lf 135802505322647) (lf 123709890977949) (lf 3350935)) (node (lf 123708011454621) (lf 17114325151) (lf 486445941139456068) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (lf 1342130966160048171) (lf 1679555) (lf 16040911023)) (node (lf 47832447000599) (lf 11879686289) (lf 14765719748) (lf 1007723)) (node (lf 4228128799) (lf 12953526425) (lf 105785658228184424664121374) (lf 3326229)) (node (lf 11476967587) (lf 141300197728433) (lf 56631493189671) (lf 11543830572)))) (node (node (node (node (lf 1335431) (lf 10201194520) (lf 1335431) (lf 1335431)) (lf 12148121765) (lf 13758963909) (lf 15638257893)) (node (node (lf 1695919) (lf 1695939) (lf 1695919) (lf 1695919)) (lf 130304812884139) (lf 14832738501) (lf 1153052362330144976)) (node (lf 396334361072549908) (lf 1482805) (lf 15101272217) (lf 572024230804963390)) (node (lf 53328528793629) (lf 106115557138589) (lf 141302345490593) (lf 3244351))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 11745419427) (lf 1646665) (lf 16040943787)) (node (node (lf 11879587985) (lf 15034081376) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 1712209) (lf 2056439)) (node (lf 1270064574955225115) (lf 30239992635415) (lf 14698569883) (lf 141304358772929)) (node (lf 87046201075363972919820304) (lf 12953575599) (lf 6913024035) (lf 3342667))) (node (node (node (lf 13490004101) (lf 100067638165556) (lf 13490004101) (lf 13490004101)) (lf 15637880999) (lf 8560226109437932765320) (lf 15906480301)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 11215908654132681342992) (lf 5839151123) (lf 8523800679)) (node (lf 414348759850500108) (lf 9076626847213796245654) (lf 123709890863261) (lf 3326217)) (node (lf 123708011454609) (lf 1581121) (lf 130307497681093) (lf 3342701))) (node (node (node (lf 918820095555379332) (lf 12214517814) (lf 918820095555379332) (lf 918820095555379332)) (lf 11611234467) (lf 1925327) (lf 140203773452463)) (node (lf 10256777031044749778962) (lf 12953460881) (lf 47834326425623) (lf 17114816747)) (node (lf 4228112407) (lf 12819194011) (lf 140202833862815) (lf 3195163)) (node (lf 1351717) (lf 7121298999747529801888) (lf 4353900032388126785574) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369412773) (lf 125907571875973) (lf 15638241481)) (node (node (lf 2214731785) (lf 15436636262) (lf 2214731785) (lf 2214731785)) (lf 6936768500368374268044) (lf 14832738445) (lf 1153052362061512880)) (node (lf 88520954929289) (lf 29140413874196) (lf 1794139) (lf 141304358887615)) (node (lf 18143888220177) (lf 1564735) (lf 123709622460577) (lf 3178821))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (lf 15503581351) (lf 3837319124235667931144) (lf 7315742821)) (node (node (lf 1204243) (lf 15436734566) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 12396576851988690042896) (lf 2056419)) (node (lf 10537361555) (lf 531458844581576726) (lf 53332555816989) (lf 3187075)) (node (lf 106113677910169) (lf 106115691372703) (lf 15772475619) (lf 3277139))) (node (node (node (lf 13490135177) (lf 12080242740) (lf 13490135177) (lf 13490135177)) (lf 15637880997) (lf 647245) (lf 69826438324327)) (node (lf 10182728842672787832836) (lf 12953460911) (lf 14698569875) (lf 7986798647)) (node (lf 846764701413228684) (lf 12416639157) (lf 53332690034775) (lf 3244303)) (node (lf 8265006124671624741008) (lf 35738289045536) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 385055) (lf 139650191573046) (lf 385055) (lf 385055)) (lf 15772016811) (lf 1053962173398220994) (lf 17248936169)) (node (lf 100615985504407) (lf 3557187603) (lf 4353827965996922093590) (lf 2056411)) (node (lf 10805829787) (lf 1126004373065187498) (lf 1843297) (lf 3178789)) (node (lf 29140078338053) (lf 9445602264933327044768) (lf 9076870068535266394278) (lf 1106006))))) (node (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 10773348923200854310916) (lf 1859779) (lf 1908841)) (node (node (lf 1302673) (lf 12885606464) (lf 1302673) (lf 1302673)) (lf 26941055082509) (lf 5436448781) (lf 17248919785)) (node (lf 1253401) (lf 12148170915) (lf 5973401673) (lf 8188166236)) (node (lf 12819095707) (lf 12953559221) (lf 436900846807679008) (lf 3326247))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 1630279) (lf 7449976939)) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 647239) (lf 1007715)) (node (lf 828750302635278472) (lf 103366442524850) (lf 8255168603) (lf 9445881521099734106302)) (node (lf 53330676293661) (lf 69823350956063) (lf 9445746397716005126304) (lf 3293511))) (node (node (node (lf 40133852274697) (lf 11543371820) (lf 40133852274697) (lf 40133852274697)) (lf 11879637157) (lf 110514274869385) (lf 7315497005)) (node (node (lf 3422740499) (lf 15435874390) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 15101206729) (lf 1728691)) (node (lf 14698143899) (lf 105015642841255) (lf 6241755165) (lf 3285391)) (node (lf 123705863938201) (lf 12819292319) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 1044936279761125512) (lf 876635) (lf 17114718443)) (node (lf 47830433718291) (lf 1450157) (lf 14765719762) (lf 139654554501302)) (node (lf 990895282853224588) (lf 12953526453) (lf 69825364451415) (lf 3195157)) (node (lf 6644097059) (lf 141300197744817) (lf 61029942616135) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 1459208065542299652) (lf 7047258185)) (node (node (lf 1433735) (lf 139650862661696) (lf 1433735) (lf 1433735)) (lf 103915460059301) (lf 14027432133) (lf 17248886993)) (node (lf 18143619751945) (lf 12282388627) (lf 6510288921) (lf 69826438225983)) (node (lf 8191210140627843104918) (lf 12685058205) (lf 123710025212065) (lf 3309873))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 1468229559387799623) (lf 8255299691)) (node (node (lf 10805715081) (lf 704591) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 1695943) (lf 811059)) (node (lf 7969822190145161576584) (lf 1499191) (lf 14832853147) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 11732696719620923834398) (lf 6913040483) (lf 3244363))) (node (node (node (lf 9731907717) (lf 125355869110316) (lf 9731907717) (lf 9731907717)) (lf 12416589991) (lf 128107668906181) (lf 130307900350637)) (node (node (lf 945853788618670227) (lf 139653010145376) (lf 945853788618670227) (lf 945853788618670227)) (lf 35737416622125) (lf 8265082710607389065360) (lf 974951)) (node (lf 51129505521685) (lf 7010591510958326464662) (lf 14832853149) (lf 3178761)) (node (lf 106113677861009) (lf 140200551833775) (lf 486445941139456036) (lf 3342687))) (node (node (node (lf 112710479093893) (lf 109963377180726) (lf 112710479093893) (lf 112710479093893)) (lf 96218878664867) (lf 1794253) (lf 17114718383)) (node (lf 47832446984211) (lf 12953460881) (lf 52232775720983) (lf 1007707)) (node (lf 6375612447) (lf 864792845495992472) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 11476983971) (lf 106115288670369) (lf 61029808136231) (lf 12080701492)))) (node (node (node (node (lf 1335443) (lf 13892780056) (lf 1335443) (lf 1335443)) (lf 11611185285) (lf 125907840344261) (lf 15638257865)) (node (node (lf 927837191354318982) (lf 1597526) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460010125) (lf 15906480325) (lf 1153052362330144944)) (node (lf 396330512580509704) (lf 29140480991253) (lf 14564270233) (lf 572024230268092478)) (node (lf 35736342749209) (lf 106115557073053) (lf 141302345474257) (lf 3277119))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 44535120453701) (lf 15772442795)) (node (node (lf 14027071633) (lf 15301640271) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 53331750395977) (lf 2023651)) (node (lf 1270064574955216914) (lf 34638307581975) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 88521357631641) (lf 12953575583) (lf 15504023779) (lf 3178833))) (node (node (node (lf 10268844169) (lf 105565196386356) (lf 10268844169) (lf 10268844169)) (lf 15637733513) (lf 8560262138234951729288) (lf 130307497500845)) (node (lf 29139004497941) (lf 11879702701) (lf 1522266157846519826) (lf 8523800663)) (node (lf 414348759850450956) (lf 9076653869361651826838) (lf 14832738461) (lf 3178765)) (node (lf 7084274890716363292816) (lf 35738356162593) (lf 125909316706469) (lf 3162479))) (node (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 15772000427) (lf 1794243) (lf 9372022478413690945710)) (node (lf 10256777044239291965458) (lf 1466419) (lf 52232641372183) (lf 17114816731)) (node (lf 6375596055) (lf 12013887643) (lf 140202699612319) (lf 3277083)) (node (lf 29140078338083) (lf 9445602264933595545776) (lf 4353927054535982366758) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 15369609413) (lf 1908965)) (node (node (lf 3288473609) (lf 17047249022) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486564) (lf 15906480269) (lf 1153051262549885104)) (node (lf 119307817394327) (lf 29140413874196) (lf 6376104027) (lf 141304358756543)) (node (lf 35736342732825) (lf 35738356211759) (lf 141302345441441) (lf 3227973))) (node (node (node (lf 1368199) (lf 100067101294636) (lf 1368199) (lf 1368199)) (lf 15503646887) (lf 3837319128084159971336) (lf 59930565189677)) (node (node (lf 1543675923) (lf 17046683727) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 14027432137) (lf 2056403)) (node (lf 120407060603027) (lf 531454995955236886) (lf 6241869853) (lf 3195139)) (node (lf 123705863954585) (lf 140200686117047) (lf 15504007331) (lf 3178845))) (node (node (node (lf 7379382255801213173892) (lf 13893009460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637717129) (lf 745549) (lf 69826438291503)) (node (lf 10182836929063844724740) (lf 1450159) (lf 14564352197) (lf 7986667575)) (node (lf 990879889489084556) (lf 101717107974297) (lf 69825498701915) (lf 3260687)) (node (lf 1335331) (lf 4362469408) (lf 1044961022799544484) (lf 3309935))) (node (node (node (lf 647199) (lf 13087801408) (lf 647199) (lf 647199)) (lf 15771984035) (lf 1679437) (lf 16040927441)) (node (lf 100615985488019) (lf 3691405347) (lf 4353854988144777674774) (lf 8255283293)) (node (lf 10805829783) (lf 1126004373065187482) (lf 53332690051105) (lf 3195173)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 8781695141208057757862) (lf 15033491552))))) (node (node (node (node (node (lf 141839281831940) (lf 94568200896536) (lf 141839281831940) (lf 141839281831940)) (lf 11611185315) (lf 1613893) (lf 7047274597)) (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 6241755205) (lf 15906709713)) (node (lf 18143619768341) (lf 12148170899) (lf 48934106505241) (lf 884828)) (node (lf 14966579355) (lf 12953559213) (lf 436899747296051232) (lf 3195179))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 56630687899719) (lf 7315742819)) (node (node (lf 9731940489) (lf 125357748158536) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 778319) (lf 1007699)) (node (lf 972865490711134344) (lf 101167217918116) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 35736342700049) (lf 69823216672815) (lf 9445746397715736690848) (lf 3342663))) (node (node (node (lf 1188963496839159812) (lf 13892943916) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12416508069) (lf 119311039013063) (lf 13429720636300764741676)) (node (node (lf 5570224147) (lf 17046683734) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 123709085524113) (lf 1126035161941164210)) (node (lf 14698111123) (lf 100617327796375) (lf 12839366271999406604316) (lf 3293443)) (node (lf 106113677893777) (lf 17114325175) (lf 59930430971941) (lf 3244383))) (node (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 1044936280432230536) (lf 1486246157188972620) (lf 16040943791)) (node (lf 30238650343447) (lf 106114751766673) (lf 14497235140) (lf 2056315)) (node (lf 1302559) (lf 106115288703129) (lf 69825364418591) (lf 3227925)) (node (lf 3615787041520735256611) (lf 141300197744801) (lf 57731273252903) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 1459221259681832964) (lf 15638257893)) (node (node (lf 1433759) (lf 13423370312) (lf 1433759) (lf 1433759)) (lf 95119232770189) (lf 14832771277) (lf 17248886961)) (node (lf 48930482233365) (lf 1466531) (lf 5973286937) (lf 572024230805094494)) (node (lf 1318945) (lf 12684992669) (lf 141302345490649) (lf 3326257))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 1324087980348203042) (lf 927851487757353094) (lf 16040960235)) (node (node (lf 11879456905) (lf 1695830) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 1827023) (lf 679987)) (node (lf 972878685320454280) (lf 34638307680295) (lf 14967070931) (lf 17249067233)) (node (lf 87045020344130017658339344) (lf 11732696719070564040734) (lf 6778806307) (lf 3260747))) (node (node (node (lf 10268778629) (lf 126455380754476) (lf 10268778629) (lf 10268778629)) (lf 11879637129) (lf 8560262142083443769540) (lf 15906676941)) (node (node (lf 15944596496403) (lf 126459138850916) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 1728595) (lf 974935)) (node (lf 144131132739452940) (lf 9076653869361651925158) (lf 15101305037) (lf 3211529)) (node (lf 123705863905425) (lf 140200551833759) (lf 468429893160960036) (lf 3178861))) (node (node (node (lf 112711552835717) (lf 12214460470) (lf 112711552835717) (lf 112711552835717)) (lf 11745468587) (lf 1925325) (lf 140203773485287)) (node (lf 47832447049751) (lf 1581233) (lf 52232641470535) (lf 8523833451)) (node (lf 2080595991) (lf 16845889725) (lf 140202833862875) (lf 3227927)) (node (lf 15235113123) (lf 141300197695649) (lf 4353927054535982596166) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 10201251864) (lf 1597587) (lf 1597587)) (lf 15369347237) (lf 15369576645) (lf 1908967)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 130304812884133) (lf 13758931085) (lf 1071986469257216176)) (node (lf 396334361072549896) (lf 3557179428) (lf 123709622395033) (lf 572022031244836926)) (node (lf 53328528793625) (lf 103915996946589) (lf 123709890896033) (lf 3326271))) (node (node (node (lf 882795696314450053) (lf 126454307012636) (lf 882795696314450053) (lf 882795696314450053)) (lf 15503515811) (lf 3837319128084159971396) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 15302516836) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 53331750395921) (lf 2023635)) (node (lf 87421711769747) (lf 279253416822489110) (lf 1810525) (lf 141304291655872)) (node (lf 106113677910173) (lf 17114341567) (lf 15772459235) (lf 3342673))) (node (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 12416589989) (lf 8560262142083443769480) (lf 1067481769849749676)) (node (lf 29138736029701) (lf 106114751783085) (lf 1794259) (lf 8523800631)) (node (lf 88521223397517) (lf 9076653868811560468630) (lf 1008927827197264028) (lf 3162383)) (node (lf 8264866511433774596240) (lf 4362584112) (lf 130307497435301) (lf 3211631))) (node (node (node (lf 253969) (lf 125356540198966) (lf 253969) (lf 253969)) (lf 11745452195) (lf 1925315) (lf 17248936173)) (node (lf 87421443301523) (lf 3691421747) (lf 4353854988144777773126) (lf 2089211)) (node (lf 6375858207) (lf 16845725851) (lf 1008928926708908190) (lf 3326235)) (node (lf 55528357404707) (lf 9445602264933595545760) (lf 4353927053985891008550) (lf 1105999)))) (node (node (node (node (lf 1409359877) (lf 139648178307096) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 13758931077) (lf 15638241481)) (node (node (lf 5435957257) (lf 13422420040) (lf 5435957257) (lf 5435957257)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 1007735)) (node (lf 119307280507017) (lf 3557064724) (lf 6241869907) (lf 140204310388959)) (node (lf 53328528777241) (lf 35738356211743) (lf 9445746397716005191888) (lf 3342661))) (node (node (node (lf 1630343) (lf 105564659515436) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 3837319128084159954952) (lf 7315742765)) (node (node (lf 1812111379) (lf 17047347326) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 15101206733) (lf 2056371)) (node (lf 14698127515) (lf 531458844581478422) (lf 6510321741) (lf 3227907)) (node (lf 123708011454623) (lf 140200686117039) (lf 15772442787) (lf 3244381))) (node (node (node (lf 9887797121270329483268) (lf 12080300084) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828759099600830600) (lf 876621) (lf 13503516619794991923246)) (node (lf 10182836931262867980292) (lf 12953460911) (lf 14832787653) (lf 17114783975)) (node (lf 990895282853224602) (lf 12953526455) (lf 69825498701911) (lf 3293455)) (node (lf 2617548835) (lf 106115691421873) (lf 1062975421309026468) (lf 3342703))) (node (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 5436448837) (lf 16040927409)) (node (lf 711652314142883974) (lf 3691405331) (lf 1777753) (lf 8188166236)) (node (lf 12819112095) (lf 1126004373065121946) (lf 436900847076180048) (lf 3211559)) (node (lf 55528357404677) (lf 1614019) (lf 9076843046387410583718) (lf 15301927012))))) (node (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 12148056227) (lf 55530505183301) (lf 57731273498697)) (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 97318390292645) (lf 7315497029) (lf 17248919761)) (node (lf 18143619768329) (lf 1499315) (lf 5973401625) (lf 2089087)) (node (lf 12819095703) (lf 12953559197) (lf 123710025212113) (lf 3178801))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 1468220762757857351) (lf 8255283307)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 909391) (lf 1007667)) (node (lf 972878685320454294) (lf 103366241173668) (lf 14832853203) (lf 9445881521099197104318)) (node (lf 53328528744465) (lf 69823216672799) (lf 9445746396616225063072) (lf 3162443))) (node (node (node (lf 1188989885118226436) (lf 11543429164) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11208532105) (lf 128107668906183) (lf 15906726117)) (node (node (lf 3025491222364862709779) (lf 125359358771296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8781505959783715651750) (lf 14027399313) (lf 2023543)) (node (lf 981871590655615122) (lf 105015642742935) (lf 15101305051) (lf 3326211)) (node (lf 123705863938193) (lf 17114325167) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 112711552868493) (lf 105565330604086) (lf 112711552868493) (lf 112711552868493)) (lf 1044936280432214152) (lf 1695949) (lf 17114718439)) (node (lf 47830836387863) (lf 12953460909) (lf 14765670596) (lf 1040507)) (node (lf 2214846487) (lf 12416622745) (lf 105784551419033653416149022) (lf 3277077)) (node (lf 11208532131) (lf 106115557105825) (lf 61029808365639) (lf 10470088732)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 1459221259950268420) (lf 128108608659657)) (node (node (lf 1695903) (lf 1597519) (lf 1695903) (lf 1695903)) (lf 130303739125925) (lf 15906513101) (lf 15638077617)) (node (lf 144128933447761928) (lf 1466515) (lf 15101272265) (lf 572024230805094462)) (node (lf 35736342749213) (lf 106115557138605) (lf 123710025179297) (lf 3211583))) (node (node (node (lf 11074117765) (lf 10469687324) (lf 11074117765) (lf 11074117765)) (lf 1324114368627269666) (lf 1035941177349128326) (lf 15906726059)) (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 1958095) (lf 549504032302579762)) (node (lf 1269787) (lf 34638307680279) (lf 14967070875) (lf 17249067201)) (node (lf 87046200935750735069642768) (lf 12953575607) (lf 7181492323) (lf 3293515))) (node (node (node (lf 110511187370117) (lf 139649520484396) (lf 110511187370117) (lf 110511187370117)) (lf 12416508041) (lf 7969930299079227113608) (lf 15906676909)) (node (node (lf 29138736029715) (lf 139653278580836) (lf 29138736029715) (lf 29138736029715)) (lf 1369121227842879504) (lf 6107619411) (lf 974903)) (node (lf 414348759850500116) (lf 9076653869361651925142) (lf 15101304989) (lf 3227913)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 486445941139210276) (lf 3244397))) (node (node (node (lf 112711552966797) (lf 13893025846) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 1794255) (lf 140203773485231)) (node (lf 10256632915856673923090) (lf 1450129) (lf 52232641470487) (lf 8523833435)) (node (lf 6375596059) (lf 16845873323) (lf 123710025195679) (lf 3326231)) (node (lf 8338730055520019054755) (lf 141300197630113) (lf 4353927054535982596134) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 12148056197) (lf 13490495621) (lf 15638257865)) (node (node (lf 3288473613) (lf 15302418532) (lf 3288473613) (lf 3288473613)) (lf 130303739076749) (lf 15906611405) (lf 1153052362329948336)) (node (lf 396334361072533512) (lf 3557179412) (lf 123159866572952) (lf 141304358985967)) (node (lf 53330676293663) (lf 864795044384964764) (lf 141302345474209) (lf 3350935))) (node (node (node (lf 1122439) (lf 139648446742556) (lf 1122439) (lf 1122439)) (lf 12282355879) (lf 3246987285079943315464) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 15435874383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 53331750363153) (lf 2023603)) (node (lf 10671595675) (lf 531458844581576742) (lf 6510321755) (lf 3162371)) (node (lf 123705863954589) (lf 106115691372719) (lf 15369789603) (lf 3227987))) (node (node (node (lf 13490069641) (lf 109963242962996) (lf 13490069641) (lf 13490069641)) (lf 15637815461) (lf 8560262142083443753096) (lf 1957999)) (node (lf 29139004465157) (lf 11879702701) (lf 1728659) (lf 7986798679)) (node (lf 121506840682651) (lf 106115288719541) (lf 1826911) (lf 3211535)) (node (lf 8265006124671624773776) (lf 4362584096) (lf 1062977070778040516) (lf 3244399))) (node (node (node (lf 647185) (lf 126456051843126) (lf 647185) (lf 647185)) (lf 129204361715875) (lf 1925339) (lf 16040960209)) (node (lf 100615582834835) (lf 3557187619) (lf 4353854988144777773078) (lf 2056427)) (node (lf 3468267126628559306774) (lf 855787295240175770) (lf 1144036915530023070) (lf 3178785)) (node (lf 55528894275619) (lf 9445602264933595480224) (lf 9076870068535266394310) (lf 1695879)))) (node (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 15369543813) (lf 1908937)) (node (node (lf 3288604689) (lf 13893173320) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486540) (lf 1695823) (lf 974947)) (node (lf 119309428007063) (lf 103916265447589) (lf 8255152219) (lf 140203773386943)) (node (lf 35736342732817) (lf 69823350956087) (lf 8302034753247350751392) (lf 3211591))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 114912455614661) (lf 7315693645)) (node (node (lf 3422724115) (lf 15033172054) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 123709085556881) (lf 1859795)) (node (lf 10671579283) (lf 101717107957927) (lf 53332555702301) (lf 3252619)) (node (lf 88521223381137) (lf 140200686117023) (lf 8634112179769926238370) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 1044936280432230564) (lf 745551) (lf 13503584176538449985582)) (node (lf 1237015) (lf 12953460909) (lf 14832836805) (lf 17114783927)) (node (lf 8117414157133615939724) (lf 106115288719513) (lf 53332690001951) (lf 3326223)) (node (lf 6644080675) (lf 141300197744829) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 1216014783430770704) (lf 12885549120) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1417261) (lf 6241787981) (lf 17248936145)) (node (lf 819742003801809030) (lf 12282405043) (lf 6510288983) (lf 999532)) (node (lf 14966595743) (lf 1126003272882405530) (lf 436900847076180000) (lf 3227943)) (node (lf 55528894275589) (lf 1630403) (lf 9076870068535266164902) (lf 15436144742))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2052469c41509c1 0x228a46ac4ff0a16 0x228246bc8bf0a06 0x235e46b84ff0a12) (w 0x236629c85590afd 0x236e27b86ad0671 0x2376076855f073a 0x1b6c074850109f1)) (q (w 0x11d623a801891bf 0x992470c1e904fa 0x62471c6150476 0x24a472c207042e) (w 0xa7a473c1c7036e 0x1e1a474c38d06e2 0x1fc16787550fc2 0x143a4874691d7))) (q (q (w 0x132417786988e8f 0x23be16483d491db 0x99413381e70481 0x23ce31b86fe91e3) (w 0x119439e87df0f55 0x37c19c48f5800a 0x23e617a831691ef 0x1cf6002873f0e79)) (q (w 0x1cfe17a83c510d5 0x1fc39d87e30ead 0x2bc34d48fb800a 0x23f630d82ef04ce) (w 0x168a47fc1a307ad 0x6a41eb49018992 0xbbc02982649207 0x241e32785d8920b)))) (q (q (q (w 0xbb4049805311e1 0x24a478c369077e 0x138a484c1bd03a2 0x7ac120490b8a6a) (w 0x243e0fd8314921b 0x20a2488c1f10629 0x15fa489c8410726 0x1d243af49158a82)) (q (w 0x18c151474980fe 0x245e05782608ebf 0x18dc48cc5350e09 0x17bc355833a9237) (w 0xe2c193491d8db2 0x1d543f0874a923f 0x452490c07f008e 0x6e41fc4923807e))) (q (q (w 0xeec478492585da 0x249e0e6809291e3 0x24a618a81f104cd 0x2282495c4d709c5) (w 0x2a434d492d8a0e 0x24be32782e90546 0xf6a498c5570e19 0x15742bf49338336)) (q (w 0x16cc30885f8926b 0x24e60d1857e926f 0x138a49dc3050645 0x136c2ed493d8a9e) (w 0x1014272493f8d7e 0xd440c380fc9283 0x1f8c3d44943869a 0x251603f84650eae))))) (q (q (q (q (w 0x1a624a3c185028d 0x144c094494985da 0x253630d88a49297 0x1a4a4a7c61910c1) (w 0x73c463495185da 0x1fcc4724953910e 0x135c06548e5911a 0x255e26185a692ab)) (q (w 0x175c4acc6bf09c1 0x18142e6495b882a 0x130c22a495d8b56 0xd9c1b4885292bf) (w 0x258e108884a92c3 0x1e124b2c56f0a65 0xbb441e47858fc6 0x1f8c3b8496785c6))) (q (q (w 0x25a6099876b0ee3 0x4924b5c6bf09c9 0x1354271496d839e 0x25c61da837a92df) (w 0x8924b9c2070641 0x25d6133826503ce 0x9924bbc2d90125 0xd2a4bcc2d9046e)) (q (w 0x5f4049497b876e 0xd2a4bfc2b712fb 0xd4a4c0c2330612 0x25ec1db89838d6e) (w 0xecc049497b846e 0xa6c24d8070930b 0xbd419b449b8532 0x114a4c4c6cf130f)))) (q (q (q (w 0x262e00c83fd07fe 0x26361dd86df0e45 0x99a4c7c2f50631 0xc241a8499192ce) (w 0x10542ed49938466 0xb7c1088266932b 0x2666358837a932f 0x190437f499b869e)) (q (w 0xe024cfc6e7133b 0x187c42b49a18dea 0x269611d82629347 0x269e10882e304cd) (w 0x175a4d4c39f0e1d 0x82413149ab8b66 0x26be15e8092935b 0x26c6187830d0031))) (q (q (w 0x26ce171821504cd 0xd3a4dac2370125 0x79c13349b7875e 0xefc04949b984ca) (w 0x1afc27149bb877a 0x26fe3208704937b 0x270611b83c10695 0x26ba4e1c3c5069d)) (q (w 0x26be1bd837f02fa 0x157438849c582f2 0x26161d88984938f 0xc1c09b83c31335) (w 0x272e0e181249393 0x24a4e6c27106fd 0xd3a4e7c3c70792 0x86419249d18dbe)))))) (q (q (q (q (q (w 0x27561e0837893a7 0x17624ebc7a908c9 0x4e44aa49d98b6e 0x277620a85d693b7) (w 0x139a4cbc363132d 0x9b44ea49df8a6a 0x4dc1e1837a93ab 0x1c024f0c9d50126)) (q (w 0xae413249e38d4e 0xb6c34c49e58586 0x1a8c2e649e78cd6 0x1a84353871093d3) (w 0x1c5434e871293d7 0x10e404e84348e27 0x188c31485c88e2b 0x27be37386fe93db))) (q (q (w 0x27c61bd852f0e55 0x27ce21786170859 0x172a4fac7e30e75 0x1e9c23249f78b56) (w 0xae404947398e72 0x13242d249f98162 0x25de178897693f7 0x17e24fec6b90e45)) (q (w 0x114a4ffc6670476 0x175a027c04f082e 0x24a500c6470b6a 0x8242ec4a0385b6) (w 0x281e1cf83d4940b 0x169a504c18d07ad 0x17da505c733039e 0x176a506c6610b72)))) (q (q (q (w 0x176a507c21b083e 0x28462d984150c1e 0x1382509c4d509cd 0x1f843b04a158836) (w 0x1d8600280d90e6e 0x285e0bf80b10125 0x1e4e3ad87d90f25 0xc8250cc07f075a)) (q (w 0xfe250dc3830602 0x28760e582eb06d2 0xdea50fc52b028d 0x1bfa510c307075e) (w 0x28962e58a238d46 0x249a513c61104bd 0x184450249278376 0x1a8c2e54a058b66))) (q (q (w 0x10642ed4a298e06 0x28b603782a29457 0x1eb2517c2270be1 0x1efc3a1c4650e86) (w 0x28c620d85dc8f5b 0x1a6a519c2330699 0x46412e4a358c3e 0x28de30885d88233)) (q (w 0xd3251cc6cb11a1 0x66c1eb4a3b8732 0x1eae3d58464947b 0xc8251fc6cf10f1) (w 0xf6a520c21906c6 0x8ec1a64a438346 0x1ecc3f08754948b 0x17b2523c4b900fe))))) (q (q (q (q (w 0x1d5c03f4a498b56 0xb9416a80928eaf 0x293621285f09497 0x293e07486db0671) (w 0x23ea4a1c2331285 0xc52528c0e501c2 0x16c447a4a5385ea 0x1a9c3814a558b5e)) (q (w 0x2966358834c94af 0x296e19286c309c9 0x25f252ec6f71441 0x25f61a8834f0582) (w 0x297e1a7824f06a9 0x1c12530c2f50675 0xe241934a638c6e 0x18b434c4a658602))) (q (q (w 0x29a6069831694cf 0xca23d8c7b108c9 0x15043804a6b86c6 0x29be28b84e894db) (w 0x1b124bdc35d12f5 0x17da538c6dd0b76 0x1d3a539c6dd0cce 0x37c27c474f8fbe)) (q (w 0x29de02c826494eb 0x1e6a53cc399066d 0x1cdc002479b8fbe 0x6fc0b14a7b8fc2) (w 0x1b9c3884a7d80c6 0x133c2ac84f494ff 0xbbc02b82649503 0x2a1609c815c9507)))) (q (q (q (w 0xa62543c27103dd 0x9f2544c20504e2 0x16d43394a8b8c62 0x278c18b4a8d8b66) (w 0x2a4617683f8951f 0x1c02549c5b314e5 0x18642eb4a958dce 0x2a665298872952f)) (q (w 0x2a6e29a89e30629 0x2a7625784a90d31 0x1c9e39486b10e4d 0x13e2394c053016d) (w 0xf340494a9f884a 0xffc2264aa18796 0x295c18a4aa387fa 0x2a961c3882294af))) (q (q (w 0x2a9e1dc83b70125 0x13da554c6571261 0x1b2451c4aab81be 0x125c31684789473) (w 0x177a556c6990d36 0x3e44da4aaf8c36 0x2a524dac34f069a 0xe641bc4ab18a6a)) (q (w 0x2ad63e786449567 0xfea55bc1f114a5 0x192434b4ab986d2 0x6341fb4abb8cc6) (w 0x184c3338698957b 0x2b061da83f6957f 0x2a8c5564ac3870a 0x2ab632886969547))))))) (q (q (q (q (q (q (w 0x2b1636686cf10e1 0x14a6294852b06f5 0x14a40ac80691361 0x1b2451f452b8a56) (w 0xdf435e83769363 0x29ca1bec26d06ef 0x13e24fec66713fa 0x1f643ad4a3f8666)) (q (w 0x1e4e3c9807e8eb7 0x1f8c3bd4ac78756 0x12b425485a48ef7 0x2b2e33687229593) (w 0x2b3632782150bbd 0x1dde3aa87e10eed 0x1fa0d6c07f035a 0x199c34947778eee))) (q (q (w 0x2a2c3914acf8e5e 0xddc1bd86b7061a 0xb743978977026e 0xb7637a83b5070e) (w 0x2b462b285631289 0xde2569c3b50e4d 0xb745604ad58d6e 0x193c2ef4ac1870e)) (q (w 0x2b66331872295af 0x2b6e37b827306f1 0xe3456d4add860e 0x18d2570c30715bf) (w 0x4b2571c6bf0d76 0x14d43804ae580b2 0x125c24c829e95cf 0x2ba635e87248933)))) (q (q (q (w 0x1f52575c0530259 0x119432e87a90fc6 0x2bb62ab87108f53 0xde2577c6f706f1) (w 0xb5c0494af184e2 0x1f343224af385d2 0x1e9e23287a70fc2 0x80c39b87e10ef1)) (q (w 0x1b9c37e4737800a 0x2bde35585ca95eb 0x17ba058c0b112fd 0x167c458497f8cae) (w 0x2bee025825c95f3 0xb1a39dc73b0009 0x1acc2ee4afd8472 0x2c06074833a95ff))) (q (q (w 0x1caa3c9c7930751 0x2b0a581c6df0dea 0x27d43b54ac38e5e 0x1d6c03f49f5800a) (w 0x2c1639988308eb7 0x17ba583c0e909ed 0x1cbc1fc4b098b56 0x13140494b0b8776)) (q (w 0x12b42548af8961b 0x2a2e15f8a8a95f3 0x10b2339c4af0ce5 0xffc217442d87fe) (w 0x15d62568574885f 0x16fa2bbc4ad0aed 0xff421045bf8806 0x90601d82408843))))) (q (q (q (q (w 0x3fa486c2bb1219 0xe408040ff8072 0x3f601c80fc8203 0x16a265c4a90995) (w 0x12b450b405b806e 0x27e625789f8942f 0x2a32581c3c51605 0x12942b44a8d895e)) (q (w 0x159e25285668ad3 0x19722b5c4a50ad5 0x128425c465d894e 0x197e253865e8973) (w 0x26ca4bcc35d12f1 0xc1c4e049b38c36 0x275618389d49383 0x27da4f9c3ff13e5))) (q (q (w 0x144c02749f78c0a 0x2a0e30f8a82809f 0x2492561c2e71585 0xc1c4cd492586d2) (w 0x271604789c49337 0x1ea24f8c6f913e1 0xb9c16e47a9894e 0x237636d88dc85bb)) (q (w 0x2a8a4f0c30713c1 0xd844da4aa3953a 0x2b065618ac0936b 0x12295c4730a55) (w 0x1d1400247418e82 0x1d163ac807e800b 0x1fa3aac75500fd 0x1ebc232407f8eba)))) (q (q (q (w 0x1d663dc84d288cb 0x1f4a269c7b709a5 0x1f843aa475d8fc2 0x1d8e3f187628eab) (w 0x275a39dc7e30e75 0x1f7c3d047af8fc6 0x1d963ef87648f43 0x1dfa3b6c7df0ed9)) (q (w 0x1f7c269477f8fbe 0x1d063ec874089a7 0x123d1c7c90f45 0x1f2403f40058f92) (w 0x11963e4846480ff 0x1da23a8c7970ea1 0x1e5c3b747698f2e 0x1dd63cb87748edf))) (q (q (w 0x1e323c1c7970f05 0x1e5c3ca478d8f2e 0x100e20180188f2b 0x621fec3fd0031) (w 0x100400c446988d2 0xffe1ff80188803 0x62239c4730031 0x224400c4797911e)) (q (w 0x1ee644680188f6f 0x623e4c83f0031 0x225c00c47d39136 0x1f7e41380188fb3) (w 0x623f0c8990031 0x215400c47e39126 0x20fe43d8018904f 0x6242ac8690031)))))) (q (q (q (q (q (w 0x225400c480d901a 0x5600a84788033 0x11e2006c00d08f1 0x1fc423c4017802e) (w 0x109e251842688f3 0x10aa214c4a30851 0x1fdc3db442b8946 0x10b6255842c8f6f)) (q (w 0x2432217c4ab085d 0xf41ff47f18076 0x1e5e3fa879687ff 0x27ca23cc7f708f1) (w 0x1fcc3dc48698956 0x1f263f487c88f73 0x1f623e9c8010fa5 0x1f9c3ef47d98ffa))) (q (q (w 0x1f863ff87e08fbf 0x209a3f1c7f90fc5 0x1fbc41f47e78fd6 0x20fe3f68854904f) (w 0x62406c7e51019 0x2244e240198ff6 0x21ee1c689e090ab 0x14aa446c72f1581)) (q (w 0xef4478452b871a 0x9cc00a8826911f 0x9cc006888104e2 0x18fc10148919102) (w 0x29ec39e87790f56 0x225601880709127 0x9b413887b70125 0x22661fe84e6912f)))) (q (q (q (w 0x11ca44dc6c3061a 0x1acc2ff48f1828a 0xbd419c45fb8bf6 0x243636184e68bff) (w 0xdfa4e2c1010245 0x1ba43d549d7861a 0x1c1437f853b0a86 0x24c09b837693c3)) (q (w 0x4fc06549f3930a 0x2b0618784d701ea 0x1aba561c30f12a9 0x1d0c3ac87470b5a) (w 0x2c3e2ad855d0f62 0x27ca4ccc6b71331 0xb561c282d505ca 0x1be40a1854712c9))) (q (q (w 0x1bd44b8496589aa 0x2c4602580b692e3 0xc1c1e286f506f1 0x1be4478837a9627) (w 0x125c24984e6962b 0x2c6624a84e6962f 0x2c6e58b8499053e 0x2c7617b82f90e79)) (q (w 0x15602a84c7016d 0x2c7e187830d08e5 0x268618383c51341 0x203a590c5b50d89) (w 0x228a591c50b0a12 0x2c9659188170a1a 0x2c9e281850d1029 0x24b6593892d101d))))) (q (q (q (q (w 0x2c9e40e850d1151 0x2ca6435850d1011 0x2be4595c4ff1159 0x13fc4624af989fa) (w 0x1be42994b2d9196 0x22fc2838816965f 0x142c4044b3191aa 0x14244584b3390e6)) (q (w 0x2cac4584b35913e 0x5437b837a9657 0xc3c29485530272 0xc3c56d80148a53) (w 0xb9c39983f695b7 0x9c45778016966f 0xb7c1b483f09673 0x2cf61d783851677))) (q (q (w 0x48c4e080530125 0x97259fc0f71582 0xf04049805305c2 0x1acc1a8834d01f2) (w 0x9c4102823303de 0x15b45974b41860e 0x1c6c2cf4b4389aa 0x1e5c47d4b458b4e)) (q (w 0x2d261c6875e968f 0x37c092824f024d 0x1a6a127c2270676 0x169a5a5c4c90e5a) (w 0x23ea5a6c4c90e5a 0x1aec2714b4f915e 0xe34031829896a3 0x604064810096a7)))) (q (q (q (w 0x2d5e3e3856696ab 0x2d6600b80150fbd 0x2d6e00a80170f91 0x209a3e5c7750f95) (w 0x2d7600b8015001a 0x5c00a800d0fcd 0x2d6e0068b5a96bf 0x2d862ad85611289)) (q (w 0x10a25b1c5ab0be1 0x271a5b2c7450f42 0x12cc5b049c78da6 0x5441f4b67896e) (w 0x2da64378017001a 0x2dae0d4819b1061 0x2d7a5b6c1f10649 0x1ce43d94b5f90b6))) (q (q (w 0xe8c3a24b6f8972 0x345ac4b718742 0x2d764408b5c96b3 0x2dce209860f0bad) (w 0x1c32209c413152d 0x6c254bc4a7094a 0x5ac38841b18eee 0x27d40794b7582d2)) (q (w 0x2de63e1856696ef 0x2dee25084a50b05 0x2df620084030d89 0x2dfe17f83570645) (w 0x1d5a5c0c1710221 0x21425c1c3a7074a 0x6a41ed4b858d9e 0x2e2611385ee970f)))))))) (q (q (q (q (q (q (q (w 0xbfc1ab83bb069d 0x6740884b8b8dbe 0x2e3e0c983d6971b 0x17725c8c0690069) (w 0x6943a24b938b6e 0x2e5e4598944972b 0x15f25ccc8431289 0x27425cdc4a1094a)) (q (w 0x1eb42a249d18776 0x2e760ef86ae8f5b 0x2e7e463872d119d 0x27ba5d0c1a507b5) (w 0x8f42fc4ba38c46 0x184c5d2c6e10b76 0x198c3788720974f 0x2eae35485f09753))) (q (q (w 0x1ea25d6c6590bd9 0x146c53f4baf8556 0x2ece17e86ae9763 0x25123afc2e50ebd) (w 0xe643934bb5915e 0x2ee654a88d0976f 0xc9a5ddc43f0d21 0x88c3e44bbd872a)) (q (w 0xb9c1c783fa977f 0x1b4c2ae870c9783 0xb9c1c983f69787 0xe7c36a8710978b) (w 0xf1436f8ad8978f 0x176a5e4c6f70e5a 0x2ab25e5c41512d6 0x1cea556c2e90982)))) (q (q (q (w 0xff25e6c2fb05fa 0x7ba5e7c3090616 0x134447a4bd184f6 0x1a9c3874bd3899e) (w 0x169c2b88b0c97ab 0x1b0c49e4b0d8b42 0x1e843d54bd78a22 0xc1c4db4bd9884e)) (q (w 0xc041c48320936f 0xe7c19c4bdb8422 0xbbc5014bdd85ea 0x7ae0f5827c9407) (w 0x2f7e187813906f5 0xc62578c30d15e1 0xaec0f54be183fe 0x2f8e25d849c83d7))) (q (q (w 0xf5a5f2c18d0259 0x2fa61ce8be7832e 0xe041bc8387028d 0x2fb620f83fc97d7) (w 0x29aa5f7c51309c9 0x1b0c2714bf18432 0x2fd62d985fc97e7 0x296c182830317d9)) (q (w 0xd644a14bed864a 0x12044a249438606 0x71417583fa97ef 0x2fee21285ec97f3) (w 0x19ca5fec42309f5 0xae634d86910572 0x140452786ad09ed 0x105c2724bff81d2))))) (q (q (q (q (w 0x300e377870c9803 0x17b2602c5b90d89 0x302627a8c078d52 0x2512605c03f0875) (w 0x102458e4c0d8dde 0x30363768c0c981f 0x1722574cae9069d 0x157c50c4c11880a)) (q (w 0x1a8c37e4c138aba 0x305e05d80ee982b 0x245260cc2270be5 0xcc1314c1b833a) (w 0xe8c4a24c1d805a 0x13a2610c3a1183f 0x195c5c44c23882a 0x309631c87aa9713))) (q (q (w 0x2ba260acc150b91 0xc52574c17b02fe 0x33c18b4af795ee 0x1d5c3a2873b163a) (w 0x30a606a8b1c984f 0xc72615c31d062a 0x1a8c2e44c2d81a6 0x157c2ac8944985f)) (q (w 0x30ce0d583da9863 0x2fa41cd81ab1289 0x1c0261ac3d507b6 0x14dc3d54c378af6) (w 0x1c0437f84891873 0x30f637587009877 0x1ad42724c3f8a6e 0x16cc2db82409883)))) (q (q (q (w 0x31161ca83289887 0x452623cc3d1869 0x1ab427c4c4981d2 0x13e4356833a9897) (w 0x1b640748505084a 0x313e4858700989b 0x13ea628c7c30ad1 0x7dc18a4c53884a)) (q (w 0x315e29e894498ab 0x31663d581dd0e79 0x1bac4a28643059d 0x1e1c38087050dd2) (w 0x18f437f4c5b8eaa 0x317e1678c5d8dd2 0x316c29b853d0f62 0xe743a487550f0e))) (q (q (w 0x77418a4c5b8736 0x318e171869298c3 0x319604e80990b05 0x1b7439081890e45) (w 0x14f461a4c678cce 0x190c6234c698a6e 0x31a438087050dd2 0x30bc37f4c4798ba)) (q (w 0x2a4e3068a9298d3 0x2ae2635c021081d 0x1b9c4d44c6d8382 0x31be0da80929353) (w 0x17e2638c2e31459 0x97a639c6610b72 0x31ba63ac2ed06c6 0x7ec1674c6f838a)))))) (q (q (q (q (q (w 0x31e60fb873c98ef 0xc5463dc6ab0b99 0x31fe068831698fb 0x7dc0ff8b1d0e76) (w 0xaac15385ee9903 0x3216068873c9907 0x15fc05181750e89 0x4a2643c2a90b0a)) (q (w 0x4aa644c12d02f6 0x982645c36101f2 0xd844d24c8d844e 0x29ec3cc840a934b) (w 0x3246331898c991f 0x324e18a86a70dfd 0x309264ac1fb0c82 0x1cf437f853b0a86))) (q (q (w 0x35c35382f713c6 0x309618e831501a2 0x2a3a61ec53b1879 0x224a64bc54101a6) (w 0x2a3c0fb81ff01a2 0x326e2ab89149933 0xd4a4a5c0f71295 0xb64553809301f2)) (q (w 0x139a1a9c36905d6 0x156c2bf4c9d8d76 0xbd448745398a72 0x19040fd8af6993f) (w 0x1ba431c86fe9943 0x255e28789569947 0x7ba652c3650645 0x1c32160c2bd0582)))) (q (q (q (w 0x1b4c2ae85ed0d46 0x260c1a54ca7884a 0x20b64168b588697 0x86c10483ff0bf9) (w 0x1b9c53649838b66 0x97c056826296b3 0x32a618483fe815b 0xd421b7c36f0545)) (q (w 0x1c92655c309047a 0x45a656c56d0de6 0x13a2657c0d50082 0x111c3004cb18a26) (w 0x60407e44478bf2 0x32d602b82669967 0xd3a65bc05904cd 0x12b43904cb981f6))) (q (q (w 0x32e40494cbb895e 0x32f618288269973 0x32e61858aa71971 0x1c8a555c5571555) (w 0x33061de8cbf8cd6 0xd341fc823718dd 0x12c42be4cc38776 0x331e15e827c998b)) (q (w 0xfc2664c78d0f61 0xc8a665c38718de 0xc0c4b94ccd8716 0x81c10b87d292e7) (w 0x3346249869a999f 0x144669c21b04cd 0xe8432d870e99ab 0x297413e4cd78da2))))) (q (q (q (q (w 0xbac04989f30302 0x8dc1198ccb05be 0xebc1c3834f069a 0x3246594181860e) (w 0x29760f9873c93e7 0x139a659cbab09f1 0x1afc2734cd989ae 0x28ca66eca0f19b7)) (q (w 0x84c1334a338612 0x3386170804b19bf 0x338e12f802b04c9 0x339611b83cb0699) (w 0x1612673c9f31341 0xc92674c19d0a82 0xec1a84ceb860a 0x12442104ced8072))) (q (q (w 0x1392248c4e509c6 0x152c0064c119822 0x107c66e85b50aa6 0x4e45614cdd941e) (w 0x81c10b840099df 0x33c4361832499e3 0xe4c41d4cf389ae 0xef46374cf59046)) (q (w 0x1c8a67bc3fb07e6 0x132a67cc6f5078a 0x1a4c34c848f0166 0x33f6373870c99f7) (w 0x61e1a881870699 0x15744e386a509e9 0x101c20488f499ff 0x340e25b843c9a03)))) (q (q (q (w 0x2932682cca31875 0x582526c6070b56 0x160a683c38d0272 0x6ac2c24d09896e) (w 0x181c5b14d0b896e 0x16ec11a85f896c7 0x343e16c8c6e9a1b 0x99a688c3f307ea)) (q (w 0xd32689c2eb0096 0x345618382370782 0x345e056805b04c5 0x3466042805b12f1) (w 0x97a216c03d0859 0x8dc16c8d190056 0x18445fa4d1992f2 0x15742ad8bd897eb))) (q (q (w 0x2bee1098afa97b3 0xebc68dc3070699 0x8ec3708bf49a3b 0x348635985d89a3f) (w 0xdfa603cc0709f1 0x2423b8b15198e 0x2c560a2830f0026 0x2dc24e8157028d)) (q (w 0xa2c143828f06f6 0x18400480330056 0x16ac30385ca816f 0x331e01180d88c0f) (w 0x1f4a691c6b51279 0x349645e8017002a 0x349e20481ff0b99 0x2e32694c6a50dfd))))))) (q (q (q (q (q (q (w 0x13925c6c0e90a02 0x9cc1bf4d2b882a 0x40664481009a5b 0x902697c2170649) (w 0x197a15ac267056a 0x34c635785ef0c56 0x349645e800d1a49 0x57403481390fa5)) (q (w 0x10ba699c38d02c6 0xf4434442f807a 0x225624a889490d3 0x348a5adc84516b5) (w 0x20c42a4d238a22 0x2d0e2a38b4290ab 0x104a3afc3930ebd 0x16cc5b944138c9a))) (q (q (w 0x2f461868bd096e7 0x339251bc5b3146d 0x1cbc6604ce58dbe 0x335630e8cd49983) (w 0x2c52170c2e115f5 0xc3c44d4afb8df2 0x27f636e89fc9137 0x2ba258ac65118e1)) (q (w 0xd7468c4ae9879a 0x260e308898298e3 0x2ce24becced12f9 0xd845a04b39861a) (w 0x346641589449683 0x250a69ac8bb1289 0x3c65c49438026 0x6061ae81809973)))) (q (q (q (w 0x301a5ecc4a517b1 0x12945b04c078dae 0x2cfe1b08b3e96c3 0x2b42564cac91619) (w 0x1b6c5ff4ad1894a 0x236e36d88da961b 0x304a5ffc4a51861 0x1b4c67f4c13894a)) (q (w 0x2d9e2528b669863 0x330a643cb7b190d 0x12945874cc38dbe 0x12ac25785fa961f) (w 0xec01e85fa8957 0x2f462de8bd099ff 0x2ba257dc00f15f5 0x445a04ae98dbe))) (q (q (w 0x250e00889429683 0x330a59fc00f167d 0x14c0914cc386ba 0x144c4b54d3786d2) (w 0x34ee4ee8d39882a 0x175a69ec96b0bad 0x4f45974d3f8d7e 0x192433086349a83)) (q (w 0x4f40b04d4384e6 0x2f7636a8bdc9a8b 0x2a1a6a3c38d06f5 0x2a1e18685bb040a) (w 0x34120d7c777035d 0x1dde18e83151852 0x1c0431f85371289 0x30a63738ca313de))))) (q (q (q (q (w 0x18fc6a4c53d0e09 0x45c05d80f29a97 0x17c0b14d4d822a 0x18bc5774d4f838a) (w 0x35462ba872695df 0x354e37c813d06f5 0x2da26aac26d0531 0x17626abc5530a96)) (q (w 0x1bdc4eb4d598c8e 0x356e54a887893af 0x2f7c1bc827b107d 0x261413c83769abb) (w 0x358655888789abf 0x22346b04d638e5e 0x2b626b0c7ed10de 0xbc44dd4ad98de2))) (q (q (w 0x35426b2c3fb07ea 0x31bc6ad8665077a 0x1fb44378d61036a 0x153c6ab854b0a6a) (w 0x1fc3ed4d519ac6 0x1c44158870c9aaf 0x358603482a29ab7 0x1cbc67b8d0f1ac9)) (q (w 0x343e331872699ef 0x35446b1c13702b9 0x9e448683789acb 0x58c01889850dee) (w 0x21bc3f680931aa2 0x14c629884e69acf 0xc40ae8d6716d2 0x1cc6b28d5102c6)))) (q (q (q (w 0xde26b2cd5102c6 0x20fc1868275193a 0x261409b81390126 0x12540ae87ed10de) (w 0x35946a8816300d6 0x35960fd831c80d7 0x21c26b3c63713dd 0x29fa6b4c6e7138e)) (q (w 0xfdc2ab8d6b8732 0x35b617887331202 0x35726b4c3991ad1 0x357609e8b690dee) (w 0x353c3f6889b1ad2 0x58c03288731aa2 0x1960358d5102ba 0x354403289b11ad9))) (q (q (w 0x21e2032c70700d6 0x1fb44378065111a 0x19443248b6880cb 0x57c474813d00d7) (w 0x1fb4437898500c6 0x26c603282e71aa2 0x5746a7c89b1ab9 0x1fb40b1806f00d2)) (q (w 0x1966a880651362 0x4f40aa806b053d 0x21e2035c26d06ee 0x2bbc35b8cc113de) (w 0x21da4d8c6370dee 0x180c30286990cd2 0x35761b1885095df 0x2bbe1f68aef1942)))))) (q (q (q (q (q (w 0x2bbc67b899f10f1 0x2da4326848f10ea 0x25dc035883b1362 0x1fb44378c6f036a) (w 0x34fa4d8c065027a 0x2bbe2738a6f0c32 0x2bbc20d841f1a9d 0x33de3f68c9510ea)) (q (w 0x21446a7c3010645 0x7240e08d5119ee 0x6d44bb806b1076 0x1943f6886f18de) (w 0x33dc6ae4d699362 0x7044bb806b1076 0x7243f6886f18de 0x26c40328d69036a))) (q (q (w 0x123c34949b19aa2 0x1bd4660448f8d32 0x35a6018890c99ef 0x26bc5ef883f02c2) (w 0x21d26b6c7ed10de 0x35743018ca10c36 0x35b437c8b69091e 0x357c41d8d5107da)) (q (w 0xddc13a8a8b038a 0x26c40da897700d6 0x1fb4437806518de 0x106c018807287db) (w 0x27bc43a863715de 0x353c4288161192a 0x266467b887907da 0x3544035883b1362)))) (q (q (q (w 0x6d44bb81c518de 0x7240e0886f0fda 0x107c486406b80ca 0x26c635e8cc087db) (w 0x1940e2898500d5 0xdda032c7ed10de 0x26c08b406b8762 0x1be458f89cc9aa3)) (q (w 0x2c724e6c38d027a 0x29c0394d5d81ae 0x1bfa6afc15d02c2 0x194c00b4d6d8d3a) (w 0x35c61058bbc9adf 0x275c16081830125 0x2d4c03780170b7a 0xe3418682051512))) (q (q (w 0x9c4008800b139a 0xb1414b863496a7 0x60c43d83cf0582 0x273c2de89d70dee) (w 0x1bc0318017130a 0x2c4e6838d061a 0x293a14bc2710022 0x192c6b742c185ea)) (q (w 0x275c2a980169adf 0x2c4e6838d02be 0x271a4ebc2710022 0x194c5184d738dce) (w 0x2bcc5a94a31841a 0x2d4a6bac1830022 0x12725a9c0110162 0x35d44eb4d778aa6))))) (q (q (q (q (w 0x2c6a14bc29716a6 0x275e35d838d15e6 0x18dc5a9c1f10b95 0x2ce26bac29f0532) (w 0x4400589cd13ae 0xa5c1bb813715e2 0x2a1a14bc271071a 0x12143d449cd846a)) (q (w 0x27d64fa8c1693af 0x2172543ca7b0e95 0x1a8419a4b398da6 0x194414f4335867a) (w 0x3454049433d95e6 0x26146884d79830e 0x22f25fcc38717f2 0x1a9c19b4d1193de))) (q (q (w 0x1b7439583990dfe 0x1b3c25684af0dea 0x185468884ab044e 0x35ee43788b90c6e) (w 0x12b46becb031a21 0x18dc6bd8d7f895e 0x12b42578ad29af7 0x18dc3418ad39a22)) (q (w 0xa9c04f82ce9b03 0xe6419b83d707aa 0x22f43d887270f1a 0x27bc65186a70dd6) (w 0x227c2e484070dfe 0x127c25684af0c3e 0x1b6430185ab04fe 0x35fc4378d811102)))) (q (q (q (w 0x22d46bd86370d06 0x4844094d818c9e 0x33c12f826109d2 0x2c0c18b8d010fe2) (w 0x22f429a86a70dd6 0x1bfc65181f7080a 0x28942e489ef0e0a 0x48624f84ad095e)) (q (w 0x102a6c1c301064d 0x1bac3d5879b0242 0x1bfc65181ff090a 0x216c51285c90e0a) (w 0x18dc24f86051b06 0x16ac148828f0bc2 0x486144864f116a 0x482144c72f1a21))) (q (q (w 0xa22090cd7b1b02 0xbb454e428f8c6e 0xa3c56942918c36 0x311c458428f8c6e) (w 0x12b425787270e5a 0xe641ea4ad3893e 0x281c45e8ad31af7 0x22c45f48c5695a7)) (q (w 0x317445e86eb0e5a 0x1a644f787050dfe 0x2b4c16482cb059a 0x186c24f84a9095e) (w 0x2b4c6be886e95a7 0x1954147888115a7 0x119c2578121108a 0x48631b8471095a))))))))) (q (q (q (q (q (q (q (q (w 0x32ea147c6150955 0xd6419044ab8dbe 0xe6439388bc8643 0x86463a4c5793de) (w 0xa241484c758c36 0x12bc56942898c6e 0xa244408637095a 0x211423884670caa)) (q (w 0x9441258a9c8513 0x22e411d886e84a3 0x2a7616689448523 0x21bc569c0bb0675) (w 0x7dc0ff8b030e8e 0x14f418a83170f62 0x1c1465186a70dd6 0x12bc39688b10dfe))) (q (q (w 0x18dc688849f095a 0x89c144864f116a 0x34461ac8bda9977 0xdfc1bb86f5079e) (w 0xe241808091011e 0xc041088bbc8123 0x51c4cb8090879f 0xf3c24d80090052)) (q (w 0x23c04383890532 0x1a0c171821108de 0x1b2c36782908053 0x216a148ccbb0123) (w 0xa2409082910052 0x9461288bda8053 0x12b44378c57130d 0x2462578091044e)))) (q (q (q (w 0x1b9437384ab1179 0x94442d80910dfe 0xa614486370052 0x22f2048c1f113ed) (w 0x12b425786e71606 0xa4631b8d7e84a3 0x2ec2ff890d1565 0x10140fb88f90e7a)) (q (w 0xde21e7c535004e 0x804180822914f2 0x1eac3bc83cf10b6 0x1c1401384850e72) (w 0x1b9437586e90b92 0x127c4fb86ff0d4e 0x1b2c2d5827f0c6e 0x22d414788b90c0a))) (q (q (w 0x806148886f0c9e 0x20b41e7cc850f55 0x1724382838d090a 0x7fc37586e911f2) (w 0x216c4fb86ff03ee 0x11bc23884670712 0x80430285ab093e 0xa3c45c829110de)) (q (w 0x22d409086370052 0x1952014c2890c9e 0x1b34456412184fe 0xa2628388ac8403) (w 0x3292147c4f10be1 0x19044fb42918602 0x13c61088a6a8957 0x1abc0fb80c11125))))) (q (q (q (q (w 0x328c37f8b1d062a 0x127c6508d271a0a 0x1ce629b85ab0d96 0x29ac4b982170f6d) (w 0xe443dbc3631276 0x1504416873910b6 0x11bc2388467152a 0x21124cbc6e71102)) (q (w 0x1ede3db838f133e 0x127c6828b1d062d 0x29e61098d6094d7 0x1edc42d8d2714d5) (w 0x1b9c2d58881132e 0x1cbc39988bd1162 0x22d445c889f0d2e 0x186c30a861f05da))) (q (q (w 0xa425484af1102 0xb8c42247b78c06 0x186c45a4997933e 0x1cd434b89971567) (w 0xa425484af0e0e 0x265e2bc87b707a2 0x2ef625684af1605 0x1bac4a28c831869)) (q (w 0x1c143808d0b0c7e 0x2fa465185ab093e 0x160c212856a97b7 0x197c0d580a30bda) (w 0x320c3e187d50e92 0x14f461a87b10f5e 0x328c5f48bdb0a6e 0x2ef443785ab093e)))) (q (q (q (w 0x22e444f8b350d96 0x186c30a861f116a 0x2cd645e85790c06 0x15fc5dec1ab0e91) (w 0x17c469884f30fba 0x278c35186a50676 0x2cd25edc49f0e02 0x35ea4cbc7b7132e)) (q (w 0x1cb434b87270592 0xa425484ad095e 0xf6c0c685a2966b 0x12a425682c90d1a) (w 0x227c5fd88b898af 0x18e445a86190c1a 0x321630186250c46 0x267442282110649))) (q (q (w 0xbfc30d8359116a 0x27c4a2499d84a2 0xaac244851b16ea 0x27bc54a83d70c46) (w 0xe7c50387110e1e 0x127c59a88bd0dce 0x87e10f8a64994b 0x8044ce8ca510dd)) (q (w 0x265e3db89971162 0x267659a8a951179 0x17fc0ee80bb1125 0x32ee011849f130e) (w 0x13e4212861f113d 0x22b45958bdb0666 0xe6c39586dd1172 0x21bc5f48cbb0732)))))) (q (q (q (q (q (w 0x1ba412888bd062a 0x278c37286a50dd6 0x2a3c3828701152a 0x267445884ad095e) (w 0x1a74380499d8c06 0x1ce4535499d933a 0x22e444f85ab1a4e 0x186c30a861f116a)) (q (w 0x265c42d88b1133a 0x240a39cc7b70c06 0x2e45ef80d90732 0xa6c1518069112e) (w 0xe343b28c350592 0x1eac43781f10046 0x1ba41288315062e 0x20b439c86a70dca))) (q (q (w 0x22c429b853d0a82 0x23c043847108ce 0xa43fb849f08de 0x265c42d827f133a) (w 0x7dc47a42518f6e 0x32143d687a701a2 0x1ce6244849f115a 0x1c3c38683a30acd)) (q (w 0x159e3d58623190a 0x1ce418a8b1d0f8a 0x1ce624486e7093e 0x17c445ac4251159) (w 0x19742e6822d0816 0x1f5c3cc87810c8a 0x2c7453d80050f9e 0xc5435582f705f2)))) (q (q (q (w 0x2e43a387d09173 0x77c2e188970c8a 0xa6c15186af00d2 0xe3445c81f10626) (w 0x146c4168d5b0e1a 0x1ce4231851d187a 0x23c043847108ce 0x180c01487f708de)) (q (w 0x14d462b857904fe 0x27bc24486e7194a 0x1cf2043cb35117a 0x159a047cb1d18aa) (w 0x159e3e286e7093e 0x187c2f888b5113d 0x356c386865d045a 0x1e042b384630a36))) (q (q (w 0xbe458e80050fae 0x21c18b86ab05ee 0x1b9c65285790c06 0x2cd445e89ef0912) (w 0x45c00f831c800b 0x204c144808781aa 0x355a2b3c18d0386 0x1094657865d034a)) (q (w 0x143c27a8813113e 0x159c2cf8af90a22 0x356c38683a3115a 0x30f428d882d14fe) (w 0x12b423384630a3a 0x127c23784710952 0x119e37382010a6a 0x22b2237c1ff1565))))) (q (q (q (q (w 0xc7406b87ad190a 0x1224002846708de 0x80459a88bd13de 0x9fc4ce82510af2) (w 0x1edc4cb885b093e 0x211464a8ab2800b 0x164cb885b000a 0x2512128c2cd1865)) (q (w 0xd6c19144678146 0x2c0c39a446f85fe 0x11c625684af05da 0x1a522b3c0f706a1) (w 0xa425484af05c6 0x127c6234739800a 0x1ede42288b10592 0x22023e8c90b1529))) (q (q (w 0x1ce43db87f785da 0x1a4434a847110de 0x12bc2548029000a 0xbfc1ad832488e3) (w 0x14d40c6859e8f6f 0x12a42568a9507b6 0x22f444082c9095b 0x11c4399872d0a22)) (q (w 0xa400286910d2a 0x1972238c4af0952 0x227c38684f5084a 0x118c28e851b115a) (w 0x1f742bc85450a1e 0xe8432187490f82 0x6940c983d513de 0x12b454a83db0336)))) (q (q (q (w 0x1b9c39c88450512 0x8043968881117a 0x1a54164849f0e66 0x12a401480050d22) (w 0x8062388813095e 0x204c3fb82c9170d 0x1434a82011162 0x11c425784a90052)) (q (w 0xa606f84fa800b 0x792100c51b0e01 0x135c20042898b5a 0x127e107822308e3) (w 0xfc2254cd5d0639 0xd2a256c35f0382 0x150c38244af93e6 0x1ce603481608b5b))) (q (q (w 0x23ea3e0c1dd0675 0x109427a47f783ba 0x211604c843c9027 0x1d1a42dc05b04b9) (w 0x26f2437c0cf01aa 0xc1c1a848818a4a 0x160a456c0df113f 0x350a458c57f08fe)) (q (w 0x99245ac5b90dee 0x13a245cc0af016a 0x22f61098261005a 0x289a47dc1f71125) (w 0x107427449979306 0x1bc24c8162933b 0x239e00288e68933 0x223a049c0050125))))))) (q (q (q (q (q (q (w 0x144c2488f800a 0x21ee002887a930b 0x24224d7c005135d 0x144934909800a) (w 0x25de0028976924f 0x2bca4bec00512f9 0x144da4a6b800a 0x2236002888c936b)) (q (w 0x26ea16ec00505b9 0x144e749bb800a 0x2a860028aa0939f 0x2a9a058c0050161) (w 0x1400b4aa7800a 0xb5600282d4802f 0x292a559c0051681 0x1459f4a4b800a))) (q (q (w 0x2b6e0028ada95e7 0x52294c0050a51 0x140064015800a 0x280e0028a02801b) (w 0x330a57cc00518dd 0x1466e4b2b800a 0x2cfe0028cb8966b 0xd4a0c0c0050301)) (q (w 0x146654353800a 0xa5e00282969683 0xcf25edc0051add 0x146bc433d800a) (w 0x160028bf89867 0x241e10a85b3120d 0x2fe635f84dd0bb9 0x20d2623c41f0fbd)))) (q (q (q (w 0x13a262ac82f0dae 0x199c2fc4c578a6a 0x32161cc834a98df 0xaa46134ca5844e) (w 0x32ee1cc83d69973 0xd2a661c1710229 0x2b22665c0390076 0x19ac0494ac991ce)) (q (w 0x34c618386c499bb 0x34c26a1c0170f71 0x184c5394d318dea 0x358606f81149abb) (w 0x26724e1c3071385 0x194c2ef4d6f8aa6 0x34c40f4d798836 0x35f600687e09af7))) (q (q (w 0xff26bfc015002e 0x11e46c0c015002e 0x15f26c2c41f0836 0x325c41a4d878972) (w 0x3400b80189b13 0x5c3f14d8b802a 0x32a26c6c00d002a 0x1be46c24ca98616)) (q (w 0x1b2436688c49b1f 0x5ec05381d89b23 0x176a6c9c15d02c2 0x365e3798d959b0a) (w 0x2fd26ccc2370125 0xd526cdc23b1952 0x10d26cec3c5060e 0x4f46c54d9f890a))))) (q (q (q (q (w 0x283c6cd86c49b43 0x139a6d1c6110b66 0x36326d2c4e30882 0x1afc6d2854b0aa6) (w 0x31cc2fd85f9085a 0x325c41786150cce 0x1b1c56288bf0476 0x10e26d3c6cd1b22)) (q (w 0x1bc45904da9807e 0x1b2c6d388c29b57 0x338c6544da78d9a 0x36b6360823b0bfa) (w 0x230a6d7c60b1941 0x34726d8c6cb0d9a 0x6061ae81810076 0x319c47689e70125))) (q (q (w 0x17e435c872d0986 0x199c30b86c719fe 0x36d633385fa9b67 0x36cc2168db78c2a) (w 0x369e6c8823b1b4e 0x21a630088690bf1 0x369e6d88da71589 0x21ea6d9c04b0069)) (q (w 0x188c5d74db994fa 0x36ee0268128975f 0x48a6dec611141d 0xd2c1a88dad0162) (w 0x36fe02683610476 0x4b26e0c5750e55 0x155c39340498092 0x37161cc8dc38cae)))) (q (q (q (w 0xd26e3cb211b09 0x26b26e4c21b00be 0x2a844da49ad8466 0x8f42fe4dcb99da) (w 0x1bd41c68db89b9b 0x373e3798d849b73 0x2d634880b50d25 0x24c360867110d1)) (q (w 0x19c611d83611b96 0x36126e8ca0311c5 0x14ac6a04dd38a96 0x5400b87d88a57) (w 0x6fc0494dd5801a 0x376600a880c9baf 0x24a631c61518c5 0x17726edc1cb0372))) (q (q (w 0x2f7a6eec41f0442 0xd4c1324ddf8dea 0x1bc45654de18476 0x378e2638abe9597) (w 0x37961b0823b0695 0x36fc5fa8ca906a1 0x10d26dfc3610476 0x101434a8de78962)) (q (w 0x3400b8dd89bd3 0x37ae03288229bb3 0x33d64118cf500c9 0x366e3608dbd1b35) (w 0x3e433880531ba1 0x36443638de51996 0x369c366881506c2 0x112338cd91078a)))))) (q (q (q (q (q (w 0x2b126c8c4390e2a 0x2192338cdb10ce2 0x373259cc6711672 0x85c2484da78b76) (w 0xf041aa4db1864a 0x276a11fc6e1047e 0x35024edc30701ee 0x1ea43864dbd89aa)) (q (w 0x4746e84dcd9ab6 0x1b846554ded830e 0x37be3118dcc9957 0x37c64f785370a7a) (w 0xc526f9c60b0b95 0x128c5b244a98952 0x3bc061831696cb 0xe8c5f340c3982e))) (q (q (w 0x1e8e3d1878097cf 0x1d1260bc2f918fd 0x31a63fc18f033e 0x68468440c78262) (w 0x6865ac88248263 0xc541ea82f31475 0x269413281f10592 0x8ec37080590c2e)) (q (w 0x33b46f64a3b86c2 0x8ec1b08307113e 0x1b044344ded8dc2 0x1c341cc8657069a) (w 0x157411d86e1138e 0x37de05d87609beb 0x346e1eb83991a35 0x37d435288ad09ed)))) (q (q (q (w 0x220c2ae823b0dc2 0x37d6373870e915b 0x21226fcc2ff1999 0x28240914dfb933e) (w 0x2fde3748bf69bfb 0xf6a6ffc2c510d1 0x10944144e01859a 0x562702c8351c07)) (q (w 0x1ac443d4e078366 0x382e15885f29c13 0x15f45ba80a10359 0xa8a706cd5b0afe) (w 0x38463278e0f94d6 0xd2a709c57b07ad 0x375a6cccccb1b32 0x6fc0914dd78366))) (q (q (w 0x100444c4e1580a6 0x385e21284389133 0x1ee43f184251861 0x14c04983c31302) (w 0xd844e08037009a 0x24e270cc3611bfa 0x24e644c87df0a6a 0x2a0409888b1183d)) (q (w 0x329c32c865b1862 0x217421286090346 0x307e42c88571042 0x14e438686590f61) (w 0x2dec4178c0d0e92 0x3bc62945399162 0x2dc43da876d0972 0xe8c1d085390e92))))) (q (q (q (q (w 0x2542c188b107ae 0x2b040c6809316f6 0x40c00780b915e6 0x14fc52a4e1b8656) (w 0xc5c5b380d70b0a 0x89c2f786ab0b5e 0xe641d0870b0696 0x18240d18c1707ae)) (q (w 0x230c42e88a1105e 0x156c252836109fa 0xe8429c453f8aba 0x68c0988be707ae) (w 0x119a29cc8a1105e 0x19641ed85831162 0x1c3466b81a30746 0x133c2518e050e22))) (q (q (w 0x14e427b84fb0d4a 0x35c52e82ce8a73 0x1fc18b83150f16 0x4c435683a116e2) (w 0xf6c27b8be707ae 0x230c41a81a3182e 0x14e443188b7114e 0x13423a81ea8a73)) (q (w 0x1ac40918381071a 0xd3c0d981371392 0x2604665834b1b32 0x11d618383611c2a) (w 0x2dc24e4c9db1ad6 0x2dec2c183db0146 0x24e40268123031a 0x38641cc89811996)))) (q (q (q (w 0x2f9c061876d06c2 0xcac0818c1f1c36 0x20d2061c3611382 0x272429c80c316b2) (w 0xe644ed84748187 0x14fc54a857b07ae 0x14fe6f684fd0186 0x19644a281ab1a11)) (q (w 0x335c5f3853d0a6e 0x22843738a9519fa 0x1d9466349c99156 0x196461d8315062e) (w 0x1a9426884a30e1a 0x272427b84fb0d5a 0x2a546f88cfc9393 0x21724e4c9c90dce))) (q (q (w 0x2724431885718a6 0x317a4e4c5390292 0x129403f8b610f16 0x38244234b678ac2) (w 0x2d9c04a82cd136a 0xf6c1eb8cd70732 0x2d64244857b105e 0x230c37386ff152a)) (q (w 0xe418389c90aba 0x40c289853f01be 0x24a29fcded09fa 0x27044ed84750786) (w 0x24a23ac3611c2a 0x13470a81230366 0x1c4465285f096cf 0x307e27a86a50d52)))))))) (q (q (q (q (q (q (q (w 0x144c43e8609084a 0x22241b084fd1106 0x21f262fc53f1bda 0x37c441851318a6) (w 0x37b444484fd18be 0x15744414c5f8a7e 0xae229fc53f18be 0x139c210846d162e)) (q (w 0x75c059857f0a6a 0x1ad45798ac1031a 0xd2c1a789390492 0x1cd453f83991996) (w 0x37b46fc8217040e 0xd8417f83250432 0x233262fc4fd0a7e 0x331e4268ca5933e))) (q (q (w 0x14d43b480db029d 0x102431d84e70f62 0x25743038405080e 0x135c4aa81a3025e) (w 0x1f8c460882f0172 0x156c2ae88a1108e 0x37e46638c5f094a 0x81c10882170432)) (q (w 0x37b4081832503e2 0x14fc17f831106c2 0x29fc1cc8d9881b7 0x144c06d412f8366) (w 0x37e42ae893881b7 0xc9410382170fc6 0x24e617f836109fa 0x317e10382170fc5)))) (q (q (q (w 0x36c01c80f71271 0x321438840db8a7e 0x13d45b186a5044e 0x10941928219110e) (w 0xbfc1b084fd10fa 0x220c2ae85131106 0x36c6f688890a7e 0x81c10b88269273)) (q (w 0x24e407b8325190b 0xd8429f82ff01b6 0x14fe3fd847481b7 0x24e639d877d0459) (w 0x1aac17b8cd70be2 0xc7418a80d70d4e 0xf0c4c04cc7982e 0x1c2c60c834a9a13))) (q (q (w 0x7745a74c198732 0x9c52a85f11906 0xfc21d843908fa 0xf540c6819f0246) (w 0x15946638c1907ae 0x20c460b8c1f0ac6 0x228c30484250a7e 0x13f445783610656)) (q (w 0x35ae4648513117e 0x280c6f8c91104b9 0x1ab435485f1044e 0x228c304842509f2) (w 0x22fc42f84fd0ff6 0x27c16581ae9bf3 0x37e2704c3d707aa 0x37c07c811d0a26))))) (q (q (q (q (w 0x23241b0885f1ad6 0x35ae06d88851bda 0x21246fcc99f118d 0xc941088e198432) (w 0x6270dc2ff06c2 0x35aa70ec207042e 0x97206dc0db1c36 0x84c5c84d6b846e)) (q (w 0x814535825c9c37 0x38860ee85f09c3f 0x388e26880bb09f1 0x27d223ac80108e9) (w 0x13d427c80d70abe 0x1aac35485b1062e 0xe641a582270be2 0x20dc0d18c1707ae))) (q (q (w 0xd84195810308ea 0x97223ac4250c12 0x244440089f59406 0x1ab435485f1044e) (w 0x37c07c811d09f2 0x22a4212860906c2 0x11d427e88d10a26 0x234427e85131152)) (q (w 0x222c4658ded118a 0x1f5432f4e2581b6 0x101c31d87af1c4f 0x17b42e689f7055e) (w 0x233c2d58a81149a 0x7c41088219109e 0x22a43048425064a 0x231446588bb09fa)))) (q (q (q (w 0x389443282ff0a26 0x36c6f688d106c2 0x18ee258858481b7 0x32c23e8c6b50fa1) (w 0x18bc6c64ded882e 0x38a620b80349c4b 0xf6c715c0a30b05 0x2f9c32c89450356)) (q (w 0x14f429b8cd719fa 0x1b9c2ae84ff152a 0x38be2438c8e9c5b 0x20ba718c6191a75) (w 0x38d627f8e3396b2 0x38de20a86190899 0x3732703c1371c0d 0x38e6373883d18ba))) (q (q (w 0x115271dc17109ed 0x133427a4e3d898e 0x307e0148c1e9c7f 0x227a720c0f70251) (w 0x25f2721c0390076 0x2f3c07b812b0166 0x115422984191316 0x1641b0861d135a)) (q (w 0x391e4dc898a9c8b 0x4a271ec61f1c79 0x18742294e49806e 0x393602c8e4b882a) (w 0x187c501804f1c8d 0x16ec6ff4e4780b2 0x18444c189a49bff 0x307a727c23b0dc2)))))) (q (q (q (q (q (w 0x4ba60fc609084a 0x21f402c812b037e 0xd842ae84ff183e 0x1b0c5e784e4825f) (w 0x49c70a804d12fa 0x24a4bec3610252 0x4b40df8e519a2a 0x394e4be80f906c2)) (q (w 0x3e472980531ca1 0xd8406d8e4312fa 0x4a2721c0db0fa2 0x2545234e5186c2) (w 0x6340eb85831162 0x13ec21884a3025a 0x394406f80f90a72 0x29fc1d083a306c2))) (q (q (w 0x272229cce330aba 0x14e402c80c301be 0x38d40818e330aba 0x21a2061c0db1c86) (w 0x15ec4de8cfd0cae 0x1b8454a8d1b0a6a 0x36c06183610476 0x3e4723887c8187)) (q (w 0x13fc0978c1f01ee 0x36c21788830aba 0x68444487ef06c2 0x220c27f88ac825f) (w 0x30e1b080c3025e 0x3064097ca090255 0x1c2c5f283d68a73 0x182429c80df180e)))) (q (q (q (w 0x316229ccc1f084a 0x29542f685f10cb2 0x10e421d847d004e 0x331c2b18539007e) (w 0xcac3048425183e 0x164728447d982e 0x10946d48538915b 0x391c45145398c12)) (q (w 0x3dc07c84050a72 0x14fc45f842f09d2 0x14d446487fb06c2 0x11f445f4539952a) (w 0x11f646488af1146 0x3dc07c842f1c8d 0x14e4418847d115a 0x22143fd836101b6))) (q (q (w 0x39046448e4688fb 0x10bc46b853980b2 0x36c23e87fb06c2 0x6223ec0c310be) (w 0x1b8465583510616 0x24c6ff8a328a7f 0x14fc07b80f90032 0x1fec1b0804d00a6)) (q (w 0x346a29fc23b0dc2 0x1b84442836117ca 0x30c23e853f0476 0xff427240c381b6) (w 0x34bc01c820719e2 0x124223ec129064a 0xc94103821908e2 0x11c602c804d006e))))) (q (q (q (q (w 0xd842388e4108f9 0x36c061853f85fe 0x8861108b908187 0x138a3fdc6e50e01) (w 0xbe43b048ad8a4a 0x9471749c985ee 0x1d82523c2f705f2 0x17c40118b9183ba)) (q (w 0x1aa42688317062a 0x11d406f84f90d5a 0x2f960818609084a 0x10bc5f285391151) (w 0x200446888c5165a 0x14fc43288cb06c2 0x20046e845398292 0x27343e94be586c2))) (q (q (w 0x32544278be5009a 0x28ec2168bf5119e 0x8ec4be80f701f2 0x219440085390dc2) (w 0x30c44580db0a7e 0x77439e8c868a73 0xc542f8853501ae 0x1ab435484e3062e)) (q (w 0x11d406f84f9099a 0xf5c2128c171486 0x21940d186090a12 0x234445488c50a7e) (w 0x2cc30f845488eb 0xd840968c8903ae 0x232c23a842f00b2 0x222c06d8539106e)))) (q (q (q (w 0x1346f844758186 0xd3407b87d305e6 0xf5c1cc8de51466 0x1b8411d83db0592) (w 0x14e441b81a308ea 0x21941b0888b1196 0x30e06180db0a7e 0x36e248803309c9)) (q (w 0x11d635787090bdd 0x14e632b82270bf5 0x10824bec09f1c55 0x36142734a3b8062) (w 0x2ef60cb8bbc97cb 0x5260cc21d064d 0x316618781391a5a 0x51a663c3011999))) (q (q (w 0x384c5e34d1b8306 0x34b6373839f152a 0x1ea43ee84b50e91 0x346c1bf44b58cba) (w 0x9cc0064d1b86f2 0x135c20083791ade 0xe3436186bb09aa 0xc3c4134da9852e)) (q (w 0x173e20285ce9be3 0x37fe58e81f30629 0x384e1038217107d 0x34826aac2d31aa9) (w 0x7e43b04e2b842a 0x84c1304e3583e6 0x390e05185849c83 0x2922723c1ab07b2))))))) (q (q (q (q (q (q (w 0x259c1514a498c0a 0x172728c0690426 0x54406b84830506 0x1dcc3a98133029e) (w 0x28c254875b0eaa 0x12a202ec585190e 0x53e3ab87451902 0xa0e19282191b61)) (q (w 0x120e1b3847108f9 0x11c423e84d70505 0x2f0c6f789ee88fb 0x1574716853d0a6e) (w 0x21b443886e7152a 0x2eaa3a9c0c31a5a 0x109427d84f50666 0x182c4f647738c12))) (q (q (w 0x10040268e1a9757 0x2f7a640c4d709b6 0x16cc41385f70d62 0x160a696c41f0c22) (w 0x2eac25a8945108a 0x101469688870c16 0x2116444865710fe 0xa5c1c68c8109ce)) (q (w 0xe641d387731c72 0x356c29a853d0a6e 0x15747068d7319fa 0x220c43e842d104a) (w 0x40c27e851316b2 0x320637387ef10fe 0x2112696c90f1079 0x222471c89cd071a)))) (q (q (q (w 0x209443e842d0ee6 0x15746ad8bc316b2 0x35cc1d383990dce 0x2f7c1fe477389fe) (w 0x221c6968297071a 0x13a43b98415082e 0x14d429e853716a2 0x20946b98e0d0732)) (q (w 0x220c2ae84ff16b2 0x1fbc43f81031902 0x219c42986e705ea 0x6823b9c0c30ea6) (w 0x1d4c3b98367198e 0x1d4e36083248343 0xaac24486231769 0x281c1eb89ef013e))) (q (q (w 0x15942b1839f152a 0x21cc1cf8a7f0e1e 0x68444288bf0dce 0xa9c3fb41a18186) (w 0xf541eb8987013e 0x1cec12887568ee7 0x127c272425183e6 0xca224fc4151422)) (q (w 0xd9c3fbc93b199e 0xf4c7218756908b 0x261e3d78c350736 0x2ed614286431869) (w 0x8c2ff80bb0ee5 0x13420f82208ee7 0x88614b8bdf0fa6 0x68c60b805d07b5))))) (q (q (q (q (w 0xe6c1108c81906e 0x2ed442787730732 0x1c1437286e90dd6 0x2a3c5f48a530e02) (w 0x2a7461a4d2d9176 0x2f926d8cbe918ba 0x2f9635d86f90dee 0xe6c6d8884f0442)) (q (w 0x2fa452987730732 0x150429e8537106e 0x2cb418b8d2d0a6a 0x88617a88cb1176) (w 0x1dcc375863f130d 0x294c38087051946 0x261e17a831717d2 0x261a696c0b90fa5))) (q (q (w 0x233c46588bb165a 0x187c45449878442 0x13e4026842504c2 0x15ac113822f0fa6) (w 0x2ec4be833b052e 0x1df43e180b90182 0x1d841cd82c918b6 0x1dcc4278c350f5e)) (q (w 0x328c0f881ff03ee 0xc5c5f48a53121e 0x20dc17a88bb0206 0x150429e8537165a) (w 0x232c11088cf130e 0x213c1c68c808443 0x1ba4375839b176a 0x294c38087050ee6)))) (q (q (q (w 0xbd445d831717d2 0x261e11088cb165a 0xe6c6d8838d109d 0xc5c5f48a530ee6) (w 0x14dc41b82f51176 0x8844c385410a7a 0x222c06188791196 0xb2c6d842218342)) (q (w 0x213c3218987986a 0x1c1437486eb043e 0x2cb646588bb0e02 0x190442783891089) (w 0x21e459688cf0e0a 0x222c11088650186 0xe2c42240c38342 0x21940618541106e))) (q (q (w 0x30e0d088cb0442 0x686377855b0e21 0x88604d801f184d 0x211639d874d008d) (w 0x982596c5b50bb1 0x2d225dac227007e 0x1aba174c87b05d2 0x452640cb1d09a6)) (q (w 0x317454e4def98ca 0x383632b8694953b 0x361a70dc2ad0bdd 0x1ed63a48b610f6a) (w 0x1be409e8b1f06f5 0x361e15f867296c3 0x10dc21e86090855 0xbfc1ac83228857)))))) (q (q (q (q (q (w 0x27d60c389f49c5b 0x1a6a71cc6390df9 0x18a43d44e538c9e 0x1aec26c8c588c53) (w 0x364c68380cb00de 0x6943ab44d98272 0x39565b583d69b27 0x1f2254ec2cb1539)) (q (w 0x395e1088207042e 0x291272cc3891009 0x7340964a458dc2 0x396e66589b500a6) (w 0xde272ec2170fbd 0x8446224e5f872e 0x257e30f895e988b 0x3072730c63713ed))) (q (q (w 0x32d404942b5856a 0x32a65ac61f1406 0x97a09ac0fb026a 0x187c5018cb5046e) (w 0x39960b387729cc7 0x316662c86f70029 0x2f7a2a8c5490aa2 0x15440ae4e678df2)) (q (w 0x64c5ca45518272 0x39a60b581ae972b 0x350a735c21d14c9 0x364a6a1c015001a) (w 0x15246a04d938326 0x396672c88069a83 0x239a622c3671889 0x39945294e6d9aaa)))) (q (q (q (w 0x39965ee83d711f2 0xc5a737cbcd0671 0x14c12e4e7185f2 0x28ee24a8a3a9ce7) (w 0x13c26b8c3031ae1 0x1b846d344f1871e 0x2b2e36e8aca9b4f 0x36724e1c6df1385)) (q (w 0xc1c11f4d9d8dbe 0x17fe33885fe847f 0x34da518c5b71461 0xe440324d378396) (w 0x1ce61ca873880cb 0x241a698c6df1a61 0x1adc6cd49078c1a 0x39d61b38d2e9b37))) (q (q (w 0x293262cc38d18b1 0x15c71e4e778dae 0x30062898c009c7b 0x298209ac30b0269) (w 0x12c6e44a618ce2 0x36b635b8dac9b93 0x11c26e5c3611b95 0x4470f447186ce)) (q (w 0x2d9e0038b669c3f 0x34ca2a8c38d0aa1 0x33b46194d33852e 0x18463088dbe9867) (w 0x11f26d1c6e11b45 0xd746f0447d86ce 0x27d667689f49b7f 0x12d2676c3611cb5))))) (q (q (q (q (w 0x20c05b44b5894e 0x1ed65cd87b4816f 0x372a02ec2a900b9 0xc1c6194dcb8dbe) (w 0x184637086109867 0x2da6dfc6e11b7d 0x7e412840b788d6 0xf5404f8e6884a3)) (q (w 0x25cc72e4de187ae 0x1b8435c88689cb7 0x27ac19c48698476 0xce20b6c16f02da) (w 0x5be0b38b750d4e 0x2df6006801716f9 0x2f5636a8bd5149d 0x16fa734c21114c9))) (q (q (w 0x1f822dfc63303da 0xd645224e798272 0x1b8411d83549cf7 0x39fe31f85c89cfb) (w 0x3a0630486051149 0x1242741c2230649 0x1c02742c059009a 0x152c62c4e878a86)) (q (w 0x136626c8e898aa6 0xe345708d531bb1 0x13546c24e8b860e 0x31ea746c4e309d2) (w 0x1f9a63dc315080a 0x36142704e8f8612 0x3a4635d86f70df2 0xff2749c1f311e9)))) (q (q (q (w 0x107c2744e958066 0x3a6630e8bca9d2f 0x28ec21084930539 0x35662da8d589d37) (w 0x3a45ea85390669 0x3a7626784f48a73 0x133c27b4e9f8a36 0x3a8e35a84e29d43)) (q (w 0x24f2625cc4b149d 0x2b44386493d9b52 0x30f417c88929d4b 0x7ec18b89ef1946) (w 0x312a753c1f703fe 0x16bc2f64c4b81d2 0x1be43624ea98c46 0x3ab632685d69d57))) (q (q (w 0x333618383591999 0x167a590c6f71641 0x18f43d84eaf8992 0x12243d64eb18c86) (w 0x27bc54a8c5d1d67 0x3ade29b8eb09d6b 0x247a75cc55309cd 0x146c5d7491f8602)) (q (w 0x2ebe4f78a950912 0x1d1e0f987471d61 0x10ea75dc1f10639 0xe2440f4ebd8086) (w 0xe3441c4ebf8716 0x1f82760cebf1042 0x3b0e426829718b2 0x2f2a762c55d1619)))))))))) (q (q (q (q (q (w 0x24d2763c61d0432 0x8a452845018a02 0x24d619b83390456 0x2a5c3d78b791b99) (w 0x2de602c89a694a3 0x3b2600780071019 0x2de2765c61f0d31 0x1cf25bcc3670c3e)) (q (w 0x7e418e4dff9bfe 0x1a410e8e0e9d9b 0x1bc62c4e0f800e 0x26c4754ecf9a0e) (w 0x3b4e11881ee9da3 0x3b565b88b951c01 0xb3a54bc6e7152d 0x3b4408b4cc99992))) (q (q (w 0x35466a883da9da3 0x1c12134c2690511 0x78c19d42898c7e 0x190c38241e38d3e) (w 0x3b5e31881ea8d3f 0x1aba76cca8b0e45 0x2f342b481e30dd6 0x1d143ab87c70e7a)) (q (w 0x9d404941e38eb6 0x14bc4a34edb8022 0x3b760d48b7a928f 0x317454e8ba11289) (w 0x1c8c2b88cdc9743 0x251276fc72d0e4a 0x5a45c04ee19156 0x3b8e0ba8e3a9703)))) (q (q (q (w 0x15d2772c6670e55 0x2df2773c1850a5e 0xc9a774c479002a 0x37c73e4eeb8422) (w 0x3bbe39688729ddb 0xc8617f82110641 0x15a2778c3c50699 0x21ec4264ef38f8e)) (q (w 0x112c34d4ef58ffe 0x3be602b84509def 0x168a77dc6db1895 0x239e335867711ce) (w 0x21ca480c1c71201 0x2a8476f4efd91f2 0x131c51a4eff8dbe 0x24c4e78cbe9e03))) (q (q (w 0x3c0e15383d4997f 0x3c1602582130069 0x572783c0b705d1 0x3502784c161014e) (w 0x7c41744d418ada 0x31e60ff8c789e17 0x309a564c9e71591 0x294c0f98a5303f2)) (q (w 0x19040fd86069e1b 0xf1c13e837e8c0f 0x3c460f98a529e1f 0x3c4e375853d11e9) (w 0x3c5618b80cf1bfd 0x1a9c3d585370e01 0x3c5278bc3151856 0x1bac61d4f15963a))))) (q (q (q (q (w 0x152c6c54f198f56 0x10b45494f1b8aa6 0x365e35c8d969e3b 0x97a78fc6b509cd) (w 0x381427d4f218412 0x36de11d8db69c0b 0x13ea756cd851d59 0x23e2791c0df0aae)) (q (w 0x107c02d4f2581a6 0x186c4d988fd0bbe 0x2b5a793c2150c9e 0x3ca630f8215082a) (w 0x130c287854f1591 0x1447144ac98c3e 0x3cae4de85d89c53 0x2cb2796c6bd0e55))) (q (q (w 0x374c2714b2d8c96 0x1a47144dd389ca 0x152c6a24e298426 0xe3418784d89a8b) (w 0x3cbe09e815c89b3 0x24340b188550125 0x1c20e85531e0a 0xe3410980691aaa)) (q (w 0x3816702882e9e63 0x1b041858a0f08e5 0xb3462d890288e7 0x2682799c1a907b6) (w 0x270c4f98bc904fa 0x3cde326869a9e6b 0x1b7c37a8ed91341 0x33c29b8e929db3)))) (q (q (q (w 0x22c42bf8f1701aa 0x28640d481751702 0xb34165890318ba 0x3a4e28581a907b6) (w 0x17ec32089f70ffd 0x2a2c1ff87d91132 0xde46ef8259048a 0x86410382170646)) (q (w 0x247c2a7838b03e2 0x13da12cc3010dea 0x3a4283875b1de6 0x78a779c82f1056) (w 0x13dc251801d019a 0x141c27c8111022a 0x3bcc2a18ee101d2 0x1c1435286eb158a))) (q (q (w 0x80427b41e38dfe 0x3a428386eb099e 0x3612100c82f1a32 0x356469085df195a) (w 0x30f45cb82190c36 0x18dc32086430402 0x2b142bc870703c6 0xf5c1cd839d18ba)) (w 0xf1c2591c02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1153027619828244614),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(20,5571448186699267104838),(36,7969822190145161535621),(39,1044945627757355141),(42,7416383839136856023180),(45,900803498022609028),(46,1081711380995362125482150440997936292927086610),(50,869294795788623926),(53,869298093920960666),(63,1824000733125787664),(67,396345906414428165),(71,1787984580960206852),(72,90716957892709),(73,95668115996806),(86,1044936279761125521),(88,105015240040582),(90,1153052362330144913),(91,41542594117089027226949866251921531013),(97,1144037463540572278),(99,5719862362221666539633259202117651),(109,1026939476390772901),(126,86871620378770),(127,100066162573463),(128,65288783480748355504717960),(140,55617081703874596701413527),(144,1067481769849749549),(151,65288783350142316036235326),(152,3579091737048036646929),(154,945856537733341331),(167,30528254876060956382961680),(182,4686004453566807531547),(183,4686004453566807547935),(192,135252883726493),(195,9076626847213796245663),(208,572022030372397118),(214,193137990638882247014594314256),(215,237708063293524588113074257936),(216,237708063957665923211175624720),(241,2854842510814570609289641862987401829361647641),(245,128654404575399),(256,25922339504605350367156589869515612176),(271,15369412781),(272,1582159185540033100762893500227593),(287,127005875363990),(288,1035927981531652258),(295,65288156192370655362474034),(296,1967586869847340681245629293510674),(300,77077322891049225732464685),(308,6044420535703748113821091779346467),(321,7969939305727786393778),(324,6778749005),(327,292185285143130405016711774231),(328,106115490029721),(331,11611168925),(346,4706088540011644650867130872430725),(348,77380624464303882124443856),(352,391847256133115929),(362,7121240444705097097350),(366,1148524019731112070),(368,828757450333233285),(372,75566571413370964899242118),(400,103366375415981),(410,34088551759894),(414,61964385010237664622903430),(421,855785096552431766),(425,74356059173768195860537478),(439,75868802836749425271144588),(443,104466222497946),(446,855787295038873754),(487,2150158270771006059681837131931652),(502,125908846796933),(510,887298196832829572),(511,109412279795844),(512,950348591616016516),(513,1022406185653944452),(521,125909249663177),(528,1026932878649892996),(531,179226167279687),(532,179227241021511),(533,98530701312902803938115592),(534,1638599),(535,1884359),(547,74357719596934553291792550),(562,1824016129241759820),(563,262470492148165809931658051614),(564,923326993851793540),(567,103366375415961),(568,972877037260972169),(569,70126147132823186829492358),(570,2576158204948905274243567503949862),(572,128657491853447),(574,972887482822967449),(577,972877037260972178),(583,1153052362061488304),(584,1026939476390772868),(588,61964385023750113577926813),(589,465518653890705178656339263620),(591,8523427205129226854534),(596,218256615178269),(597,56631627194404),(598,58337681405931214381228185),(599,7010591510957521068184),(602,274854729019146898384798203934),(604,1513254010118275088),(613,1008921229187940496),(617,1787978535861379090),(620,8265006131268627398803),(632,12953493677),(640,4685909894469454659609),(660,995399983871271059),(661,549711573879821033008232898694),(664,120960977502363),(668,574474000999981850562608422937),(671,118759538204825),(680,1013405034652868755),(691,74355727132375418844422291),(692,12913288357932669026334),(693,12913288357382577635358),(698,123160269373598),(699,139652943790238),(726,7248388125),(735,126459139874987),(743,887268507200036900),(765,1071984270166769830),(767,34088551882774),(771,463926291855745069),(776,8523427186984063516806),(788,4095636605957378244654),(797,941305654609117216),(814,1648378493627318318),(815,1648386740300103726),(824,974901),(825,1144045712696983726),(847,6174646317),(905,69826371108926),(906,3837319124235667931153),(915,1153061708313116862),(916,7674638256168789745804),(923,3689546993468761587716),(924,8117382639083049926789),(925,216056316706820),(926,218255339962372),(927,9408740302525538148403),(928,220454363217924),(929,1806001730732277836),(930,1783468336479453200),(931,269898132273085020104875458564),(932,1842015131635269648),(935,3252489),(936,3350793),(937,124806919266468),(938,1751943139087859728),(939,1765453937969971216),(940,1801489334743490578),(941,1805986334616305680),(942,3187055),(943,8707732492637753811089),(944,1254504710997364850692),(945,3219733),(946,3252501),(948,3350805),(950,3252503),(951,3350807),(952,3219739),(953,2393517471524357842078643035291669),(954,3350811),(955,36875964177441127523450905),(957,3219749),(959,3252519),(961,3350823),(962,3219755),(966,3350833),(969,23576414949483170154922000),(970,3350847),(971,89070240825423),(973,3252549),(976,3252551),(977,2679079),(979,32947139744651717431099436),(980,4095654622005155168302),(981,1783483732595425356),(982,32040076413534073967443996),(983,1769972933713313868),(984,1837526928123871308),(986,21103644608691702721597055422102224912),(987,100617461989529),(988,900808995714924616),(992,4353679326865233567766),(996,774708206148550700),(997,2875675),(1000,16577659007),(1001,1144003375592931454),(1004,1026909785281298532),(1007,729668911339962396),(1008,1035916984536039526),(1009,89070240825430),(1011,810737003167514676),(1016,126456052408487),(1019,1144017671794630782),(1021,2056284),(1030,729666712316706840),(1033,35667112131297494145056841),(1043,864780198695960640),(1046,1053962173263609884),(1055,819744202422255670),(1058,2656484278898184495108),(1066,1126003272882331807),(1069,495231632795855984555747049604),(1076,138004683088055),(1079,1842001386934575125),(1085,9224196290704877682822),(1088,124809536823512),(1094,1148524018590261382),(1095,77077581325616841105809542),(1096,8043699256026075586624),(1097,2211045117290069408411910976716804),(1098,108312365498509),(1099,52292351196454935610835076),(1100,990880988262350980),(1101,120958292639876),(1103,1107986675685179542),(1110,122610245107922),(1112,436900846807654432),(1114,15772475565),(1116,1044950024864448657),(1118,70125815077915212482134149),(1129,1031445275444134089),(1130,10201342041),(1131,15034024025),(1132,3579078226250094084125),(1133,3468384250457521315862),(1134,3579064714899979952159),(1135,3579060208551909056537),(1136,52594619603403980974112900),(1137,1040432681274704008),(1138,900819442350571592),(1139,5192928280196925664567703113015430),(1140,71333670806227931066753164),(1141,2877912777172151681040),(1142,1153052362061652113),(1143,11878801470),(1144,986377389238960260),(1145,1941626),(1146,32039854985043495507607556),(1147,680108419080183858),(1148,3691421716),(1149,18112881628078557489898244761689669636),(1150,9445795941157780619409),(1151,53330676531229),(1152,9445746397716004708497),(1153,53330676531225),(1154,1044936279761035409),(1155,15504023725),(1156,1013416030708703366),(1157,14497235037),(1158,14765555891),(1159,55528894382125),(1160,11073396786),(1161,7379566928120584175644),(1162,436900846807285789),(1163,8560230599291517042833),(1164,1810540),(1165,1941725),(1166,4058752127205888016406),(1167,12148048029),(1168,23576710020813959689478148),(1169,617041529609068566),(1170,1153027620230914201),(1171,1013405584475758726),(1172,8560118009298818605106),(1173,14765719699),(1174,13423018073),(1175,77379812776014148785176721),(1176,1004372544080232558),(1177,35737349365785),(1178,2393579372455331024838282736435204),(1179,1108016365720871078),(1180,1992455546986249207812),(1181,103366442524819),(1182,8302007715154026012806),(1183,1044961022195687588),(1184,14497235013),(1185,1107986125795123352),(1186,32039854985043496313012240),(1187,122606016749714),(1188,1153052362061512897),(1189,7416419880578258722952),(1190,128106527227976),(1191,1049449226176331828),(1192,1153052362330144961),(1193,8412440461270913384512),(1194,97866870866067),(1195,1153045214430568608),(1196,124809335472324),(1197,8707908163813305417929),(1198,56631627382820),(1199,1013428676904665224),(1200,101715093749812),(1201,1026920231916568620),(1202,15101288607),(1203,11878793260),(1204,1256553776073105426),(1205,15235481796),(1206,8302007716801951219848),(1207,14765744344),(1208,1148524020469481626),(1209,103366442524835),(1210,574473093789347045242760659076),(1211,106114751643782),(1212,1044941228704391304),(1213,106115154436246),(1214,436900846807425041),(1215,8818075149170713051174),(1216,855785096552407190),(1217,9076838541684244783250),(1218,106115691053190),(1219,262472608100391528860559532077),(1220,34088551882790),(1221,574469467638996418572978274436),(1222,9445881521099196866743),(1223,30240126828564),(1224,8560118002701748928556),(1225,1107986675685154966),(1226,1044961022799585444),(1227,74357461333487229607395474),(1228,135802438254746),(1229,7010609525906927206550),(1230,120960776249477),(1231,8523653165),(1232,140200014856346),(1233,128105184821300),(1234,8560329682331475583112),(1235,1044936280767832200),(1236,572022031244599351),(1237,1062977070912282820),(1238,8560320675683251806344),(1239,75564800503415292904472710),(1240,1148553157863170223),(1241,125906430828680),(1242,74355948493304302486552710),(1243,1107991623554752662),(1244,1044936280432205960),(1245,1148524020670529670),(1246,15235514584),(1247,6778748973),(1248,101167352111254),(1249,140200082071702),(1250,55617303037778584379998344),(1251,572024229395619902),(1252,1955584570788981940228),(1253,8302007697010741919880),(1254,15503564963),(1255,140200551514246),(1256,9408708773487305965718),(1257,125906430894258),(1258,1126003273217990829),(1259,33551602663467881345884206),(1260,1062977070777532579),(1261,100615851286675),(1262,1062977070778040521),(1263,14094467165),(1264,217710550695965),(1265,753715),(1266,1076487866639835272),(1267,1153061707910348975),(1268,553999935549767716),(1269,69825297104947),(1270,499958389490360388),(1271,1040492),(1272,77078097870493995576557746),(1273,10403119255),(1274,74355727132375418844512392),(1275,59380540940324),(1276,1076457628526428294),(1277,9445746397715736297617),(1278,9445881511203122495678),(1279,9408947490659057287351),(1280,129208187396292),(1281,11879563398),(1282,129757876101283),(1283,69823350890544),(1284,10805059646),(1285,8302025743848535761049),(1286,1108014716520554694),(1287,127558718603397),(1288,127008962584740),(1289,14765744324),(1290,1031445275444134093),(1291,1004400035360940166),(1292,38084041293692784118841360),(1293,106115221594276),(1294,1153027620230865041),(1295,995382389537726610),(1296,1126006022332670106),(1297,884835),(1298,59380608049188),(1299,8523427187535362965668),(1300,486445941139406884),(1301,8560320698774203957381),(1302,71334187369106840803901597),(1303,6161744002556537618502),(1304,125907840114851),(1305,1107989974287311011),(1306,1153051260939215024),(1307,129757876101284),(1308,17047535735),(1309,125357748953229),(1310,35738288889881),(1311,292180448849484069200078495783),(1312,1031430430157873330),(1313,53330676416541),(1314,1040435979876753586),(1315,4021714505178561273877),(1316,531485236082286662),(1317,869292046472691846),(1318,4353895527688249614374),(1319,391847256133091353),(1320,21103969179243074555277377280701726750),(1321,3691421732),(1322,31133492715770148257153028),(1323,59379802349604),(1324,9261121310098747441318),(1325,972885284001063076),(1326,14646953510047129419780),(1327,9076653868811560337545),(1328,30240126844950),(1329,1941596),(1330,12148121764),(1331,9445800448059164459184),(1332,29140413816857),(1333,97318390186118),(1334,8188076061),(1335,1008927276233425048),(1336,9408965504506401276067),(1337,1148545463832297670),(1338,5571448183400665071686),(1339,8560194574893215695001),(1340,8707709976289488380037),(1341,213857293451268),(1342,8117414164280441512081),(1343,69826907979838),(1344,4353868500592994476102),(1345,110513267982481),(1346,990895282853224595),(1347,145687572529156),(1348,846773498580066444),(1349,131403183644834),(1350,1144045712361414830),(1351,6174449684),(1352,1153027620231119008),(1353,140203236565190),(1354,1040476),(1355,8523792463),(1356,1008906378532003876),(1357,14831493156),(1358,27203708975713964217704478),(1359,35667112104275346289401878),(1360,1148522920622030982),(1361,633895425966095133300089233584),(1362,869298644145586204),(1363,869299743725060230),(1364,1076482915011870838),(1365,8227927965295285297234),(1366,1153052360249286801),(1367,129757741613220),(1368,1810559),(1369,100616925110425),(1370,14610312257018176045100),(1371,11073413173),(1372,9445602263833278415001),(1373,9445881512850846253229),(1374,9445602264933595480097),(1375,9445881510651823202480),(1376,10671562899),(1377,10335994003),(1378,1491063),(1379,38084041298201331548536848),(1380,9445881507352818196614),(1381,1153061708111863998),(1382,127558718357677),(1383,9408902454662783312048),(1384,38387305910397901178519568),(1385,4353679326865300561939),(1386,1126035709280878762),(1387,1044961020786090148),(1388,1153061708850094270),(1389,8043699254927570608275),(1390,1058450378654671021),(1391,1058450377983500445),(1392,1058450378319044765),(1393,1071986469458567338),(1394,972888032779960473),(1395,1810554),(1396,9445881484811621900447),(1397,972878685320454289),(1398,1004372544080232510),(1399,8707894650265644073112),(1400,1126004373065146531),(1401,100616052613267),(1402,8523710556),(1403,486445941139087396),(1404,869290396399935622),(1405,120409141117075),(1406,8781690615065086386346),(1407,1112518865702125732),(1408,4353823444802960932889),(1409,140203706269879),(1410,1157531217576067100),(1411,35666780062882019517325337),(1412,4353927054535982620710),(1413,9408708773487305949344),(1414,3579091736497542848537),(1415,172883715516359266454637735780497504747524),(1416,7674638256168252833925),(1417,140200350507178),(1418,923341289315139741),(1419,15906521293),(1420,120960373596301),(1421,7748555852247528218794),(1422,218256615301124),(1423,120408536825988),(1424,1108014716319056050),(1425,109961364119641),(1426,123158725328985),(1427,1144024266716463193),(1428,900819991233503286),(1429,633902376256382602410282164358),(1430,1058473471150235812),(1431,999920078253867162),(1432,15033630809),(1433,1008906382290395190),(1434,127558718038149),(1435,8301904132363603255456),(1436,17047126135),(1437,7121298999746791473305),(1438,869295345007591577),(1439,74356059178275094559613072),(1440,58337681387912967446831238),(1441,140202833830042),(1442,77077323026176458423263392),(1443,3286111874179291240596150509764612),(1444,8707655931444088512657),(1445,9408902454662380519569),(1446,9408852908468805566609),(1447,554626153516774707917492453380),(1448,16846127320),(1449,743153319124181090),(1450,12215083159),(1451,14757827656764711682078),(1452,8523620381),(1453,1053962173263740972),(1454,1053962173263904832),(1455,1053962173263806516),(1456,8080529691578614202500),(1457,4353895527687310065702),(1458,3763460089245669244944),(1459,6789185531782209126533),(1460,1053962173263822902),(1461,1008892082800304153),(1462,101167217917989),(1463,32039854998555396720361488),(1464,14610393306415957008400),(1465,1062976521022054601),(1466,572024230804463647),(1467,25993897523213369436422148),(1468,110513066713241),(1469,53332220174368),(1470,619044377214654560520776073350),(1471,106115490046133),(1472,396351403905458196),(1473,14462819353826146312208),(1474,100067638698036),(1475,53330676416537),(1476,8818295833249102749794),(1477,1148524020133961878),(1478,3579060193705750372372),(1479,35738288906265),(1480,11788391926418074075545604),(1481,1062975419295498403),(1482,14610172622886114959385),(1484,425883413369146834369548369936),(1485,53332488683599),(1486,4501537023824492797987),(1487,1157550457016320096),(1488,222852783929048793222167642137),(1489,8523735147),(1490,1071984270166646947),(1491,1071983718397567139),(1492,1153061708850094302),(1493,499958389288804420),(1494,38387748686308213397405766),(1495,572018182417276977),(1496,572022030103961662),(1497,4501537032622733451283),(1498,1044931881579372553),(1499,1153061708313116735),(1500,139653412601948),(1501,77380034168492421826535621),(1502,15089873544343584096289),(1503,69217681669002059599462444),(1504,9445602261634590810272),(1505,572024230268117079),(1506,9445602264932588716189),(1507,572024229194113079),(1508,140203504967863),(1509,1044961022128496804),(1510,216057726263300),(1511,887309743919513732),(1512,129203757678755),(1513,32039744327098153717481476),(1514,4685968438514153873433),(1515,123707071897753),(1516,38387305919409498479984711),(1517,1067479020399337635),(1518,571992890495377430),(1519,1126004373065015443),(1520,454892702778163205),(1521,8707854107422362206348),(1522,16846201052),(1523,69825498456095),(1524,53330676473887),(1525,619035913221158128988615590034),(1526,8449581664445704470662),(1527,115462211403929),(1528,125907034931381),(1529,14765719731),(1530,1108012517295702182),(1531,304566196213566813991772340240),(1532,1062975420973605028),(1533,35667370430758769427931209),(1534,7342335617775384059926),(1535,32040113316027771239383056),(1536,115462211051653),(1537,572022031244836955),(1538,9224480051571229081778),(1539,33249297426088779860983830),(1540,292187098568775836954656432198),(1541,5054876298941544603718),(1542,38387933023129164310626320),(1543,14647169698224553762867),(1544,7969939255144882151522),(1545,29319956398876568123195408),(1546,486445941139406916),(1547,3557007379),(1548,846776247694762117),(1549,436900846807261209),(1550,1044943427794681989),(1551,3732416491514034475475223639154761),(1552,314468809833471633321965903888),(1553,125908847100105),(1554,454906446874968093),(1555,193134666092882810383789850628),(1556,38387121451959413522022416),(1557,218256615178265),(1558,29139474292761),(1559,554002134774620228),(1560,4685909892270431715390),(1561,1107986675685179536),(1562,262472608100391528860559532080),(1563,67076719632417),(1564,14610298741271021862988),(1565,1783492529762345038),(1566,745501),(1567,794715),(1568,16577659076),(1569,1031449121452834983),(1570,99517413433497),(1571,8449496083956478656540),(1572,3247018800379179769864),(1573,35666558697440188184322073),(1574,3800421132487614578713),(1575,14497235066),(1576,14462814860124271362078),(1577,35667112131297494144983062),(1578,126454307151900),(1579,14497120349),(1580,981896880563921043),(1581,29319329110498870263422992),(1582,876589),(1583,99516876472406),(1584,29140413898787),(1585,1153052362330136749),(1586,436900846807162889),(1587,1153061709118496927),(1588,59380608049220),(1589,1459221259950268425),(1590,9445602263833278390425),(1591,9408947490659057287334),(1592,8560190076241860485272),(1593,1108014716520554662),(1594,125907034874022),(1595,91882088771732427979923472),(1596,1787984580960362514),(1597,887266307975061540),(1598,468429891147571236),(1599,14610172622886114959389),(1600,8052418705686226436935390893064196),(1601,4353900032388126613551),(1602,864790645331607616),(1603,119687235224578136406892576),(1604,972878685253345416),(1605,7969817686545936883848),(1606,1044931881580167207),(1607,2804229396312455528452),(1608,9445881521098995540151),(1609,7248191524),(1610,6778429485),(1611,53329870954521),(1612,18112881628079162395642504784262766621),(1613,1004356049123409949),(1614,16846127300),(1615,55529028624429),(1616,57181383073837),(1617,876645),(1618,1035953267144441901),(1619,38387453524891685003911241),(1620,109413689352324),(1621,1040432681274597526),(1623,3246955748884884955141),(1624,120959769542809),(1625,292185285143085369019565654038),(1626,7416419875631194685574),(1627,8560194574893215678617),(1628,1582183945549855294934464673742852),(1629,12818325536),(1630,7084364974254185283648),(1631,77380661420849016429740166),(1632,1148555360443310255),(1633,3246910701343672049672),(1634,941305654743367768),(1635,12349513885),(1636,262470492037476323446537682960),(1637,104465954168967),(1638,12282405021),(1639,1144013822228578430),(1640,9445777915215808602288),(1641,8560320675682781823109),(1642,1031434827935907973),(1643,572024229798092847),(1644,14765555859),(1645,15235514564),(1646,1148549307223376006),(1647,8560118009301302313093),(1648,1044936280230731909),(1649,1044936280432230533),(1650,1148519072331612335),(1651,1148518521703170199),(1652,436897547735506969),(1653,101167217803411),(1654,74357239914014848941703321),(1655,10537320595),(1656,950359038251647110),(1657,116010826244230),(1658,869294787264872476),(1659,140204242903215),(1660,1153061708850118839),(1661,77380034150473625203245217),(1662,69826908110942),(1663,130857454854279),(1664,262473817026211141840735059986),(1665,31435650374687562141933576),(1666,1783492529426800718),(1667,990887036314607756),(1668,828762947690160278),(1669,3579082729848782200849),(1670,1108016365787996323),(1671,1153061708111790270),(1672,12282405037),(1673,8560158546095391252613),(1674,135252279746735),(1675,70125077064031577861980292),(1676,386269332112014665571836854288),(1677,75565907353105058673950866),(1678,1107991623554752678),(1679,127008962560183),(1680,1112518865903722660),(1681,135804786811033),(1682,1144042962843959422),(1683,3837377684774920298501),(1684,884819),(1685,125908578615497),(1686,1144003374653358099),(1687,101167217918085),(1688,140202900865207),(1689,9371936876480968237182),(1690,628911625031406149845175746576),(1691,106113140965521),(1692,125909316739225),(1693,1062977070777835673),(1694,1062977070777958596),(1695,1062977070777917636),(1696,1148541614736162973),(1697,1053962173263970376),(1698,120409140994188),(1699,9224227818652122194074),(1700,7248552013),(1701,6778789965),(1702,688321261383786147337877004296),(1703,12617973941),(1704,3246919708542524096529),(1705,986392784616702109),(1706,846772948824260748),(1707,1652863947285708816),(1708,129208187396260),(1709,572024230804963375),(1710,1148544913740734662),(1711,66498447197157976588894340),(1712,680091924392255496),(1713,990895282853240989),(1714,55528894341140),(1715,1941631),(1716,120958292697221),(1717,6789226074625692434568),(1718,974956),(1719,118761014403205),(1720,99517413482653),(1721,69825498636350),(1722,465518653890705165458709717090),(1723,8707800064226497896588),(1724,1044961021390069924),(1725,6346382552037966684181),(1726,70730646931626592939688038),(1727,1053968771273293926),(1728,8634058123378244501636),(1729,12617949348),(1730,128658230165701),(1731,1144045712696983723),(1732,8486204891529866551321),(1733,1053965472738410592),(1734,128657491853398),(1735,138004414636229),(1736,653663776060946523738429652996),(1737,14462598670296438546457),(1738,8634121187518869880996),(1739,9408970009756772901028),(1740,7010591510956984156304),(1741,127008962437299),(1742,140200014823574),(1743,31435502800738821360656454),(1744,8634085144973324542048),(1745,1126026915805282487),(1746,120960373563591),(1747,1044962120432017571),(1748,7969943803829117231238),(1749,9408947492308190380210),(1750,8560329682882506678448),(1751,55530236583981),(1752,240187571330339487295050465325),(1753,882795696650027141),(1754,1148545463832068262),(1755,140203236311223),(1756,77077138392078892192178310),(1757,972878684850667653),(1758,122060556427421),(1759,70126220802705889611022470),(1760,631424986976139918658319663262),(1761,1153061705090981983),(1762,1153061699789250623),(1763,75566940555442764048277682),(1764,1031432077344645253),(1765,1148518522240049296),(1766,314473646569893875051563532364),(1767,1148555909394112709),(1768,8523224525001167274118),(1769,1053968221383311517),(1770,1053967671761666148),(1771,783714856385847430),(1772,1053962173263577112),(1773,869290396399902854),(1774,1062975421308838021),(1775,1148522371201867923),(1776,237713202408993703785947955224),(1777,9445881510651353235601),(1778,1040435979809398934),(1779,7711207445555250249796),(1780,4827797863492606607893446817030214),(1781,869298094389772316),(1782,120959769190533),(1783,29319919509874975954878481),(1784,864789545618538560),(1785,486444291670482980),(1786,69826908110910),(1787,1254504710997499092996),(1788,1026943868866396205),(1789,1008900883054633056),(1790,6789090952340602101822),(1791,1787958192144269316),(1792,35737148063761),(1793,7379400247656378327068),(1794,569512870118171285348694589462),(1795,846764151657406604),(1796,237708063994631475549702422552),(1797,35667149065308140994945062),(1798,1062977069368344687),(1799,71333560148281487013421189),(1800,69217939927922141136257158),(1801,819754649057902646),(1802,828748653367836817),(1803,31435871735624143573909512),(1804,8264956591123507175520),(1805,35667370430758769427734575),(1806,1008905833407463520),(1807,6789181033131055235208),(1808,35667149065323534627414051),(1809,4353827965996116385811),(1810,1067472972145844310),(1811,1765480330611736622),(1812,110512529711237),(1813,1112518865903722669),(1814,12617965749),(1815,4021714505177285935108),(1816,129757741654169),(1817,85770430586966),(1818,16019927483509051410784274),(1819,1031443075883933894),(1820,67077390770268),(1821,35666780062882019517390879),(1822,118760746303633),(1823,7785057475544413298758),(1824,8560081978854546145413),(1825,3579082729847171317777),(1826,609135718301478805002182140038),(1827,3579082729848245305361),(1828,972878684850667655),(1829,1031443075414147208),(1830,1031443075414147225),(1831,8523427186984063484040),(1832,71333560112243892222951468),(1833,9445777926760881848493),(1834,1008892082800541721),(1835,99516876472364),(1836,851263895946756120),(1837,56826302738948949059715100),(1838,6678464537692285845532),(1839,619028055092605133460583301276),(1840,130299040931876),(1841,7416419880578997010566),(1842,38387748555682380975104053),(1843,986392784616530067),(1844,1482925),(1845,12148121733),(1846,557129843575255139639433986182),(1847,14499672300780288917508),(1848,3556933651),(1849,6789194543930004414609),(1850,99517748945029),(1851,463926292795432998),(1852,8486231943368093499494),(1853,1040435979809628338),(1854,1040435979809603734),(1855,468429893161033796),(1856,125357748199527),(1857,1031425481885761669),(1858,1026939476390387849),(1859,8187912221),(1860,121507645989011),(1861,61662227387347947641569304),(1862,128658230182104),(1863,6752319077326712242228),(1864,138004079018200),(1865,311990209229026323196906151961),(1866,887299847174111366),(1867,125908847100037),(1868,125908578541732),(1869,564561111473924030507882152068),(1870,4353854989794112364614),(1871,4353850486194484994118),(1872,4353854989794112364566),(1873,16577691864),(1874,2576168112700718216385547412553744),(1875,38387121366377276102647828),(1876,4353922552585689817158),(1877,1108009767845642418),(1878,8634121187518869881037),(1879,8302034753247350358161),(1880,1837528577391312941),(1881,32947139726638968994381852),(1882,4685905389769711788060),(1883,15053034109838933213229),(1884,115462479839389),(1885,11073396756),(1886,31435318297265438485323793),(1887,103915995889692),(1888,103907338846236),(1889,69521278327077959415676972),(1890,4685909891718998056985),(1891,125908578541749),(1892,89070643503128),(1893,1153052360450842800),(1894,29140078198789),(1895,990911776400056467),(1896,1785045178578514105540208849264660),(1897,8338730058269066559651),(1898,980486897386778786308576092185),(1899,131403183644839),(1900,77380661150598405110907034),(1901,94019184214160),(1902,436897547668693017),(1903,77078245480478680806457478),(1904,32039855021072293331976208),(1905,4353827965996922036255),(1906,9408965512754148131006),(1907,15034212507),(1908,9224480051020600803506),(1909,103366241173677),(1910,1040435979809603607),(1911,1157565304181358646),(1912,9408947464267556602022),(1913,1739629647406377030028823331780150449290813456),(1914,75566350052433282948972588),(1915,77379960295934539928740016),(1916,8560226109437932765329),(1917,3247018808627530489881),(1918,1008906378532003860),(1919,9408965501206054174854),(1920,1153051260469248145),(1921,35738289037351),(1922,882800644452352133),(1923,22838594854377779310187031348497074360882765545605),(1924,990895282651873425),(1925,75566571413370964429291557),(1926,193135270814101086172512198672),(1927,5172633489680026598710560433651866),(1928,30240126902307),(1929,304565289777510563246548074500),(1930,1787958192144326660),(1932,1783483733065187404),(1933,1053965472939352160),(1934,140203236565192),(1935,16577691844),(1936,8560320675682782068899),(1937,8227927965295285297222),(1938,30240126771225),(1939,9445764400017470496920),(1940,15369576621),(1941,8707908163813305417892),(1942,9408947493956987895987),(1943,990912327162527901),(1944,1126012618395590789),(1945,3579019666808407171097),(1946,631417428902123336615610040472),(1947,9445777926760882086064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79410c861b1919 0xa141408bd310ea 0x1c0437f85430c82 0xfc35686a50d52) (w 0x2e0408a84f7003a 0xf5c50c817102ea 0xf6c16482cd0596 0x21c412c85071046)) (q (w 0x1c1c65d81e310da 0x3bca0f1cac518ba 0x80422d86431a52 0xb2c1ea41e598ba) (w 0x7960f282018736 0x1a94375856909ed 0x133c28d84f684b3 0x96438086ff1d62))) (q (q (w 0x9663ad87490f8e 0x4e43cb8c5f01d2 0xe2c103821702ba 0x153c2bc8707123e) (w 0x153c4ab892d0402 0x15e4383810303ca 0x153c5428e1283cb 0x794411891f0716)) (q (w 0x6340cd8193034a 0x23aa0f1cac503c6 0xf5c04d839b073a 0x395a0f2c11507b6) (w 0xa0648f838b150a 0x6340cd881f0a9e 0x211c074850703ca 0x78e0f188431076)))) (q (q (q (w 0xb2c1eb839d1e19 0x22ac42e83db059a 0x128c25284fa92af 0xf5c1ce825984b2) (w 0x141c1ed82cd0596 0x15e4383895701d2 0x8047864957958a 0x962542c8ab10ba)) (q (w 0x2a1407485070402 0x1c1c4ab8193034a 0x24a24abcac50af2 0x45427b803f0d5a) (w 0xb2c50c817102ea 0xf6c1eb82c9059a 0x7e461549298a0e 0xab47054a859e2a))) (q (q (w 0x2a145ca82cb07aa 0x3c7443b8609084a 0x66c4118ac910d6 0x325443a861b1252) (w 0x1fb4436885110e2 0xdac562870712ae 0x792494c3d10206 0xe740ee8c27034a)) (q (w 0xb0419d8a530736 0x3a4283831701aa 0x20ec41c884705ea 0x2b140f189291086) (w 0x24a678489ae83c7 0x4c0f689470701 0x255e06086ae83db 0x4261eb81090bfd))))) (q (q (q (q (w 0x962562c1a51c01 0x3cca564c8bf01d2 0x2e3a5cbc1a916f6 0x2e5c5644b8f873a) (w 0x2cc45c78201158a 0x792564c6cf0206 0x211c42480e90352 0x40c5988ac91086)) (q (w 0x210e0f1870703cb 0xe2c48f8ddf1c25 0x28640ba89151046 0x6a41cc886d0e0e) (w 0x240c5c382cb059a 0x2ccc74988511593 0x210c436883b10e6 0x78e0f187070206))) (q (q (w 0x210e2538d570cbd 0x17225cbc6051821 0x1cb40f24c11890a 0x2b220f2c1e30e0e) (w 0x1cb408188731666 0x3a4c7774ac99076 0x21b43838ac910a2 0x2b260f181e51076)) (q (w 0x17c2599c1691985 0x32b636684250c12 0x32ee0e68ddb0185 0x3012661c61b04cd) (w 0x4d41fe4c058de2 0x5ec07e4d298112 0x83c11183fe9aaf 0x14942734e019422)))) (q (q (q (w 0x113c309842e9c17 0x142c40d444f88ae 0x1f8430287d89c27 0xbfc1ac8d2e9ddf) (w 0x328c62e884a9a5f 0x3c363208a249de7 0x1b1278ac20f0801 0x36ae2738dab1b9e)) (q (w 0x164639585910e45 0x21326e7c2231e29 0x392278ac84b12ba 0x4040944e498072) (w 0x3c5e30a8a728203 0x3c3a15ac02d0569 0x3c3e37a8bdf0272 0x1b242648aed0b49))) (q (q (w 0x1ba40ba84669e3b 0x306c2c28b7b0902 0xaa461e87050e02 0x6a42858541170e) (w 0x1c145fb870088cf 0x15fc0ba8b7b0b0a 0x1aba5fbc1a90a16 0x7406e80c1017e)) (q (w 0x27fa79cc111022a 0x394a4ffc6df0c2a 0x8cc70f4e538c36 0x3cee62e8c3a9c3f) (w 0x13dc27a80ed16c9 0x11ac23b86549e7b 0x31be36e8c6e9e7f 0x9ec1bc4f418c2a)))))) (q (q (q (q (q (w 0x15b44808efe9e87 0x2a82480c6f30a92 0x2a0e36f834d1506 0x1bfc39e85c312ad) (w 0x352461a49579a0a 0xa6440486370592 0x341398b130542 0x203479880691a8a)) (q (w 0x344401838d052e 0x3522150c8110172 0x207415088f51126 0x255c37286eb0dce) (w 0xc5c0f881ff03ee 0x20146518811062a 0x136440642a1992a 0x200c00d829712af))) (q (q (w 0x278c6828541163a 0x325440282a10d4e 0xa8640b83d11022 0x1a439c817902c5) (w 0x35c44ab83951c1e 0x14d42a088051006 0x1bfc38086370c82 0x136239cc81707a2)) (q (w 0xc0460c495787a2 0xbfc1ac89d29833 0x352666d85dc93a7 0xe3457c826d00d5) (w 0x9cc16a829e80d7 0x1c1429e87aa85ab 0x200a798cc5d1c1f 0x3aa43d34f45923e)))) (q (q (q (w 0x3aa637f87010912 0x3992778c6df1de1 0x2d6440b4f47873e 0x37342bd83da9e93) (w 0x2f9c3648c5d153a 0x3d2e29b853d0dce 0xa5c406841f14dd 0x20647a5880509b2)) (q (w 0x1b241e882a1152a 0x205c4088f491006 0x255c40642a19562 0x200c1ca8d711832) (w 0x20121cac8170a82 0x204454a83951e96 0x17841508807102e 0x16cc30789dc8543))) (q (q (w 0x1ce437f88190c6e 0x39f21cac2a10dce 0xe641cf8809060e 0x157427d8c3101be) (w 0x1b2421188151662 0x157427d4739902e 0xe6477684f692af 0x15745e187130d4a)) (q (w 0x205459886c10cae 0x185c11d85fd0bf6 0xa8440b86c90dc2 0x204473242a18e72) (w 0xa84404839f0d92 0x29fa150c395100e 0xe7c364833909d6 0x13ae3f2849e872b))))) (q (q (q (q (w 0xbcc4028e591dd5 0x13ac40c8395133e 0x202440a84fd0622 0xe547328806872b) (w 0x20241cf86c91022 0x2ebc1ea4395925a 0x1b9c3648a7f0e1e 0x39ea39cc5e109d7)) (q (w 0xe5439c839905fe 0x2064611892c872b 0x24f44028c950e73 0xe6440384fd0fca) (w 0x1784150839509d6 0x7dc1e78ea68543 0x1ce46128ca303fe 0x12241508803187a))) (q (q (w 0x13f440886ff152a 0x2b9c1ca88070dce 0x1bdc36242a18dce 0xf3e2638698872b) (w 0x40239cc6e91c71 0x1bdc6c7402d805a 0x29be1c58824927b 0x13ea5d7c27f1ca1)) (q (w 0x3a477d8c071b8a 0x284e2028a129833 0x2642618c3010649 0x2e324c8c1f103f6) (w 0x155c6294b8d81a6 0xdd409b833c9ae3 0x363e1c6806f02c2 0xd426e2c66719f1)))) (q (q (q (w 0x29d636184cd14ea 0x177271cc023184d 0x2622728c4151d76 0x8241ff4e65844e) (w 0x3a6430e8e4d141e 0x3bb64a383769d4f 0x360620b84111b01 0x206a7a4c3050505)) (q (w 0x5c407842a18542 0x39fa078c33b066e 0x13442678bd31a02 0x1394004802c9cff) (w 0x349c73f402d8922 0x72c4c24f4d8d5e 0x29127a7c3fb07e6 0x344a6d6c6151b5a))) (q (q (w 0x30f464c4d138436 0x1c1432087010dd2 0x3d4628e86ae9933 0x24a27a9c0cf1ce1) (w 0x3012494c30f0272 0x18644ee4f558dba 0x139c2248ef69eaf 0x109460c4ef789c6)) (q (w 0xc9a60cc6cb0c12 0xf6a7acc303040e 0x35440a74f5b8136 0x1dda7aec0d30336) (w 0x1dde3738d0518f2 0x3d8645b8f5f9ea6 0x1f5c7b1cc791855 0x1eb428d870d0cba))))))) (q (q (q (q (q (q (w 0x27bc54a8ca30c7e 0x22dc7ae8f610dce 0xe841d18f530ce2 0x2b3449e82e89ec3) (w 0x1ffc542884d0c36 0x118c14286449ecb 0x1f3c5ca854507b6 0x22dc0f88f650f7a)) (q (w 0x122431b81490b82 0x2f941668ef49ecb 0x2dc45ca809507b6 0x21dc1d088b71856) (w 0x27bc7b28f67873e 0xe842a78579152a 0x3d96275839f10ee 0x3b427b4c5071185))) (q (q (w 0xf6c2a1853b1742 0xe8c1d08f69152a 0x20d4069819b147a 0x45a5d0c8b71eca) (w 0xe8417b831d0442 0x28f418b83db0746 0x1f02110c19b01a6 0xbd447c8e39020a)) (q (w 0x3adc37f47c18ce2 0x354c6be4e398e02 0xf141838ae11bbe 0x2342570c297071a) (w 0x2f6c5c94d7d8dce 0x1be437b8d7e9727 0x186c35c8eac97b7 0x3ade37c86f717b6)))) (q (q (q (w 0x1b9438085351939 0x7c41b78e9a993b 0x101424a841d18fa 0x213430f82e3193a) (w 0x180c37f86370c82 0xdbe75b88cd0dca 0x1a5474d87171b0d 0x31f417181f10d36)) (q (w 0x182c37f8641109a 0x122c6c0841d114e 0x1b943ff84050926 0x11b42358eb7119a) (w 0xe34035815e8917 0xdbc24584e68927 0x3444426436f8d76 0x13ac1cf899f10ee))) (q (q (w 0x23240618e128917 0x1a40b147179472 0x87410587e09473 0x8763b983168417) (w 0x24ac3f0820d13b1 0x372a4ecc64f1d2e 0xd8407b830b1c2a 0x8cc7398dca993b)) (q (w 0x2682709c3610612 0x270c69880c90b7e 0x81c10b87e109ae 0x23fa2dfc3590432) (w 0x16fc192446788ce 0x22222dfc2ff06b2 0x274c46888cd0916 0x190463445bf8b7e))))) (q (q (q (q (w 0x39ce1c1832298d3 0x16fe2df835705fe 0xfec1fa83b912ed 0xa1c159827c9da3) (w 0xace39988c8850f 0x3d9637383b511a1 0x82e49d820b0651 0x24c0c6863b13cd)) (q (w 0x1cbc4928a1d07f2 0x353a31dc2ed111e 0x18dc57a4f698706 0x38da7b6c5351ed7) (w 0x3da27b7c4c30a1e 0x2d644684f7186c6 0x1a3c55e85829ee7 0x1a5c39385570962))) (q (q (w 0xfdc57c866b0d26 0x1bac29b86fc8d1f 0x82e1c4820a957b 0x8642a089bf1199) (w 0x21346638325106a 0x3baa105c3010416 0xd9c1054f758602 0x82c799881a8417)) (q (w 0x21dc45b8e69109a 0x82e7b888890b7e 0x11f4238842f12bd 0xe2477544718a22) (w 0xf5c1cf88d103ca 0x21dc238881b0336 0x82c46485bf0602 0x23420f2cf711112)))) (q (q (q (w 0x86456488cd0916 0xc0440d891f1dd6 0xe2c7b888890b7e 0x11c20f2c1e5106a) (w 0x79410588c90602 0x4f40178d5e83cb 0x35fa105c46b1a8a 0x11c615186510c92)) (q (w 0x1ffc6a28e0714d6 0x273c5b0448b871a 0x1a4031806f1d86 0x16fe426838d0ffe) (w 0x21342df89110915 0x218a5b0c1e510c6 0x218a761c1e5156e 0x3cc27bbc1e514a6))) (q (q (w 0x1dfc6c286370a32 0x16dc11785db0bb2 0x2e405d87e10676 0x356459a831704a2) (w 0x22dc7bb81f30c36 0x79443182f50ce2 0x3de664f88cc9eef 0x2d841008ec31eee)) (q (w 0x7944318be905ea 0xe346a2847096c3 0x33c128884d0b7e 0xc5c1cd82c903e2) (w 0x206c4818b87062a 0x2fa417a88b716c2 0x172128c1e510c6 0x1762a08c17187a)))))) (q (q (q (q (q (w 0x174238c4ff1185 0x79443188350346 0x20d452188ff116e 0x1764688be904a2) (w 0x218c33888b71e8d 0x32e202ec05d03ca 0xf6c0b8809b003e 0x6a4088811707ae)) (q (w 0x94618b82f7063a 0x2544618c131229 0x17443b83071b96 0x23fc15481a308e2) (w 0x1f825b0c8351486 0xd8430d8a33166a 0x21342df848a9827 0x304e60988cc8917))) (q (q (w 0x218c0f8848b03f6 0x276c1e286df03ca 0x213464a8c128917 0x1ffc4f185351b72) (w 0xc544ed83c50dbe 0x2d840f288630916 0x1f82245c05d10ee 0xcf432884c11e0e)) (q (w 0x2b8414b838d0106 0x213477a85bf09b2 0x3a4c37a83070ffe 0x218c1e88579116e) (w 0x206c468887703ca 0xf5c0698399106a 0x122c40d81a904a2 0x218c45b88d108e2)))) (q (q (q (w 0x2132238c05d03ca 0x3d2c31b8f671e16 0x2a544f78eb70a6a 0x20d402e88770ffe) (w 0x3d8446688b70442 0x19c4061881b1206 0x15e41e887070e2e 0x17623881e510c6)) (q (w 0x174444872f1ee5 0x206c1b4863a88e3 0x2d642a08c9711a2 0x22240f288630ffe) (w 0x122e30d850900ba 0x2f2a31dcc971035 0x13542aa47178a26 0x38c427284e90c9a))) (q (q (w 0x105428981490af2 0x218c31d848b114e 0x1a3a245c8cd03ca 0x1cbc1c382dd85ba) (w 0x1c144688f650c6e 0x22243ff8a950e02 0x1ffc16e455580ba 0x22241da805d1112)) (q (w 0x3b3216ec83500ba 0x2a1479d463b81aa 0x2b863388c808d1f 0x1e9c3118bc31185) (w 0x234437389ef0d1e 0x218c45b82dd16c3 0x155429b853d03ca 0x122c41a881b0a16))))) (q (q (q (q (w 0xb743978b6085bb 0x155429b853d116e 0x79443183870a16 0x222424588351036) (w 0x2a1479842dd80ba 0xb7431b864f109a 0x22dc28585550a6e 0x122c41a81e510c6)) (q (w 0x1216ec81b119a 0x2e8c3d44b618ffe 0x2a54158853d0a6e 0x2e8e37389c71786) (w 0x230c5d1888d11a1 0x17444481c10ffe 0x122c41a82dd1747 0x9b40aa829e85bb))) (q (q (w 0x3c82245caf900d6 0x1346694c138466 0xe1c1d784ac9903 0x32e602e888905da) (w 0x255c6e6843313d9 0x5c42c188d91162 0x2f0c6ad87930322 0x1b9c2ae8131138e)) (q (w 0x218c33888b71186 0x20d402e832b03ca 0x229c30585091972 0x26c46e5419185ba) (w 0x2c2c36f8a1d1bb6 0x229e1ae82ed0e5e 0xbe149802f0449 0x15404985131915)))) (q (q (q (w 0x25e46ed83f1005e 0x16430f82671372 0xbb416e85c103ca 0x1ffc02e888906ba) (w 0x1ffc45388d10322 0x22241d7805d1112 0x3624431402f80ba 0x1560f2802f1036)) (q (w 0x222402a835d16c1 0xebc1fc405580ba 0x1cbc7af88d08323 0x22dc017881b00aa) (w 0x22240f2886305ba 0x152c6bf402f80ba 0x2ebc51c86510c92 0x4e4744815c80ab))) (q (q (w 0xa5c02a87e10527 0x192409e8d7e80ab 0x154245806b0ca2 0x20d444482ed0ffe) (w 0x243c4268471070a 0xbd416e805d1112 0x794431802f10ee 0x21341c28f4e80ab)) (q (w 0x325c40d890f06d2 0x222417682dd0ffe 0x218c02a82f500ba 0x156017887703ca) (w 0x17602a8ba31069 0x34146518f130aa9 0x7fc0fb80cf0e7a 0x206c2858315062e)))))))) (q (q (q (q (q (q (q (w 0x22dc02a883500ba 0x79443182f505ba 0x3d3a017c02f10ee 0xbc44c2405586d2) (w 0x39e202ec3f507f6 0xb7614b815d1472 0x2612238c5131d31 0xb961fd83f505ca)) (q (w 0x99a2aacc790f55 0x357a5b0c05906d2 0x144c7264ba3827a 0x376c08d897a975f) (w 0xb761c682dc9973 0x103c01280270635 0xebc18383788637 0x362604c843a99a7))) (q (q (w 0xaca6dcc4df0259 0x141c08842b3805e 0x24244bd80df1186 0xbc46487ff031a) (w 0x218c17a88771036 0x21dc1d78a9103ca 0xacc0f2886305ea 0x24260f28863062e)) (q (w 0x242406980051069 0x794431881b0ffe 0x23cc5a540058566 0x2e844688eff05de) (w 0x23243ff8eb70c36 0x794431881b005e 0x24a40378bda8567 0xb7453c87e11a0e)))) (q (q (q (w 0x1ffc2a78297071a 0x2a3a484c02f1192 0xbdc0ff88f50a76 0x18fc7a98317063a) (w 0x20d4548c0d30c72 0x190442682e31212 0x206c45b86ff0c6e 0xb72718c1e510c6)) (q (w 0x21340f8838d1cda 0x243c18a854f0b7e 0x234418b80d3106a 0x1ffc71886a70dce) (w 0x218c01788c91036 0x28cc79a4e3183ca 0xc1c1e286df19ca 0x10bc7b78f271592))) (q (q (w 0x23345d088d10e5a 0x14444881b1c62 0x794431802f1192 0x38c61c38834800b) (w 0x218c16083af10ed 0x230c1cc881b03ca 0x23e40698e309cdb 0xfdc0f288631036)) (q (w 0x39b41ae82ed10ee 0xbc4648733000a 0x39b61ae80049c63 0x218c17a8a691035) (w 0x20d4736887703ca 0xbc4648e310392 0x19445ed8ef494d3 0xb8c16e8909038e))))) (q (q (q (q (w 0x794534836b04fe 0xbc464854f000a 0x79464a88629213 0x38c4484884c9c63) (w 0x2f243268d7e9213 0x3bfc48082ef1696 0x186c5d088d10e5a 0x1ffc48488cd1d6e)) (q (w 0xdac40d802f1192 0x218c5348889000a 0x1a9c18b490183ca 0x2224002836b0566) (w 0x240441a80d314d2 0x160f288631036 0xaa43568ee31eb9 0x141c4998317147a))) (q (q (w 0x233446180d30ce2 0x22244808835000a 0x794431881b14d2 0x7344fd4005916e) (w 0x206e27588d08567 0x1ffc480c399139e 0x1428882b31213 0xdda159c02f1192)) (q (w 0x151c1368adb143e 0x16942ce89270376 0x2fcc1bc49fb8a22 0x1ffc493859504da) (w 0x1401788c90a22 0x35fc6878d7c8b2b 0x168429a85470e02 0x1ffc15989fb0b2a)))) (q (q (q (w 0x1401788c90a22 0x9cc77642b397b6 0x24a2cacd7f15b6 0x16544b2852f06fa) (w 0xdf601788c90ffe 0x23243ff84c91202 0x3c72480c2b3005e 0x35fc55d88d11afa)) (q (w 0x24240e685a70a8e 0x1ffc1cc818914d6 0x1401788c90a22 0x151c0e685a68313) (w 0x24040c4859506fa 0xbc46485110566 0x14b42714189800a 0x23242c4858d0b2a))) (q (q (w 0x206a159c189005e 0x62415983990e36 0x2324396881a8567 0x23221bec399005e) (w 0x24a2c4c02f0e5a 0x35fc0a185471d5e 0x275456e837b124e 0x206c1cf8877060e)) (q (w 0xdf4288858911a2 0x1ffc5ed81890566 0x626002802f1192 0x144474b892b0fc1) (w 0xace002802f1192 0x249c04980530249 0xde41bd826d0192 0x26743f08ac1061e)))))) (q (q (q (q (q (w 0x14442a6836f15e2 0x23240f288630ffe 0x2d121b7c005005e 0x206c4e781cd097e) (w 0xdbc1cc85110a9a 0xbc46487ff0312 0x14445a64189800a 0xbc4648005039a)) (q (w 0x186c323869286df 0x233439682ef0cc6 0x218c01788c9121e 0x15342a38d7f03ca) (w 0x273c43b82f506de 0xe6427588d1078a 0x218c01788c90ffe 0x24446ac436f83ca))) (q (q (w 0x243c46684bf8c36 0x15342a38d7f05ea 0x794431802f1192 0x23245e48bb88b13) (w 0x35fc2c48877005e 0x232429a854d0a8e 0x32544664589805e 0x17622cac1e510c6)) (q (w 0x16842cf868b0d0e 0x7a413a8947124e 0xdec49585b70d0f 0x165475b82b306f2) (w 0x232428887ff060e 0x16241b78005005e 0xdea2cac189109a 0xc342db83790d0e)))) (q (q (q (w 0x1ffc75b82b31256 0x1401788c90a22 0x624426858906de 0x218c2ca88771ef2) (w 0x6260c4884d03ca 0x4c186894706f5 0xddc187894686df 0x1c941b78a8b06f2)) (q (w 0x33b21b7c6f50e46 0x232454a88d10dbe 0x15522c4c005005e 0xacc4668c251946) (w 0x162461e85350a86 0xc1c5598c170a22 0x1401788c9116e 0x6241cb883510c6))) (q (q (w 0x23d22c4c3d103ca 0x34464c81f70a86 0x30f447c8a5301ae 0x218c45b85959946) (w 0x1b046e3468783ca 0x2fe469085d90a8e 0x193c75b8ad713b2 0x1a1c46682150c36)) (q (w 0x1401788c90a22 0x20d42c488770d0f 0xf440f28189072e 0xe5c34388348b13) (w 0x6260c483d103ca 0x1b9c1be85111e39 0xf0c46889270126 0x62443b83c50782))))) (q (q (q (q (w 0x23243ff85890732 0x58a0c4c005005e 0x15443f080690a9e 0x140e1838d052e) (w 0x21340c4802f1192 0xdf60f28863192a 0xe3410a8e071c21 0x143ff884d0b7e)) (q (w 0x2d2c66e86928aa3 0x1c822c4c72d1406 0x15242b686b511ce 0x191c3268d7f1a82) (w 0x232439686f50ffe 0x86c4704549805e 0x1adc69080f50702 0x15c409b8edf0316))) (q (q (w 0x162404680830792 0x186c2a8827f0a92 0x1ffc37a837d119a 0x232400281890386) (w 0x158c75a40f5805e 0x9ec57186570e1a 0x230c26a8b7d0c8e 0xacc20d84e31256)) (q (w 0x52433888b70ffe 0x13a45eb8d230dce 0xb74426851116a2 0x218c07a88d10a9e) (w 0x232400281c303ca 0x21346528189005e 0x3d4468854f05ba 0xbc46481890386)))) (q (q (q (w 0x144446440f5800a 0x1c020c4c005005e 0xda417683f91eca 0x1ccc00281cf0a6a) (w 0x3d4444802f1192 0xbb44c283f88317 0x282c26487ff06d2 0x73c399818b0312)) (q (w 0xbc46480f51112 0x12c7204005800a 0x33c07080c6805f 0x1e443c7873d0ee2) (w 0x1f4c6ce87ed0756 0xec0088007001e 0xd743f6404b8072 0x2dbc4be8b86818f))) (q (q (w 0x160c45886590a6e 0x13fc3fa8cfd0a02 0x1c41381a90aba 0x10c40638011001e) (w 0x1b8400286c70a2e 0xec6ce88011996 0x1c00780190072 0x40c3f687f90022)) (q (w 0x6a429a8500818f 0x3c1ab882709c6 0x1fe435a8011000e 0x11e42a984e281c3) (w 0x1f241c68add1aa6 0x1f7c07087eb0d1e 0x1fd406386e71836 0x13fc66586b5060e))))))) (q (q (q (q (q (q (w 0x1c00780190aba 0xec6ce88010022 0x31e3f687f90072 0x31c3f2835f0185) (w 0x1b1c01c803b1b3a 0x1f92063c7ed1996 0x2eb2070cccb06c2 0x109474f87ad0b5e)) (q (w 0x257a07ac7f50c12 0x122407a87f30a1e 0xdc0a489ef152a 0x3d62838579007a) (w 0x1fac07a82210fbd 0x1c41385070fea 0x20041ac8011001e 0x1b1c01c803b1b3a))) (q (q (w 0x38466586e1000a 0x332c063835d0ff2 0x144409740c78fda 0x3aca070c0370072) (w 0x1c3c4f785630cb2 0x1b1c3fa8a950e22 0x5242bc86e70ff2 0x4451e8ec881eb)) (q (w 0x3d43ef80e1025f 0x140088007001e 0x3846b9801881c3 0xe641d78341104e) (w 0x3c37087f9018e 0x36744008011000e 0x31e3f680390076 0x52454a8eb313dd)))) (q (q (q (w 0x1c442b189c70fea 0x1b9c364870f0cb2 0x200418383550732 0x13ac01c803b1b3a) (w 0x1fe41cc812f0fbe 0xc1c1aa83af104e 0x2004008800f000e 0xd8401c803b1b3a)) (q (w 0x31c01c803b113e 0x72459b40c78fda 0x3d626a847881c3 0x3922097c99f0ff9) (w 0x39343fe418986ce 0x1f7c28185950fe6 0x1fac09281c30ff2 0x440038039001e))) (q (q (w 0x31c01e80370fea 0x62e27e818909fa 0x3b24286895f0fe5 0xf401b80110316) (w 0x13fc3fc418b89fa 0x1c007818b0032 0x2ec27b418b8022 0xace26a88ac83cb)) (q (w 0x1caa16ec0890aea 0x1bd435a87250cf2 0x14d47218c5a8683 0xe64130834109c6) (w 0x209c1ed83d70592 0x6401d87f50382 0xb740088007001e 0xdc01c8125031a))))) (q (q (q (q (w 0x1fac17a831503e2 0x75a16ec0c70316 0x22404082dd06d2 0xdc01c81251c92) (w 0x1f7c0e0812485bb 0xb7440080c316b2 0x31c36780370072 0x44003800f0032)) (q (w 0x133427142dd8312 0x3a4088857b09ee 0xd0629a80c70d9e 0x15743e9872f0e49) (w 0x3c27184cd09ee 0xd5e29a8011000e 0x44003800f0032 0x2242ba83990ff2))) (q (q (w 0x1fe4074808103b2 0xb74764818b0112 0x76606386cf0022 0x198c0b1849508f1) (w 0x36c439587c9071a 0x13a41cf839b0fa6 0x14dc1ab87df104e 0xe643fa85410a7a)) (q (w 0x3a4044857503b2 0x1b3c0c585350ff2 0x6406382dd1d92 0x25bc0088007001e) (w 0x14d45a841d98a6a 0x1d9c2a080dc86af 0x15ec08a801d0e82 0x2c3416082fb05fa)))) (q (q (q (w 0x1fe406380e9149e 0x44003800f0032 0x37475181d881bb 0x14d43fc834106ae) (w 0x3b24003800f0032 0x3760c5801105ba 0x7660a38a1f12dd 0x1ff21a0c4250009)) (q (w 0x33fc2198bab0c1a 0x17ac3ff84b516ca 0x1a942678bc30cae 0x14042be84f7034e) (w 0xab42ae8957074e 0xb0407482f50676 0xd5e06386cf0316 0x1cac30088810ae9))) (q (q (w 0x1b74044803d0076 0x31c16083990cce 0x3dc43f583570fa6 0xb7476480dd0fde) (w 0x44003800f0032 0x140606a8be086fb 0x1fcc0258e4b0ffa 0x13dc212855f0ab2)) (q (w 0xab401e803711be 0xbd419d82290582 0x1cf2025c0c701d2 0x1e440888115003a) (w 0x1fd456383ab034e 0x5d40ca857e8a93 0x2e3402584d10a92 0xd5c1be80050452)))))) (q (q (q (q (q (w 0xbd4160833b055a 0x643f78f710fd6 0x1b3c0c58007001e 0x3b2406380e901ba) (w 0x2fda025c01105ba 0x1d5a1abc0c70736 0xcd473783d9054e 0x742ac809d06ae)) (q (w 0x44408a857f0b0a 0x3a402581a911ba 0x1c00780190fea 0x62c00882dd1d92) (w 0x1fe406e80c70d9e 0xcea025c0dd0ff6 0x1ab400280dd8bd6 0x255c32b84f7088e))) (q (q (w 0x1bd44008bc30aba 0xec35c86b10dca 0x33fa16ec0c701d2 0x17ac32b87ff0c2e) (w 0x1ab4352833b1786 0x3a42ae895709ee 0x112c7054357818e 0x2243958cff0aea)) (q (w 0x1ffc1bec6670dba 0x17221ecc3990096 0x37ba223c9f7004e 0x74422444b834e) (w 0x2fc22a8cb811666 0x1fac3fe87ef0706 0x263c2acc5cd0352 0x7400f80210222)))) (q (q (q (w 0x15622c4c0c70316 0x45406a8023004a 0x15445a385890226 0xf642f282290896) (w 0xd5c3e9843109f6 0x3c00c804b05ba 0x1aa42668011000e 0x3a419d82ad09a2)) (q (w 0x1b3c0c586ad149e 0x7402343d9818e 0x1d2c61b8111022a 0xab40c587f50eaa) (w 0xdf61be804a8aa3 0x27b42e4848917a5 0x139c20284150ffa 0x1aa426687f5180e))) (q (q (w 0x105427345598a6a 0x8a42ac8eef0b7f 0x161429a837d000a 0x44408a801d013a) (w 0x157c2768551034e 0x293c19d839907b2 0x3a426686ad0d4a 0xb741ab87d30862)) (q (w 0x1c00780190096 0x31c367818b0022 0x31d4564882686fb 0xcec56682f50fd6) (w 0x180c77785e5082a 0xec0088007001e 0x178406386cf0656 0x2bfc341899487b3))))) (q (q (q (q (w 0x1cac39382190d66 0x247417a86570fd6 0x1f4c06386cf0676 0xe640088007001e) (w 0x12ec07a44ed882a 0x14d457784e70c8e 0x11440d3809d0b0a 0x17a42c4861d1242)) (q (w 0x1fd420a84ed055a 0xb74218803d006e 0xf6427b855f0aae 0xd5c3e9837d11be) (w 0x145c003800f0032 0x1b3c0c580e90096 0x3d60088ec9018e 0x3c7c392867f0e55))) (q (q (w 0x12ee01e803708a2 0x12ec20286fb0b91 0x2742c285350c3e 0xcb449086af034e) (w 0x10c406387f5055a 0x3d6a196c5ab0732 0xac45a385491b26 0x247417d82fd179a)) (q (w 0x16ac2c4832d0676 0x1fd41ec80f50ffa 0x237c16e83570fa6 0xdf427b855f0aae) (w 0x3b24074804b0a2e 0x6406386cf0316 0x3d60088007001e 0x3d43ff86dd1dc9)))) (q (q (q (w 0xb741ab87d30732 0x145c1be84f70aae 0x62c76480e90096 0x3c00c80c70d9e) (w 0x36d207ac011000e 0xec11587ff0c2e 0x8ba01ec0c7007a 0x3ce216ec4290f46)) (q (w 0x2743b385850a82 0x16245a38741034e 0xbf401e82dd07b2 0xcd435386ab05f6) (w 0x10c407a8a4f0582 0x157c46f83570fa6 0x12c28b837d09ee 0x1b3c0c58ec901d2))) (q (q (w 0x1c0078019018e 0x278c527403d8022 0xab4563409d818e 0x1fd404e89e30676) (w 0x157c06380e90d9e 0x4540d4857b034e 0x3a41be84f7007a 0x3b24025851706ae)) (q (w 0x31c367818b0032 0xf60088007001e 0x1fe204ecf710fdd 0xe0c148803d807a) (w 0x48c66381d681eb 0x22404080370072 0x3d607a803d06ce 0x180c21d86150681))))))))) (q (q (q (q (q (q (q (q (w 0x316c13084b70136 0xec01b87f50592 0x109411741d7818e 0xc05d8e230676) (w 0x1d143b1877f01b2 0xf6c52181ab0eae 0x7c4011839b03ae 0x1fd418b83150ee6)) (q (w 0xbd428987f30206 0xf43fc882711ba 0x3d43f586cf0096 0x3c00c818b018e) (w 0x1d1a0ebc011000e 0x1fd444942918fea 0x1c1414887010dd2 0x8c61e8c170a82))) (q (q (w 0x31c17a8315062e 0xb7c51387fe85bb 0x7dc65687fd06d2 0xa443e482dd03ba) (w 0x305c38287010d46 0x6401d8541187a 0x1fcc0088007001e 0x12c01e87f90a26)) (q (w 0xc5401181f103ae 0x3d43f582f5062e 0xda44e2404b818e 0xdc02587df0382) (w 0x1c007832b0112 0x75c063803d0022 0x12e0a58114807b 0x2b2410c812f1001)))) (q (q (q (w 0xcac1938eeb0fd2 0x3d604e8301018e 0x2b141eb839f04b1 0x1f7c3f4819b0402) (w 0x3d41c58389171e 0x44003800f01d2 0x2743fc803d0af2 0x27606386cf0316)) (q (w 0x3d6044800f03b1 0x2743f285110311 0xe44e5409d807a 0x59c1eb412f806e) (w 0x1f94288896c8297 0x62601b803901a6 0x382097c511025d 0x1fe41608399070e))) (q (q (w 0x6243ef812f1d92 0xc5c003800f0fde 0x1fac008803d05ea 0x2faa070c0c7013a) (w 0x1ff413e890d17ca 0x1cc487846d092a 0xb041cc80e10fd2 0x4f40978ec90ff2)) (q (w 0x2042a7815d02c6 0xe1c0e4808b0112 0xbd418b81890fbe 0xf404e87eb018e) (w 0x1fbc003800f0022 0x20616f83f680e7 0x11e2044c5950ff9 0x138c2a683770c62))))) (q (q (q (q (w 0x26641bd85910d86 0x222045cb430dea 0x11e42a684e91b0a 0x1f9428880f51686) (w 0x1fd47a387d301a6 0x443ef83170d9e 0xbd40398007001e 0xf4063809d0fd6)) (q (w 0x3d1c33187d28113 0x3c00886cf0fea 0x31c039809d0fd6 0xe5a070c0070112) (w 0x164435b838104e6 0x3d4045808901c2 0x4940c683d70732 0x1f4c3f286f50a22))) (q (q (w 0x1f7c18b8f4701a6 0x440038039001e 0xbd401e80370fea 0x31c367809d0fd6) (w 0x972003c07307a2 0xec01b812f06d6 0xf6c16480c70656 0x1c03983d1007a)) (q (w 0x1fac17a831503e2 0x1f02007c0c7013a 0xb045c781a50736 0xc54007812f1d92) (w 0xbd401e87f50022 0x1cc063809d0fd6 0x1a6a003c7f9000e 0x25c2007c2ed0c36)))) (q (q (q (w 0x1b8a008c3010706 0x183400240378bc2 0xee47180048073 0x10ba01ec5e10ce5) (w 0x16cc00240738bc2 0x22e2dc80048113 0x1204ec6670009 0x17f400240c78bee)) (q (w 0x3d62fc800481c3 0x902097c5fb0009 0x17843f841898bc2 0x75e30980048317) (w 0x120ecc60f0009 0x185400242418dc2 0xa462f0888e84b3 0x1216ec6dd0009))) (q (q (w 0x16ec002423b8476 0xd063308004865b 0x121abc66d0009 0x8f4002437d8cd2) (w 0x8d611a8004847b 0x1211cc2390009 0x281400243d99422 0x11e65398004885f)) (q (w 0x1225dca710009 0x2bf400244ed957e 0x15465d280048a93 0x122accba70009) (w 0x2dcc0024589959e 0x16ce54980048b23 0x122dccc670009 0x28dc00245bb934a)))))) (q (q (q (q (q (w 0x17a663980048bcb 0xae22fbc9fd0009 0x260c00242b98bc2 0x17ee5fa80048bf3) (w 0x122fec9cd0009 0x265c0024601916a 0x183e30880048c1b 0x12308cdbf0009)) (q (w 0x357400246139b4e 0x185e6d180048c2b 0x12318c9ab0009 0x379400246619596) (w 0x19a62f08c548ccf 0x12336cdd10009 0x318c0024673920e 0x1a0e6f180048cff))) (q (q (w 0x12343cd9b0009 0x32ac00246dd926e 0x8fe11f80048dc3 0x12371ce4f0009) (w 0x347c002449f893e 0x1d0652280048e37 0x123a3ce7b0009 0x3434002476790d2)) (q (w 0x1e8e73e80048ee3 0x1229cc5390009 0x178470247c1941a 0x1f966db80048fc3) (w 0x1215ac5e10569 0x178478a47e998de 0x1fb660280048fd7 0x123f7cf410009)))) (q (q (q (w 0x380400247f193fe 0x1fd66d680048fe7 0x123fccf550009 0x371400247fb9e2e) (w 0x17862f08d86800b 0x1ff633583bd0e4d 0x382347c6e70d1d 0x38612c82410476)) (q (w 0x1ffe30f84c71df1 0x1c54a85351131 0x206e7348ac89003 0x1c20184011a62) (w 0x1f6432088fa906b 0x1ba437586370bba 0x1c0438280d503e2 0x1f9c5478a531ea6))) (q (q (w 0x34c429a883f106a 0x100c3cb83fd1132 0x20d600387d30802 0xc5428086eb11f5) (w 0x32544f187010e0a 0x20d2422cca31ea6 0x2dd42bf48019002 0x37ac43348358ac2)) (q (w 0x218e20e8d76909b 0xdd41b980b70125 0x126415188e904da 0x1a409b81571496) (w 0x1c1c6848d092e 0xdd611a812e816f 0x18dc246c5410e09 0x24e003809290d3))))) (q (q (q (q (w 0x2612148c0070521 0x1c43d4877800e 0x220600389ae90f7 0x25da444c007142d) (w 0x1c4fc488f800e 0x22b60038a6a913f 0x223245ac0071369 0x1c4dd488d800e)) (q (w 0x230e00389ce916f 0x2c2464c0071541 0x1c55340b1800e 0x11a60038468919b) (w 0x262a200c0070801 0x1c20148d1800e 0xff600383fc8807 0x225a44dc0071135))) (q (q (w 0x1c5254897800e 0x237e0038b1e91bb 0x2fb2470c00711e1 0x1c50148e3800e) (w 0x23a60038bce91cf 0x2caa478c00715f1 0x1c67848fb800e 0xd4e00383529203)) (q (w 0xcf2483c0071681 0x1c307433d800e 0x184600386108c1f 0x376a336c0070cd9) (w 0x1c2954909800e 0x226600388988a57 0x33ca48ec0071c89 0x1c24f4927800e)))) (q (q (q (w 0x24de0038da8893f 0x398a174c00705d1 0x1c65a4947800e 0x11ce003847292bf) (w 0x3d3a4b2c007197d 0x1c74a496d800e 0x25de0038a8292e3 0x36024c1c0071bad)) (q (w 0x1c0354985800e 0x262e0038dce80d7 0xb52494c0071251 0x1c6c742d5800e) (w 0x265e0038cba931f 0x122a249c0070925 0x1c453448b800e 0x1560038054914f))) (q (q (w 0xb9202ec00700b9 0x1c65c42e5800e 0x1e0038ed0933b 0x139a4d2c24106a9) (w 0x145c27049ab899a 0x112c5b284cd0862 0xe941d384fb09ee 0x15742bc8ec501d2)) (q (w 0x9c414b8d1a935f 0x9d476949b58026 0x6e446e49bb861a 0x1dca4b6c2e512da) (w 0x3e4049414b8296 0x1d024e2cb670ee7 0xe6473249cb86c2 0xdec09b888e939b))))))) (q (q (q (q (q (q (w 0x3e41a549cf87e2 0xda41f1888f13b3 0x27e61af8b0a87c7 0xfe2453c3bb114d) (w 0x21dc1bd49fb919a 0x27fe36f8cf893fb 0x242405280af0e51 0xd4c1db88cd1372)) (q (w 0x2961b482331466 0x22d2501c5131d4d 0x135c3064a05919a 0x1836120823b0c2e) (w 0xca2505c2ed0d2d 0x4ba506c93b1c3a 0x89c2f58a1184b2 0x2f5419a84230cae))) (q (q (w 0x285e367839f1896 0x2743904a2781d2 0xd6c17f8e82946f 0x292e0dc888e948b) (w 0x29a618183050031 0x29ae16e809d0e45 0x10545e5893f09cd 0x19342a98aee94e3)) (q (w 0x2e8a539cd8b1b0a 0x2cd4539846b0a96 0x20c41c3861b1ab2 0x1fa2541c81701a6) (w 0x231a549c0390112 0xda453b4aa1921e 0x205c16088be94ef 0xbb430d825f06d2)))) (q (q (q (w 0x262464f88c7044e 0xf5c0b3821c954f 0x294c0f88aa7110a 0x212433888af0672) (w 0x16dc201421d85ea 0x212417a8aa0954f 0x7c41ec842c9543 0x179255dc5b314a6)) (q (w 0x294c37f81f10c6e 0x2a8455d88cb0dce 0x2afe0398bae9577 0x235c5508abb1662) (w 0x2b2e158865e958b 0x150c2d48a950bda 0x101418d85db08ba 0x1f5c3a687991b22))) (q (q (w 0x37fc39d876114f6 0x7e40f983171c46 0x18242128a5303e2 0x22fc0398baf1146) (w 0x170417a86710206 0x152c539445d8c36 0x34c6ac8a711062 0x228c529831703e2)) (q (w 0x1cbc40b82f51832 0xcac4658ac9110a 0x2b1422e88170c36 0x212410e8aa11576) (w 0xc5c55b8a828f33 0x117417a839f110a 0x8745508abb158a 0x1e6445f421d9092))))) (q (q (q (q (w 0x23ec418421d843a 0x6418e830b01a6 0x304c4a38cd503e2 0xbb45858ae90c36) (w 0x270a22ec35d0e5e 0x344c4d080190192 0x31c467d80931516 0x2c2c6098ae908ba)) (q (w 0x21cc1ae82ed0e5e 0x117630d8817043a 0x27841ed82850639 0x22bc4188b6b01a6) (w 0x145c2714799950a 0x25c247dc4d50a96 0x35642eb84d70412 0x186c32385b51642))) (q (q (w 0x152c2df88fa9507 0x1e645418a7309aa 0x1b7c22e8885060e 0x205c10e88731092) (w 0x241c01f897888bb 0xea41ae82ed1666 0x356c1cc8ed5110a 0x30f428d883114fe)) (q (w 0x27bc62e86430f56 0x117446586e7152a 0x22bc30d8a850f22 0x87443988490ce2) (w 0x3254463445d902e 0x223222ec84908ba 0x2cc422e479991e2 0x89c1838ef088bb)))) (q (q (q (w 0x19c437f86a30be2 0x235c06f8a9e91f7 0xc5435689c3117e 0x241e45183610ce2) (w 0x364428c87511d61 0x18dc2ef84051b0a 0x235c6ac842511f6 0x241c0f881f9117e)) (q (w 0xd8408188af0c36 0x228c3048607118e 0x117410e88731092 0x1b7c48e845c91f7) (w 0x1cc47d821d10e6 0x21242898c95118e 0x1fc247dc8fb08ba 0xd8411d83510d82))) (q (q (w 0x87443986df08ba 0x164216490791f6 0x29ce1b087e50cda 0x21cc47d890701f2) (w 0x231a47dc45d043a 0x241e216899f0e36 0x241c0eb80590c21 0x1bfc31b8d3a8c23)) (q (w 0xc6c38a49078c32 0x1eac568879b0637 0x196c4f786ad0c86 0x158c60384f90cb2) (w 0x235c3048425183e 0x267c46389071146 0x22bc06f88bf0c22 0x18461af86e70ce2)))))) (q (q (q (q (q (w 0x196c356831b15a1 0x10943388c0709f2 0xc6c60b80ee8637 0x3ac43b785651d6a) (w 0x27bc32187ab0f36 0xc6e2b1860918ba 0x22bc45f88d7183e 0x21cc1af81030ce2)) (q (w 0x232c33880c31146 0xd7c12089b6953f 0x19c40618611153e 0x18462e088731196) (w 0x184446586e7120d 0x212410e845d11f6 0x212447d88cb1bf2 0xbfc1ad8e72843b))) (q (q (w 0x370222ec21d10be 0x18460f58ed708ee 0x24c70e805304cd 0x1cac33c86810cd6) (w 0x18444d08ee70e4a 0x270c1e280f701f2 0x87442f835b0dea 0x38744fa46118dbe)) (q (w 0xd3446480f700a6 0xd6c17f861106a2 0x184610e885f0dbe 0x184446586c90185) (w 0xd94739445d88ba 0x117443986cf0186 0xc8a308c21d10be 0xc0430843918722)))) (q (q (q (w 0x11f2308c21d10be 0x386442f46798602 0x150c34f4681843a 0x249c48c84e291f7) (w 0x228c0f88df2920f 0xc043518513064a 0x217c37f8367120e 0x72c5754907843a)) (q (w 0x28ae30e8a2a936f 0xad447386890b71 0x186c2ed85d904ce 0x1af41818a69009a) (w 0x117410c83250d82 0x87442f83670c22 0x231c3208906856b 0xe4215ac849056a))) (q (q (w 0x3dc442f439186c6 0x1864538445d843a 0x81c1b183248c23 0x8d43f746898606) (w 0x18644ca47ef865a 0x28361b18a0c920f 0x1cbc67b879906dd 0x29a61208d1c8f33)) (q (w 0x232c54fc39f09d5 0x221411d88731592 0x2a8615a881708ba 0x117444289d31591) (w 0x87442f82b5102e 0x19045b689f69577 0x2b2446382ff06b2 0x117444288491576))))) (q (q (q (q (w 0x87442f82b5102e 0xd641924aa19542 0x247c72a4ac585fe 0xad440b821d10be) (w 0x232c22e8885073e 0x1a0456288731542 0x87442f8aa11196 0x21401e80b48d03)) (q (w 0xae420a841b0996 0x1cd44f786370bbe 0x186c6ac8abb1196 0x87442f845d0432) (w 0xbfc1ac8ef0816b 0x231c4cf88cb1592 0xad440b8849016a 0x87442f845d110a))) (q (q (w 0x359c2f240b58d02 0x37ec46382b98432 0x212605a821d10be 0xf14550c3590699) (w 0x212446582dd1592 0x217c18080b50d02 0x205c22e8885043a 0x2247ab40b5856a)) (q (w 0xad65928110843b 0x1bfa22ece690169 0x34c18b86a71522 0x2d479482b48d03) (w 0x2c9408b42b58206 0x5c4475809b1e52 0x9fc1ed83d70552 0x231c15a8103016a)))) (q (q (q (w 0x217c06988af0d02 0xad65b5883108ba 0xa643178d451b15 0x117605a806914f2) (w 0x2d414b84d90031 0xb8c58a845d09b3 0xf4408182b5016a 0x117615a80b5071a)) (q (w 0xad422e821309b1 0xad61e880b50206 0x32da22ec30b0acd 0x3dc4e144d98c3e) (w 0x84c00c8a990acf 0x30c05a81f1040a 0x19c41e882b5102e 0x2d9c0348d548d03))) (q (q (w 0x38544618ddf0032 0x212605a838d052e 0x377c12e804d0031 0x17fc19d8399044e) (w 0xa5c1c6884901be 0x22bc17a85951062 0xad440b80c3016a 0x2126338868107a2)) (q (w 0x272c1138e77117d 0x21cc18383c51de2 0x1a0426c88a31092 0x205c06180b505c6) (w 0x1a0633883d1056a 0x7dc19d85951bed 0x22bc52983170046 0x1d82424c2f50ce2)))))))) (q (q (q (q (q (q (w 0x294c0fb80230b2a 0x21cc11388489533 0x205c463868106c2 0x260c5884849856a) (w 0x381c6aa86850126 0x1340348a7904c2 0xa5c1c68ddf0032 0x22bc42485951062)) (q (w 0xf4406180b505c6 0x1a041b088730ce2 0x165615a8817118e 0x294c18b814b0671) (w 0xe640a5c2f50ce2 0xd8443988af0b2a 0xad440b88c70d02 0x1a041b08873156e))) (q (q (w 0x165615a8817118e 0x182445f88d71c2d 0x98401f80591146 0x205c06182e31526) (w 0x101433883d1056a 0x165410a861b15ae 0x225414e4681816a 0x14c00c829704e2)) (q (w 0x2d3a342c0b5009a 0x34406b809503b6 0xc441888950032 0x2d414d829d071a) (w 0x9c420f80188063 0xe6c1ce88f90062 0x26cc1b088730296 0x205c17188af0d0a)))) (q (q (q (w 0x186c56b864f056a 0xc605a8595042a 0x2252342c3610acd 0xa6c14e8085071a) (w 0x19cc342818b0312 0x30c17180310026 0x19c41e882b5102e 0x193c30d821515ae)) (q (w 0xc634080b50b2a 0xe345a488c31bbd 0xc4734885e8187 0x22040ae4031816a) (w 0xafc34942b59e12 0x854327861b0536 0x19443248da08b2b 0x2d41c9848b00d6))) (q (q (w 0x362c78d8f2e8917 0x1a0605a86510c92 0x1a0453c82930031 0x22141c982df0916) (w 0x6601880b5052e 0xc444288f71a6d 0x205a149c2f50ce2 0xa4c439848b9e4a)) (q (w 0xe641d7887710e6 0x644188031110a 0xd740698efc8527 0xa4c59d83f1102e) (w 0x221405a838505be 0xa4e00c88310062 0x21cc00c848b1061 0x51c50f85308917))))) (q (q (q (q (w 0x355424d88950012 0x6416f831503e2 0xc4442838505ea 0x9b41bb80b504da) (w 0x6e448481cb07ca 0xe1416f848b00aa 0xa4c0188885016a 0x3aec151448b90e6)) (q (w 0x221416f89ef0c6e 0x232a24dc0b50062 0x205c069849b0e5e 0x6441881cb014e) (w 0xd7416f83af07e6 0xc444280b5070a 0x5ec0bc899a8397 0x22d435889d48937))) (q (q (w 0x72c24d81d50126 0x122c1d7830706ba 0x2d41c280190526 0x217a00cc031110a) (w 0x2d41c28019141a 0x1a0a00cc031110a 0x25ea018cf011cc2 0x2d648482370232)) (q (w 0x1d459983d705a1 0x1e608a8b7700f2 0x323a08cc38512d9 0xc7401282f705f2) (w 0x324c31f8c7d062a 0x111421f84e48397 0xb4648c8da48527 0x1aba21fc5550f4d)))) (q (q (q (w 0x2f9c54e444589de 0x122e54a85370a7a 0x3492277c5b51ca1 0xb8c58a8a790c92) (w 0x12cc29e85848a63 0x1a0649b84e28aab 0x383a341c13d1a8d 0x28c5ff48179946)) (q (w 0x15aa418c5850afe 0x25f42fa811509e6 0xb3c32f80750136 0x1f1c3c587db03ba) (w 0x23d452a8a851856 0x14dc78c874308ca 0xf6c48182a90a7a 0x2dec12880d51ea6))) (q (q (w 0x13ce0d4850b0ce2 0x1bac2408a850f4d 0x1c042c28c87108a 0xf6c48184f30e0a) (w 0x13ce28581a916f6 0x6a42c280a317ed 0x30e23c5c2a90a16 0x21165bd8c870a7a)) (q (w 0x212625184a70bd9 0x3dba42fc5031025 0xbb453b487380e6 0xd84529886c910b) (w 0x164130826503e2 0x95612a87169147 0x294c3cb8c9d10d9 0x98c0f882090436)))))) (q (q (q (w 0xb24521882b04aa 0x164442887f1146 0x142c76e42558c36 0x674446882a9147) (w 0x12942508583031a 0x21fc45d88110032 0x954408850b1146 0x2a5c43988bb0032)) (q (w 0x17d43048227113a 0x129c25186711092 0x22cc302884884ab 0x2a5a12ac67104aa) (w 0x13fc27a48738ce2 0x80a457c4a50946 0x22fe47c83150046 0x231e44e885f1155))) (q (w 0x1aac2d48911120d 0x231c12a85ab1166 0x129433882550d52 0x13d4354884884ab) (w 0x232e54b88ba918f 0x133425089df0af9 0x19c446bc8ab09ea 0x23de28484a50946))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1153061708849668198),(3,9445602263833815474336),(6,128657491853445),(7,1153051262348558529),(8,140200686035098),(10,128657491853459),(11,128657491853475),(12,1835104),(20,5571448186699267104838),(22,68916741657339590744653977),(23,8560081978854546219141),(24,77380661200134150908846116),(27,139654554108007),(28,15638241382),(29,828762948562387046),(30,1144045712696524903),(36,7969822190145161535621),(37,28110772063615235758661640),(39,1044945627757355141),(42,1153027620096835737),(45,900803498022609028),(46,1153027620096901280),(50,869294795788623926),(53,869289846644121754),(57,1630311),(60,3389833063860107213990434397728939787367284740),(63,1824000733125787664),(64,9445602264933595455648),(67,396345906414428165),(68,15369789542),(69,15772442726),(71,1787984580960206852),(72,90716957892709),(73,11678236816),(78,17114718310),(82,9076843025493803688089),(86,1044936279761125521),(88,12819243169),(90,58337460022480482633785497),(91,66800715568068329194348677),(97,77077728656364053976031379),(99,9076870068534930620518),(109,1026939476390772901),(110,35667407319725722147635222),(112,124258102992998),(120,688330328327437770552456183826),(122,9076870068534930358374),(126,86871620378770),(127,100066162573463),(128,7969822202239789449352),(132,3283813213184631152665),(140,1153027619828375705),(144,1067481769849749549),(151,1071984267951915110),(152,3579091737048036646929),(154,945856537733341331),(165,351316509224001589),(167,30528254876060956382961680),(182,4686004453566807531547),(183,4686004453566807547935),(192,135252883726493),(195,9076626847213796245663),(196,819750800901554279),(197,100067035111527),(200,9445602261634725052576),(208,572022030372397118),(214,193137990638882247014594314256),(215,237708063293524588113074257936),(216,237708063957665923211175624720),(229,468429891416006692),(235,15638012006),(236,128108474212454),(241,9445881483711371288601),(242,35666780062882019517046803),(245,128654404575399),(246,75566239552130970010542236),(256,35737819275309),(261,8117553784116233937053),(270,129757741654118),(271,15369412781),(272,38386641751037957797814297),(282,11208515686),(284,11745419366),(285,12282290278),(286,100616522457190),(287,100617059221606),(288,16577388646),(295,65288156192370655362474034),(296,29319698103928238987485204),(298,6912860213),(300,1908838),(308,6044420535703748113821091779346467),(320,990891434562527276),(321,7969939305727786393778),(323,1053939631060721826),(324,6778749005),(327,292185285143130405016711774231),(328,9408884418821112406119),(329,115462748315847),(331,11611168925),(336,5608382211641445982232),(345,14967070936),(346,9224362932138836992154),(348,125906229125222),(352,391847256133115929),(360,115462211428460),(362,71335294196275858583560332),(366,17114783846),(368,828757450333233285),(370,9445602263833815392416),(372,9224434986983760363677),(397,11601817870820665671705157915838741206084698349592),(400,103366375415981),(406,15235047526),(410,34088551759894),(414,7564011842070027419788),(416,16040943718),(421,855785096552431766),(425,9076667379610375471257),(427,140203773485158),(439,77380661402803833608175772),(442,1071984267951890534),(443,104466222497946),(446,16040452198),(456,106115020243101),(458,1108014716117729458),(487,9445804950007443751057),(492,125907571605606),(497,9482495749231985606809),(502,125908846796933),(510,108312768168068),(511,109412279795844),(512,116009349562500),(513,124805442584708),(521,125909249663177),(528,1026932878649892996),(531,179226167279687),(532,179227241021511),(533,98530701312902803938115592),(534,1638599),(535,129757741342822),(543,2211045117290069552535895816839186),(546,36876591371252581406228503),(547,3984965150914137309189),(549,3579091737044815364113),(551,972891882211803272),(558,9076626847212990832787),(562,1824016129241759820),(563,53330676260889),(564,112710814679172),(567,103366375415961),(568,125907571605657),(569,8560320694924705423522),(570,2576158204948905274243567503949862),(572,1148545463496523878),(574,972887482822967449),(577,972877037260972178),(581,4685909886771397009453),(582,7248551965),(583,1153052362061488304),(584,1026939476390772868),(585,8117436682278578372748),(588,61964385023750113577926813),(589,7010609525906927263903),(591,1031443075414007910),(596,218256615178269),(597,56631627194404),(598,58337681405931214381228185),(599,7010591510957521068184),(602,274854729019146898384798203934),(604,1513254010118275088),(605,9408965492959381577830),(607,129207984627762),(613,1008921229187940496),(617,1787978535861379090),(620,905324691983728793),(629,69825834000446),(630,9445881498006969516134),(631,8707921674610911125524),(632,12953493677),(633,38085074491528537723805721),(640,454892702778204165),(660,995399983871271059),(661,67103463608376590943387805),(664,628939433350897161559593754750),(668,574464024742419781414476505113),(671,118759538204825),(676,8781505959783715651686),(680,1071984266945257574),(682,436897547534540832),(684,1071967224515027046),(691,1148519072331407507),(692,12913288357932669026334),(693,12913288357382577635358),(698,123160269373598),(699,139652943790238),(708,9408902454660233035878),(712,1062975419899781222),(714,9445764393419863875757),(726,7248388125),(729,140203102093414),(732,1153061709117907046),(733,8560113499103262998630),(735,125908847050953),(743,887268507200036900),(752,1144045712696500327),(754,129757741351014),(756,1108014716520022118),(763,9445881511200907837542),(764,9076829499850306502758),(765,1108011415703437414),(766,11611168870),(767,34088551882774),(768,15772000358),(771,463926291855745069),(774,9224403462336795770982),(775,1031424930250670182),(776,125908846977188),(777,1044943977483362406),(778,1148542163283918950),(779,1126025815018365030),(788,4095636605957378244654),(792,1062977070777794662),(797,29140078239749),(814,1648378493627318318),(815,1648386740300103726),(816,1153061708111528038),(819,855784544783220838),(820,85769893765148),(822,828762947354427494),(824,974901),(825,15369347174),(828,118760679055513),(831,1153052362329661542),(832,990910678029410461),(833,9224358429638721380509),(834,140200014717075),(835,125906363768934),(836,12953493667),(839,4685909886770591670297),(847,6174646317),(878,1108016365586137190),(880,828762947690086502),(881,8449433028613221974118),(905,69826371108926),(906,3837319124235667931153),(907,1044961021121560729),(909,125907370434662),(915,1153061708313116862),(916,7674638256168789745804),(923,3689546993468761587716),(924,7181475932),(925,216056316706820),(926,218255339962372),(927,9408740302525538148403),(928,855785096552530022),(929,1806001730732277836),(930,1783468336479453200),(931,855784546662498406),(932,1842015131635269648),(935,3252489),(936,3350793),(937,124806919266468),(938,1751943139087859728),(939,1765453937969971216),(940,1801489334743490578),(941,1805986334616305680),(942,3187055),(943,8707732492637753811089),(944,1254504710997364850692),(945,3219733),(946,3252501),(947,138004682694758),(948,3350805),(950,3252503),(951,3350807),(952,1108016365787439206),(953,824254399589310608),(954,3350811),(955,38387121451959413991743506),(957,3219749),(959,3252519),(961,3350823),(962,3219755),(965,29319845731924024863629337),(966,3350833),(969,23576414949483170154922000),(970,3350847),(971,89070240825423),(972,9408947469215828770988),(973,3252549),(976,3252551),(977,855784546460942438),(979,32947139744651717431099436),(980,4095654622005155168302),(981,1783483732595425356),(982,32040076413534073967443996),(983,1769972933713313868),(984,1837526928123871308),(986,21103644608691702721597055422102224912),(987,100617461989529),(988,900808995714924616),(992,1108014716520284262),(996,774708206148550700),(997,2875675),(1000,16577659007),(1001,1144003375592931454),(1004,1026909785281298532),(1007,729668911339962396),(1008,495223168175012604337488887830),(1009,89070240825430),(1010,140201021595750),(1011,810737003167514676),(1012,1148545463496261734),(1013,8412489973376875855908),(1014,9408947492306915049574),(1015,17114095718),(1016,140202900643942),(1017,8449514118697630974054),(1018,855785096552513638),(1019,1144017671794630782),(1020,1148547111690059878),(1021,140202900766822),(1022,1153061707239137455),(1023,110514207752337),(1024,729663412841750553),(1030,729666712316706840),(1033,35667112131297494145056841),(1035,14610307750669568393294),(1037,1148517972684840985),(1043,864780198695960640),(1046,1053962173263609884),(1048,2150175606163239298660135277543456),(1050,38387896309796549945917471),(1055,819744202422255670),(1057,4649079464410648657936),(1058,119687567288489461315674144),(1060,531481937547378767),(1062,846776789799190556),(1066,1126003272882331807),(1069,495231632795855984555747049604),(1071,4353895523839958990921),(1073,8707800064223880511621),(1076,15905595421),(1079,1842001386934575125),(1081,8523472949),(1083,12953575568),(1085,1126000523767685264),(1088,9224218811452062122128),(1090,1044945627421917337),(1092,122607426191521),(1094,140200685863069),(1095,12953460894),(1096,8043699256026075586624),(1097,2211045117290069408411910976716804),(1098,108312365498509),(1099,6383343651911002882180),(1100,120957151887492),(1101,14765416580),(1103,131403519107230),(1105,53331616079897),(1107,140200686051481),(1110,11879686302),(1111,531478088182808655),(1112,436900846807654432),(1114,9076653868811560362128),(1115,140200686117008),(1116,1044950024864448657),(1118,70125815077915212482134149),(1119,88255274428409791583191074),(1121,17114325136),(1123,292185285143112391168226877510),(1124,140200551833744),(1125,17046618191),(1126,106115691372688),(1128,70125667436400930001584260),(1129,1031445275444134089),(1130,10201342041),(1131,59241719029619071822454854),(1132,3579078226250094084125),(1133,3468384250457521315862),(1134,106114751766686),(1135,14698307716),(1136,120407396147332),(1137,1031443074273157284),(1138,900819442350571592),(1139,1450142),(1140,108314177724548),(1141,2877912777172151681040),(1142,1153052362061652113),(1143,11878801470),(1144,106114550341789),(1145,1941626),(1146,32039854985043495507607556),(1147,882758858580762677),(1148,3691421716),(1149,5167751197),(1150,9445795941157780619409),(1151,53330676531229),(1152,116010624786578),(1153,53330676531225),(1154,1044936279761035409),(1155,125909249630372),(1156,106114550341785),(1157,14497235037),(1158,14765555891),(1159,55528894382125),(1160,11073396786),(1161,7379566928120584175644),(1162,436900846807285789),(1163,8560230599291517042833),(1165,1941725),(1166,74357387487973486938742937),(1167,12148048029),(1168,23576710020813959689478148),(1169,617041529609068566),(1170,1153027620230914201),(1171,14161477813),(1172,9224362932137696141459),(1173,14765719699),(1174,13423018073),(1175,77379812776014148785176721),(1176,1004372544080232558),(1177,35737349365785),(1178,2393579372455331024838282736435204),(1180,1992455546986249207812),(1181,103366442524819),(1182,16846201029),(1183,1044961022195687588),(1184,14497235013),(1185,1107986125795123352),(1186,32039854985043496313012240),(1187,905324692453490846),(1188,1153052362061512897),(1189,7416419880578258722952),(1190,128106527227976),(1191,1049449226176331828),(1192,1153052362330144961),(1193,8412440461270913384512),(1194,97866870866067),(1195,38387748641263419956707350),(1196,124809335472324),(1197,8707908163813305417929),(1198,56631627382820),(1199,905324691849511070),(1200,101715093749812),(1201,1026920231916568620),(1202,9445881521099733450896),(1203,11878793260),(1204,1256553776073105426),(1205,15235481796),(1207,14765744344),(1208,108312969625746),(1209,103366442524835),(1210,574473093789347045242760659076),(1211,9408744802284324929702),(1212,1044941228704391304),(1213,106115154436246),(1214,436900846807425041),(1215,8818075149170713051174),(1216,855785096552407190),(1218,128657491828933),(1219,262472608100391528860559532077),(1220,34088551882790),(1221,1031440325292630162),(1222,9445881521099196866743),(1223,1130524466507784349),(1224,70124486552012696202944549),(1225,1107986675685154966),(1226,1044961022799585444),(1227,9371729704300569567350),(1228,135802438254746),(1230,977387234293719193),(1231,8523653165),(1232,140200014856346),(1233,128105184821300),(1234,7010587004609114587238),(1235,1044936280767832200),(1236,572022031244599351),(1237,14765555795),(1238,8560320675683251806344),(1239,299481052059563310478763440162885075394585),(1240,1148553157863170223),(1241,125906430828680),(1242,9224353924939582382243),(1243,972883634733392017),(1244,1044936280432205960),(1245,124256559333539),(1246,15235514584),(1247,6778748973),(1248,101167352111254),(1249,140200082071702),(1250,55617339994316576826458245),(1251,572024229395619902),(1252,1955584570788981940228),(1253,855784546460967014),(1254,105014568083509),(1255,619028357324096069213833396381),(1256,9408708773487305965718),(1257,15369429173),(1258,1126003273217990829),(1259,33551602663467881345884206),(1260,7010591510957521100953),(1261,100615851286675),(1262,1062977070778040521),(1264,217710550695965),(1265,753715),(1266,1076487866639835272),(1267,1153061707910348975),(1268,553999935549767716),(1269,69825297104947),(1270,499958389490360388),(1271,1040492),(1272,77078097870493995576557746),(1273,10403119255),(1274,74355727132375418844512392),(1275,59380540940324),(1276,9408708772937080242329),(1277,77378373727311667630702736),(1278,9224241334948897964176),(1279,140754603065527),(1280,129208187396292),(1281,1031448572971917458),(1282,9076667379610442473616),(1283,69823350890544),(1284,10805059646),(1285,1153052362329948353),(1287,127558718603397),(1288,130855172620390),(1289,14765744197),(1290,1031445275444134093),(1291,38386641791570354578333718),(1292,38084041293692784118841360),(1293,106115221594276),(1294,1153027620230865041),(1296,1126006022332670106),(1297,884835),(1298,59380608049188),(1299,4685869359322553049113),(1300,486445941139406884),(1301,1031448572972007557),(1302,71334187369106840803901597),(1303,6161744002556537618502),(1304,125907840114851),(1305,1107989974287311011),(1306,1153051260939215024),(1307,9445881521099733975142),(1308,8117414164280642871429),(1309,125357748953229),(1310,35738288889881),(1311,292180448849484069200078495783),(1312,1031430430157873330),(1313,53330676416541),(1314,1031424932129742981),(1315,4021714505178561273877),(1316,531485236082286662),(1317,106114751668377),(1318,4353895527688249614374),(1319,391847256133091353),(1320,21103969179243074555277377280701726750),(1321,3691421732),(1323,59379802349604),(1324,9261121310098747441318),(1325,972885284001063076),(1326,14646953510047129419780),(1327,9076653868811560337545),(1328,30240126844950),(1329,1941596),(1330,12148121764),(1331,9445800448059164459184),(1332,869295895434543206),(1333,1153061709118160998),(1334,8188076061),(1335,864795044451188764),(1336,1044961022396932260),(1337,1148518520897871974),(1338,4989995228812229313033366214991942),(1340,8707709976289488380037),(1341,213857293451268),(1342,8117414164280441512081),(1343,69826907979838),(1344,4353868500592994476102),(1345,135255702675634),(1346,218256615251993),(1347,145687572529156),(1348,846773498580066444),(1349,131403183644834),(1350,1144045712361414830),(1351,6174449684),(1352,4021845114515557163033),(1353,140203101831270),(1354,1040476),(1355,8523792463),(1356,30528254885072003525681170),(1357,14831493156),(1358,27203708975713964217704478),(1359,69825834000439),(1360,9076653868811761893542),(1361,633895425966095133300089233584),(1362,869298644145586204),(1363,125909316288644),(1364,1076482915011870838),(1365,8227927965295285297234),(1366,1153052360249286801),(1367,129757741613220),(1368,1810559),(1369,100616925110425),(1370,14610312257018176045100),(1371,11073413173),(1372,9445602263833278415001),(1374,7248552027),(1375,125907571515495),(1376,10671562899),(1377,10335994003),(1378,12282405028),(1379,38084041298201331548536848),(1380,1148517972080861209),(1381,1648386740300103743),(1382,127558718357677),(1384,38387305910397901178519568),(1385,4353679326865300561939),(1386,1126035709280878762),(1388,1153061708850094270),(1389,8043699254927570608275),(1390,1058450378654671021),(1391,1058450377983500445),(1392,982961267046057394155825545220),(1394,972888032779960473),(1395,1810554),(1397,972878685320454289),(1398,1004372544080232510),(1400,1126004373065146531),(1401,100616052613267),(1402,8523710556),(1403,486445941139087396),(1405,120409141117075),(1408,4353823444802960932889),(1409,140203706269879),(1410,1157531217576067100),(1411,35666780062882019517325337),(1412,4353927054535982620710),(1415,172883715516359266454637735780497504747524),(1417,140200350507178),(1418,923341289315139741),(1419,15906521293),(1420,120960373596301),(1421,7748555852247528218794),(1422,218256615301124),(1425,109961364119641),(1427,1144024266716463193),(1428,900819991233503286),(1430,1058473471150235812),(1431,999920078253867162),(1433,396351403905458184),(1434,127558718038149),(1436,17047126135),(1438,869295345007591577),(1439,74356059178275094559613072),(1444,8707655931444088512657),(1448,16846127320),(1449,743153319124181090),(1450,12215083159),(1451,14757827656764711682078),(1452,8523620381),(1453,1053962173263740972),(1454,1053962173263904832),(1455,1053962173263806516),(1456,8560194579841018003609),(1457,4353895527687310065702),(1458,3763460089245669244944),(1459,6789185531782209126533),(1460,1053962173263822902),(1463,32039854998555396720361488),(1464,14610393306415957008400),(1466,572024230804463647),(1467,25993897523213369436422148),(1468,110513066713241),(1469,53332220174368),(1471,106115490046133),(1472,396351403905458196),(1473,14462819353826146312208),(1474,100067638698036),(1475,53330676416537),(1476,8818295833249102749794),(1477,1148524020133961878),(1479,35737819144217),(1480,11788391926418074075545604),(1481,8449590678241492107427),(1482,14610172622886114959385),(1483,7969939255144815042658),(1484,425883413369146834369548369936),(1485,53332488683599),(1486,4501537023824492797987),(1487,1157550457016320096),(1492,1153061708850094302),(1493,499958389288804420),(1495,125907571884185),(1496,572022030103961662),(1497,4501537032622733451283),(1498,1044931881579372553),(1499,1153061708313116735),(1501,77380034168492421826535621),(1502,15089873544343584096289),(1503,69217681669002059599462444),(1504,9445602261634590810272),(1505,572024230268117079),(1506,9445602264932588716189),(1507,572024229194113079),(1509,1044961022128496804),(1510,216057726263300),(1512,129203757678755),(1516,38387305919409498479984711),(1518,571992890495377430),(1519,1126004373065015443),(1521,8707854107422362206348),(1522,16846201052),(1523,69825498456095),(1524,53330676473887),(1527,115462211403929),(1528,125907034931381),(1529,14765719731),(1531,240188176235921611682650202128),(1533,35667370430758769427931209),(1534,7342335617775384059926),(1535,32040113316027771239383056),(1536,115462211051653),(1537,572022031244836955),(1539,33249297426088779860983830),(1540,292187098568775836954656432198),(1541,5054876298941544603718),(1542,38387933023129164310626320),(1543,14647169698224553762867),(1544,3984965149814424313933),(1545,8560320675683251912867),(1546,486445941139406916),(1547,3557007379),(1548,633902372935540777143270563865),(1549,436900846807261209),(1550,1044943427794681989),(1551,3732416491514034475475223639154761),(1552,314468809833471633321965903888),(1553,125908847100105),(1554,454906446874968093),(1555,193134666092882810383789850628),(1556,38387121451959413522022416),(1557,218256615178265),(1558,29139474292761),(1559,554002134774620228),(1560,12349513892),(1561,1107986675685179536),(1562,262472608100391528860559532080),(1565,1783492529762345038),(1566,745501),(1567,794715),(1568,16577659076),(1569,1031449121452834983),(1570,99517413433497),(1571,8449496083956478656540),(1572,3247018800379179769864),(1574,3800421132487614578713),(1575,14497235066),(1576,14462814860124271362078),(1577,35667112131297494144983062),(1579,14497120349),(1580,981896880563921043),(1581,29319329110498870263422992),(1582,876589),(1583,99516876472406),(1584,29140413898787),(1586,436900846807162889),(1588,57181383196717),(1589,1459221259950268425),(1590,9445602263833278390425),(1592,8560190076241860485272),(1595,91882088771732427979923472),(1596,1787984580960362514),(1597,887266307975061540),(1598,468429891147571236),(1599,14610172622886114959389),(1600,8560320675682781962373),(1601,4353900032388126613551),(1602,864790645331607616),(1603,119687235224578136406892576),(1604,972878685253345416),(1605,7969817686545936883848),(1606,1044931881580167207),(1607,2804229396312455528452),(1608,9445881521098995540151),(1609,7248191524),(1610,6778429485),(1611,53329870954521),(1613,1004356049123409949),(1615,55529028624429),(1616,57181383073837),(1617,876645),(1619,38387453524891685003911241),(1620,109413689352324),(1622,463924643527991334),(1623,3246955748884884955141),(1624,120959769542809),(1625,292185285143085369019565654038),(1630,7084364974254185283648),(1632,1148555360443310255),(1633,1031425481550102664),(1634,941305654743367768),(1635,12349513885),(1636,262470492037476323446537682960),(1638,12282405021),(1639,1144013822228578430),(1640,9445777915215808602288),(1641,1126006022332670122),(1642,1031434827935907973),(1643,572024229798092847),(1644,14765555859),(1645,15235514564),(1647,8560118009301302313093),(1648,1044936280230731909),(1649,1044936280432230533),(1650,1148519072331612335),(1651,1148518521703170199),(1652,436897547735506969),(1653,101167217803411),(1655,10537320595),(1658,869294787264872476),(1660,1153061708850118839),(1662,69826908110942),(1664,262473817026211141840735059986),(1665,31435650374687562141933576),(1666,1783492529426800718),(1667,990887036314607756),(1668,828762947690160278),(1669,3579082729848782200849),(1672,12282405037),(1674,135252279746735),(1675,70125077064031577861980292),(1676,386269332112014665571836854288),(1678,1107991623554752678),(1680,1112518865903722660),(1682,1144042962843959422),(1683,3837377684774920298501),(1684,63475874371180876157657220),(1685,125908578615497),(1686,1144003374653358099),(1687,12282404997),(1688,140202900865207),(1689,9371936876480968237182),(1690,628911625031406149845175746576),(1691,106113140965521),(1692,125909316739225),(1694,1062977070777958596),(1695,1062977070777917636),(1697,1053962173263970376),(1698,120409140994188),(1699,9224227818652122194074),(1700,1062975420906373284),(1701,6778789965),(1702,688321261383786147337877004296),(1703,12617973941),(1704,3246919708542524096529),(1705,986392784616702109),(1706,846772948824260748),(1707,88520887820434),(1708,129208187396260),(1709,572024230804963375),(1711,66498447197157976588894340),(1712,680091924392255496),(1713,990895282853240989),(1714,55528894341140),(1715,1941631),(1716,120958292697221),(1717,6789226074625692434568),(1718,974956),(1719,118761014403205),(1720,67401968339036117913903126),(1721,69825498636350),(1722,465518653890705165458709717090),(1724,1044961021390069924),(1725,6346382552037966684181),(1729,12617949348),(1730,128658230165701),(1732,31435318297265438485389329),(1734,128657491853398),(1736,653663776060946523738429652996),(1737,14462598670296438546457),(1738,8634121187518869880996),(1739,9408970009756772901028),(1740,7010591510956984156304),(1742,140200014823574),(1743,31435502800738821360656454),(1746,120960373563591),(1749,77078097829965449234366642),(1751,55530236583981),(1752,240187571330339487295050465325),(1753,882795696650027141),(1756,8154348190872022229128),(1757,972878684850667653),(1758,122060556427421),(1761,1153061705090981983),(1763,75566940555442764048277682),(1764,1031432077344645253),(1765,1148518522240049296),(1766,314473646569893875051563532364),(1769,1053968221383311517),(1770,1053967671761666148),(1772,1053962173263577112),(1774,1062975421308838021),(1775,1148522371201867923),(1776,237713202408993703785947955224),(1779,7711207445555250249796),(1780,4827797863492606607893446817030214),(1782,120959769190533),(1784,864789545618538560),(1786,69826908110910),(1790,6789090952340602101822),(1791,1787958192144269316),(1793,7379400247656378327068),(1796,237708063994631475549702422552),(1798,1062977069368344687),(1801,9408663733091710558361),(1802,828748653367836817),(1805,35667370430758769427734575),(1807,6789226072975619637384),(1808,35667149065323534627414051),(1809,4353827965996116385811),(1810,1067472972145844310),(1811,1765480330611736622),(1812,110512529711237),(1813,1112518865903722669),(1814,12617965749),(1815,4021714505177285935108),(1817,85770430586966),(1818,16019927483509051410784274),(1819,1031443075883933894),(1820,1837535724686655533),(1821,35666780062882019517390879),(1822,118760746303633),(1823,7785057475544413298758),(1827,3579082729848245305361),(1829,1031443075414147208),(1833,1153047412648313005),(1835,99516876472364),(1836,851263895946756120),(1837,56826302738948949059715100),(1838,6678464537692285845532),(1839,619028055092605133460583301276),(1843,986392784616530067),(1844,1482925),(1845,12148121733),(1848,3556933651),(1850,99517748945029),(1851,463926292795432998),(1855,17614380564842424918034218487638147076),(1856,125357748199527),(1858,1026939476390387849),(1859,8187912221),(1860,121507645989011),(1861,61662227387347947641569304),(1862,128658230182104),(1863,6752319077326712242228),(1864,138004079018200),(1867,125908847100037),(1868,125908578541732),(1869,564561111473924030507882152068),(1870,4353854989794112364614),(1871,4353850486194484994118),(1872,4353854989794112364566),(1874,2576168112700718216385547412553744),(1876,2474746156930646931135429555568684),(1877,1108009767845642418),(1878,8634121187518869881037),(1880,1837528577391312941),(1882,4685905389769711788060),(1884,115462479839389),(1886,31435318297265438485323793),(1887,103915995889692),(1888,103907338846236),(1890,4685909891718998056985),(1891,125908578541749),(1893,1153052360450842800),(1895,990911776400056467),(1899,131403183644839),(1900,77380661150598405110907034),(1901,94019184214160),(1904,32039855021072293331976208),(1907,15034212507),(1908,9224480051020600803506),(1909,103366241173677),(1912,1148519072331612326),(1913,15302230123),(1915,9445795936211723428016),(1917,3247018808627530489881),(1920,1153051260469248145),(1921,35738289037351),(1922,882800644452352133),(1926,57181383008292),(1927,631420149132768903022609932435),(1928,30240126902307),(1932,1783483733065187404),(1937,8227927965295285297222),(1938,30240126771225),(1940,15369576621),(1941,8707908163813305417892),(1942,9408947493956987895987),(1943,990912327162527901),(1944,14610307748470075277357),(1945,3579019666808407171097),(1947,9445777926760882086064),(1950,19608181976366408559500213862661472272),(1951,130307430506668),(1953,9224430487233430438051),(1954,815241702708314136),(1956,7969939305727786393747),(1958,1360506088001935259430858445457955585840791586),(1960,4501537032623471943730),(1961,3556974611),(1963,129757741859017),(1964,12617949347),(1965,35736275525641),(1969,1787984580960264210),(1972,12953518261),(1973,15905841244),(1974,15906611327),(1976,1581237),(1978,12617949357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c435684f51155 0x16ca48cc4a50946 0x9542188937885a 0x128421a496d9176) (w 0x23dc20285090946 0x182c4b688b291ef 0x23de3388a9711ee 0x1ae411c85b90125)) (q (w 0x23b42168479025e 0x21cc45d809d0e5a 0x64218825504b2 0x8542f245b991ee) (w 0x23b617683f690e7 0x1e5a02ac2ed00a9 0x23de00b8015001a 0xe1c0e28ee713f9))) (q (q (w 0x1ff437a8cc10d6e 0x22340e4872f11e2 0x143e2878018911b 0x620e4c1c90031) (w 0x144400c47318e62 0x1cce39980188a23 0x622c6c58d0031 0x70c00c41c7838e)) (q (w 0x153e2a780188387 0x62396c72d0031 0x12f400c454d8a9a 0x15b62b68018897b) (w 0x622b7c56f0031 0x161c00c45718ae2 0x162e2c580188b0f 0x62261c4c30031)))) (q (q (q (w 0x132400c44c5898a 0x16662cc80188993 0x622c9c5930031 0x166c00c45158a2a) (w 0x163e2c780188b37 0x620e7c1cf0031 0x165c00c45478a8e 0x6f60de80188b2f)) (q (w 0x620ddc1bb0031 0x74400c41b7836e 0x7360e6801883a3 0x622d3c5a70031) (w 0x168400c459d8b3a 0x168e2d180188b43 0x622cfc59f0031 0x15e42ba40198b4a))) (q (q (w 0x132e2bc84ca8aeb 0x75228bc5790a2d 0x15e439a41d58af2 0x169630d8acc8af3) (w 0x36f239ac085132d 0x1cbc3fe496d8a96 0x1e1ae80068ffb 0x126a4c1c369136d)) (q (w 0x187c442449b82fa 0x265e1e28ed8910b 0x204a369c6d312ad 0xed43cc48138dae) (w 0x2d61b480b48f33 0x3ab20b6c6d502d9 0x152c105495788d6 0x266e36b885e8417))))) (q (q (q (q (w 0x1f820b4c16902dd 0x141460c416f8cd2 0x1f8636d8f3c8cd3 0x24d24dbc6d1183d) (w 0xdf434c46d98db2 0x204249ac093111e 0x277e289850f1146 0x231a506c4c30d35)) (q (w 0x231e36b84a50946 0x232a24fc50f093d 0x231a50fc6cd0b66 0x231a50fca1f0c12) (w 0x1f944364a558c16 0x13ec54b80e91176 0x287c4598a5594aa 0x204444e842d0d9a))) (q (q (w 0x13f4288850f1156 0x250253bc4a50946 0x128427a8435099a 0x2aee28184a50946) (w 0x1672566ca770c16 0x3b82567c4bd0a9a 0x1f403d8077159a 0x22cc230845f08b2)) (q (w 0x1b347704acd913a 0x1ec03b8acd15af 0x118422f845900fa 0x1c9c36688ca959b) (w 0x2a8c1a080b11156 0x167400c854711ee 0x2b3c56681d70986 0x1b2c4244acd94ee)))) (q (q (q (w 0x22cc56686050b56 0x2b8e3648a96959b 0x1674500854711ed 0x2b3c26184150c32) (w 0x138a566cacd14ee 0x2bbe26a8ae98a8e 0x18244558503118d 0x2bbc47b8ba905ba)) (q (w 0x29dc5678ae31176 0x238a463cacd113a 0x238e2dc88590432 0x15b40f18d850b49) (w 0x20443678a971176 0xd8c1b3886d10fe 0x8646ac88c706b2 0x78e30d85b910b2))) (q (q (w 0x13f42168a1f1155 0x78c4714a1f8862 0x1dc56b41e3943e 0x117c22c807d00f6) (w 0x14b427048e388c2 0x2564209452d8a4a 0x280429688f70a9a 0x104e28784150c32)) (q (w 0x231c20981e31139 0x22ec5c5886c83c7 0x13ec54b80df01d2 0x104e28384a50946) (w 0x13b2424c5ab1091 0x22ec2b8884911ce 0x78c45984c3152e 0x22724acc8c711c6)))))) (q (q (q (q (q (w 0x22ac47189591576 0x204452a889c92b3 0x13f4288850f085a 0x129425188ab12b2) (w 0x256647181e31166 0x287e34c824d025d 0xd04049856f11ed 0x11542088a1f06fa)) (q (w 0x143c4638e3d089a 0x15342d34a1f8986 0x24c296817f11ee 0x143c46380570886) (w 0x115c15989848887 0x143c463837d0886 0x115a159ca1f0986 0xb6c2b78443130a))) (q (q (w 0x231c159869911ce 0xace50f84c30a1e 0x1a6447385711195 0x227426182b30682) (w 0x2564301860b0c0a 0x231c47181e31166 0x2b8c39688ba83c7 0xc0c3cb41e383c6)) (q (w 0x182449b42b3860a 0x22ec21a8415113a 0x105444e8509152e 0x78c25184a1080a) (w 0x129425188d6860b 0x13fc770444383c6 0x1f403d80770a5b 0x78c230845f08b2)))) (q (q (q (w 0xc14463c4430adf 0x232e5cd81e2860b 0x212246bc5351961 0x142c22148498c0a) (w 0x235c46548e383c6 0x15be2b788e31022 0x22ac27184cd115d 0x227429a86150882)) (q (w 0x33f421a857d1176 0x129c25184a11092 0xc1445981e3094a 0x1dc230ac8c7080a) (w 0x135420089850682 0x22be20b86b509ae 0xe4427189df10fd 0x78c29a85411056))) (q (q (w 0x105c15988af1736 0x180c3058605113a 0xc1445981e30c2a 0x93c40842b3918e) (w 0x21b419d88ab01d2 0x1fc448c8441044e 0x22ec0c684790fd2 0x12942538cfd16f6)) (q (w 0x16e444e81d703c6 0x231c159885904aa 0x116422f81e30a5a 0x118403b807d00f6) (w 0x24ac29a8b9a849f 0x2552159c1e30a26 0x325c415813b0052 0x1e5c4c282b31022))))) (q (q (q (q (w 0x128c12a832d0116 0x13fc12786c1094a 0x15bc20b81e31156 0x228c209887e8053) (w 0xcb43cb82b31022 0x105c01488591092 0x78c45584ff0ade 0xa612783051166)) (q (w 0x182c22184050869 0x22cc014889d0a12 0x78c25184a1060a 0x33345368d188053) (w 0x19c4367885910da 0x1ec03b80290d3a 0x118422f845900fa 0x864675402983c6))) (q (q (w 0x1ee261844c80ef 0x258a03ec8890b39 0x18c43b41e38432 0x1aac19885f0849f) (w 0xace11d86dc84ab 0x2482182c4bd0b4d 0xa450c432d8052 0xe4601489e08663)) (q (w 0x1d12209c0291125 0xa43d544418052 0x116601487548887 0x1d5a03fc02900fd) (w 0xa43ad445f8052 0x11e6014874888c3 0x1eba250c0290f61 0xa43a144a38052)))) (q (q (q (w 0x11960148464894b 0x1e9a253c0290f59 0xa44a2452d8052 0x16e60148b828adf) (w 0x6c230ac02916e1 0xa456341b18052 0x1b760148c5a8d3b 0x309a3a1c0291869)) (q (w 0xa461d47458052 0x1d560148c248e93 0x34123abc0291a01 0xa4614475b8052) (w 0x6be01481ae8f2f 0x6b23d3c02918fd 0xa43c941ad8052 0x1eae0148bbc8f27))) (q (q (w 0x38223d6c0291819 0xa46d847af8052 0x1fa601489868f63 0x2a723f8c02911d5) (w 0xa40a748118052 0x20ae0148de0829f 0x364a424c0291729 0xa461048598052)) (q (w 0x1b6601486d890db 0x332243fc0291d69 0xa447a48898052 0x22760148eb09127) (w 0x2dba451c0291e65 0xa475448ab8052 0x22ee0148f4c9167 0x39fa463c0291e61))))))) (q (q (q (q (q (q (w 0xa412848cb8052 0x1a3e014868e84a3 0x8823bbc0290eed 0xa454842218052) (w 0x238e0148e3891af 0x2a6218dc0290635 0xa40a548eb8052 0x10fe014843e8297)) (q (w 0x3c62245c0290915 0xa440b48f58052 0x26604c81b08053 0x2eda0d8c92b0201) (w 0xb2445683d50ae2 0x1e6c22148178e5a 0x246629e88f78816 0x24866af8b1902c1))) (q (q (w 0xfda4a2c2dd146d 0x1b124acc1d105e2 0x34924b1c2ff0482 0x234a4c3c54d0a8e) (w 0x36524efc4d50a8e 0x6f449a49e19ab2 0x25c249ac73303a2 0xa940494a1983d2)) (q (w 0x1be409e82b4943f 0x1224311852c856b 0x29563eb865c946f 0xc5a159c2410565) (w 0x170c17c86af0182 0x21da53bc67118f2 0xe1417283f303a2 0x1a6c38c86949523)))) (q (q (q (w 0x2a5e02b82608e33 0x283254cc6f510f5 0x302c12e4a0d8c3e 0x140c2128e77044e) (w 0xf404284ca953b 0x2b1e26184549577 0x15ba566c39f0211 0x7440494ad78736)) (q (w 0x22b434b4ae3837a 0x2bf63648a7e95f3 0x1c3c264865715f1 0x2bfe1cc83b310ee) (w 0x28d2585c09d0cfd 0x15c43924a3585c6 0x19ac04943cd879a 0x964171825e961b))) (q (q (w 0x2c4610883590476 0xfcc1fa81bd111d 0x7440034b1986c6 0x25cc1434b1f919a) (w 0x5e437b83771436 0xfcc1fa888f10aa 0x204a143c3630602 0x21562d588cb17fe)) (q (w 0x2c860fe84090b99 0x2c96281855d136d 0xe6436cc0950db1 0x187c1768aa29657) (w 0x2cc629a89be9547 0xf6a59bc61f13cd 0x22dc3304b3b831a 0x123c34c86550992))))) (q (q (q (q (w 0xfda2c4c589013a 0x18c232ac1b50766 0x2742d980391776 0x2d062b68944916f) (w 0x176434982c31519 0x2d160e380929687 0x1ea5a3c60917f5 0x3dc371407b8c3e)) (q (w 0xc2c3e9460f8c1e 0x7ec63e46e38612 0x2d360fc8dfe9697 0xc7203bc36700ed) (w 0x28125a7c027004a 0xb6c0c446e38dc6 0x1346408a4504c6 0x281610c83670016))) (q (q (w 0xd9c522c2191861 0x2db632085c896d7 0x14425b7c3671861 0x2dc621880db14da) (w 0x333c2898b311255 0x233c5b78211109e 0x182c7864b3196d6 0x213c0f88b311152)) (q (w 0x2dac4678b6f0422 0x2dbe2518e269663 0x17a2421c2af1085 0x24a2f4c2590476) (w 0x130c22b4b738e6a 0xf6c44544578c3e 0x2df63998bc096f7 0x30f444e85ad1a69)))) (q (q (q (w 0x804166847918ba 0x20740cd83db171e 0x213c5c1c8791662 0x153c41b4b8b906e) (w 0x20744518b83171b 0x39a442788791662 0x3bac4274b959116 0x24825c1c88b1706)) (q (w 0x85c66784d70272 0x2e0c41b891f1cd2 0xe2c5c54b838602 0x222c5ca8b830712) (w 0x2e2e10c8d589707 0x1fde1b183830fed 0x1fdc4454b839706 0x2e565628b828fef))) (q (q (w 0xe646638a3d106d 0xbfc1ac89f70e8e 0x2cc440e87f71706 0x844427864103e2) (w 0x1fde5ca8219119e 0x138c273850f0841 0x388c3b04b318012 0x1ba44184b83884a)) (q (w 0x188c5a34b958e02 0x1ba437f86258c4a 0x1a1c0c388e69737 0x1836120823b0c1a) (w 0xebc51084ad095d 0x152c2a98d24895b 0x1a1e44584938926 0xdc409e84991a49)))))) (q (q (q (q (q (w 0xecc46e83850d0e 0x21dc03183b111e2 0x192416a43719116 0xec61be854885ab) (w 0x34479488eb119d 0x233a1d9c84f11f2 0x99c4d981f10eaa 0x1641d9887906c2)) (q (w 0x213c171861f0206 0x233c46b86fe8767 0x34c18b8f290d4e 0x9fc42783b3103a) (w 0x172406887568767 0x1a8c37486eb062e 0x126630586ff0d4e 0x7dc24c83b31151))) (q (q (w 0x305c21f43b39926 0x126631f8639187a 0x213c1d985498eaa 0x1d5c64743b3992a) (w 0x172438280d1090a 0x1a8c37486eb062e 0x169a343c6ff0d4e 0x169a3abc50f130e)) (q (w 0x23ae26181c30a2a 0x9cc3e98e671a49 0x28b4151829b00d2 0x2dc3e94a2d852e) (w 0x4f469282970272 0xddc1468492816f 0xf441b880b7070a 0x21dc1738a2c851b)))) (q (q (q (w 0xa361c2828d0ebe 0x1494295824f02b1 0xa3424b8d250a4e 0x2de1c280b700d6) (w 0x4f4136833d1a49 0x1ac0bc88f102aa 0x1ae05b83851a66 0x31643e9806905a9)) (q (w 0xa5c035846d08ee 0x8ec534406b870a 0x1ccc4a840b786ba 0x31f460788f482b3) (w 0x93e6498639062a 0x19642880651045 0x44a146c4a516ad 0x2c7a04cc1110132))) (q (q (w 0x1ccc1f942d58e66 0xb561ae82ed05aa 0x25f21b8c39f0295 0x73c1fc44938aba) (w 0x188c37f44978e66 0x14ae4eb843c8a4f 0x13d421487a114a9 0x271c38986a50dda)) (q (w 0x15f24a8c55d09fe 0x319429549d78142 0x108c097860312a2 0x12d42be82270cae) (w 0xabc35284f50bd6 0x236c07689eb066e 0x271c37787130dda 0x14ae2ae86cf09fe))))) (q (q (q (q (w 0x10f40228001045d 0x1eb43a58781090a 0x14ac22c807f0fc2 0x4bc25a86030afa) (w 0x89c15784230bd6 0x1bb432b833709ea 0x27ac07686a50dde 0x1b3c46d89c70e26)) (q (w 0x6762855d09fe 0x11602c85130259 0x201c42b8baf10c1 0x1a8c2f38bc28a57) (w 0xa3e14784748bcf 0x157435485e709e9 0xa3e147833a88eb 0xcbe356832f09ed))) (q (q (w 0x4ba2f3c6230cb9 0x1bb6113833317fa 0x28aa377c9d70afd 0xd8c40547138436) (w 0x26bc403474b86ce 0x105427f86cf1962 0x13ec06e8bc28f5b 0x1cc29580e9065e)) (q (w 0x42ae84ff0d9e 0x3db44ee40dd8dce 0x37404481d90f5a 0xfc206ec5c10862) (w 0x14ae4b081d985da 0x2bd4377863f0f69 0x3a40d647ad8e72 0x12e421485830da6)))) (q (q (q (w 0x15bc3d987a50cb2 0x10a62ae845908f2 0x32c44c2889b0569 0xcec07488071bda) (w 0x188432c81d70dda 0x214c1c38657065e 0x17ac27d433b873e 0x11d4302828f0666)) (q (w 0x13fc2ae8001065e 0xcec3d443338d9e 0x14f44108333074a 0x1eb429a85410a6e) (w 0x157427f86cf1786 0x1b9c00083a5074e 0x37621880dd10c2 0x12cc0748ea10add))) (q (q (w 0x1bbc2be8623035a 0x13fc3678af50afe 0xe941d3839f0aba 0x149c2b7433b8002) (w 0x1b9c1d283a70da7 0x69c29588068ddb 0x214c1cc818d0dda 0xcec29e8537073e)) (q (w 0x1b9c5e1800116b2 0x1b4a295c0dd10ae 0x15742958583096e 0x2d6419d853d0a6e) (w 0x2f0c00083a7074a 0x37442b84ff0dce 0x214c5ac8821070e 0x29ba06ec001073e)))))))) (q (q (q (q (q (q (q (w 0x1b3c67e44b78706 0x1334485452b8aba 0x145c07484f70676 0x209466383671016) (w 0xe7c2ae84ff0d9e 0x1b4e000852b0862 0x13344cd86290d5d 0x14d429b853d09c6)) (q (w 0xcbc38483a50676 0x1b3c27f855d0002 0xd9428b852b0c53 0x331c295c4310da6) (w 0x24ec72d8a1a8ddb 0x12dc369852b0dda 0x14ae5ac8001073e 0x11d42f185eb051d))) (q (q (w 0xcbc1d283a716ca 0x120457a428f8aba 0x1ecc2be852b0972 0x3741d286ef08b2) (w 0x41d384ff0aba 0xa3c27d432f8a82 0x112e2ae80e90896 0x13fc3678cfd0e96)) (q (w 0x41cf80dd0a56 0x331c40144b98aba 0x12e425b8d4e8a57 0xcbc06e8001073e) (w 0x133428b890a81bb 0x112c27b84310676 0x33f45ac800101d2 0xcbe36784ff0aba)))) (q (q (q (w 0x6b454088b10851 0xe9c1cf855d051e 0x149c25a428f874a 0x4dc11c80928677) (w 0xcec2c1818d02ba 0x8e61c38657025e 0xcee2118e3f1b49 0xe941d381d70471)) (q (w 0x25419d85370dce 0x14d41cf880b1006 0x33f45ac828f0dde 0x1574197880f0002) (w 0x16fa11cc6cf09fe 0xccc3578819099a 0x1bbc29a823908ea 0x1b9c17a880f051e))) (q (q (w 0x4367855d19fa 0x37427f8b59065e 0x10c428b86288473 0x1b3c2ae8cfd0472) (w 0xda40ec423996b2 0x1bbc0d6857e851f 0x36406081e4835b 0x8c31184a10ed2)) (q (w 0x79618a831713de 0x3ae26880eb09ed 0x6b429e853703c9 0x8e40818cfd16b2) (w 0xe9c1d280dd05ea 0x13fc2ae8001073e 0x130c34841ad8d9e 0xbb45a1825e83cb))))) (q (q (q (q (w 0x327c419861b0e66 0x18dc17a831503e2 0x14444c18876865f 0x207c16f838507e2) (w 0x73c38389ef065e 0xdc4412432f86d2 0x6ba197c1ad065e 0x1c3c32d8169013e)) (q (w 0xe7c2758a0707ae 0x1720b4c6e70d9e 0x73c3998825096e 0x6b40b4882506ca) (w 0x17619788210206 0x2c620b4c51515c9 0x1b9c31b873315fe 0x1b3c37f84b7104a))) (q (q (w 0x207a197c6e7035a 0x20ca197c32f133e 0x209425b832f1482 0x3a42838a170602) (w 0x27ba197c05d1006 0xcce212840b090e 0x301c5a386050819 0x13ec27c870b0d52)) (q (w 0x2f2c41943338666 0x301c28786030c0a 0x13ec21b870b1052 0xe1458280808677) (w 0x3a64419890f103e 0x28419d8e030a1e 0x209417a818d0216 0xccc3a281f10732)))) (q (q (q (w 0x33c39d877d045e 0x3540ee886f0f3a 0xe9c1d28bdd0132 0xcbc41085ff14c2) (w 0x17440180e90a0e 0x982199c6cf035a 0x243c40f82df0c3e 0x20a42878e991066)) (q (w 0xccc08a803f0086 0x7c4113882505ea 0x2f7404c80d50e8a 0xe9c1d281ad0a0e) (w 0x208453081dd0bfe 0x17440180e9065e 0x26639988ec80bb 0x208417a805d0629))) (q (q (w 0x3cbc2bb405d865e 0xfdc43b84c90b46 0x1ccc2a781c90caa 0xb7c6b1888e85bf) (w 0x169a16fc54f0392 0x1682197c50f0986 0x1cf43d343338aae 0xe9604f87f08677)) (q (w 0x2982206c1670fe1 0x89c530442981be 0x112e15387f0886f 0x100223ac4990d0d) (w 0x76c271892b1d2e 0x14d42a0873d0a22 0x11021c8c7050722 0x24a25ac2cd0596)))))) (q (q (q (q (q (w 0x73404944b9898a 0x15de26b8400898b 0x1d540ff81f708e9 0x2ebc039860e88eb) (w 0x6ec049457f80b2 0x224a2f1c1cd0b7f 0xc742f5cc5d03f2 0x121c24084348c53)) (q (w 0x1b4e2878c228cab 0x1d22376c1751229 0x1bfc31c824f14ee 0x1c26380860b0a7a) (w 0x97405a805313f5 0x2c943f1474b86c2 0x2d44fc84970dc6 0x1ee405b86b706c2))) (q (q (w 0x13402988cd00b2 0xd4a371c30b0612 0xd4e35b86e3049a 0x223c0dc80f90245) (w 0x48a0dcc35306c2 0x6e412e80b5068a 0x15d20dcc36106a6 0x2b041fe43458a4a)) (q (w 0x24c45a86b30bb6 0x99c640823700a6 0xd8430d825f1826 0xd4e1ef83e90372) (w 0x1f8c3dc8b250fa5 0x149456080928a4b 0x26740918d37009a 0x27444c0897b016e)))) (q (q (q (w 0x14441ef83610372 0x1da671988c48dc7 0x1e7673b8b25119d 0x22a43d3c99f1081) (w 0x1e743d6c8a50f53 0x149402f80610ed2 0x24c4fc868b0e52 0x89c11b8233092e)) (q (w 0x3e408e825d04ce 0x26741a986e301ee 0xd841ef83e9016e 0xd1c09143538a26) (w 0xa3c466805304ba 0xd4c4ce836105da 0x1f444dd87d286a7 0x3dc07c809306a6))) (q (q (w 0x233445a86b30696 0x97402680531b96 0x6e60dc836107c6 0xd844c18773024d) (w 0xd4c0dc82371212 0x18243658cb28373 0x2d21a9c503084a 0x287404940b59496)) (q (w 0x27621a3c0f9068e 0xd843a5888f07ba 0xf8e0dc80b5000e 0xf8c11b81b9068d) (w 0x14c12689fa868f 0xf8c05a81b906c2 0xf8e35185ee8373 0x48a1f4c61b10c1))))) (q (q (q (q (w 0xd8405a83470372 0x14c466834a816b 0x6e605a8361048e 0xd844bd89090245) (w 0x149610987a6868f 0x2d445388a9114a 0x1ee410287a68d17 0x9241b0845d0d16)) (q (w 0x229c45488a5016a 0x1b9c53689128d17 0x267428883f1133e 0x1ad41a380db0692) (w 0x229445388a90d16 0x95e05a825706c2 0x95a1a4c0f7068d 0x95a345c0b50412))) (q (q (w 0xd2434587b90436 0x14440964257816a 0x267c423468b839e 0xd8459286e39182) (w 0x2dc05a821b0426 0x1d2e4218c068e53 0x32ca3b4c42506a6 0xabc32f474b8e96)) (q (w 0x233c303884e8f3b 0x86c45382130e52 0x2192394c0b7016a 0x1a2c394885d164a) (w 0x2d41b08217114e 0x2c92394c0b704ae 0x1a2c05b87a786c2 0x824371468b86c2)))) (q (q (q (w 0x2d434587e3040a 0x1a2e394834904ae 0x213c467860710c9 0x8141048207114e) (w 0x1f4a3d9c0b7016a 0x1ca434587b3114e 0x95e30f82570692 0x322c468888f1371)) (q (w 0x24241b08513009e 0x2dc039834912f2 0xd4c06f83468d17 0xd2405b87e30f72) (w 0x1a2c1b08265044e 0xee44ec434985da 0xd840f389b9111e 0xd4c3d643b9816a))) (q (q (w 0x1ca437188c48e53 0x223c1328227114e 0x84c1a380df01f2 0xd8434583490436) (w 0x95c1dc80b5016e 0x25c46208d1c84af 0x6e408e80f7048e 0xd1e05a825706c2)) (q (w 0x29435a811d01b5 0x2d41a3820904b6 0x29612b80590372 0x239c07c83c30695) (w 0x2d61b082331826 0x61c0c186b50195 0xc2c1b088e7049a 0x8dc04941b981ee))))))) (q (q (q (q (q (q (w 0xd840dc818304be 0x5044f041b980a6 0x6e452f8d990d66 0xc2c029836112aa) (w 0x13405a87b901ee 0x9361e080928373 0x91c1a589550306 0x1ee418580f70372)) (q (w 0x2d41b0804d00a6 0x24c34287348373 0x5e44738265046e 0x1b2c1b089550246) (w 0x3dc18586030372 0x5e63048605114a 0x239c07c8b3b0245 0x5e43dc8c810592))) (q (q (w 0x21f445280b50372 0xd8430186090c0a 0x2d9c4144179814a 0x239c16d8a4301f2) (w 0x2d43dc8c810592 0x91e052887d06c2 0xb8c12bcc951081 0xbdc05f8e2e84b7)) (q (w 0xc5452389f6868f 0xd260fd8d651696 0x97a1dcc04d19bd 0xee43dc8233040a) (w 0xd8412d83491082 0x91e0bc8247114a 0xc241028dcb0f51 0x338c0dc87b9114a)))) (q (q (q (w 0x24c11b825f04ca 0x49a0dcc36111ce 0x96e07c81bb0a22 0x6e61b082470372) (w 0x86c10982571149 0xbbc13389b90f72 0x6e61b081b900a6 0x91e119820704c5)) (q (w 0xd841238d2f0f71 0x1ee41038324848f 0x215c17f8247009a 0x1eda0dcc3610372) (w 0x1cfc18a424791ca 0x95e1b086df069a 0x121c64782f90629 0x35944fb895d004a))) (q (q (w 0x7c40ed82051082 0x95c17983148693 0xd243dc85251152 0x6e44a681f10492) (w 0x328212bc24710ae 0x1314096434982f2 0x228427e84ff1912 0x104a292c04d06c2)) (q (w 0x155c27b84d1099e 0x17244f681f71606 0x18401a840518fa 0x16ac06f80f90126) (w 0x228432b88410036 0x89c2d585ef1386 0x8dc36581790a4a 0xd2442082e304ba))))) (q (q (q (q (w 0x27da1a4c361009a 0x35944878b4b068e 0xe3453c434783f6 0x27bc23a86371052) (w 0x22a41a3884105c6 0x25340bc801b0692 0x95c12388570372 0x3254559884084af)) (q (w 0x384c1778dca868f 0xd1c3dc43498612 0x2534123885704ae 0xc246e541b98372) (w 0x95e1698d6a848f 0xb4e09f89c10125 0xd843838af30e6a 0xd1e18580f712aa))) (q (q (w 0x14c292c3991bf9 0x22a436f8dcb069e 0x3dc1858361068e 0x1b2c0dc80a510fa) (w 0x1b7c292834e8373 0x14c07b830b06c2 0x149639a8122868f 0x14c07b8361068e)) (q (w 0x1ad41a743478d96 0xb4c04980cb0786 0x3dc1b080cb9382 0x32a169c30b068e) (w 0x16c439b40cb8616 0x2e441a3ccad1cee 0x1a2e1e180928d0b 0x3182394c2af1271)))) (q (q (q (w 0x13e415789390d5a 0x35c3658cb3180e 0x13e435684d1062e 0x1cfe36584250a06) (w 0x97409682370989 0x239c1a487e3009a 0x91c3f144c586c2 0x1312123c04d00a6)) (q (w 0x163409644c58a22 0x1cac4ff8a6d039a 0xf1436f83610cae 0x3bc411385ef0dea) (w 0xbcc35386ab1b96 0x163612386cb06c2 0xd842888c890989 0x326c39544c5848e))) (q (q (w 0x97411385ef0cae 0xb241cc86e50d46 0x14240d188ff14da 0xc540f884c51486) (w 0x6e40bc86cb06c2 0x163416982470dbe 0x1f8a262c2d302f2 0x634093458d9b76)) (q (w 0x16344c0839907ae 0x824742458d86c2 0x9d435986b503de 0x8cc18483611a2a) (w 0x1ea402980928f53 0x1ea60c68361025a 0x53c460861b1825 0xb2416682cb0746)))))) (q (q (q (q (q (w 0x211c3d483db07ae 0x31020a7c3611566 0x8dc68a825d12e2 0x1cd41ed80930592) (w 0x1f8c026812d031a 0xd842c680f9029e 0x32a0a7c8c50ce2 0x3dc57981290156)) (q (w 0x1a5a055c361029e 0x2d64462414f8996 0x1f8a2c6c3611386 0x38545b380931a12) (w 0x1ea61b089c113b6 0x16363d4858d105d 0x4a409380530b7d 0xd844e0858d0a22))) (q (q (w 0x29405588828b1b 0x16fe5ac85108157 0x1632055c8c50156 0xc9462f87a981ee) (w 0xd84055885d05fe 0x31144e986e28157 0x1b8e055882f118a 0x84c51c8db90069)) (q (w 0xe3414b87e300d2 0x46c08e8c95108e 0x21741b0858d13b6 0x46e055882f0dc6) (w 0x29e414c8d451c49 0x22b40348d6f0426 0xe3414b80f90fc6 0x211a08ec58d13b6)))) (q (q (q (w 0x1b8c42e811d192a 0x46e08d80ab105e 0x2b208ec61b1669 0x16dc4dd80930c36) (w 0x4743f182330412 0x23044ed858d01f2 0xd84055882f0236 0x3724262882e8157)) (q (w 0x2ac0528883083e 0x34bc42e842d0e36 0x4763608a0e8237 0x4722c6c3611389) (w 0x46c0558dcb0c36 0x47616987e28237 0x1c6c05288830236 0x91c4fa411b885a))) (q (q (w 0x4c18482330412 0x2ac36f83610236 0x257c2ea87188237 0x3dc04182ef069e) (w 0x11243f18dcb19ca 0x18744d6841911d2 0x183c039891d06c2 0x106605586df00b2)) (q (w 0x1b0418587130fc5 0x1cc20c87ff1b96 0x16430e860f135a 0x46e05583610236) (w 0xc2c1848c010fc5 0x1cc11d44198d86 0x372c4bb87ff0893 0x106605583610832))))) (q (q (q (q (w 0xbfc42e82f3121d 0x183e08d88c10bab 0x183c42382e30771 0xc2c18487e306c2) (w 0x372c0418a728c1f 0x272418a46e38156 0x220c08184c51aca 0x46c46080ab014a)) (q (w 0x7c462f885d0e27 0xd8400d88e704ce 0x26e238cc0530106 0x372c029836105de) (w 0x159c3f147ad8156 0x1ed605583610f67 0x1eb43da80090e31 0x1b8c0558dcb108e))) (q (q (w 0x387c670811c8e33 0x20c02986e30e32 0xd8420c860f1b96 0x47605580a51106) (w 0x163220cc0611e09 0x1f8c417803500be 0x2b1442e82d3098a 0x8dc11982530492)) (q (w 0x17e05580a51106 0x23046978c9510b9 0xc2477842538236 0x1f8a307c3610156) (w 0x17c22e860f04a6 0x1b7c08e82590c3e 0xd2202fc3610156 0x3c142c64253840a)))) (q (q (q (w 0x1f8c417825700d2 0xd8416984c5048e 0xd2605580a51106 0xbfc6e584190f65) (w 0x94c1b0834910ba 0x11743f143498156 0x94c1a482490426 0x96430f805f108e)) (q (w 0x2ac36f8361023a 0x95c5a4858c80bf 0x217208ec2e306c2 0x47441784c5158a) (w 0x5e42d585c90c6e 0xd84171803b09b2 0x230405580a51106 0x91c02f84050236))) (q (q (w 0x25c41fe88470156 0x2ac1b0856700be 0x25c41b089468077 0x372c041805f0f52) (w 0x7ec389411d8156 0x2172129c11b1182 0xec08e82531a5e 0x1ea41fe801b0476)) (q (w 0x46c46085d500be 0x1af4391403b8076 0x27d433e868d1192 0x98c12e86df05de) (w 0xec22e824712e2 0x17c05586df06c2 0xc241198ef08077 0xee05583610076))))))))) (q (q (q (q (q (q (q (q (w 0x4aa02fce151041 0x932055c053039a 0x2ce4091817d0e6a 0xd844e18361009a) (w 0x144c59288568237 0x24c02987350256 0x1b1c36f88650786 0xec1b089930dc2)) (q (w 0x24c39a8af2823b 0x1b7c095c9550306 0x1f9c185845d0d8e 0xf0408d8361023a) (w 0xf0c5b981228237 0x8dc1b087e7009a 0x46c11d86d70466 0xd0c11b812b0076))) (q (q (w 0xec08d823b0dae 0x4d208dc3611386 0x2d9c04987e709ae 0x17e1b0882100be) (w 0x196c32c81650add 0x329c6cc88b10262 0xd8443287350aba 0xec46c86670dae)) (q (w 0x1cac32b85f2823b 0xec21286d702fe 0xd2095c6df0c12 0x218201ac41f0436) (w 0x36640538035149a 0x1b7c1a786bd0256 0x144c42b8609023a 0x134091812909fa)))) (q (q (q (w 0x1b5c1b0834b044e 0x68c01d811b0cce 0x32c0298524806b 0x1f9c185834f0dbe) (w 0x1b5c1b08981006a 0x17c01d811b0cce 0x46c4c0834b046e 0x3cb46e5403586c2)) (q (w 0x24202fc6df1192 0x14c3a5825d0c46 0x155c2af805f012a 0x89c60384fb0cae) (w 0x29cc4738e77084a 0x3e406f836110ae 0x180c3838861006a 0x187c01d84ff0d9a))) (q (q (w 0x1f9c11988b88123 0xd84289804f08aa 0xbbc132411b80a6 0x46c42b8e77044e) (w 0xd407b836100e6 0x46e02988610076 0x24401a80f914e6 0x139c1a2805e823b)) (q (w 0x1f9c0268c1d13ca 0x372c11b8a330d86 0x24408e80931192 0x3e407b83610dbe) (w 0x239c1324091806a 0x184a08ec23706c2 0x10b442b87e7164a 0xd8408e8059009a))))) (q (q (q (q (w 0x2c944d1411d8076 0xc1c1e0812b9396 0x3e407b8361023a 0xec0488865006a) (w 0xc1c1cc812a823b 0xd8427b86a50e22 0x13fc366803501be 0xec04888650aba)) (q (w 0x24408d866c8123 0xd8408e809300a6 0x1f9a048c03501f2 0xd8447380b51902) (w 0x3e4048861b0237 0x2aa01ac03501ee 0x24601a83610a22 0x2ae02c8515158d))) (q (q (w 0xfa405a80cb0fcd 0x24604885c106c2 0x3dc07c83e90235 0x46a048c5c10122) (w 0xd41b083e904b6 0x24604880090b82 0x22d2065c4a318a1 0x219208dc6c30d6a)) (q (w 0x162c02f811d933e 0x2c444f811b09c6 0x218412b825d1072 0x73404982370122) (w 0xd42888c89025a 0x310468a405f86c2 0x3dc005805f12e2 0x4b40e680930252)))) (q (q (q (w 0xd8401a85111912 0x372c08e883880bf 0x17c3f383091c3e 0x322409680f7039a) (w 0x24443083610252 0x3a3a02fc0350a22 0xd8436f8ce508ba 0x267c43040b1846e)) (q (w 0x13405888650122 0x25aa058c83900be 0x81413581ef1d36 0x23445682370612) (w 0x1f9c26b8e84823b 0x144404880b1023a 0x17c0268059006a 0x3e40dd81268123))) (q (q (w 0x17c02980910126 0xd601a851106c2 0x173a02fc7830941 0x734575409183e2) (w 0x4762028de68163 0x1362094c2ad07a9 0x187c055412b85c6 0x4c604586348157)) (q (w 0x89412e894700b5 0x7440bd80090026 0xd741a583f91aae 0x4e25789988013) (w 0xfe209ac3851a3a 0x270a0bdc73315c6 0x3a4269417d99ce 0x153c2d041bb818a)))))) (q (q (q (q (q (w 0x31420e6c1c30a22 0x13e440984a301ce 0x74628284251d3e 0x89627c86a51165) (w 0xd9c07f8cef1cad 0x3fe6668cc70792 0x13a426b8a1906f1 0x153a123c4e316a2)) (q (w 0x27a44e3424d9ae6 0x95e26b8e5684a7 0x35cc287425b89c6 0x96e423824d04b6) (w 0x395a135c4d71201 0x52476080ff1bbe 0x3fe12d884f0622 0x86407f826b01b5))) (q (q (w 0x293c11f883a84b7 0x27cc0e388050126 0x58c28886ab026e 0x94c4ae85cd1242) (w 0x139c20280331476 0x182c42381f1049a 0x3ae211fc8411096 0x12ec7878b5b12e2)) (q (w 0x1bd410582dd0fda 0x3bec1b38804849b 0x333441d824d084a 0x211c12b823f109e) (w 0xc440a48ec10602 0x210412d84fd198e 0x22c1ca423f81fe 0x47c28b854e8117)))) (q (q (q (w 0x135c09c8ac31242 0x8fc10782230f92 0x331c76080ff04b6 0x1a5a07fc1490622) (w 0x1cb4535411f91de 0x20e4289853e847f 0x96e0398e3684a7 0x9ae261850f093e)) (q (w 0x26143f582410115 0x138c2728547080a 0xd64562892703e2 0x119c17f850f1d8e) (w 0x201441c8e2d1d82 0x241a129c83d04a6 0x83c5df43438b6e 0xe56261859c8693))) (q (q (w 0xbfc1ac89010649 0x1b9c5b883c389ae 0x17041ad82ff064a 0xfa641c846f1d82) (w 0x14d475f85bf1255 0xfa44258349152a 0xbfc1ad832508de 0x159c72b43e99072)) (q (w 0xd6c19283e9109e 0x94c420883905fe 0x5c42128c0686b7 0x1cb41d6865f000a) (w 0x18fc251878f0faa 0x182c42786df0656 0x150c0e8874687d3 0xfa437f87050d4a))))) (q (q (q (q (w 0x3bcc28682ff0d9a 0x211c1cc8c3d0b82 0xaa4666881f1082 0x66c12983db147a) (w 0x20e4666881f08ce 0x74641e835b100a 0x20e40e889d31095 0xfa607f891e83a3)) (q (w 0xd2220cca3d103e 0x207c760891f17be 0x249c27343499072 0x10c051843d080a) (w 0x1d1c1ed86090fe2 0xe641d183a10336 0x14d471684191d7e 0x143417f8359152a))) (q (q (w 0x21041ad880503a2 0x74641e883904a6 0xe6402988ef04b9 0x90411d89cb1866) (w 0x94e1b08307107a 0x10945a38e230e51 0x7dc12985ab1cee 0xc5c18a802303e2)) (q (w 0x19c401d85030656 0x1ca45a3425383a2 0x14c336435b9cee 0x90411d8c33030e) (w 0xbdc17c8d2706b6 0xc1c19582530d56 0x19c401d860b06c2 0x187c027418783a2)))) (q (q (q (w 0x252c03982330f92 0x31ea027c05906c2 0x187c131845303e2 0x18140398513009e) (w 0x210402c836103a2 0x2414619404f830e 0x13c120823b03ae 0x13e1b081871082)) (q (w 0x117461985f90159 0xd8412080390476 0x26b410d87c8830f 0x11746198053015a) (w 0xd8448240ad86c2 0x2704345834a84a7 0x1f2410489ba84c7 0x98c07c80f70126))) (q (q (w 0x2b43598a0f04a6 0x186c027884b06c2 0x212a056c04f1096 0x1f22129c04f0c36) (w 0x32b42d48af3141e 0xec1b08b250bc6 0x89c027884b030e 0x94c05682370466)) (q (w 0x98c2bf884084c7 0x3202131c04f1096 0x159c6e587c905de 0x8cc1298263109e) (w 0xd84027884b015a 0x7ac0be404f860e 0xdba056c3071de2 0x207c1cb8c970e5a))))))) (q (q (q (q (q (q (w 0x5f630d8311166a 0x374c29a8a710a2d 0xf6c231881f0f16 0x240c0d484f308ce) (w 0x1b7c541861b100a 0x13c26b8617060e 0x20f40e8884f0dea 0x2a2c09c8e5e84a7)) (q (w 0x94c3968cf9132e 0x200437a83070622 0x213c36f83c502fa 0x13c402883d03a2) (w 0xafc1a28b0284a7 0x265c4d0872d04fa 0x367407d8cd90192 0x34c412982450ba6))) (q (q (w 0x20f4056880109ae 0x2a0c40283c502fa 0x13c183884f0dbe 0x13544f040ad83a2) (w 0x2b42db82091a62 0x3182056c84f0c36 0x3267a9893905ee 0x14dc51b8bc3108d)) (q (w 0x27bc54a86e70b82 0x146429640fb815a 0x139c4208dc70c4a 0x5f62e084e30a1e) (w 0x210461586251569 0x1acc6908f5703e2 0x1704338861702fa 0x27bc24486370c36)))) (q (q (q (w 0x2a5429a80fb108e 0x13c05681d1100a 0x2a0c6c240fb860e 0x186c35a84d51a7e) (w 0x1ae449e85d682fb 0x27bc31b817d01f6 0x2b6056861b060e 0x8b207dc507108d)) (q (w 0x17c43be8245855e 0x17c2129c73b0bda 0x109c122c5ed048a 0x3d4c39d879f0efa) (w 0x19c44ae81ff03ee 0x16ac302850d0a0e 0x13c07d880484c7 0x8b41568f0281f7))) (q (q (w 0xac415583d4857f 0x18dc26186948557 0xf6c4f787770592 0x195c15588490cbe) (w 0x1cec3be82bf0bde 0x16ac0e581ff03ee 0x1f5c65184310c0a 0xafe3388f531ec6)) (q (w 0xe6404d8d6106a9 0x21241ed83d7059e 0x13c4028307107a 0x13b21a2c78901f6) (w 0x130c427834b8e5a 0xb24154890309d6 0x114e37a823e86ab 0x2e1c1cc83a1109e))))) (q (q (q (q (w 0x8ec1a2835507aa 0x3d4c7b182bf0482 0x20f40e8832b0c3e 0x2b4425804f100a) (w 0x1abc17b8078857f 0x204c1ed8caf0136 0x197442486150b56 0x14743868d5b14fe)) (q (w 0x1ddc31f85450a36 0x11d437389ef152a 0x1ef43c48ca30c16 0x19c47a98f630fae) (w 0xd56155865e80f3 0x11761138b090475 0x16ac2f78c830251 0x4a421687e48253))) (q (q (w 0x182c1aa845d068a 0x3d4c7b187d71946 0x1e442786df0ce2 0x212c07d82bf1082) (w 0x7440278805015a 0x2d6a027c32b107a 0x28044b584d512ae 0x186420a851311a6)) (q (w 0x2b6212865480f3 0x223469881ed132d 0xeec3978725060e 0x1c9429784d50dbe) (w 0x13c1dd872f0de6 0x2d1c42040fb8dbe 0x2b8c2a6832f108e 0x20120e8c72f14d6)))) (q (q (q (w 0x7460e88c97014a 0x263432b888d103e 0x1cbc36f83bb1982 0x1bd402786710b56) (w 0x1cbc3788c9083db 0x1b7c0f68004857f 0x7420f6c04f0e5e 0x33041dd86710b52)) (q (w 0x1cbc4c686570dbe 0x746027888d103e 0x2104266899b108d 0x19340e88f571a62) (w 0x1cbc392855714d6 0x1bd436f804f0776 0xafc5ad81ed1096 0x201207dc0fb009e))) (q (q (w 0x35c06980d10722 0x74637f86a7062e 0x36145ad864d0bb9 0x213a0f6c27b03d2) (w 0xd1607d82bf93de 0x195429685631d39 0x117628184250c4a 0x11be24384810879)) (q (w 0x1ccc0e4854f065d 0x69c5ba8b98890f 0x15f42c184890a6e 0x188c32d86950962) (w 0x1b9c5e1855d0cae 0x2832257c5070c6e 0x12bc42344c58e66 0x18dc338861f098a)))))) (q (q (q (q (q (w 0xd743fa80a5100a 0x12be02783d112ce 0x22269cd1502f5 0x2d8c2e08733044e) (w 0x211c212845d164a 0x1fd425788410c12 0xd14052896706ba 0x13c338831107a2)) (q (w 0x13a07dc0fb109e 0x13a07dc0fb075e 0xe0c07d883916fe 0x13e02780fb1072) (w 0xfbc47882bb0959 0x223c1fb40fb99a6 0xd160f18aae8577 0x28744928b0d0d25))) (q (q (w 0xa46397829105da 0x110a22ec2fd15a5 0x211a256c6e90dd6 0x7343b0855701d6) (w 0x13c41d86cf0206 0x32b442341cd8292 0x97c2c4836a895f 0x40c564896704b2)) (q (w 0x77405d8a930ec2 0xc444c485ff044e 0x8c0f8804f1076 0x143c21644ed8e5a) (w 0x29ac35c8b510ff6 0x13b639684ed0732 0x144442386691009 0x2e0a292c04f1076)))) (q (q (q (w 0x20ec36788470cd2 0x2b244024567809e 0x121c475883d0b13 0x1636396854f009e) (w 0x159c0ee81df095d 0x19a442344af8046 0x163425788408acf 0x5242a7872d09da)) (q (w 0x35646cb872289db 0x17bc30d83990cae 0x7740ef884b1312 0x13c41d86cf03ee) (w 0x188c2f7458d83e2 0x12b447a86ff0b5e 0x1d8439e81050aaa 0xc54011845d14c2))) (q (q (w 0x173e30482f50d9e 0x13c564888d1079 0xc540a484ae8ba7 0x2104027883b05ea) (w 0x1756216812e895f 0x212a2f8c09d04b2 0x1aec3728dab0e12 0xe6453586b90d7a)) (q (w 0xb742f882271312 0xbd418a84ed095e 0x12be420804f1076 0x8c0a485d30ec1) (w 0x13c41d82f5062e 0x1bac20980288ba7 0x3bcc0fb870918f2 0x8c22e89371096))))) (q (q (q (q (w 0x20ec17a86cf062e 0x17da014c431009e 0x17ce3968259085a 0xe642f98e77108d) (w 0x13c41d84311312 0x1a1c60b84128bef 0x1c242e786e90dd6 0x17dc2848029062e)) (q (w 0x13c41d82f50c16 0x174a014c1ff03ee 0x109428184f909a2 0x17c40fb8671108e) (w 0x140c42345cf8862 0x207c257884e8ba7 0x20f423a831706e2 0x17c6027883b05ea))) (q (q (w 0x30f45cd86550a59 0x1b3c304842503a2 0x20ec2e088470ba6 0x1f045ad41d1809e) (w 0x13a44b786b50836 0x213c5ac851109c6 0x10b40e880390b66 0x76c0e641d18862)) (q (w 0xc5439987c90046 0x144441e8e971256 0xbd40d6831706e2 0x1a120e6c04f1076) (w 0x294c47c8e230046 0x73442785b3084a 0x174c36781d1103e 0x10c421688470206)))) (q (q (q (w 0x11f20e6c04f1076 0x74628884e30d86 0x78c19245f7835a 0x20e42e0830106ce) (w 0x10c40e841cd839a 0x78e35f87fa83a3 0x1f240f8836719d5 0x10142d4841d0b9a)) (q (w 0x12ec27386c516b6 0x212c16e81e30ff2 0x78e41c83010dea 0x13542738e750841) (w 0x10b418081e308d6 0x7c42a41e39072 0x10e438a8bab0c7e 0x139c20285cd0b92))) (q (q (w 0x8ac11485ed124e 0x16ac73b842506ce 0x20ec36781d103c6 0x211c2e98431009e) (w 0x20e40e6884b0c16 0x7442fb884e83a3 0x10c4027883b1072 0x170c45d41d1908e)) (q (w 0x182c37389ef1946 0x2a1c6c841e383ee 0x1fec40f842501a2 0x13a4202872d095e) (w 0x10b40818511137a 0x7dc47c80230862 0x182c18a81e3109e 0x212c0e882f50ba6)))))))) (q (q (q (q (q (q (w 0x20ec3678847039a 0x34420944bb809e 0x173a2e6c023091a 0x173440f87610176) (w 0x12ec3848ca30dd6 0x78c4278029044e 0x23e418a802303ee 0x73442581d105ea)) (q (w 0x40c027883b0d9e 0x262c1934029908e 0xa42188516839b 0x16dc44d8daa83a3) (w 0x13542b6853311c2 0x2b2441e41e38de6 0x78c16e85250e62 0xa4402896f03a2))) (q (q (w 0x314a0e8c41f009e 0x28dc38641e381d2 0x2cbc2ab87010dfe 0x24f436285b711c2) (w 0x13c41d86cf0dce 0x213c46f85190b82 0x12ee20f84d503a2 0xb7a01bc04f006d)) (q (w 0x3c9441c42df870e 0x1736027883b0706 0x25643e481431db5 0x173457d837b06f2) (w 0x20f439982df103e 0x14e411c8399073e 0xdc01c8847085a 0x213c25d86b70d62)))) (q (q (q (w 0x10c420f8d8503a2 0x13c41d8029100a 0x23e45f88838806f 0x7320e8c04f1076) (w 0x2434273883909ae 0xa440281d101a6 0x20f41cf8a3c83a3 0xa440281d10977)) (q (w 0x12ea0e8c04f1076 0x744027883b0b9a 0x211a0e8c029100a 0x12ee027883b035a) (w 0x20e45ee82df1079 0x211c0748707039a 0x173626b804f1076 0x3b041c383711079))) (q (q (w 0x12ec48684e70b9a 0xa440281d1103e 0x74601b804f1076 0x1b3c27c84250b65) (w 0x3a4218842d109e 0x1334027883b108e 0xa440284e70ba6 0xafa01bc1d1006e)) (q (w 0xe7c20c41d18e5a 0x236a15fc04f1076 0x251453585570732 0x27bc42786f50cd2) (w 0x20ec42380e90ba6 0x201431b81d1009e 0x1bac25341d18052 0x3bcc37f87051e4a))))) (q (q (q (q (w 0x30ba25dc04f1076 0x12ec37f8705090a 0x1c0225dc84b100a 0x12b42e6c6af0a3a) (w 0xc5404785c3087e 0x18fc31c85011ea6 0xdc425860b0976 0xbd401488050d9e)) (q (w 0x23e027883b1072 0x293c27b81750ad1 0x128c42387c301d2 0x1a9437585c9080e) (w 0x27bc37f86a70d46 0x212c30585d31de6 0xa440286cf006e 0xfea25dc04f1076))) (q (q (w 0x1b9c75245cf8706 0x1ff434b884f0cae 0x2b8c2c78599054a 0xd8c49384e30b9e) (w 0x1b3c41e89670e66 0x213a2e7c04f1076 0x173c51385f79592 0xa440285d30086)) (q (w 0x23c0e8804f1076 0x212c25d863f0c72 0x9322fcc847006e 0x247c427876904ae) (w 0x207c75f8301057e 0x174c0c9819b034a 0x211c074884b0c16 0x173a126c04f1076)))) (q (q (q (w 0x454126863f03a2 0x20ec42380e90bf2 0x23c31c85d3009e 0x212c25d8029100a) (w 0xa0440f41d1806e 0x4540c681d10332 0x23c42380e90bf2 0x20ec01488050ba6)) (q (w 0x18fc250408f809e 0x17fa0ccc7390dfa 0x113a091c12301be 0x25c4049802b098e) (w 0x4dc0f482790f92 0x2d6c37b837b06f2 0xe6412385530a52 0x247c760820b01fe))) (q (q (w 0xae41c81490602 0x3fe0278ab71075 0x1120e8c4c30031 0x8408b420b86ce) (w 0x5da010c40b004a 0x96072816d0ac2 0x9a2072c3d30295 0x11043c2873b18f2)) (q (w 0x29844c4817108be 0xe7419c416d85ea 0x91e28789de82ef 0x11dc2a380371082) (w 0x294c1a28838849b 0x186420a85df03e2 0x95e2e0804f1076 0x1ba40d185550a59)))))) (q (q (q (q (w 0x152c3808705103e 0x21042e980370a6a 0x146423b85c104ae 0x34ac4204257849a) (w 0x93426a84fd0a12 0x2014583884684d3 0x21044b680790aae 0x14d42a08037103e)) (q (w 0x9a437f87050d4a 0x11dc12682570c6e 0x936027883b0d9e 0x6b442780790b11) (w 0x95e027883b108e 0x29b438286e90a59 0x11ec2a9881f187a 0x14d430c8a0116b6))) (q (q (w 0x9342e0841504ae 0x9a630d8a0084af 0x211c056c6090159 0x13743e4830f0ff2) (w 0x18d40f68269083e 0x11ec5ad86630b6a 0x213c37286eb0a5a 0x2a5438086370c4e)) (q (w 0x210412685c10e0a 0xfa20f6c53504ae 0x17da134c3490732 0xa44028903073e) (w 0x20ec12b884103da 0x13fc42341ed809e 0x2d6a0f6c1ed04af 0x9340f6854d0c8e)))) (q (q (q (w 0x15345ad85b51eae 0x1e4126c1ed049a 0x10b405685b280f3 0x213c382852d108e) (w 0x1c0454a86e90dd6 0x21042e980290a6a 0x13a203cc5c100f2 0x10540f6850f049a)) (q (w 0x8c0ee8736815b 0x3d4c52988f914c2 0x201442380e90b82 0x93603c804f1076) (w 0x9340a482691071 0x7b42a780370dee 0x29aa01bc0ad1082 0x213c37a872d0ace))) (w 0x207c51e8399073e 0x20140568841006e 0x13c41d81ed00f2 0x6f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572010484828979255),(2,1153061708849668198),(3,1153027620096893088),(4,348487030639896382723572060801553543659616),(6,128657491853445),(7,1153051262348558529),(8,140200686035098),(9,74658179970729258465411224),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(16,97926238358055094761816089),(18,38386973720368191564406809),(20,990886486289752108),(21,7969898757936164274220),(22,68916741657339590744653977),(23,8560081978854546219141),(24,77380661200134150908846116),(26,824257698123489332),(27,125905624637484),(28,15638241382),(29,12282175574),(30,1144045712696524903),(34,110513267933337),(36,7969822190145161535621),(37,28110772063615235758661640),(39,12282331180),(42,140750441906329),(45,900803498022609028),(46,702631366697082908),(47,162185079373900),(50,869294787264938012),(53,1144020419835306110),(57,1630311),(59,125906229338259),(61,972888033719779424),(62,633891799004123791236437123168),(63,222654191878160),(64,9445602264933595455648),(67,396345906414428165),(68,15369789542),(69,1108014715043725414),(71,8634067112978534703148),(72,887299843549888613),(73,11678236816),(76,869299194304921696),(78,17114718310),(82,12953510041),(85,110514207400032),(88,972878684850626656),(90,1044961019913592985),(91,12953509990),(97,77077728656364053976031379),(99,9076870068534930620518),(100,1992487076032267100164),(101,38085074460002242498494494),(109,1026939476390772901),(110,572010484828921908),(112,124258102992998),(114,292764215906017313),(117,4353854988144777551891),(120,688330328327437770552456183826),(122,9076870068534930358374),(125,636376745177701365970753560733),(126,86871620378770),(127,94569073385516),(128,7969822202239789449352),(132,3283813213184631152665),(140,1153027619828375705),(141,950363987261989008),(142,7711626289117695385670),(143,9445804952206935859262),(144,1067481769849749549),(145,55616491349502043032576053),(148,35667370430758769629077551),(149,905324691782402201),(151,1071984267951915110),(152,9224444023324234039398),(154,58337681387916815670493336),(165,35738289102901),(167,633897239908163818262113681505),(172,1071986469257093216),(180,905324690909896800),(182,17614319603709528420488620353375043588),(183,60452046828804900686888982),(187,4353724365611158724630),(188,900820541056557159),(189,7121298997547969658976),(190,129757741736114),(192,135252883726493),(195,125906363555942),(196,819750800901554279),(197,100067035111527),(200,9445602261634725052576),(204,1837535724955205722),(208,572022030372397118),(214,69825498636343),(215,29015916919841163728584720),(216,8117540271118999560328),(219,88521357631584),(220,900820541056540744),(221,14647120164125271072791),(222,106113677910112),(225,88521223381088),(227,88521223315552),(228,106113677893728),(229,468429891416006692),(230,8449559148646590988434),(231,106113677860960),(232,9445732883617312669792),(234,5940563246247708852321),(235,15638012006),(236,869299194305118368),(241,292184982579589072035701514265),(242,9445804952208547586144),(245,128654404575399),(256,35737819275309),(261,110513066606745),(270,129757741654118),(271,15369412781),(272,4685869347227119624217),(274,19608222563472163458144244880237756438),(282,11208515686),(284,684616968858951735),(285,12282290278),(286,100616522457190),(287,1148555356684468320),(288,16577388646),(290,727944410248868925175312597026),(291,125908779868256),(295,31435797989174198067961892),(296,3579064702804546494484),(297,2393581855892524201319766002122756),(298,35667149065308140458106903),(299,94564510277676),(300,1908838),(301,1031443075883933799),(305,31133566498237344433741849),(309,125907571744864),(320,990891434562527276),(321,7969939305727786393778),(323,1153027620231151797),(324,6778749005),(326,32040076422541273759055902),(327,869299194304921753),(328,9408902454660232847463),(329,115462748315847),(331,11611168925),(336,5608382211641445982232),(341,7449616431),(345,130857253134438),(346,990912327162675357),(348,125906229125222),(349,9445602264933595349150),(351,6678496043642116210713),(352,391847256133115929),(360,115462211428460),(361,824242854314172481),(362,106115490046048),(366,17114783846),(367,139650930024544),(368,828757450333233285),(370,9445602263833815392416),(372,9224434986983760363677),(386,9445723876418326364256),(397,1416237533059163290003071034625755395068895256),(400,103366375415981),(406,2656538328690782707716),(407,1153042464376094816),(408,4648863263041232551952),(409,9445723876415305941087),(410,34088551759894),(413,19646741822333036586483716),(414,7564011842070027419788),(416,16040943718),(417,125907571605667),(419,255041944922787768852172390404),(421,9408776336827094974560),(425,463918595274227734),(426,1648386740300103745),(427,140203773485158),(429,19608202276110195075674455937776762884),(439,77380661402803833608175772),(440,69823350890549),(442,1071984267951890534),(443,104466222497946),(446,16040452198),(456,8449297895877536530436),(458,9445732885817342894176),(466,220701673461653534),(472,855780697969082470),(473,1143983581363085341),(476,8560118009301302452357),(481,14161469621),(486,77380661420849018107584608),(487,9445804950007443751057),(492,125907571605606),(497,4538430527368699109414),(500,815246101090648108),(502,125908846796933),(510,108312768168068),(511,109412279795844),(512,116009349562500),(513,124805442584708),(518,1807988108997865693200),(521,269902968419044799595709349892),(524,6678496009557054423065),(528,1026932878649892996),(531,179226167279687),(532,83016819318822),(533,98530701312902803938115592),(534,1638599),(535,129757741342822),(539,91812912341014),(543,269902968419188923580549472274),(544,217706389553168),(545,217710416576588),(546,36876591371252581406228503),(547,3984965150914137309189),(548,13356163239),(549,220700573614456848),(553,140200484061280),(555,972888033585070176),(556,213858098855952),(558,531454995149791251),(559,215507366297616),(560,220455168622608),(562,222658218901580),(563,53330676260889),(564,112710814679172),(567,4021858630813608386568),(568,125907571605657),(569,8560320694924705423522),(570,468429890140864541),(572,224853215133712),(574,972887482822967449),(577,972877037260972178),(579,110513871888480),(581,572010483352477741),(582,7248551965),(583,1153052362061488304),(584,1026939476390772868),(585,4685909892270431543313),(587,7121298997547969486944),(588,4021845100771057901597),(589,846777897297649823),(591,1031434827733975136),(592,224307486343244),(593,216061149134924),(594,220459195646028),(595,3911142140323983622172),(596,218256615178269),(597,56631627194404),(598,26576117836),(599,42540468424320309031815059772050604053),(602,1783461189855322142),(603,103915996053532),(604,941362834717261920),(606,14027432032),(607,129207984627762),(609,14027399264),(610,1062960025931481184),(612,14026940512),(613,941364485729419361),(617,74356059205297242683867232),(620,905324691983728793),(629,69825834000446),(630,5172440347758570720003368937627669),(631,8707921674610911125524),(632,12953493677),(633,38085074491528537723805721),(640,454892702778204165),(647,14564270176),(648,14563876960),(650,119310501748832),(651,119310434631777),(658,633902377141776737115384127532),(659,8188190827),(661,828761847439261720),(662,4021867644610805334060),(664,628939433350897161559593754750),(668,574464024742419781414476505113),(671,118759538204825),(675,14832853088),(676,490947888277717021),(678,14832738400),(679,14832345184),(680,1071984266945257574),(682,436897547534540832),(684,1071967224515027046),(692,12913288357932669026334),(693,12913288357382577635358),(694,140202699612256),(695,3911115109377417396240),(696,140202699120736),(698,122610177523809),(699,14161297540),(700,141304291393633),(703,125907571761305),(707,122610379268192),(709,122610378874976),(710,42540468488684726084917124016147570723),(711,122610110439520),(712,1062975419899781222),(713,141302076940384),(714,9445764393419863875757),(715,141302076547168),(716,119311038685280),(717,141301808111712),(718,9445732885817342951520),(719,8191345279406278180960),(720,9445732885817342558304),(721,9445732885816805687392),(722,15369535661),(723,9445723876418527690848),(726,7248388125),(729,140203102093414),(732,1765480877145907216),(733,8560113499103262998630),(735,119307280310301),(742,549504032302653490),(745,94563973275692),(746,1071984268086132838),(752,1144045712696500327),(753,95668317397088),(754,129757741351014),(755,1648378493828644910),(756,135255702298726),(757,27203635085143882028302354),(760,42539758490464161800057097732865040428),(761,1148527868893773920),(765,1108011415703437414),(766,11611168870),(767,34088551882774),(768,15772000358),(771,463926291855745069),(774,1126025813273534566),(776,125908846977188),(777,1044943977483362406),(778,1783495275789672464),(779,1126025815018365030),(786,4353922552585622577225),(788,27203635085143881826861074),(792,1062977070777794662),(797,29140078239749),(810,4021858630813608386630),(814,1648378493627318318),(815,1648386740300103726),(816,1153061708111528038),(820,77380660758732454326886425),(822,828762947354427494),(824,974901),(825,15369347174),(828,118760679055513),(831,1153052362329661542),(832,990910678029410461),(833,9224358429638721380509),(836,12953493667),(839,572010482547138585),(846,4648867771588662247440),(847,6174646317),(873,125908846977120),(876,43827361269562908573114372),(878,3578961118913739759632),(886,3579064701703625629725),(887,436900847076179985),(900,549494686386561077),(906,3837319124235667931153),(907,1044961021121560729),(909,125907370434662),(915,1153061708313116862),(918,17249067104),(920,141304358510688),(921,17248559200),(923,3689546993468761587716),(924,7181475932),(925,216056316706820),(926,218255339962372),(927,257522661221276435168897507350),(928,855785096552530022),(929,32040113293503725050454064),(930,16019964363487499526471684),(931,855784546662498406),(932,217711490449505),(933,171521921191283753743001431220664599232528),(935,3252489),(936,3350793),(937,124806919266468),(938,55528894267421),(939,633902075537673315431165706336),(940,1801489334743490578),(941,217711490408545),(942,3187055),(943,8707732492637753811089),(944,1254504710997364850692),(945,3219733),(946,3252501),(947,138004682694758),(950,3252503),(951,3350807),(952,1108016365787439206),(953,824254399589310608),(954,3350811),(957,3219749),(959,3252519),(961,3350823),(966,3350833),(969,2361466997901248151568),(970,3350847),(971,4685927911613991731216),(972,1148553157863243948),(973,3252549),(974,1648386740300103719),(976,3252551),(977,855784546460942438),(979,55314001523069623900758089),(981,1842025578270933025),(983,29016618026728600356749336),(984,29319771881897334705340461),(987,100617461989529),(988,900808995714924616),(992,1108014716520284262),(996,774708206148550700),(997,2875675),(1001,1144003375592931454),(1004,1026909785281298532),(1007,729668911339962396),(1009,89070240825430),(1010,140201021595750),(1011,810737003167514676),(1012,32040113293503725050454061),(1015,17114095718),(1016,220701673461628944),(1017,8449514118697630974054),(1018,855785096552513638),(1019,17047134334),(1022,140202632290479),(1023,110514207752337),(1024,729663412841750553),(1030,729666712316706840),(1032,3320756242576816054302),(1033,3800452665933491224649),(1035,9408911431621575180353),(1037,1148517972684840985),(1043,864780198695960640),(1045,29017724844893168734535704),(1046,1053962173263609884),(1048,2150175606163239298660135277543456),(1050,38387896309796549945917471),(1055,819744202422255670),(1058,119687567288489461315674144),(1060,1783461189653897241),(1062,846776789799190556),(1068,1765446791144415257),(1069,495231632795855984555747049604),(1071,4353895523839958990921),(1073,8707800064223880511621),(1076,15905595421),(1078,38387305887873854989656080),(1079,1842001386934575125),(1081,129757741424742),(1083,12953575568),(1085,1126000523767685264),(1087,572009935274352668),(1088,9224218811452062122128),(1090,110513871962265),(1092,32039854976021453651410960),(1094,17114341533),(1095,12953460894),(1096,8043699256026075586624),(1097,3911115109376611991556),(1098,108312365498509),(1099,6383343651911002882180),(1100,120957151887492),(1101,14765416580),(1102,224307687669805),(1103,131403519107230),(1105,436884901674197017),(1109,3911115112128210075664),(1110,11879686302),(1111,1044951125517181030),(1114,9076653868811560362128),(1115,9445881513402011557990),(1116,1044950024864448657),(1117,166077403320548737723493462577566722703394),(1118,70125815077915212482134149),(1119,88255274428409791583191074),(1121,17114325136),(1123,1783484832576913453),(1125,2150192940044241323002223600615428),(1126,106115691372688),(1129,1031445275444134089),(1130,10201342041),(1131,490947888277594137),(1133,3468384250457521315862),(1134,106114751766686),(1135,14698307716),(1136,120407396147332),(1137,224308560142381),(1139,1450142),(1141,9445723868168767873120),(1145,1941626),(1146,217710416633932),(1147,3911115109379162546180),(1148,3691421716),(1149,5167751197),(1150,9445795941157780619409),(1151,53330676531229),(1152,116010624786578),(1153,53330676531225),(1155,125909249630372),(1156,106114550341785),(1157,14497235037),(1158,14765555891),(1160,11073396786),(1163,8560230599291517042833),(1164,32040113307022220983836676),(1165,1941725),(1167,12148048029),(1169,617041529609068566),(1170,1153027620230914201),(1171,14161477813),(1172,9224362932137696141459),(1173,14765719699),(1174,13423018073),(1175,77379812776014148785176721),(1176,1004372544080232558),(1177,35737349365785),(1178,8560226105037402456160),(1180,1992455546986249207812),(1181,103366442524819),(1182,16846201029),(1183,1044961022195687588),(1184,14497235013),(1185,1107986125795123352),(1188,1153052362061512897),(1189,7416419880578258722952),(1190,128106527227976),(1191,1049449226176331828),(1193,8412440461270913384512),(1195,1053969871523299533),(1197,8707908163813305417929),(1198,56631627382820),(1200,101715093749812),(1201,9224389965831564861542),(1202,9445881521099733450896),(1203,11878793260),(1204,1256553776073105426),(1205,15235481796),(1207,14765744344),(1208,108312969625746),(1209,103366442524835),(1210,574473093789347045242760659076),(1213,106115154436246),(1214,436900846807425041),(1215,8818075149170713051174),(1217,118760209064081),(1218,128657491828933),(1219,1144042963044647008),(1220,34088551882790),(1223,1130524466507784349),(1224,70124486552012696202944549),(1226,1044961022799585444),(1228,135802438254746),(1229,463922444504809545),(1231,8523653165),(1234,7010587004609114587238),(1235,1044936280767832200),(1236,572022031244599351),(1237,14765555795),(1240,1148553157863170223),(1241,125906430828680),(1242,9224353924939582382243),(1243,455617247499204227614418591817),(1244,1044936280432205960),(1246,15235514584),(1247,6778748973),(1248,101167352111254),(1251,572024229395619902),(1253,855784546460967014),(1254,105014568083509),(1255,619028357324096069213833396381),(1257,15369429173),(1258,1126003273217990829),(1261,100615851286675),(1264,1044961022799724708),(1265,753715),(1267,1153061707910348975),(1271,1040492),(1272,77078097870493995576557746),(1273,10403119255),(1275,59380540940324),(1278,9224241334948897964176),(1279,140754603065527),(1280,129208187396292),(1281,1031448572971917458),(1282,8560320674031970852967),(1283,69823350890544),(1284,10805059646),(1285,1153052362329948353),(1286,1153051260469248096),(1287,127558718603397),(1288,130855172620390),(1289,14765744197),(1290,1031445275444134093),(1294,1153027620230865041),(1295,10604380207),(1296,1126006022332670106),(1297,884835),(1298,59380608049188),(1299,4685869359322553049113),(1300,486445941139406884),(1303,6161744002556537618502),(1304,125907840114851),(1306,1153051260939215021),(1307,4095668131704727093292),(1308,8117414164280642871429),(1309,125357748953229),(1310,35738288889881),(1311,292180448849484069200078495783),(1313,53330676416541),(1314,15369437365),(1316,531485236082286662),(1319,391847256133091353),(1320,21103969179243074555277377280701726750),(1321,3691421732),(1323,59379802349604),(1324,9261121310098747441318),(1325,972885284001063076),(1326,14646953510047129419780),(1328,30240126844950),(1329,1941596),(1330,12148121764),(1331,9445800448059164459184),(1333,1153061709118160998),(1334,8188076061),(1338,4989995228812229313033366214991942),(1339,14647264293610085326885),(1340,8707709976289488380037),(1341,213857293451268),(1342,8117414164280441512081),(1343,69826907979838),(1344,4353868500592994476102),(1346,218256615251993),(1348,846773498580066444),(1349,131403183644834),(1350,1144045712361414830),(1351,6174449684),(1352,9445602261634255265888),(1354,1040476),(1355,8560194570494498078865),(1356,1148518521904537744),(1357,14831493156),(1358,3732399171535531802756479273533513),(1359,69825834000439),(1360,9076653868811761893542),(1361,77379406898120326785867969),(1362,869298644145586204),(1363,125909316288644),(1364,1076482915011870838),(1365,8227927965295285297234),(1366,1153052360249286801),(1367,129757741613220),(1368,1810559),(1369,100616925110425),(1371,11073413173),(1372,9445602263833278415001),(1373,628945781908712744723743039585),(1374,7248552027),(1375,125907571515495),(1376,10671562899),(1377,10335994003),(1378,12282405028),(1380,1148517972080861209),(1381,1648386740300103743),(1382,4685873850826881409049),(1383,1153043564894724192),(1384,38387305910397901178519568),(1386,1126035709280878762),(1387,262470491963639815252983660560),(1388,1153061708850094270),(1389,8043699254927570608275),(1390,1058450378654671021),(1391,1058450377983500445),(1392,982961267046057394155825545220),(1393,106114550341728),(1395,1810554),(1396,120411020476512),(1398,1004372544080232510),(1399,14698610784),(1400,1126004373065146531),(1402,8523710556),(1403,486445941139087396),(1404,9445804952206936744094),(1405,120409141117075),(1406,8523595838),(1408,4353823444802960932889),(1413,1153061708178497638),(1415,172883715516359266454637735780497504747524),(1416,100617462063206),(1417,140200350507178),(1418,923341289315139741),(1419,15906521293),(1421,7748555852247528218794),(1422,218256615301124),(1424,3837377684774920232965),(1425,109961364119641),(1427,1144024266716463193),(1428,900819991233503286),(1429,57731557906280920406761476),(1430,1058473471150235812),(1431,999920078253867162),(1432,8412706204991989375072),(1433,396351403905458184),(1434,127558718038149),(1435,1153061706299678895),(1438,869295345007591577),(1439,74356059178275094559613072),(1440,9445881521097921052768),(1441,633902075611568393511297671332),(1442,783714856452989024),(1443,4353927053985891147849),(1444,8707655931444088512657),(1446,1787958192144424978),(1447,4630945797),(1448,16846127320),(1449,743153319124181090),(1450,12215083159),(1452,8523620381),(1453,1053962173263740972),(1454,1053962173263904832),(1455,1053962173263806516),(1456,8560194579841018003609),(1460,1053962173263822902),(1461,15369412761),(1462,468429893160960045),(1463,4649079464413601824814),(1467,25993897523213369436422148),(1468,110513066713241),(1469,1144019866924482592),(1470,7121271974300736553056),(1471,106115490046133),(1472,396351403905458196),(1474,100067638698036),(1475,53330676416537),(1476,8818295833249102749794),(1477,129208187396277),(1478,1144035809843478556),(1479,35737819144217),(1481,8449590678241492107427),(1482,240188176162233721726641225760),(1483,7969939255144815042658),(1485,531483586814730313),(1486,4501537023824492797987),(1487,1157550457016320096),(1496,572022030103961662),(1497,4501537032622733451283),(1498,1044931881579372553),(1505,572024230268117079),(1506,9445602264932588716189),(1507,572024229194113079),(1510,216057726263300),(1512,129203757678755),(1516,38387305919409498479984711),(1519,1126004373065015443),(1521,8707854107422362206348),(1522,16846201052),(1523,69825498456095),(1524,53330676473887),(1527,115462211403929),(1528,125907034931381),(1529,14765719731),(1531,240188176235921611682650202128),(1536,115462211051653),(1537,572022031244836955),(1539,33249297426088779860983830),(1540,292187098568775836954656432198),(1544,3984965149814424313933),(1546,486445941139406916),(1547,3557007379),(1549,436900846807261209),(1553,125908847100105),(1557,218256615178265),(1558,29139474292761),(1566,745501),(1567,794715),(1568,16577659076),(1569,1031449121452834983),(1571,8449496083956478656540),(1572,3247018800379179769864),(1574,3800421132487614578713),(1575,14497235066),(1579,14497120349),(1582,876589),(1588,57181383196717),(1589,1459221259950268425),(1590,9445602263833278390425),(1592,8560190076241860485272),(1595,91882088771732427979923472),(1596,1787984580960362514),(1598,468429891147571236),(1600,8560320675682781962373),(1601,4353900032388126613551),(1602,864790645331607616),(1603,119687235224578136406892576),(1606,1044931881580167207),(1607,2804229396312455528452),(1609,7248191524),(1610,6778429485),(1611,53329870954521),(1615,55529028624429),(1616,57181383073837),(1617,876645),(1620,109413689352324),(1622,463924643527991334),(1623,3246955748884884955141),(1625,292185285143085369019565654038),(1630,7084364974254185283648),(1633,1031425481550102664),(1634,941305654743367768),(1640,9445777915215808602288),(1642,1031434827935907973),(1643,572024229798092847),(1645,15235514564),(1648,1044936280230731909),(1649,1044936280432230533),(1650,1148519072331612335),(1652,436897547735506969),(1653,101167217803411),(1658,869294787264872476),(1662,69826908110942),(1665,31435650374687562141933576),(1667,990887036314607756),(1669,3579082729848782200849),(1672,12282405037),(1674,135252279746735),(1675,70125077064031577861980292),(1678,1107991623554752678),(1680,1112518865903722660),(1682,1144042962843959422),(1683,3837377684774920298501),(1684,63475874371180876157657220),(1686,1144003374653358099),(1687,12282404997),(1688,140202900865207),(1689,9371936876480968237182),(1692,125909316739225),(1694,1062977070777958596),(1695,1062977070777917636),(1697,1053962173263970376),(1698,120409140994188),(1699,9224227818652122194074),(1700,1062975420906373284),(1701,6778789965),(1702,688321261383786147337877004296),(1704,3246919708542524096529),(1705,986392784616702109),(1706,846772948824260748),(1708,129208187396260),(1709,572024230804963375),(1711,66498447197157976588894340),(1714,55528894341140),(1715,1941631),(1716,120958292697221),(1718,974956),(1719,118761014403205),(1720,67401968339036117913903126),(1721,69825498636350),(1722,465518653890705165458709717090),(1724,1044961021390069924),(1725,6346382552037966684181),(1729,12617949348),(1730,128658230165701),(1732,31435318297265438485389329),(1734,128657491853398),(1736,653663776060946523738429652996),(1742,140200014823574),(1743,31435502800738821360656454),(1746,120960373563591),(1751,55530236583981),(1753,882795696650027141),(1761,1153061705090981983),(1763,75566940555442764048277682),(1766,314473646569893875051563532364),(1770,1053967671761666148),(1772,1053962173263577112),(1774,1062975421308838021),(1775,1148522371201867923),(1780,4827797863492606607893446817030214),(1784,864789545618538560),(1786,69826908110910),(1791,1787958192144269316),(1793,7379400247656378327068),(1798,1062977069368344687),(1805,35667370430758769427734575),(1808,35667149065323534627414051),(1809,4353827965996116385811),(1812,110512529711237),(1813,1112518865903722669),(1814,12617965749),(1818,16019927483509051410784274),(1819,1031443075883933894),(1821,35666780062882019517390879),(1822,118760746303633),(1827,3579082729848245305361),(1829,1031443075414147208),(1833,1153047412648313005),(1836,851263895946756120),(1838,6678464537692285845532),(1844,1482925),(1845,12148121733),(1848,3556933651),(1851,463926292795432998),(1856,125357748199527),(1858,1026939476390387849),(1859,8187912221),(1860,121507645989011),(1861,61662227387347947641569304),(1862,128658230182104),(1864,138004079018200),(1867,125908847100037),(1871,4353850486194484994118),(1877,1108009767845642418),(1886,31435318297265438485323793),(1887,103915995889692),(1888,103907338846236),(1893,1153052360450842800),(1895,990911776400056467),(1899,131403183644839),(1908,9224480051020600803506),(1909,103366241173677),(1913,15302230123),(1915,9445795936211723428016),(1917,3247018808627530489881),(1920,1153051260469248145),(1922,882800644452352133),(1926,57181383008292),(1928,30240126902307),(1937,8227927965295285297222),(1938,30240126771225),(1940,15369576621),(1941,8707908163813305417892),(1947,9445777926760882086064),(1951,130307430506668),(1953,9224430487233430438051),(1954,815241702708314136),(1956,7969939305727786393747),(1960,4501537032623471943730),(1961,3556974611),(1963,129757741859017),(1964,12617949347),(1965,35736275525641),(1969,1787984580960264210),(1972,12953518261),(1973,15905841244),(1976,1581237),(1978,12617949357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470949 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1494334847d1009 0x13c41d872d14d6 0x14d401440798862 0x2b615f8a95100a) (w 0x1064402851108f9 0xc0421880790732 0x11d441c80ad109e 0x1e601b884b0c16)) (q (w 0x1554056c39b1729 0x15040d18a4311fe 0x13c41d85d300f2 0xf6c31f80ac80f3) (w 0x68c27f848d11fe 0x1cc0558804815b 0x213c3968a6b1592 0x13c41d8399073e))) (q (q (w 0x82c4c4883883db 0x63c40287f1054e 0xf5c51e818d013e 0x212c05681ed07aa) (w 0x2104027883b006e 0x213a056c84700f2 0x167c396855714fe 0x1b3c1eb818d065e)) (q (w 0x1504261850f0a6a 0x120a0f6c04f1076 0x25418081d31256 0x3bcc23a856f1072) (w 0xcbc2ce860502fe 0xe6c427872d14d6 0x7b41cc839f073a 0x150c29d850f0986)))) (q (q (q (w 0xf4405685350a82 0x13c41d80371096 0x207c42380791082 0xe7c11f884e80f3) (w 0x2b6027883b0732 0x1cb44f385e3065d 0x143c27041ed8986 0x15340478841130a)) (q (w 0x1be44278b5b035a 0x1e435d86f70dea 0x1e6423804f1076 0xf5c153809f0819) (w 0x20e44c485ff07aa 0x20ec047c07907d2 0xe743f8424d809e 0x13c41d824d0736))) (q (q (w 0x3fc646845c84d3 0xac47c8a5318f2 0x7b42898059108a 0x212c01488410c3e) (w 0xb2436780371de6 0x213c564880507a6 0x13c41d824d073e 0x16142a7402b80f2)) (q (w 0x9a4051802b0a6a 0xae126807907a6 0x201447580291081 0x1d0c42c872d0a9e) (w 0x1c14375863f0946 0xe6c03c884b0e02 0x3bcc126839f109e 0x20ec01583db006e))))) (q (q (q (q (w 0xa0441c40ff809e 0x2b419786050be2 0xdc42583d10e5a 0xe7c42786f500f2) (w 0xac1ed818d049a 0x3fc29a804f1076 0x14f429b8742815b 0x3bcc01580ff015a)) (q (w 0xae027883b006e 0x201401bc72d11d5 0x1e42a788470a0e 0x95c01585d31082) (w 0xe7c047402b8056 0x13c41d802b109e 0x170c7a884428057 0x18fc18a8a9514ee))) (q (q (w 0x1e637389ef0c72 0x20ec047c2f50d9e 0x76c39b40ad809e 0xe1c6af81390f92) (w 0x201406980cf103e 0x107c20a88410052 0x8c29a8d490836 0x18dc18a8a9503e2)) (q (w 0x2b442589ef11f2 0x20ec17a802b107a 0x12cc54e40ad809e 0x259c1b487371126) (w 0xd1c21281dd1502 0x20f4027883b0d9e 0x201442381f10056 0x223440f80d301a2)))) (q (q (q (w 0x23e401187010dd2 0x21042e98609062a 0x213c027883b05ea 0x14d4015883d015a) (w 0x80c35488ca81ff 0x29ec2ab87791336 0x1cbc304858d0e42 0x4920f6c02b107a)) (q (w 0x12c401f80191e46 0x7b2101c4350872 0x80c37884051882 0x201442381cf084a) (w 0x34c06886210cc6 0x15342a3881f16b6 0x8c07f852509da 0x182418a86cf11f2))) (q (q (w 0x20ec17a88410ba6 0x2b4427872f009e 0x201207fc02b107a 0x3fc01484af1af6) (w 0x213c015883d0e5e 0x21042e988f9015a 0x29aa07fc04f1076 0x20f439786e5076a)) (q (w 0x213c07f8ae70056 0x12bc40f40ff815a 0xa4402831701a6 0x21042e9872f01fe) (w 0x20ec17a802b107a 0xa6056884f009e 0x2014069888d103d 0x20f44b3861f16c2)))))) (q (q (q (q (q (w 0xa4056884f0056 0xbd418a81f1062e 0x1a4a014c04f1076 0x12e2027c9670c3e) (w 0x2b8c2d085a70ae2 0x3fe0c28574815b 0xe0c14341858a5e 0xac7b8883c83db)) (q (w 0x92014c0291072 0x3d0a012c195074e 0x13a2015c6f7061a 0x37442e41958a2e) (w 0x273a101c85101bb 0xd7407d83af060e 0x8e611c881481f7 0x2d12126c2090685))) (q (q (w 0x7e418a4257836e 0x1bfc6ff86a704d3 0x1b7c4384279918e 0xafe156822c8503) (w 0x201a1a1c2b11c35 0x182c5b643458a56 0x5cc42f43498b56 0x1e04268807f09f2)) (q (w 0x17b415782451272 0x2dba1c1c6cb084a 0x19044cf8abd1de6 0x117a1d3c27f0b82) (w 0x160a1f4c1970356 0x185432f440b8a36 0x101c1d3440d8fae 0x156c60143a78692)))) (q (q (q (w 0x148c28f857c8833 0x7845e6822c889f 0x148428e857c83c3 0x113c37484a288ef) (w 0x11dc62e84a2889f 0x17bc20481e10d5e 0xe9c2f68433089e 0x182c2d58349080e)) (q (w 0x16120f0c5090d96 0x6ac220440b8816 0x3174250840b032e 0x101c0f0877f0f06) (w 0x16ac1d385ed0866 0x1b2c30585090692 0x1ec40fa822c832f 0xfa42058641144a))) (q (q (w 0x17bc21981970efa 0x1b2c28483a70bda 0xd2420385ab0c16 0x16ac1a183d4832f) (w 0x1b2c30581970596 0x7863058b20832f 0x21921a4c03b1029 0x19e442e43a78fee)) (q (w 0x20544388511193e 0xbfc55043498692 0x9fc3038ac910ba 0x1c8c32b85ef044e) (w 0x2b22205c72d0b56 0x9fc37a840b0dbe 0xe640cb86cb0c16 0x102c4cf88c48817))))) (q (q (q (q (w 0x65c21883d70692 0x12ac0fa83828693 0x140c30583db059a 0x16ac1a481e11cee) (w 0x133c073856e83c3 0xd26212881309f6 0x10c21d80a10229 0xfec1df888e8817)) (q (w 0x3974194443387ea 0xfca227c9731276 0x10cc48483bd05b2 0xe1401442d986d2) (w 0x11de17380288867 0x120e37a83b50e45 0x12be6ad86ef08bd 0xea225cc50710b9))) (q (q (w 0x30521d4c4a10f2a 0x139427184050a6a 0x131e354899a8977 0x1ec426ec53d0d3d) (w 0x13b661f84e18402 0x1486430860b10ad 0x148e261872d0b39 0xf5c1ed839d1021)) (q (w 0x14a60c785448a4b 0x281c410803710c9 0x14a42b78811033e 0x1efc2928859100e) (w 0x317427684a3094a 0xde29a88530402 0x1904430894f12b5 0x14d428f86ff0c6e)))) (q (q (q (w 0x169c59b82568a53 0x13b428784c30e5a 0x208443f886510a6 0x14d429480370a86) (w 0xde42984ed0a1e 0x22dc40380730155 0x128c292872d10b2 0x190432186eb10c2)) (q (w 0x1c1438088650c6e 0x13b41008037152a 0x32b201bc85318ba 0x1b3c35186a5147e) (w 0x3622294c4250a06 0x15bc29280a18142 0x1c0437f8e9f0c86 0x29ac30484250a52))) (q (q (w 0xe7443286f50e5a 0x31741008399073e 0xdc42b85030d9e 0x1496429885d09da) (w 0x30f444e85ad0941 0xb3462e87af08f2 0x59c46d452b87aa 0x289c432452f82d6)) (q (w 0xf5c297852b1592 0x215c28182010a4a 0x214c42e84ed006e 0x38ea01bc32b04fe) (w 0x1cc41fc45258abe 0x1b2c1f1452f839e 0x14be1b4852e87c7 0x3d122b0c4251105))))))) (q (q (q (q (q (q (w 0x26e40c4456783e2 0x22e404280af0b07 0x2be34c848f0996 0xc7210ac2150051) (w 0x541ff4589803a 0xa21ffc017001a 0xd042ea420d841a 0xb9c1c283f68b1b)) (q (w 0x10ec635843485cf 0x16b630d8e2a870b 0x29222e7c03510a1 0x151c5af45d38d96) (w 0x17c649780288bab 0xa22fbc8df0d89 0x235403d45f98c9e 0x1ee27e892d00e6))) (q (q (w 0x1264151838d1005 0xa431b895d03e2 0x242c54744998c82 0x1e427e895d0626) (w 0xba2303c6c90542 0x257403886bb03e2 0x344440384990c0e 0x38f420284170822)) (q (w 0x13f4496807300f6 0xa417186370542 0x201a24cc9ef0c82 0x20241b88e591eea) (w 0x27bc32080290932 0x1ec20a892c8933 0x1ee24c88190542 0x2272150c50f11a5)))) (q (q (q (w 0xe8c06280ef0ede 0x2bf440984fb1d3e 0x10b438d831b084a 0x201c150880f102a) (w 0x1c0429a817d13a6 0x267c40c86e70d92 0xcac03d89ef0c6e 0x63c415407b860e)) (q (w 0x2f1c10083d70a56 0x1b9c03d8809073e 0x335c0c783a480f7 0xe7c54f8a0707ae) (w 0x2e6c40740c58dce 0x14b440a8f2910e6 0x122431b80291032 0x3964190449993de))) (q (q (w 0x1524190c029100e 0x202429d89ef0932 0x1b9c3648701018a 0xe8427540c580f6) (w 0x1c421d0c6e719ae 0x218a24cc6c91056 0x20340b18d6f0b32 0xa5c15a8ecf00de)) (q (w 0x20241c68e8b060e 0x200c24c8399073e 0x14d431b83a1018a 0xa4373870113de) (w 0x1eac1ed407b80f6 0xe84373848b11c6 0x21b43118cfc818b 0xf541ed81ab0af6))))) (q (q (q (q (w 0x1c42245c53d0d92 0x126636483d30af6 0x58c43180b310f5 0x3b3c0378469131e) (w 0xa5c1838d531d16 0xe641cf8809071a 0xa4245849907ae 0x200c29a8637018a)) (q (w 0x29b461f870113de 0xa203dc6e700f6 0x75c49a448b955a 0x7c454b44998986) (w 0x202a018c61f0062 0x3fc395454980f6 0x2e4c01440ff93e2 0x181e2f183048b33))) (q (q (w 0x183e26186190d35 0xa210fc21f0051 0xd960e7836516fa 0x20ba311c54f0d01) (w 0x201a313c80301d2 0x188c014464f8972 0x199e01d88668c47 0xa233cc3fd09c9)) (q (w 0x18140e542998532 0x1bac5b785d28cfb 0x1e8453b822b084e 0x1d8403c88f508ba) (w 0x7dc17a84ff0c7e 0x142c33e8ca303fe 0x246203cc6710a12 0x1e438285c9157a)))) (q (q (q (w 0x7fc30285ab1946 0xa203cc5090cfa 0x9dc0f7426d84da 0xa20f7c5bd0462) (w 0x227413c42319cd2 0xc5c0f980cf10de 0x9de17a8315187e 0x6022dec2271171)) (q (w 0x3ee1c380fb0d62 0x14d431b8d3f0541 0x60620a8a9513de 0x12b2150c2f70c51) (w 0x2612314c6431bfe 0x11f4271808b0a8e 0xd9c288892709ca 0xf143a044e58602))) (q (q (w 0x3bec21185388cfb 0xe5e13f83968d03 0xa21c7c38f0051 0xe4c014438d871a) (w 0x84610880288727 0xa2171c2e30051 0x814014428b8516 0x84e1098028840b)) (q (w 0xa21c4c3890051 0x19440144295852a 0x192632480288ca3 0xa2151c2a30051) (w 0x194c014429b8536 0x19e03380288ca7 0xa2036c06d0051 0xa7c014406f80de)))))) (q (q (q (q (q (w 0xa7614e8028853f 0xa213ec27f04f9 0x1a4014427184e2 0x192e325802880d3) (w 0xa2139c2730051 0x9bc01442d785ae 0x186030802884df 0x25d2031c0630051)) (q (w 0x269c014468584fe 0x1a2e43d80288d0f 0xa2346c9b30051 0x2994014469f93aa) (w 0x1b1e53e80288d53 0xa2370cadd0051 0x9fc54546e3915a 0x1c6654480288e27))) (q (q (w 0xa2394cb3d0051 0x2c6c01447359692 0x1dde55980288ed3 0xa23bcc8970051) (w 0x2b6c014478191ba 0x1e2e44880288f0b 0xa23afc75f0051 0x9fc0f5478f978a)) (q (w 0x1ea658a802883d7 0xa23d6cd070051 0x9fc57d47af99c2 0x1ed651880288f67) (w 0xa2170c2e10051 0x34cc01447c995e2 0x1f866ba80288fa3 0xa23f5c8bd0051)))) (q (q (q (w 0xa5c01444f189e2 0xcf619e8028852f 0xa2339c6730051 0xba401447ed9af2) (w 0x1fe65bc802885d3 0xa23fdc27f1dad 0x3ca4014480594f2 0x16962d28028903f)) (q (w 0xa241ccb2d0051 0x3554014483b9d12 0x21067828028907b 0x2b22421ceeb0051) (w 0x394c014484784fe 0x213e13f8f3e9097 0xdba42acd470051 0xb94014436f84fe))) (q (q (w 0x216651c802885cb 0xa2040c0810051 0x1804014467f8cfe 0x17f62fe80288c03) (w 0xa2431cadf0051 0x21cc014402f805e 0x16562ca802890e7 0xa2061c0c30051)) (q (w 0x26d401446838d06 0x2236735802890f7 0x1e62298c5310051 0x464014479984fe) (w 0x224654c80288233 0xa244bcb0b0051 0x2c440144817902e 0x22b67678028914f))))) (q (q (q (q (w 0xa2458ce290051 0x28d401448b39bba 0x22e65488028916f 0xa245ecaf90051) (w 0x9fc004406b80d6 0x4ae09580288013 0xa209ac1350051 0xb9c014427f8772)) (q (w 0xa62d6802885cf 0xa6215ac2b51159 0x124215bc2bd056e 0x200440642bd8aee) (w 0x124600a800d0773 0xe24446887b0aed 0x1c414e45ad8d76 0x22b630d8d58911b))) (q (q (w 0x132437888c30e45 0x198c40b86490d2e 0xf5c64183a49187 0x15c4393839907aa) (w 0x18d4137809302ca 0x1a5c26488c30d66 0x1bc43318649102e 0x2ac435426f8ce2)) (q (w 0x197c4048281168e 0x64c0b3875d0bfe 0x1c1c16787f10f0e 0x320c04f86df0ce2) (w 0xe641d2c3d507ae 0x1cc2d586050ce2 0x1cc2d583a48cbf 0x325433886051946)))) (q (q (q (w 0xde409b8778874b 0x215439a80c3100a 0x14a445d40c3871a 0x16ac302867105ea) (w 0x20a441788230e6b 0x232c6e184f48ebb 0x18142818425168e 0x2e2412f44f58b56)) (q (w 0x2ac30f836b0d32 0x1de633883110986 0x1d7412b854f0b45 0x181438e866b08ea) (w 0x1e1e36f872d1946 0x1944248c0170921 0x1e1c39386970ada 0x1cd43dc47878e5a))) (q (q (w 0x546c6800d16d2 0x15b43288735802e 0x1ee639687270d2e 0x11d42d1854f0eb9) (w 0x1ee438e866b0bc6 0x1cb465186050f0e 0x30c3ae471d8dbe 0x1de438e867708ea)) (q (w 0x7dc1e8807303e2 0x1adc35886df05c6 0x9bc651865f074a 0x181464a85ab0e5a) (w 0x1c9c2b687348187 0x1de438e84bd0186 0x1cc1e881f103ee 0x328c32f82e3074a)))))))) (q (q (q (q (q (q (q (w 0x16ac396826f0dbe 0x323a061cc950c0a 0x2d3c17b80bf09ea 0xc7418a82810c7e) (w 0x30c52989f712ba 0x19c46518c950cbe 0x3242f740c38e5a 0x1f5c3b083550252)) (q (w 0xbdc05f8b1d08ea 0x257418e8315169e 0x328c2d58c9514a6 0x17ba05fc6710c0a) (w 0x31da094cacb057e 0xf541eb8c83013e 0x1f5c3be812904df 0xbe458e873b0f12))) (q (q (w 0x7fc2d586050ce2 0x16ac137428183ee 0x12b2137c6710c0a 0x172438286ff090a) (w 0x23121d2c6050b56 0x3043ac44758dce 0x13d62c182648183 0x24a2c1c3fd0bb5)) (q (w 0x1c94248866b0ae6 0x1fa22b9cad90e46 0x25c42eb465f89ba 0x1ac601d88708baf) (w 0x53e235884f029d 0x34f2076c0ed02ed 0x5146e341778bf2 0x11ae49e830f1586)))) (q (q (q (w 0x1a5238ec3990d05 0x4ec0ad4735951a 0x1d6c6a584ac8eb3 0xbd4552884c8eb7) (w 0x3d8c3ad477987a2 0xd7445c47879ea6 0x233c47c8d6510f2 0x213e28388c48f73)) (q (w 0x3494039864d0b21 0x105471b82471402 0x164628784c30c32 0x2dea42ac98709d1) (w 0x1a4434a87330592 0x143c26188550682 0x34c5c684e890ab 0x19443248d249187))) (q (q (w 0x2154461831d03f6 0x21562c888cf0a1e 0x138a2f4c2410bd1 0x23e406988af171a) (w 0x21544c285e910f2 0x9bc44548558a1e 0x1e243be84c50252 0x192417180e90fba)) (q (w 0x454437873d0e76 0x7fc0fd8f53022e 0x26144ae862103ee 0x1154226803f080a) (w 0x19c403986050b56 0x233c28784c3109e 0x131642a88c50b22 0xb8c22a844904c1))))) (q (q (q (q (w 0x45c0f881fb007e 0x213c47c8879063a 0xf5c64a871c8893 0x2fcc41b84871116) (w 0x130c22480d316a2 0x151c2c888cf0a1e 0x230a224c61f098a 0x10f408b8455880a)) (q (w 0xaa416780a30136 0x7ec30583db07ae 0x121e7a98c790f12 0x115663e84550639) (w 0x58a262c7330f71 0x7242a7871d8726 0x34c46188371476 0x121c171888b098a))) (q (q (w 0x1704427845503f6 0x115622488a90c16 0xff2243c1c90e39 0xa5c3d68d450a62) (w 0x172238ec837071a 0x34c18b86ab11ae 0x31f40f881fb0e3a 0x17042028a3b09be)) (q (w 0x1fc238ec8a90c16 0xaa408b8b810086 0x9b4037833c8f5b 0x354c0db82570922) (w 0x24341c687d110c6 0x1eb406988370a9e 0xf5c65083990206 0x22a4305884f07b6)))) (q (q (q (w 0xcf622484550e3a 0x20da22ac0d30f71 0x36bc23b845500d6 0x170419e888b0e66) (w 0x24a19ec4491152 0x57403181830b2a 0x1ccc1c9878f090e 0x60e2a781c908ee)) (q (w 0x2b8c219826d0535 0x21e40f883af05ce 0x20dc06988f9063a 0x17e439984770306) (w 0xa7a0c1c33d119e 0x24a413683b900d2 0xa5c3e88be504ae 0x34c41b838d0a9e))) (q (q (w 0xf6c16483d70f5a 0x40c2fc81831116 0x233c22488a9109e 0xd4c30b4183867a) (w 0x5f42a78be5118a 0x3240698307106e 0x2e3c0b88b8110f2 0xcc4788874488ab)) (q (w 0x11d46568616890f 0x1bfc5f284d50d46 0x193432389870922 0x115443c80c90c6e) (w 0xf5c6578487171e 0x40c1ed82cd0596 0x233c22488a9109e 0x330a0c1c183067a)))))) (q (q (q (q (q (w 0x7c408b803f06ba 0x213c47c831d10f2 0xd74638817a8893 0x112222ac2ed0c36) (w 0x222c19e88cf05da 0xb7c41b433d8306 0x222c19e80d305bf 0x12f479b41838306)) (q (w 0x37fc3148748867b 0x1ac13cc27918ba 0x31746ff88448893 0x2d0c48b84ca88eb) (w 0x85442585f90836 0x186c23a881f0b4a 0x15e416488cf01aa 0xf6c481878704a2))) (q (q (w 0x213c0c18f5307a2 0x132c2f08694890f 0x106c456875f0536 0x8541c985f90ce6) (w 0x178630d82ed0b4a 0x222c0438c3f0891 0x325c41b8f53090e 0x21e1d3884f0306)) (q (w 0x33607180cd0221 0x34c18e81f11159 0x60e2a78987106e 0xe9a224c19b1719) (w 0xebc22a41838306 0x1fdc7928864874f 0x10dc68b42df85be 0x294c47c81f1020a)))) (q (q (q (w 0x186c59a886506d6 0x222c0cd88370fee 0x1644043832b05be 0x41c3a542df8206) (w 0x18242128b9b0872 0x22a4462842d0e36 0x21943388193034a 0x10140818b270fee)) (q (w 0x41c66d85da820f 0x186c04385910306 0x139a21bc2df10f2 0x10dc1048577020e) (w 0x16440c1861b166a 0x66c41b82df10f2 0x8342cc4107810e 0x41c1d3888a8307))) (q (q (w 0x40c2c882df10f2 0x6341ae8190820f 0x6461768733010e 0x8364548daf0865) (w 0xe6419c81050989 0xbb43388107010e 0x21940c8887905ea 0x18b43ab41918fee)) (q (w 0x130c506861f0d32 0xbb40c88099041a 0x233c043818d0e66 0x6463fb8865020e) (w 0x112441b8c950fa1 0x21940c8888b0336 0x233c043818d0fee 0x32540354107820e))))) (q (q (q (q (w 0x6a444587f710ca 0x21c083819d106e 0x83640f85e08323 0x21e41c380fb000d) (w 0x1fdc432820d04ee 0x20dc0d4888b031a 0x233c0438107033a 0x2c3c25740078322)) (q (w 0x19c428588350946 0x1972043c443163a 0x1e4c3ed816d0452 0x12bc377807f0e76) (w 0x6842ad84190562 0x19c42858835010e 0x32e0b980ca810f 0x283207dc6df0799))) (q (q (w 0xbc049410785c6 0xbe0a188e10dc6 0x20dc0a1c05d105d 0x22f20b9c2dd02db) (w 0x20b42b88651097a 0x29ac33087270de6 0x20ca0c8c72d013a 0x20dc1b6860d133e)) (q (w 0xc041c4867d0e82 0x352c3f4420d889e 0x13945228c3f1066 0x20dc62e881b1006) (w 0x8344118173153e 0x836412844f0712 0x20da0b9c1731045 0x200c4118847153e)))) (q (q (q (w 0x2094106836706b2 0x1f6c32e870c841b 0xe8c436807f0a36 0x1b9c36483a1152a) (w 0x836106823080ff 0xac63f78371106d 0x1b9c16fc51b0e19 0x17f4062887f152a)) (q (w 0x195c3f788370ce2 0x208415888230aa2 0xac612c8825041a 0x17da19cc5f90bc9) (w 0x1bfc41b86e505ba 0x18dc416857713de 0x21cc41c8a0f0fda 0xdb615880890072))) (q (q (w 0x1dfc63c822f08b9 0x5ce12081728713 0x2a5432e82df0825 0x19c437383a113de) (w 0x20dc1e2845285bf 0x7dc651878705be 0x3d4c63c87d703fe 0xb8c12f83611006)) (q (w 0x20cc11d81f104b2 0x209410688210672 0xe243ad42df83e2 0xe641cd81f70322) (w 0xdb40a588371066 0x23e40f88671153e 0x208c1068821104a 0x22cc2bb419185be))))))) (q (q (q (q (q (q (w 0x14d45f286370d8a 0xbcc35389e30dfe 0x5cc1588089062a 0xb7e10688210322) (w 0x2c7424e875b0979 0x20b400d841d00da 0x278c29a84d50aee 0x6e35386ff0c6e)) (q (w 0x3bdc28787e50af1 0x182c41482e31b4a 0x138c273840518fa 0x14d430086370036) (w 0x1a9c4f188230dfe 0x644158831514a6 0xb7c419820d1042 0x179426b85d68037))) (q (q (w 0x2245f286c50072 0x1bfc41985350c6e 0xbcc0b98c9513c6 0x1b641083150d4e) (w 0x7c44f083970f65 0x22401c8a0f0fbe 0xac403681fb1066 0x6e10688210036)) (q (w 0x1bac32183430add 0x317438087050d46 0x12d4542852a80db 0x140c0b741918596) (w 0x200c01d8abf1052 0x6440c9816702d6 0x6c07283d31046 0x1b7c1b740e5904a)))) (q (q (q (w 0x59e41188370e5a 0x5ae1cc839d0746 0xac4ab896f002d 0x3a5c49587df0b6e) (w 0x2a1429a88030a22 0xb3430d84b500da 0xf5c1ed839902d6 0xe5c412801b0d96)) (q (w 0x2a14220402b8622 0x27820b5c1af00db 0x1f7c2db820912de 0x5be30d8e971256) (w 0x151c4f184bf1059 0x14440b785350a9a 0x8040b3416f9006 0x2a140d288490c2a))) (q (q (w 0x3941ea839902de 0xc441cb88250056 0x143c261825a8057 0x6c01586091052) (w 0x94406a84748057 0x6a428583d707b6 0x2afc40180e59ea6 0x209400d86091052)) (q (w 0x16dc7ab41678056 0xdbc07f87130cea 0xf1437a8b1306f6 0x208c41b83070dbe) (w 0xac41284ed018a 0x301a0b7c311072e 0x3fc6ce865701be 0xf14589837b03d6))))) (q (q (q (q (w 0x380c41183070dbe 0x1bd400d882f09da 0x20a428480c5106e 0xc441cb8167104a) (w 0x208a07fc02b02de 0x7a44b88a5305a6 0x18d44568a0103e2 0x1bc42da86470cc6)) (q (w 0x13cc40180ff0c36 0x6c62e80c5106e 0x20a2015c02b104a 0x20bc13580ff90be) (w 0x146c28e81678d96 0x6c0b7ca9510fe 0x367a0d7c02b1042 0x7a674f84a708fe))) (q (q (w 0x59c065c0cb09f1 0x1c1435286eb0c86 0x182428181e90e02 0x20bc13588291c06) (w 0x6bc0b3cc5d0d96 0x6be01588210036 0x7ae01589d31041 0x208c41288a3035d)) (q (w 0x2dac40141af83d6 0xae0158821035e 0x19c15141af843e 0x4fc04987850dc6) (w 0xde41bd826d028a 0xc06c413f861e 0x11ac11484288007 0x16dc20180b90e6e)))) (q (q (q (w 0x176420f80230d7e 0x16940148a5311f2 0x170400d85f90c36 0x6bc410802b042a) (w 0x24b47018224828b 0x11ac06f80f7105e 0x20a430485c10d96 0x1afc2db84030a32)) (q (w 0xa42ec8d85083e 0x17e430d88ad0b4a 0xac10a801b103e 0x1fc2015c1451046) (w 0x140c27c41458326 0x6be36588291c06 0x1c3c57e851b146d 0x35420f5c9ef0dce))) (q (q (w 0x171c131820d9092 0x9bc30a83a10dfe 0xa0417c8c790f12 0xc7418b8ca30d4e) (w 0xac419882511f2 0x2ac0d7421f8036 0x87c40180ef0076 0x9bc12283a30846)) (q (w 0x1e243a4876b0efa 0x7fc63c873b0502 0x1a9c35682f705f2 0xc5c18e8ca31046) (w 0x16ac30286cb11f2 0x209401588330036 0x87e4cd882e81df 0x147435783130396)))))) (q (q (q (q (q (w 0x1b2c37587010a36 0x20cc00d85ab0c0a 0x1d72112c0ef0056 0x7dc09481070656) (w 0x20dc05f826f0e5a 0x2a543c1878d0faa 0x18fc25384a10946 0x16ac30286cb0c6e)) (q (w 0x20cc4128ca30036 0x96e41082250056 0x1c14131c485094d 0x1814112825b0b92) (w 0x2084651801b0b56 0x20ba112c02b1066 0x1a9405d8431035e 0x172437f8c7911ee))) (q (q (w 0x16ac30285cb088e 0x20cc65180ef0036 0x29dc0e541af8056 0x6bc37d870904b7) (w 0x30fc3ad801b0c0a 0x6be01588331a96 0x1e42c280a30db9 0xd0c09487ab0e86)) (q (w 0x278c18a81f704de 0x1e343ea81af152a 0x352c3bf84a10946 0x328c112875b187e) (w 0x1b2c412882101de 0x20cc00d85ab0c0a 0x2b12077c2310056 0x13542d641298422)))) (q (q (q (w 0xcbc07f882e835f 0x323a112c72d0d96 0x172c2e481fd03ea 0xac320883284d7) (w 0x147c37f826f81de 0x121462e88f68563 0x172c2e481fd05bf 0x16ac3028825032e)) (q (w 0x3bc01588330036 0x18ac2688bb2832f 0x2d1c3bf873d048a 0x10c441787bd1c06) (w 0x121416f84a70a8a 0x172c2e4844703ea 0x6c2d586050d96 0x65c077802b1066))) (q (q (w 0x20ca00dc2b104de 0x6c077802b137e 0x2dfa015c0a50037 0x3be00d83d1096e) (w 0x65e7a9863b04f1 0xac40180ef1042 0x7c4238402b987e 0x3be13b8a531006)) (q (w 0x20840fac4b717e1 0xf44015882301de 0x186c148402b8036 0x1cbc2d986691006) (w 0x17600d805d106e 0x380c1c284b1001d 0x20dc39785b30c12 0x10b441485c10036))))) (q (q (q (q (w 0x133428b8c4e81df 0x37344db881306be 0x208c07786e70aba 0x190c221879b00ba) (w 0x317461f801b0c6e 0x176015842d1052 0x16cc656879d168d 0x1a8c29e84650fb6)) (q (w 0x27bc37f8705106e 0xac414842d00ba 0x7d2015cc5d187e 0xac417405d87a2) (w 0x22c4ab882c8057 0x22e0b980890072 0xae01584ff105d 0x22cc329864b1059))) (q (q (w 0x135426b81830fbe 0xac10a40ef8d7e 0x2a4397873483eb 0x186c44a85f10bb2) (w 0x2a623b82a30b4a 0x11dc0fa829b04da 0x17e4015801b0866 0x1b34417402b8056)) (q (w 0x6c1da845283eb 0x22a122c1f50056 0x22e35e86bb0df2 0xc1c0a1c1431045) (w 0x20dc04481730d8a 0x21ec6234173848a 0x1b0c26a84d701de 0x562045c08b02e6)))) (q (q (q (w 0x146c38680390cae 0x27bc43f863701df 0xac00d808b152a 0x91441b86e703ea) (w 0x5ce1e884b68117 0x18dc21980ef10fd 0x1b9c0458a9513de 0xac00d8245106e)) (q (w 0x18640c0408b83ea 0x14744cd882901df 0x20bc219887f0a36 0x7d4015801b152a) (w 0x183c41441818116 0x1474112899b07ce 0x1cc429a84a70a36 0x7c455742258036))) (q (q (w 0x190c11289e3062a 0x3174410808b0c6e 0xac0c08837105e 0x180c0f4418183ea) (w 0x13f449f88291c06 0x7c427484e70c22 0x1c143538535062a 0x317441781810dfe)) (q (w 0x7d401588210116 0x10ca0c0c01b0866 0x7471184ad1bfe 0x1c143808a8f0902) (w 0x140c0f484350872 0x18244178e031736 0x60420284151052 0x7d4015801b1042))))))))) (q (q (q (q (q (q (q (q (w 0x6c1e884b70116 0xac0b781668303 0x200a0b3c1f50116 0x15600d8f5300aa) (w 0x1acc4178f5701fd 0x20a207fc01b0f32 0x3fc41b80ef043e 0x22c253851b0a3a)) (q (w 0x190c31e86370302 0x18a2077c1f50056 0x3bc38089e304d2 0x1ccc0b3882100aa) (w 0x6040fa802b0036 0x208c334882881df 0x1b7c41786110ec2 0x1e640f881f903e6))) (q (q (w 0x20dc02a8317062a 0x27bc41086a70a6a 0x1ccc0b386ff0e0a 0x22c0fa802b0036) (w 0x2a202ac0ef0302 0x11dc2fc82150b2a 0xac0c080550e66 0x6a015c01b03ea)) (q (w 0x26c4672405585da 0x1b7c1dd835d02f6 0x74202ac01b00aa 0x174c4178e030a1e) (w 0x1c9c5718657013a 0x1cbc01588330ffa 0x2a8c056408b8036 0x1cbc28784c3166e)))) (q (q (q (w 0x2a470185f28153 0x20bc313850709f6 0x200c04585570ada 0x15441186cf0a5e) (w 0x6c1da801b05da 0x22e1b1844e80ab 0xdec4108c9f0865 0x208c35b81850022)) (q (w 0xed44ff84830e4e 0x1cbc01588330dea 0xa1a008c0550036 0x1cbc1e884b7076a) (w 0x33c39e40a98036 0xeac0d387910222 0xc404981650d3a 0x200c3138a4f0a02))) (q (q (w 0x8ac11482ed110a 0x1cbc38383d105ea 0x19ac02a84ff0036 0x17bc11385d31c06) (w 0x195c41786cd0b56 0x20cc008809d0c0a 0xc605488210056 0x208c36f835d1a39)) (q (w 0x17bc113801b0062 0x195c41786cd0b56 0x20cc008809d0c0a 0x22c00d40118056) (w 0x6c4cf84328063 0x4441b802b1066 0x3254018882080ab 0xae015883300aa))))) (q (q (q (q (w 0x20dc00d83af0285 0x440b640318022 0xa8c12486948117 0xf405380b31ace) (w 0x4d424d823703aa 0xd7405286e103b2 0x22c41182d5016e 0x4441b80550062)) (q (w 0x4600d802b08ee 0x6e3998ae305cd 0x1814264809d0d31 0x181404e402b8c06) (w 0x156003881c8063 0x1f42045c1c90021 0x2a600881c30a9e 0x152056c0d30021))) (q (q (w 0x1dca059c879014a 0x178c096812700a6 0x1cc72588ce81df 0x345400882410766) (w 0x1640b480ef0386 0x219443c83610a2a 0x153c00840ff8fee 0x37c271873f024f)) (q (w 0x3bc68a89c10d6a 0x61c01d83610a22 0x3fc454818702f2 0x3fe3fb886510f2) (w 0x2a61d98c950151 0x1fdc43280ff119e 0xe643fa40ff80aa 0x22c43bb87d2826b)))) (q (q (q (w 0x233c1d98011192a 0x219402c857f1296 0x1c40e83610fee 0x137c420414390f2) (w 0x6fc03186c70092 0x276c1c6868b0fa6 0x1c2464a86e50eee 0x21e40a188a906c2)) (q (w 0x20743fb886501fe 0x2cd43e94049800e 0xb4c43c861b016a 0x10b402488cf0e36) (w 0x21e4003881d0286 0x20c2024c0b31116 0x150437485550552 0x29b40d18a4311fe))) (q (q (w 0x50c45480490022 0x1c40e803b09fe 0x3fc059888b10f2 0x1fb40c5888c800f) (w 0x9e433985e10bf2 0x97c029822708ba 0xda41768c8104ce 0xc5c0118c3f0656)) (q (w 0xc540f8861b0e2e 0x219400382f50ce2 0x1a4a024c8cf0fee 0x17e43f6884b1576) (w 0x22b430d867305c6 0x124445857909c2 0xc540f8861b0e2e 0x1c17a88cf187e)))))) (q (q (q (q (q (w 0x2192024c7f710ca 0x2ce02487f7192a 0x1f4c0348d450a61 0xa5c0f8839917be) (w 0x294c0a586e5071a 0x21941d980110e12 0x34b205ac0070fee 0x7fc0fb8761052e)) (q (w 0x4417a8a53062e 0x1c3fb88650766 0x40c05a88a91162 0x219402483b30022) (w 0x1aa059c0b30fee 0x114454860b1942 0x2cc44583690382 0x219402483b30022))) (q (q (w 0x14c09140498fee 0x2ce161826080d7 0x105450184d717dd 0x219402480a8816b) (w 0x22b474640a98fee 0x2a446785110a9e 0xbd418a81f10092 0x3fe3fb8865000e)) (q (w 0x22b431b89871e55 0x4406885110722 0x23e40f8802301fe 0x12400382f5062a) (w 0x233c30d87f710ca 0x42003c0550152 0xcc15b40498726 0x1a442c84e904ae)))) (q (q (q (w 0xe3431184e30aee 0x138a02ac54f052e 0x70c00840a98aee 0x16a42d580e081ff) (w 0x50e5a080068247 0xf5c51e818f0a55 0x130c1a541658402 0x1054123818282cf)) (q (w 0x5be1d1881082db 0xf6c61e88fb1021 0x17220c0c165073a 0x7f4351818391ee) (w 0x26fc78686ff0a86 0x61e61e8c5d0c82 0x9aa0e1c4251965 0x63424c80cd0b56))) (q (q (w 0x1c0c29a8543065e 0xdda066c5070c82 0x20ec15a41c990ee 0x7d6109883c83a3) (w 0x214210fc6711709 0x13b443a4225806e 0x19c436a8850848b 0x9ae1b4849684d3)) (q (w 0xdd2137c1cf1571 0x1f41824287885a 0x1444303407d897a 0xac626186988523) (w 0xd6c1c180e30815 0x38e2128e770c16 0xad626481c70b4d 0x1afc26b88b30fc5))))) (q (q (q (q (w 0x38820b6c8d302da 0x2b8c04042b78b62 0x153450a42d384da 0xd2e081892c85bf) (w 0x421adc94d0bb1 0x1b9c5e1435f8a96 0x13541838eaa86db 0x190c31e807e86eb)) (q (w 0x28dc4f7438389d6 0x247c0084385987e 0xe4647985e48713 0x1a6a1c9c07308a1) (w 0xe9e46683dd0992 0x4920b1c1630021 0x1444574412596aa 0x1af452c43ab89aa))) (q (q (w 0x1c39782d88767 0x1ccc00088c085b3 0xbb40ec8c6d0732 0x704052887506d2) (w 0x1ccc137400185b2 0x40088b5905da 0x3d6c08a400185b2 0x3547b187451092)) (q (w 0x7dc5c78317019e 0x17fc1cd82f5062a 0x1cb4061857284df 0x1bd404a87a9047e) (w 0xaa41cc8441071a 0x4141ed83d71ec6 0x2e3c18a81f104de 0xbd40818317019e)))) (q (q (q (w 0x9b456a87248187 0x216412b859b0b1e 0x15437a8ddf0772 0x1562a78297071a) (w 0x18fc2e18f51094d 0x9be65187010dfe 0x21aa16cc1f70825 0x59c01580c31122)) (q (w 0x181401888170e5a 0x129c24285c90c16 0x1bac00382d90e0a 0x140413786a30dce) (w 0x32547a98149062a 0x225a015c6711946 0x3254383872d0502 0x1bfc31b82f51946))) (q (q (w 0x83430a40318d4e 0xc400383a115fa 0xc4c7b184130a36 0x328c64a8f5303fe) (w 0x1a9c37f89e305ee 0x4540718b768063 0xf6c302809b0396 0x1d143eb88490bce)) (q (w 0xc7406a8f531ec6 0x1c341d186710742 0x30e33886ff15fa 0x1a5c25e86010921) (w 0x2fc396809d102e 0x146428d80c3000e 0xc418e80d3094e 0x278c37f86370c7e))))))) (q (q (q (q (q (q (w 0x1a9c35582f705ea 0xc66518c950206 0xc418b802b0159 0x146c2f78a508057) (w 0x2a5438683a31272 0x1b9c1d08acd0e1e 0x1a543968657000e 0x141c171861f020e)) (q (w 0x130c0fb81ff03f6 0x18fc31b802b0696 0x17147a985c30c72 0x3d8c1d240318ce2) (w 0x1bfc3538317019e 0x30e155865c817f 0xe641e2810910e1 0x1b943738007047e))) (q (q (w 0x2fc01585070dfe 0x59c00340bf8f0e 0x146c1ed870d0592 0x110c08686050186) (w 0x72c4f187d7095a 0x3d4c7b1831d062a 0x2fc01886390c7e 0x1e1c015850d0696)) (q (w 0x1afc16f402b8ce2 0x38dc50083ff12ae 0x143c20a84c30c32 0x1b43f84031848e) (w 0x10ac2028d4880db 0x7c40ee85e5068e 0x3543d08c2b0e7a 0xee205fc5f9019e)))) (q (q (q (w 0x1afc26b82971166 0x1e8a061c5f909ce 0x34a404940e3860e 0xdac11b82330d7e) (w 0x85434682610bb2 0x30c20f805b0c36 0x1b404a82cd0bf2 0x34c008854f02e2)) (q (w 0xc41ed82a90592 0xf5c08183d10622 0x1bfc14283148213 0x19c42f783e30d56) (w 0x133c44e86fe821b 0x11c27b87510d4a 0x32408686091142 0x1545428c5d081a))) (q (q (w 0xe8c0ba80070b66 0x45404d806d171e 0xf5c15483990212 0x34c00880d507b6) (w 0x40c018892d085a 0x36144d541098ce2 0x1c942ab856d09ee 0x21ac39686df15b2)) (q (w 0x5ac30a839b000e 0x19c44508be5150a 0x34c008854f0062 0xe640828193034a) (w 0x18dc183817c821b 0x16a437f88711a62 0xab41a183e30386 0x24b40b582ab0736))))) (q (q (q (q (w 0x69433881030062 0x185400386090326 0x4140d2810d150a 0x34c0818031125a) (w 0x4340c883d4821b 0xe0c4f7410d8326 0x10b408685b3000e 0x43608481a50062)) (q (w 0x1c615861509d5 0x59e19c85b303e2 0x15140bec4630c89 0x1ef43e786ff0912) (w 0xc5461586a713c6 0x116c0be41918056 0x2284304846e82fb 0x122438086a509ee))) (q (q (w 0x12b42a28700841b 0x1ef40be8569041a 0x10f2106c7cf0f8a 0x11fc27b88a10c12) (w 0x1bac2568569090a 0x83437f87050d4a 0xac3e288490742 0x64c3388103125a)) (q (w 0x8ce174886a841b 0x1ba4253847f017e 0x1bfc38286e50dd6 0x17e406980110a9e) (w 0x8fe0818031125a 0x1c0405f86e50465 0x34c00884890902 0x34a450f40bf8bf2)))) (q (q (q (w 0x18c3df886b08c2 0x2b843ac854506a6 0x18843748d850e02 0x77c008854f087e) (w 0x107c2bb81dd14c2 0x1732119c73d03b6 0x8fc05f82330dd6 0x77c20f8a610772)) (q (w 0x1cf406181db03ba 0x6440f88313041a 0x42c082810d02ce 0x4240c681a50326) (w 0xc42a7892d085a 0x33c06a86710206 0x2e7205fc0d30022 0x1f3c380873d0a3a))) (q (q (w 0x30e29686450dd6 0x4c2082c72d000d 0x64c0b5410984e6 0x1c041eb81eb147a) (w 0x1512085c6e70d92 0x1f341ed817d0336 0x11640368a850f76 0x122408583a30c2a)) (q (w 0x42e37386ff0e02 0x1b9c36481eb0e01 0xb8c12c827e821b 0x59e1c580108263) (w 0xcea0b5c38d0021 0x8c0f9839b01a2 0x64652e84b482fb 0x76e19b82a707d1)))))) (q (q (q (q (q (w 0x1b8c03082130545 0x24415140838106 0x255a033c067093a 0xf141b7409188da) (w 0x12f466841df8dbe 0x35c068889283d7 0x74618781d0841b 0x8ce2a3856d0a45)) (q (w 0x124211fc5071181 0x8fc137c6530c96 0xac27e834b0466 0x9fe2a384908467) (w 0xa06283802b1181 0x4424880d309dd 0x5b4123854f0a9a 0x141c27e82330502))) (q (q (w 0xe8c3f8416d8696 0x25a2086c3a1021a 0x54c0a680f30a76 0x26c0698f53021e) (w 0xe8c15487f1012e 0xf6c003819b07ae 0x1c5cf81de821f 0x34c47c822110ea)) (q (w 0x52418883d1072e 0xac11f802b192e 0x7c04d832c829b 0xc7408b87ad1702) (w 0x5b41ed8a3d0552 0x66c0698103192e 0x66c087416d829a 0x1c1108acd0a0e)))) (q (q (q (w 0x95a087c14d02da 0x1f64034885903ea 0x153c1c6829703a2 0x5b6087814d8022) (w 0x74431b88050fb1 0xb241c6829713de 0x440b681a907b6 0x5b60158007021e)) (q (w 0x216412b83c700a9 0x35146b487d880ab 0xe3414b8ddf0d06 0x37520efc6f30a96) (w 0xa64151862f0ca2 0x1f641098069071a 0xe3414b8ddf03be 0x240c1ed83990592))) (q (q (w 0xac08780110352 0x1543ec41df82da 0x40c1c6829703a2 0x5b401581df0a9e) (w 0x259202ac10f0022 0x3ee07d82b50dbe 0x1c5cf88750dea 0x69442486150402)) (q (w 0x44542854f07b6 0x5b61ea8055021e 0x5b416582cd0215 0x3ec423416d80aa) (w 0x5b40038b9f0dea 0x43c008854f00aa 0x5b60f4870081f7 0x3a045a384250d46))))) (q (q (q (q (w 0xe64160887483a3 0x74416e8453000a 0x2294087872d06aa 0x1f5c62e88c10a1e) (w 0x3ec27e8055150a 0x1032002c7070ce2 0xf6c1eb870d059a 0x2a5443f88490a36)) (q (w 0x1400383a10dce 0x1540878a8518ba 0xac02a80e50ce2 0x142c018834a800b) (w 0x2b4547402b800a 0x1202ac5350a9e 0xd6a056c0550da6 0x15b400340e58b82))) (q (q (w 0x89c4bf823c81f7 0x15dc13d8bd10c6a 0x106c20f8d430c06 0x13a4271896f0bb2) (w 0x1540028e91137a 0x21ac18e81f10d56 0x1bfc31b80ad11f2 0x43e33883170d4e)) (q (w 0x74635f84db0bb9 0x23845618aab165d 0x1acc2db8dc707fa 0x2f9427380e5083e) (w 0x228435682f300aa 0x18dc08781d1015a 0x7c418b86a70dfe 0x14338802b063a)))) (q (q (q (w 0xf5a02ac005017e 0xc7414280550f5a 0x2fc18b86a70dfe 0x512056c02b000a) (w 0xa1464180ad034a 0xe4430486ff0d56 0xc5c353831d03e2 0x1543388005017e)) (q (w 0xd0c0858330815b 0xf6c1ea81a50326 0x7c41c88609015a 0xc7447c86a70d56) (w 0x170402a80bf062e 0x149a02ac671000a 0x32427985ef0dd2 0x1704036810d073a))) (q (q (w 0xce45c389030552 0x35413c800503e2 0xac7a98c3f04a2 0x13ca036c0550ce2) (w 0x28dc38586ff0dd2 0x1cdc2c281dd0bde 0x170403680a312fa 0x7c419c8b871206)) (q (w 0x94406a8279000a 0xac7a981a9187e 0x1d22036c0550ce2 0x1a8c2d885af0e7a) (w 0x140f8833900da 0x30fc12880d504f2 0x1b602a802b1ea6 0x294c154822d0bdd)))))))) (q (q (q (q (q (q (w 0x1a9c37f8a370d56 0x240c5c38c2b190e 0x142e08c3f04f2 0xc5417b873b0efa) (w 0x6a412880d500da 0x19c40158f5300aa 0x94406a82790ce6 0x1540158f53187e)) (q (w 0xdb4079406d800a 0x28dc3b583ad022a 0x1bfc39d80750136 0x321c35382f7059e) (w 0x294c18a87890f22 0xaa400285c11856 0x35413c8b871206 0x3d4c0d48c3f04a2))) (q (q (w 0x1a0a03ac0550056 0x17646c286b90d82 0x1d40f885df1ab2 0x142fc806d0c06) (w 0x240c1cc8c970022 0x30fc12880d504f2 0x1602a802b1ea6 0x22ca015c54d0921)) (q (w 0x4202ac10304de 0x9cc1bb406d84ae 0x2b6216871a80eb 0x1d1a05acd390169) (w 0x17e401440bf85fe 0x32618081ae8053 0x210206ac2ef1e01 0xb8c425406180c2)))) (q (q (q (w 0x3ce21982e481cb 0x3aa085c61b1715 0xc3443d40eb8db6 0x42637b8108821b) (w 0x3d22087c30908e5 0x1a8412a414589ae 0x69626b8b308327 0x124a0d7c61b1409)) (q (w 0x1b0c0e641d189fe 0x3be1b080ee839b 0xa0a076c6db01d9 0x1b5c5a341df924e) (w 0x8b636686248443 0x70a119c0a508a9 0xf7c1d341c38dae 0x8fe35a8a74847b))) (q (q (w 0x26da123c6c90e19 0x16ac22342518a06 0x95e17a88be84ab 0x1a13dc6f5000d) (w 0x1bc400342818dbe 0xa1637980068507 0x1a14bc2dd000d 0xf1400342a78e5e)) (q (w 0xab638f80068557 0x1a04ec09d000d 0x19ac00342b58cc6 0xb3e1dd80068583) (w 0x1a16cc3b5000d 0xef400342dd8796 0xb961df800685bf 0x1a174c3c9000d))))) (q (q (q (q (w 0x19bc00342ef878e 0xc4e1ab80068613 0x1a196c731000d 0x1c9c003433b8ae2) (w 0xd1e39180068687 0x1a1a9c725000d 0x1cac00343558e42 0xf6383803c800f)) (q (w 0x421abc7070af1 0x4ec00841398272 0x5560aa80108277 0x4209bc1370021) (w 0x4f4008415782ae 0xd6e2a98010827b 0x42037c06f0021 0x704008436f870e))) (q (q (w 0x6fe0df80108383 0x420e2c1c50021 0x18c008406980d2 0x6d60da801080c7) (w 0x420d9c1b30021 0x6dc00841c7838e 0x5760ae8010836f 0x420b0c1610021)) (q (w 0x57c008415b82b6 0x51e0a481468023 0x74a038c14900e1 0x5240ea415f8292) (w 0x41404e86908293 0x143c6d7887c83a7 0x195c110888283ab 0x239c53389848707)))) (q (q (q (w 0x187c2ce817f01f6 0x8821c3c4c3065e 0xe2e32b809d0b56 0x22f21c6c2c1068d) (w 0x239c76543918c92 0xe9609e815c872f 0xd0a1d3c271104d 0x4dc1bb43b58cae)) (q (w 0x43409e837e8773 0x13a21ddc16b04e2 0xaac1a343bd824e 0xf161af896e877f) (w 0xf1e21285050871 0x14441e4c12709c5 0x7960eb81e48797 0x421e6c06302c5))) (q (q (w 0x274508401180c6 0xd7417687f487bf 0xf3e0eb83ce87c7 0xa0c1f3c3ff018d) (w 0x100e14b86b9050a 0x103614082cf06a5 0xf74264803d0d31 0x258a1dbc8cd076e)) (q (w 0xa0c6ea43dd8112 0x12445ae4413850a 0x96411d825e8833 0x50c14b83e68853) (w 0x25221f3c1050806 0x10ae30f84c30e66 0xb7e17282df0125 0x36e49380db14b5)))))) (q (q (q (q (w 0x5ce045817307f5 0xf427a805305bd 0x100433c4053858a 0x14440068017002a) (w 0xa041df40158a8e 0x32e065899a802f 0x350a162c1fb14ad 0xd1a172c2850506)) (q (w 0x21da1dfc28105ba 0x1a52058c4970162 0xfee48d86930b26 0xc9a200c13902b9) (w 0x28ec0b1443782ce 0xe7c0718850887f 0x10fc1de40e38732 0x8dc0098d14887f))) (q (q (w 0x110609c837a8027 0xfe2223c26d06f1 0xd1a224c2cf065a 0x2172227c09d054e) (w 0x3b02228c883000a 0x28ec290816318d2 0x2434430850f080a 0x63409383ed09c6)) (q (w 0x1b0c51e83d71206 0x31242b54453800a 0x15bc3e1897d0136 0x11566518d4b0946) (w 0x218402a835f07d9 0x119c61f8b8708aa 0xf4411286c10352 0xe6c1cf84b9171e)))) (q (q (q (w 0x14229830710a2 0x24c04a87f087db 0xd1c1a982c10676 0x1adc0cd83db020a) (w 0xf4411283990d7a 0xe7c1f6839b171e 0x14229830710a2 0x166c2c7835288ab)) (q (w 0x1a4093816309c6 0xe7c1f6845502d6 0xe641838851044a 0x1b0c35e86b708a6) (w 0x1f9a1f6c00507a2 0x582229c30f061a 0x19241b9800d06be 0xb8c1518299162e))) (w 0x3603486c30426 0xc0400283ed08a5 0x6e7 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1026926830530273380),(1,10182760370069404033028),(2,4362510361),(3,9224480053219892379774),(4,348487030639896382723572060798254068793389),(6,846775145162178588),(7,1153051262348558529),(8,66497856775236931906011164),(9,7010609525906927378584),(10,1053963822531027040),(11,1153058959533727870),(12,9445732883617782431840),(13,869299193364873260),(16,97926238358055094761816089),(18,572010482681241625),(20,16577765420),(21,8634071641870687797313),(22,68916741657339590744653977),(23,70125777995270382417043500),(24,15369576544),(26,824257698123489332),(27,864790088193048621),(28,15638241382),(29,12282175574),(30,1076488965479981159),(34,110513267933337),(36,106115556016156),(37,28110772063615235758661640),(39,9445804952206466089004),(41,39715433032384132140578291549404864615),(42,69219342083116677621710873),(45,900803498022609028),(46,125907034873884),(47,162185079373900),(48,107761871396908),(49,79724055724060),(50,869294787264938012),(51,321263112362498804497592367086327359643692),(52,77524495597596),(53,55616491349506990834901045),(54,95668316930076),(55,112709404557340),(56,918813498284212253),(57,1630311),(58,1058450378654433324),(59,125906229338259),(60,255046177048802806922496671765),(61,83571407069208),(62,77379369995618930717474912),(63,38387305941917050518102032),(64,9445602264933595349036),(65,1062952875884322860),(67,11602029736067659326799610603258907861601730314244),(68,15369789542),(69,106113677393948),(71,69825766809653),(72,127558718603469),(73,11678236816),(76,869299194304921696),(78,16040050790),(80,3837319124235667644433),(82,12953510041),(84,120960775897220),(85,110514207400032),(86,125907504652390),(87,5192886188118604533581723072258145),(88,7969862735737490972768),(89,8818588599115484266632),(90,15369576601),(91,12953509990),(95,104465887043686),(96,1801489334743490581),(97,19608323982947821435528651774466605060),(98,69825498456109),(99,9076870068534930620518),(100,14161453100),(101,1405107578398976210922508022773821847672266822),(102,2854769004505024306445994520150513779260760089),(106,140753327693969),(109,8412688185095385186485),(110,810717758425063476),(112,124258102992998),(113,54407196477893657858924596),(114,140752857989164),(117,423386749323370515),(118,391848905400533023),(119,972878136504164448),(120,688330328327437770552456183826),(121,1153027619828269100),(122,9076870068534930358374),(125,122610244370528),(126,86871620378770),(127,88520954478620),(128,7969822202239789449352),(130,17248010336),(131,1153051260468592684),(132,1071986469457674284),(133,15772459189),(134,1126019766227853356),(135,1044961022329675955),(140,1153027619828211756),(141,950363987261989008),(142,7711626289117695385670),(143,9445804952206935859262),(144,1067481769849749549),(145,108863932899427),(146,7969813182946041077896),(147,14831845404),(148,12282404908),(149,905324691178332204),(151,1071984267951915110),(152,828746453002010668),(154,828762948562108479),(155,10671579164),(156,10403078172),(157,120406926319644),(158,14698111004),(159,75566571444904408627961900),(161,9445858986051112845408),(162,972887483024318611),(163,981871590588432413),(164,5940563244048148340765),(165,35738289102901),(166,1026875697064673308),(167,5192886186910379762296188216025133),(170,88521089064988),(171,121506840666140),(172,1071986469257093216),(173,990879889287643164),(174,990895282853199900),(175,7084274890716094791709),(176,990895282450432028),(177,990895282853085212),(178,3542067630216564809757),(179,12685058076),(180,905324690909896800),(181,12683935772),(182,20273120522527921900874908835181543452),(183,38386715529007054052532269),(185,77378373727310568118550556),(187,1044961022128455724),(188,900820541056557159),(189,7121298997547969658976),(190,1318512621306994112726499399540757),(192,3542067626367602917405),(193,2190762711918506900090076231434244),(194,14966546529),(195,468429891415941149),(196,819750800901554279),(197,100067035111527),(200,160948225182192931123197263876),(201,3837386676579804274711),(202,990901882338869345),(203,436898645435326489),(204,1837535724955205722),(208,572022030372397118),(210,1026941675010941024),(214,69825498636343),(215,1031423830738903143),(216,8117540271118999560328),(217,88521357598748),(218,106113677910044),(219,88521357131804),(220,900820541056540744),(221,14647120164125271072791),(222,106113677910112),(223,88520954880028),(224,106113677860892),(225,31435871735624143573663766),(226,106113677795356),(227,88520417607708),(228,869298093585285264),(229,468429891416006692),(230,1031440325762523282),(231,106113677860960),(232,572010484828872721),(233,8707908152262124159072),(234,65591309718734280413585453),(235,15638012006),(236,869299194305118368),(237,7950996747799575637569955248349217),(239,972887483024318642),(240,31133566426178101128306720),(241,292184982579589072035701514265),(242,9445804952206466400352),(244,19608263130766042024916703137822720028),(245,9445777913566004117600),(246,140750441922741),(247,1058443780712333475),(250,846772946609414188),(256,35737819275309),(257,819754096751550516),(258,11074297900),(261,110513066606745),(262,32039854976023651869237269),(264,12148056108),(265,11074052140),(266,15369281580),(270,129757741654118),(271,12215287927),(272,495452590436966473),(274,864791196093284397),(278,490951190168395849),(280,1482796),(281,8449509611800073003104),(282,11208515686),(284,684616968858689560),(285,12282290278),(286,71335183515813066667647072),(287,522466313918388742342398632006),(288,16577388646),(290,8412535007725828448301),(291,69827176546398),(294,15369576611),(295,31435797989174198067961892),(296,55617339782617703566205001),(297,2393581855892524201319766002122756),(298,486445941273698309),(299,10773348929249242087458),(300,1908838),(301,119990389093255471486795829),(305,3911142140323983564828),(308,100067638763639),(309,869299193499557984),(310,11745452076),(311,8744788135109963817004),(312,11476951084),(313,15771983916),(315,436879403981840409),(316,3579073703406194540548),(317,2056318),(318,1053937981793255469),(319,8634071634174106402881),(320,16577388670),(321,16846250110),(322,16846119038),(323,1071984268086108262),(324,6778749005),(325,103915325792300),(326,32040076422541273759055902),(327,869299194304921753),(328,9445723870368931979360),(329,115462748315847),(330,130304812818476),(331,16576921702),(332,6936768498718703976492),(333,8707709976289287110700),(334,8707655929794820931628),(335,8707709976289286914092),(336,27203635085147181099941906),(337,8707709976288884260908),(339,17248559230),(341,12819292286),(342,131406606360702),(344,9445804950007443751008),(345,130857253134438),(346,16040943742),(347,4353900032386247467043),(348,125906229125222),(349,9445602264933595349150),(350,1026939475719372932),(351,1324092928687398946),(352,16040452222),(354,486444291267665965),(359,106115691372670),(360,115462211428460),(361,77378373754336013837926444),(362,106115490046048),(363,11879702572),(364,12953575550),(366,105015642808446),(367,106115691053182),(368,828753600633151532),(369,1450028),(370,1130515670078832712),(371,1153027620230922284),(372,12819095678),(375,12819226750),(386,9445723876418326364256),(388,131407411535998),(393,131407411134566),(397,1416237533059163290003071034625755395068895256),(400,824242298182533144),(406,141300197212256),(407,1153042464376094816),(408,4648863263041232551952),(409,9445723876415305941087),(410,34088551759894),(412,125905088069676),(413,122606217838688),(414,9445777926760680521824),(416,16040943718),(417,1153052361390276734),(418,828745897809772568),(419,9445859000902036734078),(420,160630891546948053393114602613965475487760),(421,13422501913),(425,9445859000900962992254),(426,9445859000902036996222),(427,141300130111585),(429,14832738332),(431,14832853020),(434,869294244153262124),(438,69826371133527),(439,12953559068),(440,69823350890549),(441,12013019161),(442,135255098613943),(443,104466222497946),(446,16040452198),(449,8818408414993046904896),(450,4685972949262955946028),(451,633896937086467147992807751776),(452,12148047900),(453,1076429586952806473),(454,9445859000898815385726),(455,106115557138476),(456,9445804951657180807212),(457,8560226109437798056039),(458,9445732885817342894176),(459,1153052360450842782),(464,8523358255),(466,990912327162527772),(467,7084319920113955897388),(468,262470491963635311653289312286),(469,14698094688),(472,855780697969082470),(473,1130507972424163494),(474,1153043563149246575),(475,42540042523427078370521400097104519264),(476,855787294703214620),(477,1125997774316601372),(478,118760409923612),(479,9445858996500299112574),(481,14161469621),(482,14698610716),(483,31435871731112847029248008),(484,118761349447708),(485,115458989359132),(486,8117414157132809732124),(487,9445804932963335544934),(492,125907571605606),(494,9224403476630446973030),(495,108862792253542),(497,106115624263782),(499,589330189420595642534363709536),(500,1765464384605634593),(509,1071984269495500896),(510,108312768168068),(511,128657491853511),(512,990895282853142556),(513,9261337509270549151846),(517,31435318265738588806365201),(518,9445858987704877244542),(521,1130528864486801508),(524,1053962173263904920),(528,1026932878649892996),(531,179226167279687),(532,828762948562616422),(533,130855374168160),(534,1638599),(535,129757741342822),(537,12953559084),(539,99517749035036),(543,564567156804106473091441098780),(544,9224227824150015795228),(545,217710416576588),(546,36876591371252581406228503),(547,9224227824150016024620),(548,58337460022480482365063264),(549,220700573614456848),(551,9224480028478732746854),(552,105565196566553),(553,98968060067892),(555,972888033585070176),(558,531454995149791251),(559,215507366297616),(562,222658218901580),(563,53330676260889),(564,112710814679172),(570,1967611628043663492554611235110916),(571,12953460780),(572,224853215133712),(574,972887482822967449),(581,1153052360249057324),(582,7248551965),(583,1153052362061488304),(584,1053962173263577153),(587,7121298997547969486944),(591,1031434827733975136),(592,224307486343244),(593,216061149134924),(594,220459195646028),(595,3911142140323983622172),(596,218256615178269),(597,56631627194404),(603,103915996053532),(604,98962019614745),(605,972892975481552997),(606,14027432032),(609,14027399264),(611,463925193753681993),(612,14026940512),(613,941364485729419361),(617,74356059205297242683867232),(620,905324691983728793),(622,6510190637),(629,69825834000446),(630,53330676473901),(632,12953493548),(640,454892702778204165),(647,14564270176),(648,14563876960),(650,119310501748832),(651,119310434631777),(658,35666890743346461774700575),(660,4538362960727824130103),(661,29016618026729151119212568),(662,4021867644610805334060),(668,574464024742419781414476505113),(671,118759538204825),(675,14832853088),(676,105563317854232),(678,14832738400),(684,1071967224515027046),(688,864747758203494464),(691,815235097921028120),(693,12913288357382577635358),(695,3911115109377417396240),(698,122610177523809),(699,14161297540),(705,70126147164337937719640196),(707,122610379268192),(708,29139474128901),(709,122610378874976),(710,1058473469204021350),(715,141302076547168),(718,9445732885817342951520),(719,8191345279406278180960),(720,9445732885817342558304),(721,9445732885816805687392),(722,15369535532),(723,9445723876418527690848),(732,1765480877145907216),(733,8560113499103262998630),(734,1044950024864276519),(735,119307280310301),(743,810732049928732724),(745,60480052568134),(746,8634071634175985451060),(753,95668317397088),(754,129757741351014),(756,15772082278),(757,27203635085143882028302354),(764,15906676780),(765,1108011415703437414),(766,10939580460),(768,15771418668),(776,125908846977188),(777,1044943977483362406),(788,4538389963632011264004),(792,1062977070777794662),(804,15906725932),(807,98966247776308),(808,15906480172),(810,4021858630813608386630),(815,3911146642272665657389),(819,864775246866546742),(822,828762947354427494),(824,974901),(825,15368765484),(831,1153052362329079852),(832,574442565386721367666364702745),(834,574473093789347045240344707117),(835,1044936280767529004),(836,12953493667),(838,125906430525484),(839,572010482547138585),(846,4648867771588662247440),(847,1126003273217990700),(852,12148047916),(856,10268360758),(876,43827361269562908573114372),(878,3578961118913739759632),(880,1058450378654670892),(886,3579064701703625629725),(900,549494686386561077),(905,131403116462125),(906,3837319124235667931153),(908,846773497908789292),(909,125907370434662),(916,869295344135118892),(921,17248559200),(923,3689546993468761587716),(924,7181475932),(925,216056316706820),(926,218255339962372),(929,32040113293503725050454064),(935,3252489),(937,124806919266468),(938,55528894267421),(941,26575937633),(944,1254504710997364850692),(945,3219733),(946,3252501),(947,138004682694758),(948,7748555852247528194092),(950,3252503),(951,3350807),(952,1108016365787439206),(954,3350811),(956,869294787197820956),(957,3219749),(959,3252519),(960,106114751643692),(965,8043699256025940492332),(970,3350847),(971,4685927911613991731216),(973,3252549),(976,3252551),(979,55314001523069623900758089),(983,1044936278351585324),(984,29319771881897334705340461),(986,125907840032812),(987,100617461989529),(992,1108014716520284262),(996,1126004373065064492),(997,2875675),(1004,1026909785281298532),(1008,465518653779889573236220641324),(1009,89070240825430),(1011,810737003167514676),(1012,32040113293503725050454061),(1013,70125815077915212012101676),(1014,1044961021389996076),(1016,220701673461628944),(1017,8449514118697630974054),(1020,110513066549292),(1021,131403116503085),(1023,110514207752337),(1024,729663412841750553),(1030,729666712316706840),(1033,3800452665933491224649),(1039,15369576492),(1043,864780198695960640),(1045,29017724844893168734535704),(1052,1058473471150161964),(1054,846772948220084268),(1055,819744202422255670),(1057,103366241173548),(1058,119687567288489461315674144),(1062,846776789799190556),(1069,495231632795855984555747049604),(1076,15905595421),(1078,38387305887873854989656080),(1083,12953575568),(1088,9224218811452062122128),(1092,32039854976021453651410960),(1095,12953460894),(1097,3911115109376611991556),(1100,120957151887492),(1101,14765416580),(1103,131403519107230),(1105,436884901674197017),(1107,100617461481516),(1109,3911115112128210075664),(1110,15772459172),(1114,9076653868811560362128),(1115,1153051260939214892),(1116,9445602261634254635052),(1117,166077403320548737723493462577566722703394),(1118,9445804952206936621100),(1130,10201342041),(1139,1450142),(1146,217710416633932),(1147,3911115109379162546180),(1148,3691421716),(1150,9445795941157780619409),(1151,53330676531229),(1152,116010624786578),(1153,53330676531225),(1155,125909249630372),(1156,106114550341785),(1158,14765555891),(1160,11073396786),(1163,8560230599291517042833),(1165,1941725),(1169,617041529609068566),(1170,1153027620230914201),(1171,14161477813),(1173,14765719699),(1174,13423018073),(1176,1004372544080232558),(1177,35737349365785),(1184,14497235013),(1185,1107986125795123352),(1189,7416419880578258722952),(1190,128106527227976),(1193,8412440461270913384512),(1198,56631627382820),(1200,101715093749812),(1203,11878793260),(1205,15235481796),(1207,14765744344),(1208,108312969625746),(1213,106115154436246),(1214,436900846807425041),(1217,118760209064081),(1218,128657491828933),(1220,34088551882790),(1224,70124486552012696202944549),(1226,1044961022799585444),(1228,135802438254746),(1231,8523653165),(1234,7010587004609114587238),(1236,572022031244599351),(1244,1044936280432205960),(1246,15235514584),(1247,6778748973),(1251,572024229395619902),(1253,855784546460967014),(1254,105014568083509),(1257,15369429173),(1264,1044961022799724708),(1265,753715),(1271,1040492),(1273,10403119255),(1275,59380540940324),(1278,9224241334948897964176),(1280,129208187396292),(1284,10805059646),(1285,1153052362329948353),(1286,1153051260469248096),(1287,127558718603397),(1288,130855172620390),(1289,14765744197),(1294,1153027620230865041),(1296,1126006022332670106),(1297,884835),(1298,59380608049188),(1300,486445941139406884),(1303,6161744002556537618502),(1307,4095668131704727093292),(1309,125357748953229),(1310,35738288889881),(1313,53330676416541),(1319,391847256133091353),(1321,3691421732),(1329,1941596),(1334,8188076061),(1339,14647264293610085326885),(1343,69826907979838),(1351,6174449684),(1354,1040476),(1357,14831493156),(1359,69825834000439),(1363,125909316288644),(1364,1076482915011870838),(1368,1810559),(1371,11073413173),(1374,7248552027),(1375,125907571515495),(1376,10671562899),(1378,12282405028),(1381,1648386740300103743),(1383,1153043564894724192),(1384,38387305910397901178519568),(1387,262470491963639815252983660560),(1393,106114550341728),(1398,1004372544080232510),(1399,14698610784),(1402,8523710556),(1403,486445941139087396),(1408,4353823444802960932889),(1422,218256615301124),(1425,109961364119641),(1428,900819991233503286),(1429,57731557906280920406761476),(1431,999920078253867162),(1433,396351403905458184),(1439,74356059178275094559613072),(1446,1787958192144424978),(1447,4630945797),(1448,16846127320),(1449,743153319124181090),(1452,8523620381),(1454,1053962173263904832),(1455,1053962173263806516),(1460,1053962173263822902),(1463,4649079464413601824814),(1472,396351403905458196),(1475,53330676416537),(1479,35737819144217),(1483,7969939255144815042658),(1487,1157550457016320096),(1496,572022030103961662),(1498,1044931881579372553),(1507,572024229194113079),(1510,216057726263300),(1516,38387305919409498479984711),(1521,8707854107422362206348),(1522,16846201052),(1523,69825498456095),(1524,53330676473887),(1529,14765719731),(1531,240188176235921611682650202128),(1536,115462211051653),(1539,33249297426088779860983830),(1540,292187098568775836954656432198),(1544,3984965149814424313933),(1546,486445941139406916),(1547,3557007379),(1549,436900846807261209),(1553,125908847100105),(1558,29139474292761),(1566,745501),(1567,794715),(1569,1031449121452834983),(1572,3247018800379179769864),(1574,3800421132487614578713),(1575,14497235066),(1579,14497120349),(1582,876589),(1588,57181383196717),(1596,1787984580960362514),(1602,864790645331607616),(1609,7248191524),(1610,6778429485),(1611,53329870954521),(1615,55529028624429),(1617,876645),(1620,109413689352324),(1622,463924643527991334),(1623,3246955748884884955141),(1630,7084364974254185283648),(1634,941305654743367768),(1642,1031434827935907973),(1643,572024229798092847),(1649,1044936280432230533),(1652,436897547735506969),(1653,101167217803411),(1658,869294787264872476),(1662,69826908110942),(1665,31435650374687562141933576),(1669,3579082729848782200849),(1674,135252279746735),(1675,70125077064031577861980292),(1680,1112518865903722660),(1683,3837377684774920298501),(1687,12282404997),(1692,125909316739225),(1695,1062977070777917636),(1697,1053962173263970376),(1701,6778789965),(1702,688321261383786147337877004296),(1715,1941631),(1718,974956),(1720,67401968339036117913903126),(1721,69825498636350),(1729,12617949348),(1730,128658230165701),(1736,653663776060946523738429652996),(1746,120960373563591),(1751,55530236583981),(1753,882795696650027141),(1766,314473646569893875051563532364),(1770,1053967671761666148),(1772,1053962173263577112),(1780,4827797863492606607893446817030214),(1784,864789545618538560),(1786,69826908110910),(1798,1062977069368344687),(1809,4353827965996116385811),(1814,12617965749),(1818,16019927483509051410784274),(1827,3579082729848245305361),(1848,3556933651),(1851,463926292795432998),(1856,125357748199527),(1858,1026939476390387849),(1859,8187912221),(1871,4353850486194484994118),(1886,31435318297265438485323793),(1887,103915995889692),(1908,9224480051020600803506),(1917,3247018808627530489881),(1938,30240126771225),(1954,815241702708314136),(1961,3556974611),(1963,129757741859017),(1964,12617949347),(1972,12953518261),(1973,15905841244),(1976,1581237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2470949 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc21f6c33b111d 0x115628483db12fa 0x27416f8403089d 0x1dbc078444f852e) (w 0x3c63cf87a5179a 0x116603989c70155 0x660e787330031 0x214c5588a090b3d)) (q (w 0x130c38885570032 0x1b2c27e850310ae 0x30440cc4019938e 0x158c56884790c7e) (w 0x6432741998aca 0x116e6b381588033 0x169417185f91bd1 0x186c22d88530a56))) (q (q (w 0x2ac42d044618206 0x214c0e784638e66 0x664050851107ae 0x159423088610b56) (w 0x195c32c865b0aae 0x10946b98df50e22 0x1b2c22c88570c12 0x12c450540198032)) (q (w 0x193c40380430876 0x13ea050c6090e66 0x10ee428880701d2 0x37d2173c73305cd) (w 0xb9c1cc82df0d92 0x2172173c6570992 0x195c22785ab0442 0x27bc32082e688b3)))) (q (q (q (w 0x19ec264886108b2 0x2142173c4c310ae 0x3a443083990466 0x109460385d31bea) (w 0x116642b86c90c12 0x10bc4b88141165d 0xb9c04985e50c62 0x1354264867b0cee)) (q (w 0x2b8c2ea8b5f0b46 0x201c22c837d0682 0x1ccc27e850f0a22 0x16820a0c85d0cae) (w 0xdf41a08ae30baa 0xe5422c42e78e66 0x1994403864f0baa 0xb9c2318ae3039e))) (q (q (w 0x217432b87330282 0x195c37386c91262 0x221c64a86008283 0xd044cf810885cf) (w 0x21d21cac9ef0c6e 0xb9c1ca85e906e2 0x14ac1cc834685cf 0x80427680ed020a)) (q (w 0x272a076c00505ea 0xbcc17a88750556 0x21d21cac0051032 0x1f6402685bb0cbe) (w 0x206461f82790172 0x2302217cc5d000a 0xa5c04e827b01da 0x1d9c1df80ee81db))))) (q (q (q (q (w 0x144408280ed10ea 0x7c412c8771085e 0xe5418b83150046 0x1440c8297013a) (w 0x3754245809281db 0x50c1df833b072b 0x414120860106aa 0x1a5c16b8290877f)) (q (w 0x1c0425e86510a6a 0x4141df86e50826 0x24a1dfc0051032 0xc1c4e5442f80c6) (w 0x20641df84eb0732 0xbbc1ca43bf800a 0x18041a3814305d2 0x2a7c14b810504f6))) (q (q (w 0xf521cac3bf10ea 0xa1dfc9890896 0x1436e82571486 0x1d8c47c8a530046) (w 0x2fa41cd845f0ef6 0x25f427f88c08007 0xa5c00382578aae 0x340c452444b813a)) (q (w 0x138c20285131d02 0x13fc2c2853509ce 0xdea22fc6b51182 0x109a230c16b026e) (w 0x13fc11485f501e2 0x161439b86a30a12 0x19c42a080d10e02 0x23e45298023000a)))) (q (q (q (w 0x1f2400687d881e3 0x2b04078816b08c2 0x1c32b82c10126 0x26c225825708be) (w 0x2540d583db0146 0x1440c83990006 0xefa001c37104f6 0xc1ea83d7013e)) (q (w 0x1a414f400397d2 0x4e46ea87d904e6 0x111a04fc16b027a 0x1182078c27b05de) (w 0x313a0d5c27b05d2 0x1fec1a640c98192 0x111e16e834c84af 0xc04191c1670645))) (q (q (w 0xc041b383228897 0x85c10387d88647 0x4e424a816088bf 0x228c09384e7034a) (w 0xc8c40c88750462 0x117c2bb844b063e 0xc0421b8217040e 0x81c0b38e2c840f)) (q (w 0x85e2768230840f 0xc7e14082ab069d 0x2b1422f80f716b2 0xd9c10b887505fe) (w 0x119c40c4217840e 0x21d210bc207042e 0x20640cd82810302 0x118615a8016869f)))))) (q (q (q (q (q (w 0x104c0c08b9f10ea 0x81c40c819b1562 0x151c2a68dd50462 0xe6408f4463842e) (w 0x47e1aa83470b0e 0xa5c03980ab08f9 0x2e7c15a811f0d6e 0x14442a38dd51236)) (q (w 0x85c2a6841308c6 0x28f208fc535152a 0x2a542a1853b02de 0x85e11882071266) (w 0xd9c49385bf09c5 0x47c10382171032 0x117c07b831e842f 0x9141b382ff0f6e))) (q (q (w 0xd9c49384e30a22 0x3de08f82170462 0x139c562824903d5 0xe643ec834d034a) (w 0xd6469783c31286 0x2e7c164887507ae 0x119c1ed834f0302 0xdcc10b811f0462)) (q (w 0x81c07b88190336 0x47e0e2809281ef 0x113a0d2c5570769 0x27434c848f0992) (w 0x81e3678b0083d7 0x85e4fe81370125 0x92607b8f69110d 0x1f621a7c1c507e1)))) (q (q (q (w 0x1bc0b1435580d2 0x6141a1406f86b6 0x4dc04582ba830b 0x221c1b182488577) (w 0xab42d140f781ee 0xb6493802c8493 0x187c60080590d09 0xed616c8346855b)) (q (w 0x294a186c30d0775 0xf6c0a588f902fa 0x34406b819082fb 0x52c47c8a53073a) (w 0xf3443b80808323 0xeee0458049024e 0x104e0938511087d 0x5740b1813906a9))) (q (q (w 0xf3443b435582d6 0xd741f843cd8092 0x140c452443f88ee 0x5a601d836102d2) (w 0x1e046ea813700e9 0xfdc1aa835f06b6 0xa6203ac8870092 0x5543ec890d0066)) (q (w 0x3c41bb830f02ae 0x6d43c0809304da 0xb643e48075038a 0xce443804904f6) (w 0x55448689710531 0x3c41bb830f02ae 0x55e13d87c904da 0xce44382a70065))))) (q (q (q (q (w 0x1d43c082710771 0x1d6443804907ee 0x18c1398f6b053d 0x14d41af835b1baa) (w 0x1d41e6887707c2 0xcc443804901e6 0x7d438c87d88067 0x9b41bb813902aa)) (q (w 0x1e04024887700eb 0xcc0e281b50126 0x18c0e44033910e 0x1924086829f013e) (w 0x1246ea86f704e6 0xd7c1d2409f88ee 0x221c024806f013e 0x6d403a8092813f))) (q (q (w 0x27c1f283ef038a 0xce01988870092 0x52a03ac2ab0dc1 0x27e07b88610732) (w 0x1d4001c00310e9 0xd54037835f1baa 0x3dc4308033029a 0x3ce13d830d02d6)) (q (w 0x24c17782d702ad 0x5ac07981bf0366 0x3dc43080051032 0xe1438040338066) (w 0x2304079c6e706da 0xb7a019c14d0066 0xbb41fc839900d6 0x21840e082a706d2)))) (q (q (q (w 0x134092406b81ee 0xc1451d842102b6 0x49c1de8b9f065e 0x221c12280ff0a22) (w 0x13643a803300d6 0x262035c32d03d5 0x43604582d906de 0x496176825900d5)) (q (w 0x293c2128acb180d 0x434443414d81d2 0x3dc4308819000a 0xcc026881904ee) (w 0x13643a80f710c2 0x3dc4308371110d 0x5541b7800082ab 0x129a0abc04d10ea))) (q (q (w 0x122431e83991762 0xdbc54a89ef0132 0x206400288870116 0x2184019867102ae) (w 0x2062026c04d01ee 0x3dc430815704ee 0x13602688750066 0xc1407d84611ba9)) (q (w 0x14445a88b9f0b42 0x1440c80ff024e 0x13407b8861110e 0xdbc15d8a208133) (w 0x26419682cf04f6 0x34540494099809a 0xd8414081bf0366 0x221c02680051032))))))) (q (q (q (q (q (q (w 0x70a0abc0f710c2 0xc7c1a680df044e 0x56e14083070556 0x55c02288a51d02) (w 0xec1b084ff01da 0xcc44380051032 0x26402680f710c2 0x71417583f08133)) (q (w 0xc1c68a836f042e 0x264167835d04f6 0x206204cc04d0502 0xc6c12841578d1e) (w 0x26f421688a501c2 0xd842888169008a 0x49c40c80ff0076 0x3dc4308887000a))) (q (q (w 0x264026832b0066 0x1141b782d4808b 0x3140194045809a 0x55a0b4c0450132) (w 0x1140b48887014a 0xcc07b88610132 0x2741ca4033809a 0x882022c0f710c2)) (q (w 0x195c04e88c1098e 0x1361a983470aae 0x305c01182b70e6d 0x3a042128a5311f2) (w 0x27c02682971182 0x21840198671114a 0x115a026c27b01ee 0x16448d8099870e)))) (q (q (q (w 0x1444026809f820e 0x3dc43080051032 0x1340c8817c809b 0x13607b88610066) (w 0x1320abc91b0b39 0x260c16f404d973e 0xda44a9851107f2 0x3dc43080d31032)) (q (w 0x23e4443832d0066 0x221c07b886105da 0xcec2d1404d809a 0x136026887482d3) (w 0x1140bcc17902b5 0xec452850306c2 0x3dc43080051032 0x5e40764045809a))) (q (q (w 0xec1b08503008a 0x3dc43080051032 0x22e2022c8a5009a 0xbb426940ed88ee) (w 0x114443835d059e 0x1f62022c04d0502 0x1cc20b809d0ab2 0x14544a580ab08ae)) (q (w 0x1440c836100b2 0x11402680f710c2 0xd3418580fc808b 0x6f4571823712f6) (w 0xb3c1ae80a50502 0xcec13d840c81fb 0xcb407e8449111e 0x114443817986ba))))) (q (q (q (q (w 0x3c9440c4045809a 0xda428880b0809b 0x21d4022815505da 0xcc07b8861009a) (w 0x8b409a404d90ea 0xb8c51b852d1bea 0x110c5a684a88163 0x27bc0588c5d026b)) (q (w 0x2a5460b85430a76 0x1440c803b06c2 0x3dc43080330ce2 0x2c6452804d008a) (w 0x1cdc21f818d195d 0xc742f583af0866 0xc5c2a1853b05ee 0x34c1a58a95182e))) (q (q (w 0x2c444380a51032 0x3dc4308033114a 0xd42022c04d008a 0x8ec3368ca901f2) (w 0x115c03984170482 0x20641b080590156 0x218444380050a1e 0x2c6022804d01ee)) (q (w 0x10cc21f801315c5 0x3e61ae80a5075e 0x10ac0bd82c30011 0xebc07c82ed0e66) (w 0x11405880a506ba 0x22aa004c0f7009a 0x123c22740458902 0x13615381d7079e)))) (q (q (q (w 0x1c12058c2a70231 0x12cc18a82790186 0x161435386e901ae 0x30fc60b8701151e) (w 0x68c2a086710a12 0x9ec177838c8187 0x221c001800881f3 0x1b72001c0f710c2)) (q (w 0xc52188ff059a 0x221c004803310ea 0x46615488888007 0x35c24080a308ea) (w 0x16141ed88ff0dd2 0x30fc60b8701151e 0xc01d848d09fe 0x221c00281a31032))) (q (q (w 0x242a080f710c2 0x10cc00040038066 0xcc0048c971032 0x15d2000c0f710c2) (w 0xd0c35a82ad029e 0x249404982c101f2 0xbb415382d9143a 0x325c40c83690002)) (q (w 0x2407b88610066 0xcc0048b590006 0xe082832e8003 0x6ac078842f02c5) (w 0xce0d580928013 0x9ec18681390fcd 0x53e13d830c81ef 0x104a00bc27b002d)))))) (q (q (q (q (q (w 0x414197815582d6 0x2d720bec12701fe 0xb041c888bd0ca2 0x71c2ce809301f6) (w 0xcbc261850f036e 0x58a0c6c127020a 0x24c0318163838e 0x5ac07881918356)) (q (w 0x70e07880928367 0xad419d85870721 0xe4424584188393 0x2614328849c83af) (w 0x29c0eb82b50832 0x130c0bf815f01f6 0x95c1c040a7865e 0xa0413d80170556))) (q (q (w 0x562a6801483af 0x3e45af854d0521 0x9ec14b81430c02 0x7d62a1828883d7) (w 0x12444c2854d09d1 0x29a116c50f15de 0x1672015c0fb0056 0x130c0158acf04fe)) (q (w 0xa0c248402b8a1e 0x8347384245850a 0x7fc61e8ca31126 0x95e0fa875503ee) (w 0x199a138c23b07bd 0xca13fc6cd0d9e 0x1a44868061107a 0x1bac44980b9104e)))) (q (q (q (w 0x7dc0ff8405080e 0x305437e873903e2 0x9ec186816b1452 0x226c22088268067) (w 0xa26186816b0426 0x49c34f83070321 0x28420c8c27b02d6 0xe6411383431ae2)) (q (w 0xbd4527820701d2 0x64443342918ce2 0x220c216838b0522 0x4140c6887d0696) (w 0x214c000817d1016 0xa4611b8446831b 0x182c04e82b110f9 0xa6608286030c0a))) (q (q (w 0x442982570319 0x3a14080418d8462 0x1444675853f124e 0xab607d83528203) (w 0x2d72158c22708b9 0x96404e87c1091e 0x321408042b7852e 0x327c4298961028a)) (q (w 0x219c288818d0002 0x51664f88668203 0xaee0008961031a 0x162c17783090685) (w 0x6c42f1801505af 0x14440a288530416 0x40415d810500b2 0xd4a080c18d0002))))) (q (q (q (q (w 0x2fcc096858b0b2e 0xecc45a811b1d0a 0x3bc042823705ba 0x1444080828106c2) (w 0x2d7415a86908203 0x109415b411b9236 0xcec07d84fb11ce 0x89c50841458aae)) (q (w 0xe6477d8335084a 0x10b41c581450686 0x3a428386cf10fa 0x7bc05441459106) (w 0x240420b89850126 0x2fcc0db81c709ae 0xcbc4b784e309d2 0x327c42981450a1e))) (q (q (w 0x219c405818d0002 0x6c608281270202 0x46e2a685470235 0x57c02b809901a9) (w 0x46c197859d0676 0x514287861f0986 0x404433880b0002 0xa4204cc1050362)) (q (w 0x27cc18f40d58502 0x46c03e414583ae 0x130c0e982db0242 0x21f430182990bd2) (w 0x7546d78af713ee 0x4320809903f6 0xd640a2407d831a 0x63403e885305fe)))) (q (q (q (w 0x1f608280990202 0x8441b38ebf0651 0x5ac0d581c28133 0x130c0ab8a0c8203) (w 0x10b40dc82708237 0x51664f82248243 0x2fcc51d81630201 0x55e0b5812709d2)) (q (w 0x41a0afcebf1085 0x3ba20b1c02b0c92 0x27412c87c1091e 0x27a0a1c143052e) (w 0x95c0be409f8a22 0x8ac5b7418d8002 0x32b46518c3d0442 0x7ac0fa85ab10ba))) (q (q (w 0x40c6809f10ae 0x204fc10502fa 0x51404f417d993e 0xb5a04fc32b0002) (w 0x4b400a85e30b2e 0xd9c4938e8509c6 0x6342e740158a22 0x325403e8015013e)) (q (w 0x400a809f0b9e 0x155c075401580fa 0x7fc1cc87610686 0x23e40a5838b03ee) (w 0x55c27e881514a6 0x1f40008105101e 0xe1c274409f802a 0x49c04f850f020e)))))))) (q (q (q (q (q (q (q (w 0x27e0008257020a 0x5404f8231100d 0x182c2b38a24813f 0xe5a075c641101e) (w 0xcbc11681b7056a 0x49c07581078986 0x63c56b40eb820a 0x59429d86e9033e)) (q (w 0x1c140fa86ff0302 0x5f411280eb0c82 0x403e832b013e 0x95c0c8409f802a) (w 0x202464a80eb8642 0x4b60008015013e 0x2d4a0a2c3590689 0x182c2168ac50246))) (q (q (w 0x40758641101e 0x27c404812d100e 0x16a45cb4157802a 0x9ec15586c5017e) (w 0xbfc1e181570a1e 0x3ac320812d100e 0x5404f88090502 0x49c0d940158002)) (q (w 0x312442e409f86e6 0x1442b87f10086 0xe6c118809f0336 0x66c51e8b8f07b6) (w 0x29a021c34b013e 0x41408d802b0392 0x10c287809f05c6 0x98c634402b8206)))) (q (q (q (w 0x1bfc37589bf18ba 0x92c22540438c82 0x10c30283df0286 0x10b437f86e5020a) (w 0xac01b864106e6 0x29e03e80050002 0x22640f7806d0005 0x13a426b8901082e)) (q (w 0x29c287822d0792 0xdc1b98103024e 0xe03e80050056 0x1672053c19b0301) (w 0x7941cb891b0676 0x3ae2618105013a 0x143c0758605030d 0x29c00140eb8862))) (q (q (w 0xe03e80150056 0x52015c38b002d 0x21aa04fc07d013e 0x1814305809d002e) (w 0x41a021c1050086 0x27c0218105024e 0x54081807d0002 0xac42b40438006)) (q (w 0x2144082816310ba 0xae11880050206 0x50c27b81e11141 0x1b94352817502e2) (w 0xb3451e86ff0662 0x10b41ed82c90596 0x19040cd83730696 0xc01580eb020a))))) (q (q (q (q (w 0x10c00a800100fa 0x10c01586411ada 0xc03e80150002 0x24b200ac2d90007) (w 0x14d427e85a70986 0x1814035402b858a 0xc3c0a340438c06 0x10cc169837906ee)) (q (w 0x10aa03ec32d04f6 0xdbc1fb409f8582 0xab403e40eb8116 0x2041bc81bd0d6e) (w 0x9ec196843305a6 0x1904015864e80fb 0x1a9406688568057 0x3a421d84f7084a))) (q (q (w 0x1b2c196855710ba 0x27dc0fd880710a2 0x143c08d40cd8c82 0x174c42e842510ae) (w 0x7ec06683430cae 0x1904092804313ee 0x3ac0f6836900fa 0x2ca2083c32d05da)) (q (w 0xac64f8ae3013e 0xda403e81070c9e 0xcb417680eb03da 0xd0c49680cc8057) (w 0x5ec24b82c1013e 0x7b4075802b01da 0xbb40218125065a 0x10e1c5885c8057)))) (q (q (q (w 0x54001802b0001 0x1122001c00302f2 0x56196840d07da 0x402015c1bf0201) (w 0x15bc2028095121a 0x14dc35186e90b92 0xe6c1ce85350a7a 0x1f60a587050dfe)) (q (w 0x2204fc13d06f5 0xc4c08440098056 0x27e155809e8057 0x15dc080841700c1) (w 0x53c28984bb0d86 0x24006889a819b 0x1b0408040eb82d6 0x3b614f863500c6))) (q (q (w 0x2d743c58649056a 0x5ac075835b06be 0x25c2083c96704f6 0x252c62b81099372) (w 0x144c02c861f09b2 0x95c083880a825b 0xc9a0a1c23110a6 0xa6a0a3cf59197a)) (q (w 0xd7c5ae878b0c92 0x28a401981f106b6 0x16f4049403382d6 0xe6417482ef066e) (w 0x12c42be8557000e 0xa5c12c809d0d2a 0x62c42d400784f6 0xa8c14d806300d2)))))) (q (q (q (q (q (w 0x404595837a82af 0x84c413830f0272 0xbd4280800702ae 0x19c4285886706d6) (w 0x53c13d810310a6 0x20c234416382d6 0xdec0808b5d0272 0xaac03a8307013e)) (q (w 0x9ec019863702c6 0x214c64b816b029e 0x81c44140338862 0x96417a825f044e) (w 0x155c0f188828107 0x106426a813d0a66 0x20c0ab86510c92 0x5ac13d8af703e2))) (q (q (w 0x19c44338431192e 0x1c22041c1030a16 0xdac04141578df6 0x40c01981570a6a) (w 0x1304033408390a6 0x27c0808b5d0ca2 0x55c0418075060e 0x5ac13d80330a6a)) (q (w 0x402019c853192e 0x53c02b80511be2 0x1d404f841880a3 0x9841b5847b067e) (w 0x9c0f8899111ee 0x259c55e8c151452 0x14430f816b04f6 0x9e429873910fa)))) (q (q (q (w 0x624413830f01e1 0x99c13280070426 0x19c4433836b05ea 0xd6c5f1400790a6) (w 0x4045ae898500c6 0x1c03a8307013e 0x9ec4b380270c6e 0x14430f816b029e)) (q (w 0x19445f1400790fa 0x4045ae898500c6 0x9ec03a8307013e 0x264418a402782d6) (w 0x9c433836b05ea 0x187c02880070a6a 0x259c285803310fa 0x1e4298c970206))) (q (q (w 0x99c13289cd0511 0x214c013886706d6 0x1062013c05104f6 0x21f4013835b06be) (w 0x180c302860b0c02 0x40c4298c97000e 0x411889670286 0x2fcc00440078006)) (q (w 0x33442b402782d6 0xf4c0ed40338132 0x8bc110856a80a3 0x11741548acb08aa) (w 0x7fc06c814b00a2 0xbd43a18be91446 0x128c64988f903ee 0x1f1c221877f0eca))))) (q (q (q (q (w 0x2af423287db094a 0x3422940578d9e 0xeb2006c16b0012 0x157c1ed83d70552) (w 0x2ec35884f70af6 0x1d943ca805701b2 0x2af428484430942 0x1a9464981ff0a7a)) (q (w 0x19c437f86a7062e 0x1c1429a800d1946 0x36ca02bc48d0132 0xc1c406810100d2) (w 0x172440480b9080a 0x1f40f881ff1126 0x7dc6518d4b1446 0x12340a78abd1926))) (q (q (w 0x201c1088f4480cf 0x123402b806700fb 0x2fa456b83be80af 0xc1c41f4067987e) (w 0xa8c03180690202 0x2e4041c14f02d6 0x1d6c171876501b2 0xc5469381f100ce)) (q (w 0x2a3c38089e30d46 0x342c31f86390c6e 0x18c08040bb8a12 0xad413980ec819b) (w 0x5ac1ad835f16be 0x366171800d04f6 0x18dc06c81570175 0x30fc08c40bb80ae)))) (q (q (q (w 0x150452188ff1a16 0x26405d40ed8a12 0x15c31c863f01da 0x2e403380828177) (w 0x93c6858c7903e2 0x18dc28481570eb6 0x1f431c863f01da 0x18e431f80ed0176)) (q (w 0x60a02bc2e300ae 0x14f429b86a30dd2 0x324c38286ff03fe 0x19c246803280cf) (w 0x8442468f448067 0xce0338033100e 0x8bc05180790b09 0x11741cd86dd00a2))) (q (q (w 0x1d840a587430efe 0x2a3c61f875b0946 0x278c18a81f703fe 0x18fc31c80518ce2) (w 0xcc31b809901b2 0xa8c18780cc80cf 0x7c4033816b0106 0x36417189e3062a)) (q (w 0x19e01986370132 0x19c37d825b0eb5 0xcc31b809901b2 0x4cc3e5856a80cf) (w 0x54c0a884ff017a 0x28c04b85850b02 0x15045f48c3f1112 0x68c1ed88ff0552))))))) (q (q (q (q (q (q (w 0x1fe43db886a80f3 0x1e405dc5cf0422 0x18fc31c806704ae 0x20a033c0570066) (w 0x29dc05c86fb00a2 0x7dc61f875b1126 0x18dc0e581f103fe 0x14603e863f0c72)) (q (w 0x1e412b83211011 0x18e431f806700a2 0xce17180570066 0x3aa013c513004d) (w 0x21aa028c7050a6a 0x4b40904027804e 0x278c29a802706c2 0x1442e28a53062a))) (q (q (w 0x2d7a013c60b05c6 0x341ad835f0c02 0x363028099004e 0x12344f185c50629) (w 0x2f409940278a82 0x1b7404b815302a2 0x150447f8be907b6 0x12843ba8c3f0346)) (q (w 0x123431c863f187e 0x182c00680270176 0x31e4158825e801b 0x19c447c8a5303e2) (w 0xb8c195836b0eb6 0xa4c34a40278622 0x3d435f82d10c6e 0x9c404823b07be)))) (q (q (q (w 0x27414b860305c6 0x182c006880f0c0a 0xcc0068231100e 0x3600380030002) (w 0x9e1ad835f0921 0x1ebc019c0f702c2 0x18c0b582590c02 0xb84139803280a3)) (q (w 0x16ac30281890fc2 0x404078806300a2 0xcac1b5814f02d6 0xdcc081815f05c6) (w 0x10c42164033800a 0x215c0138da480a3 0x3d409786bf00a2 0x96404e85e90476))) (q (q (w 0xa0423380050206 0x3dc20e8060804f 0x27c03a837b16be 0x9ec0b581010556) (w 0xcc4288373000a 0x14000846702be 0x1c006800306e6 0xbbc319827c800f)) (q (w 0x4e4362837b06fe 0xd4112400d84f6 0x135c14b800c8067 0xc9c0f88c8513ee) (w 0x190425b83011eb2 0x1c0008c9510a6 0xd664a8032801b 0xd2028c12110d5))))) (q (q (q (q (w 0x4003800d0646 0x15e10087b0806b 0x201a030cc9f006d 0x7840134067992a) (w 0x140d4822510ae 0x19a03ac06100ce 0x144284027804e 0x14f40c140679012)) (q (w 0x1c140fe86eb0dd2 0x16ac30284ab0dfe 0x1d42188067004e 0x1fa2013c64100c2) (w 0x18661f8d4b1946 0x31a429a84050329 0x77a03ac60b137e 0x21ac1b983590a2e))) (q (q (w 0x202203ac075101e 0x149203cc311028a 0x21c437f83310d4a 0xe6416582cd017e) (w 0x35b40d4890307b6 0x31a203cc8d500f2 0x1bac374853d11ee 0x12ac37f870503fa)) (q (w 0x10c403c86050c82 0x1904013806100ea 0xc000800d006a 0x13b4028400d800e) (w 0xd6320848c804f 0x400680070006 0x3618183fc800f 0x1464078f2510d5)))) (q (q (q (w 0xfdc1a9817f023d 0x9ec16c836f01f2 0x5fc44f4061854e 0xed41a983f507e6) (w 0x1d613d82d906de 0x61410b82750e25 0x1adc4cc81c506f2 0x9ec1b7806107ee)) (q (w 0xbb403cc2a705b2 0x85c447834e80fb 0x34545108307026e 0xb6413d828106ba) (w 0xd403e408386de 0xd600380030002 0xed204bc7790629 0x6d408f409f84f6))) (q (q (w 0xa9c04e809e8177 0x11dc026409f852e 0x1b6416f404d813a 0x71408040bd8732) (w 0xa9c03080810d6e 0xd423b82d90092 0xb043494061800e 0x2fe12b88068103)) (q (w 0x184003800106d2 0x1c01a80b0819b 0x403080cd017e 0x18464b80028163) (w 0xbc4cc40bf8162 0xd745af83530312 0x194432482c10aae 0x22dc34c8c1b07e6)))))) (q (q (q (q (q (w 0x9ec16c84330f92 0x187c02685850962 0x150405f81030c9e 0xc0588061033a) (w 0x1c153803508ee 0xb640218342805f 0xbc42b8c1b0aae 0x2c4081864f0002)) (q (w 0xa9c0018061017e 0xb641f94003800e 0xd8c1c782a708ee 0xe00380350006) (w 0xfdc1bd8137111d 0xbe4f78002800f 0x2ea01ac0010c82 0x249c74240438026))) (q (q (w 0xd8c1768172809b 0x16e453f40618e66 0xcc42940b18daa 0x2fe32b8df48067) (w 0x2066ca950005 0xeea06cc003011e 0x3ae01a800104ae 0xf8c21482950479)) (q (w 0x3b616a82e304b2 0xec2075c73301d5 0xe64219801b05a6 0x96442e842d0a72) (w 0x1ccc01a82e30006 0x13ec3858efa8037 0x3a4212845901e3 0x1b2442b801b10ba)))) (q (q (q (w 0x13c4428834b0006 0x284568401b806a 0x11641288657055e 0x18dc42e84251cee) (w 0x1240fa86ff1946 0x6c16a835d01da 0xd427888570dce 0x201c00180010696)) (q (w 0x6e01a80eb09e2 0x143c2158aa90235 0xc37386c90036 0x6e399803505c6) (w 0x1c0429a8aed0b41 0xd9413485110dce 0xb8c0e783f90732 0xda401a80a50006))) (q (q (w 0x3af200dc01b0e66 0x30f41ed886d0146 0x430283d703ea 0x9b416340a18006) (w 0x2860cd80a081d7 0x5b2075c3c101d5 0x109411086590142 0xd2c373885310ae)) (q (w 0x181400186c90b56 0x39c1d440a18002 0x29fc40984fb099e 0x1112073c4250d92) (w 0x664221840b163a 0x2bd431f80e70ac6 0x109432d865903d2 0x21f412b82211a4e))))) (q (q (q (q (w 0x4a422880a1000a 0x401a85ab0c0a 0x15241a586c90dce 0x44a073c32b0006) (w 0x2a54130803f0096 0xdec1c0816b0516 0xe644d280df13e6 0x1ae436086571bea)) (q (w 0x8ec21680e11422 0xd417180e704b2 0x6c2a4834b0d92 0x23c433404b8006) (w 0x3c2047c00110a6 0x219c212822101d2 0xd2c364887d1106 0x4e4036801081cf))) (q (q (w 0x99444c837d00b6 0x5ac1138a1119c6 0xbd47928207024e 0x964171885310ce) (w 0xd400185490bfa 0x19c1cf85388023 0x15241b584510022 0x4612c842d0006)) (q (w 0xa076c0350461 0x284228408f811e 0x16ac07380050462 0xc2a48001006a) (w 0x28407680108143 0x3aa008c01b0096 0x155c2cf806d046e 0xd46fa87110cae)))) (q (q (q (w 0x12e00186c90dce 0x7742b1805f057d 0x195c6fa85ef0e1a 0x18dc31c863f0d2a) (w 0x1134202895d0b92 0x42d5860500e6 0x17e00186c90dce 0xdea050c2570001)) (q (w 0x209c09c80eb96a2 0x5ac02587eb0732 0xc1c2fe80a1024e 0x17c453823b10a6) (w 0x130c01a82e31106 0x44195861f0a1e 0x26c08a40a18036 0x38c1d187f101be))) (q (q (w 0x66c51e89330742 0x143278003006a 0x4e41cc80ea81bf 0x200406f816b0096) (w 0x8ec55885fd0fd6 0xdcc094885d00be 0xb8c19580a1000a 0xc00d8549006a)) (q (w 0x4430f850f0986 0x17e06c88668097 0xd402f823110a5 0x146c24288f68143) (w 0x18dc37e85c904aa 0x37d432b86590d2a 0x1b9c0338bc7073e 0x430285ab0d92))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c01a80c90006 0xe7c34040c98006 0x1422880670972 0x28406482310a92) (w 0x130c287861f0096 0xd417180110862 0x1c52008c0030036 0x8fc32c81991282)) (q (w 0x1b9c21282510bda 0x140c30585110d92 0x4ba025c0030002 0x8dc025825906fa) (w 0x144443e80ef054a 0xec216812306c2 0x1c2c415404b8002 0x95c73b8221055e))) (q (q (w 0xc00081b904a2 0x2861b0803b0206 0x96409886130579 0x48c02585cf0142) (w 0x144400d8001085a 0xd8401a81290656 0x42422b404b8022 0x187c02c812b1296)) (q (w 0xd417183610096 0x22ea025c0110a22 0xb442940a185ea 0x8a432c80a112c2) (w 0x220c2128e770bda 0x144436486e70b56 0x182c02588670022 0x4001801b10fa)))) (q (q (q (w 0xd9c0268266805b 0xb412c808f0422 0x144400d803505c6 0x552016c04b0022) (w 0x2a7c2e7408f81fe 0x95c04740a18006 0x62047c0350002 0x23c2e7885d073e)) (q (w 0x28200cc0030dce 0x96200cc019011e 0x97448d829d0316 0x249c2718a3b0d0e) (w 0x8441b380db009a 0xd4171802d0032 0x6602580110a22 0x25740f88a2f04c1))) (q (q (w 0x2d7a016c5ab0c0a 0xb4208860115de 0x2ac21184050ff2 0x187c00080030d92) (w 0x16422b803505c6 0x12e00880190a22 0x12c1738aef07fd 0x108c2028411005a)) (q (w 0x187c02c80ab08ae 0x1b2400885110032 0xc00082e30036 0x24cc0f44011806a) (w 0x83200cc6c9152a 0x4e4400401b85ee 0xd7c6ec402d9102 0x4f46ec404b86b6))))) (q (q (q (q (w 0x136025806f02ba 0x1aec37c87691bb1 0x1e04049869f04da 0x1b8402681b5038a) (w 0x13601a8049075e 0x217202cc03519e9 0x13c402c81ad01b2 0x16600180350022)) (q (w 0x16401a81c10e51 0x45a026c059009a 0x15ec05840238046 0x1be0088003034e) (w 0x23e0dd80c10221 0x64c4ae801f0229 0x6b428584270042 0x430280030022))) (q (q (w 0x104011895c803f 0xbf439e801f0812 0x1bc04786af05f6 0x110c251879b0f42) (w 0x1b9c28586c9094a 0x42d58003035a 0x7e008853d0a6e 0x1241d78043087d)) (q (w 0xd4026810306ba 0x96c221402180b2 0x1b9c000863902ae 0x4429e85370006) (w 0xdb4118885c8047 0x4401a867f0cae 0x10e31b80418006 0x10c026c00500bd)))) (q (q (q (w 0x26a442840438042 0x19fc04c865710a6 0x441ab86c9006a 0x21c202cc0210006) (w 0x19fc32b836d14a6 0xc0088357006a 0x17e00086370b8a 0x17c037c0231529)) (q (w 0x18dc021854900b2 0x84001801106ae 0x1a41514043805e 0x259c75f8211028e) (w 0x8431b803510a6 0xf5472387f080b3 0x21441cf801f004a 0x16466b837302be))) (q (q (w 0x4401a850b009a 0x18e402180030dce 0xf5a00fc0010042 0x68466b84a307d2) (w 0x16404c8851073e 0x1b9c00886c9006a 0x431f86390086 0xc010801f0a92)) (q (w 0x174c5ec8cfc803f 0xd443e804f0cae 0x18dc00186c90022 0x96000863f0c72) (w 0x1814001806f003d 0x7e01780010086 0x8431b83570081 0x173a020c0110006)))))) (q (q (q (q (q (w 0x7446a640438252 0x2f9c3cb876d0136 0x18e429b8443170e 0xc28581a90c7e) (w 0x335c54a80010022 0x1b9c00f832b00f6 0x10c02080590006 0x16400f832b006a)) (q (w 0xc1b688828083 0x19fc32b80210022 0x84008800306ae 0x1a41d34043806a) (w 0xc640f882a30536 0x21c05c82f9019e 0x18dc00880030002 0x13601a816b0042))) (q (q (w 0x1342a487a70ccd 0xcac01280231a4e 0x18e400186e706ae 0xd400882e30c7e) (w 0x8402186050b56 0x400f86370082 0x25417988b48047 0x13ac1cc807f062a)) (q (w 0x431f86390006 0x9600085c50482 0x9201ac06f0005 0x142a480350c0a) (w 0xc00080410046 0x60178021003e 0x400885410199 0x2001c5c10003)))) (q (q (q (w 0x17400040118ce6 0x860d6885d003f 0x84030814108b5 0x404480390122) (w 0x562010c065013e 0x18dc2f282190282 0xe40488b5913de 0x33a2011c0010112)) (q (w 0x1ac34c834b0962 0xa9c22782f1079e 0x2440108023013a 0x8600080890072) (w 0x8e4298a9f10a1 0x1f9c01587b50831 0x135c26a805504de 0x8c14b827b0d8a))) (q (q (w 0x224429822506e6 0xc9a011c0010206 0x283c10c814706e6 0x9600080890072) (w 0x8401182b90001 0x960b380248057 0x22401c809d018d 0xf9a017c001052e)) (q (w 0xe4048809d0f82 0xd600082970112 0x150410c8a630bc9 0x10b401740418002) (w 0x940208001093e 0x8601080230056 0x1b1421684d70fe5 0x2740488403018e))))) (q (q (q (q (w 0x414b80890072 0xa141418b5e8047 0x10b411a85fa804b 0x283c1e586b50aee) (w 0x405a80890072 0x10b401c87c08057 0x308c35a841b16be 0x49c1e583bd15de)) (q (w 0x3732017c0010a22 0x30f439985350666 0x27bc321863d152a 0x37428881cf005e) (w 0x4410f88510dce 0x894008402f813e 0xbe0108807005e 0x345c11a8ceb1019))) (q (q (w 0xe4507821906c6 0x160a020c0010112 0x283c10c80770d12 0x10e00080890072) (w 0x410c83d90081 0x10601780210086 0x10e2a483010045 0x176c006c00d0649)) (q (w 0x283c1b3821900ee 0x10c00080890072 0x8601780210082 0x10b4070402f816e) (w 0x214c04480c50062 0xaca01cc0010022 0xe4020c001013a 0x2017c021005e)))) (q (q (q (w 0x1874000403991fa 0x13620a80008087 0x2027c2190001 0x17e400040558c36) (w 0x1762db800080b3 0x202fc5df0001 0x107c00040618bb2 0x1a620d800080cb)) (q (w 0x2035c5d10001 0xc207406f8c9a 0x1fe107800080f7 0x2043c2230001) (w 0x824000408f8436 0x2662ed8000812b 0x253204dc6470001 0x1a34000409f8006))) (q (q (w 0x2ae50780008143 0x2058c0030a59 0x265400040b799aa 0x32669080008183) (w 0x2066cd3f0001 0x207c00040cf9b0a 0x36e2d2800081b3 0x206ec10f0001)) (q (w 0x39400040df9072 0x38e4e9800081c3 0x2072cbe50001 0xf6400040eb8bca) (w 0x226044800081db 0x2077c71b0001 0x280400040f19eae 0x3de55f800081eb))))))) (q (q (q (q (q (q (w 0x203bc0770001 0x42c00040f98c22 0x4064f0800081ff 0x2084c9070001) (w 0x874000410b835e 0x4461268000821f 0x2089c1cd0001 0xa400041158fda)) (q (w 0x45e69c80008053 0x208cc2150001 0xcf4000411b8466 0x4860bb8000823f) (w 0x205ac0b50001 0x22b400041238672 0x3e00780008253 0x2056c0ad0001))) (q (q (w 0x24400040318062 0x3ce00180f28123 0x2001c0030185 0x2a9c00040c387ba) (w 0x662180008257 0x4b603280870131 0x15dc0618ab101c9 0x30e0448259025a)) (q (w 0x22403f83750201 0x8c06182590482 0x86010802f05fe 0x6e18e8c3d0035) (w 0x8e4f7863701d5 0x25c5298c2d1011 0xbe010802303e2 0x3aa04bcab70045)))) (q (q (q (w 0x27bc3bc86371222 0x6c18a40c396b2 0xac4f786430c7a 0x44061802303e2) (w 0x219a00dc02f0042 0x6c2a48005012e 0xdc4441402b8042 0xbe010801b035a)) (q (w 0x219c06280f310e1 0x24aa00dc01b005e 0x79c121883f07f6 0x3d42c6834100ca) (w 0x964048803116d2 0x8c1d585110112 0xac010801b012e 0x203404e82868037))) (q (q (w 0x9e412c80ab0172 0x294c13b81f9187e 0x6c04480ed0246 0x145c1e240238042) (w 0x8455b80228057 0xbe61f81968047 0x8401188090022 0x3b421680348023)) (q (w 0x219a011c0110036 0x8c55b8067024a 0x84188801b0022 0x8611c88088023) (w 0x10b2011c0650329 0x440778d67021e 0xd40208010806b 0x4405a80ac8023))))) (q (q (q (q (w 0x2d4216401b8036 0x96404480c70022 0x4600d8297013a 0x6e010802f0405) (w 0x3e2004c16b0011 0x1ae43608ee906be 0x30408a80df0d66 0x15da010c0430232)) (q (w 0x13407c84e7011e 0x6c03e40358222 0x334273401b8042 0x2a5431b85350043) (w 0x20c021804d13de 0x18dc078401b8036 0x20e26b81128083 0x76200dc01f0035))) (q (q (w 0xdbc1ae80130176 0xfac0034013875e 0x223c0408092800f 0x6e05a801a803f) (w 0x6c026850f0779 0x20602781088037 0x12c407489230725 0x325c674885d10a2)) (q (w 0x226008804d033a 0x1c140f8863700bd 0x202440382f5062a 0x235402685410112) (w 0x5240468b3e8113 0x1ffc05b83f90fce 0x44402682ed054e 0x2d64167828106ba)))) (q (q (q (w 0x2360088073192e 0x2d6414080d5167d 0x2dc046880d0616 0x2241ae82ed0ffe) (w 0x134021801b00e6 0x202039c0110222 0x1cc1b1804f0ea6 0x206021812080e7)) (q (w 0x45c2a080410e09 0x20200dc0730036 0xc2020c513009a 0xa8418b401b8036) (w 0xd7400a4073982e 0x16c130401581fa 0x19414d80630316 0x16406d81190546))) (q (q (w 0x44176801b0092 0x2e4011812a8093 0x18dc3b0853500c2 0x7e40f98a95062e) (w 0x6c18a89ef03e2 0x1540248779005e 0x97a024cb590406 0xe644c48227156e)) (q (w 0xda41e8884d051e 0xdbc17680550382 0x1265ac80490406 0x2d6402480a50025) (w 0x17410280608027 0x8e01180a88093 0x132c1608001122d 0x38408a869300c2)))))) (q (q (q (q (q (w 0x11dc02c80550232 0x600d8013054e 0x38401c81150995 0x6c1ae80550232) (w 0x4c00082a700b2 0x4009807c8003 0x1a9c2948a4e8073 0x201c4288a6d10ba)) (q (w 0x18e008801b10ae 0x305c54780d704f1 0xe40318541187e 0x1c03a40398002) (w 0x9ec03c836f060e 0x41538281059e 0x3312000c0130072 0x18dc206800f0aae))) (q (q (w 0x150453687050dca 0x2c8c01c8001054e 0x14a000c0130036 0xbb41fc80af056a) (w 0xa9c00d836900aa 0xb0448440078022 0x1541768007015e 0x44153801b06d2)) (q (w 0x405280130002 0x1e39983ba8003 0x1a009c12900a5 0x2c03840078002) (w 0x62c1618189053a 0xfc050826106ba 0x101425884c9087a 0x38408c8693023e)))) (q (q (q (w 0x164399805501b6 0x2284304801108ee 0x4400380010036 0xfe2003c01b125a) (w 0x2941b486930026 0x1c0e780550232 0x4399805908ee 0x5d414640078022)) (q (w 0x195c123870f0a36 0x317424486370d26 0x1b2c373870113de 0x26c11e400b8022) (w 0x46c16a8011076e 0x2a009c7330036 0x4399805505da 0x2cc01e4007800e))) (q (q (w 0x44032812900b6 0x38408c86930992 0x1ccc00d805501b6 0x2e23b80590002) (w 0x34c11086ab062d 0xe6008880910d6 0x3bec21d870b08b1 0x215c4038851084a)) (q (w 0x4400d892d0d96 0x7cc10684a6807f 0x317454a8a5311f2 0x129a029c9ef0c86) (w 0x1c342b180530072 0x18dc32186930cae 0xfc4f78a9518ba 0x1ccc00d86cb0dce))))) (q (q (q (q (w 0x15417680130022 0x34c03940138002 0x2c00980068073 0x18dc05f8692800f) (w 0xe6400886cb13de 0x1541768369092e 0x1e00080070e66 0x10ec60383990349)) (q (w 0x217421280e91df6 0x47c012801510a2 0x201c304805505da 0x1b2c00d88570c9e) (w 0x440008007065a 0xd4c35c80608017 0x132416f801f0676 0x15407080290232))) (q (q (w 0x40038059065a 0x168c33b80c88027 0x350c07d834306a6 0x7e405e81270252) (w 0x47c1728a5303e2 0x22c17a82ed065a 0x92200ac0110036 0x132400786991236)) (q (w 0x14400a400f85be 0x1c00d880f10d6 0xcb400740158002 0x151c509400f85da) (w 0x4a43a68dd91b22 0x205406884250e76 0x23e40f881f903e6 0x443048a531e4a)))) (q (q (q (w 0xbdc0fc8252803f 0x109418b831d0d56 0x20244388f5301a6 0x443658609003e) (w 0x6c4968015021a 0x15408f80130016 0xbb40008007065a 0x2e003800102f2)) (q (w 0x1aac00b86570441 0x9aa009c0d3062e 0x73c02a82ed001e 0x6000800b000e) (w 0x262003cc090021 0x139a005c12b001a 0x3d64041832712e2 0x3618081270802))) (q (q (w 0x1a72000cf710001 0x13ec205822b02ea 0x3e0748c4d1df6 0x442b800510f9) (w 0x132c042803c802b 0x36403481290d26 0x38406d811905c6 0x5e008805500b2)) (q (w 0x6e000802f10a5 0x15241ab8017018a 0x2ed4656401f8002 0x1842d48451078e) (w 0x36c08c82e3080a 0xc400a860900b2 0x96000801100aa 0x109474f803903d1)))))))) (q (q (q (q (q (w 0x2a5462e864308a2 0x1824012885313de 0xc41a586d1002a 0xd22014c0010022) (w 0x109400c82cd15a2 0x317437f864308a2 0x1b9c012802919ae 0xd2c36880150c12)) (q (w 0x442a4801f0062 0x12dc6c140158002 0x6600a8b59009e 0x119c1b9804f086d) (w 0x42a480150032 0x16a407180e68033 0x13c4f7863700c2 0x152402a80110002))) (q (q (w 0x400c8031002a 0xa60b783da803f 0xb2017c2310029 0x3403f8087038e) (w 0xdcc21b80e502ce 0x42a48ab1001b 0x28f461e8028805b 0x27bc321802d0336)) (q (w 0x152400c8015005e 0x14ca00ac001003e 0xd7c015813b01f6 0x33c35c86bf0256) (w 0x36406f806100ca 0x5402a811901b6 0x1aa4429401980b2 0x1a4a00fc001192e)))) (q (q (q (w 0x16a400f81050706 0x5406c806110fa 0x15400c80591016 0x400882e30232) (w 0x6c0278388803f 0xa600f80011016 0x219c304814d1105 0x1343ea80e310fa)) (q (w 0x18dc321805f0946 0x13c35386e90e0a 0x6c2a08a6d187e 0x4400080550a16) (w 0x5400f880b0052 0x1b2c007401b8002 0x3e00884250c12 0xb6c473806d02d1))) (q (q (w 0x101421a84b10d36 0x109430481050042 0x49c018887d1106 0x139a00fc0010022) (w 0x135406e86c500d6 0x1bc04d8419050a 0xc41a58055003e 0x49c00a82811016)) (q (w 0x220c00788670002 0x6c018834b10fa 0x7e00080151016 0x214a009c0130021) (w 0x219c00f801301c6 0xd2c43e8883001e 0x5400d81050062 0x382007c0011016))))) (q (q (q (q (w 0x203a009c0db023a 0x119c403800301b2 0x17a00dc019001e 0x9200fc04d0086) (w 0x109400940218036 0x24b44078609102a 0x6c00a8031020a 0x1142009c0110042)) (q (w 0x743a780470692 0x2e040ba853d108a 0xcc45fb8c5d1666 0x30fc1ed82cb059a) (w 0x142c0d48903006e 0x3c3658015000a 0x6e00880010026 0x13407a804b0069))) (q (q (w 0x278c4888128803b 0xdd2010c5350096 0x25403381010502 0x145c01184ed00ba) (w 0x5402a801d0042 0x3c00d8013100e 0x1ba416680448037 0x30fc1ed8585091a)) (q (w 0x201c00188d514da 0x6c0d1854108ce 0x32a001c00f0026 0x1c1435286eb0c86) (w 0x217421281e90e02 0xc462e88570c12 0xc36580150c9e 0x38d200dc0110026)))) (q (q (w 0x278c54783151c46 0x20542128c5d03d2 0xc4496880f0c12 0x1b2c007801b000a) (w 0x6e00880030026 0x109432b8557000d 0x2174122834706a6 0x215c08f83990c12)) (q (w 0x1540188105147a 0x193c11282c90502 0x1b2c00a80051266 0x6c00780130006) (w 0x1c0010022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,193),(1,12080840729),(4,8117369117286970261532),(5,8560118012049477484676),(6,8117382596745677209625),(7,1245248),(8,102),(9,12080840748),(10,1245311),(11,140746011975724),(12,10200907804),(13,12080840732),(15,15839338660),(19,60451936251924898053103661),(21,986398279758258204),(24,1646688),(25,864790094769717293),(26,1802441),(29,12282175574),(32,13490135084),(36,129757942669356),(39,1482917),(42,233),(43,3579073716051920740397),(44,1941548),(48,129757943185572),(50,1613957),(52,1679557),(59,12147957907),(61,178125984538628),(71,1351813),(74,1351843),(79,15638003784),(83,3542067626367602892825),(88,490950639540076588),(90,1646745),(98,69825498456109),(100,135805525622948),(103,15705260229),(109,1605676),(111,129208186863660),(113,1499317),(123,13490135143),(125,122610244370528),(127,1925301),(128,127558517211300),(130,17248010336),(131,7084238844320983384092),(133,99516071059559),(138,127557107482668),(140,1351724),(143,1153049061714428000),(144,127557845942316),(147,14831845404),(148,1925284),(154,32039854976023652607434770),(159,75566571444904408627961900),(165,35738289102901),(173,455617247462315248014429184073),(181,12683935772),(192,3542067626367602917405),(202,990901882338869345),(214,69825498636343),(256,35737819275309),(272,495452590436966473),(280,1482796),(290,1130515666857607233),(296,55617339782617703566205001),(316,3579073703406194540548),(319,105563384897600),(369,1450028),(417,1153052361390276734),(425,9445859000900962992254),(427,141300130111585),(431,14832853020),(469,14698094688),(524,1053962173263904920),(563,53330676260889),(582,7248551965),(622,6510190637),(648,14563876960),(660,4538362960727824130103),(661,29016618026729151119212568),(688,864747758203494464),(695,3911115109377417396240),(699,14161297540),(708,29139474128901),(788,4538389963632011264004),(810,4021858630813608386630),(856,10268360758),(886,3579064701703625629725),(935,3252489),(973,3252549),(1009,89070240825430),(1076,15905595421),(1092,32039854976021453651410960),(1146,217710416633932),(1148,3691421716),(1151,53330676531229),(1153,53330676531225),(1205,15235481796),(1310,35738288889881),(1321,3691421732),(1334,8188076061),(1351,6174449684),(1357,14831493156),(1378,12282405028),(1425,109961364119641),(1447,4630945797),(1454,1053962173263904832),(1531,240188176235921611682650202128),(1547,3557007379),(1566,745501),(1567,794715),(1582,876589),(1697,1053962173263970376),(1736,653663776060946523738429652996),(1798,1062977069368344687),(1809,4353827965996116385811),(1859,8187912221),(1954,815241702708314136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2470949 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2a3c38280d70c51 0x4d2002cc170e02 0x30f462e80050a86 0x6c0018807182e) (w 0xac20c40038026 0x4034800301fe 0x2fdc29a8035032a 0x30fc1ed82cb059a)) (q (w 0x3c0d480191206 0xc0278f44800b 0x3a002c005000f 0xa009c00508ce) (w 0x21a400f40198462 0x6e0018005009e 0xb3425986ed0add 0x161447f86e90596))) (q (q (w 0x203c5368c3f07b6 0x68c2a0801b1646 0x3c00280190026 0x14093800c800b) (w 0x21aa006c00f0006 0xc0c0804f158a 0x8844384013801e 0x18dc37f80a70d46)) (q (w 0xd4c1a180c90cae 0x47c122841901f6 0x13c562805501fe 0xe641ed82c90006) (w 0x540828013147a 0x3c0cd80190062 0x40088005001a 0x3a1a003c007001b)))) (q (q (q (w 0x67c295856f0a52 0x31740c08201031e 0xa009c011187a 0x1c009880901c6) (w 0x64018880f102a 0xe007800d000a 0xd8412840058206 0x220c0d6855d10ce)) (q (w 0x4400180f710fa 0x31400b40078002 0x1e0008357000e 0x360018001020d) (w 0x1ba405885610ca9 0x342a08a6d0e0a 0x45406f8b5d0a32 0x21f430480550232))) (q (q (w 0xc000801101ee 0x7e47118278801b 0x56a007ca5311f2 0x1094007886706c2) (w 0x21f4304827f1106 0x44000800301ee 0x1c429800d187e 0x5ac09f400d8002)) (q (w 0x1841cc87e30d72 0x4640a5804900ca 0x2174438805501b6 0x3e00180590076) (w 0x350c360835f0011 0x464034812900c2 0x164020809f01b6 0x383411040098006))))) (q (q (q (q (w 0x18421a85a90962 0xb8c06d8119080a 0x1094304805900aa 0x1c00780090022) (w 0x12044444009801a 0x1ba405182a9091a 0x29b447f83db0b0a 0x242a081a3187e)) (q (w 0x9c0014009801a 0xc02b86b0801f 0x36440fc85888027 0x1ea002c0050872) (w 0x1e6c3a78005169e 0x1374009842511ea 0x2d4019800f0c12 0xc0088c5d187e))) (q (q (w 0x3400480070002 0x13fc07b88a0800b 0x1400880030a12 0x40198002800b) (w 0x1541b3800a8003 0xc03b810b009e 0x1600280078022 0x48408c8129019d)) (q (w 0x2600180050a22 0x4a408080cf12d5 0xc00283ab0a22 0x2a6c271400b80aa) (w 0x25404780010aee 0x154005800903e2 0xc00283ab0a22 0xe)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h106 h107 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z885 u20 20),(R u101 (R u65 Z1703 65) 101),Z2646⟩,⟨⟨(R u71 Z319 71),Z4069,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1080,(R u37 Z1908 37),(R u120 Z2894 120)⟩,⟨(R Z545 u107 107),(R u121 (R u93 Z1268 93) 121),Z2230,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z742 71),(R u93 Z1499 93),(R (R Z2459 u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,Z1761,Z2700⟩,⟨⟨(R u7 Z343 7),(R Z4106 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨Z592,(R Z1336 u122 122),(R u37 Z2287 37),Z3258⟩,⟨Z773,Z1562,Z2484,Z3645⟩⟩,⟨⟨⟨Z156,Z4005,Z156,Z156⟩,Z969,Z1846,(R u62 Z2771 62)⟩,⟨⟨(R u1 Z396 1),(R Z4141 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1172 71),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨Z638,Z1374,(R u62 Z2345 62),Z3323⟩,⟨Z796,(R u93 Z1590 93),Z2541,Z3749⟩⟩,⟨⟨⟨Z285,Z4028,Z285,Z285⟩,(R u84 Z1019 84),(R u37 Z1880 37),(R u120 Z2833 120)⟩,⟨Z496,(R u84 Z1220 84),(R (R u106 Z2164 106) u122 122),(R u121 Z3040 121)⟩,⟨(R Z703 u74 74),(R u84 Z1428 84),Z2392,Z3412⟩,⟨(R u1 Z825 1),Z1637,Z2594,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z894 84),Z1728,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,(R u37 Z1913 37),(R u120 Z2900 120)⟩,⟨Z553,(R u121 Z1276 121),(R u60 Z2240 60),Z3226⟩,⟨(R u71 Z751 71),(R u93 Z1531 93),Z2464,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3968,(R u65 Z62 65),(R u65 Z62 65)⟩,Z932,(R (R Z1788 u3 3) u33 33),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z364 71),Z4113,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨(R Z596 u74 74),(R (R Z1340 u74 74) u122 122),(R u101 Z2310 101),Z3262⟩,⟨Z777,(R Z1574 u29 29),Z2488,Z3663⟩⟩,⟨⟨⟨Z178,Z4010,Z178,Z178⟩,(R u84 Z1000 84),Z1855,(R u120 Z2783 120)⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R u120 Z2057 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z652,Z1386,Z2359,Z3328⟩,⟨Z800,(R u93 Z1595 93),(R (R Z2562 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z290,Z4037,Z290,Z290⟩,(R (R Z1047 u5 5) u29 29),(R u101 Z1890 101),(R u120 Z2839 120)⟩,⟨Z503,(R u120 Z1224 120),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u7 Z713 7),(R u84 Z1437 84),Z2406,Z3420⟩,⟨(R u65 Z843 65),Z1647,Z2610,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z901 84),(R u106 Z1749 106),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z332 71),Z4084,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1111,(R u101 Z1936 101),(R u120 Z2906 120)⟩,⟨(R (R Z569 u28 28) u140 140),Z1288,(R u106 Z2262 106),(R (R Z3234 u64 64) u191 191)⟩,⟨Z762,Z1538,Z2471,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z944 84),Z1818,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z4119,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),Z2011,(R u121 Z2935 121)⟩,⟨(R (R Z623 u5 5) u29 29),Z1355,(R u101 Z2320 101),Z3300⟩,⟨Z782,(R u93 Z1581 93),(R u57 Z2503 57),Z3670⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4017,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1005 84),Z1867,(R u120 Z2795 120)⟩,⟨⟨Z446,Z4161,Z446,Z446⟩,(R Z1206 u56 56),(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨(R (R Z676 u30 30) u142 142),Z1391,Z2370,Z3359⟩,⟨Z804,Z1606,Z2573,Z3817⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4042 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1054 93),(R u101 Z1896 101),Z2850⟩,⟨(R Z515 u3 3),(R u120 Z1228 120),Z2185,(R u121 Z3142 121)⟩,⟨(R u7 Z722 7),(R u93 Z1487 93),Z2418,Z3443⟩,⟨Z864,Z1653,(R Z2618 u179 179),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z905 84),Z1754,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1123,(R u101 Z1940 101),(R u120 Z2910 120)⟩,⟨Z577,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3246⟩,⟨Z769,Z1553,Z2479,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z950 84),(R Z1842 u164 164),(R u62 Z2758 62)⟩,⟨⟨Z387,Z4123,Z387,Z387⟩,(R u71 Z1165 71),(R Z2034 u56 56),(R u121 Z2939 121)⟩,⟨(R u93 Z631 93),(R (R Z1364 u28 28) u155 155),Z2333,Z3318⟩,⟨Z790,Z1585,(R u121 Z2525 121),Z3703⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4023,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1011 84),(R u37 Z1873 37),Z2817⟩,⟨(R Z462 u42 42),(R u84 Z1213 84),(R u121 Z2109 121),(R u57 Z3014 57)⟩,⟨(R Z699 u74 74),(R u84 Z1422 84),Z2383,Z3385⟩,⟨Z809,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4049,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1064 93),(R u101 (R Z1904 u69 69) 101),(R u120 Z2890 120)⟩,⟨Z525,(R u57 Z1245 57),(R Z2194 u171 171),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z733 71),(R u93 Z1495 93),Z2435,Z3488⟩,⟨Z881,Z1657,Z2642,(R Z3924 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z887 u20 20),(R u101 (R u65 Z1704 65) 101),Z2647⟩,⟨⟨(R u71 Z320 71),(R Z4071 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1088,(R u37 Z1909 37),(R u120 Z2896 120)⟩,⟨Z546,(R u121 Z1270 121),(R u60 Z2231 60),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u71 Z745 71),(R u93 Z1527 93),(R (R Z2460 u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,Z1765,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z4107,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨(R Z593 u74 74),(R (R Z1337 u74 74) u122 122),(R u37 Z2290 37),Z3259⟩,⟨Z774,Z1563,Z2485,Z3649⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,(R u84 Z997 84),Z1848,(R u62 Z2773 62)⟩,⟨⟨(R u1 Z401 1),(R Z4142 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨(R u93 Z641 93),Z1378,(R u62 Z2349 62),Z3324⟩,⟨Z797,(R u93 Z1591 93),Z2548,Z3752⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R u84 Z1020 84),(R u37 Z1885 37),(R u120 Z2834 120)⟩,⟨Z497,(R u120 (R u84 Z1221 84) 120),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R (R Z3050 u107 107) u124 124)⟩,⟨(R Z704 u74 74),(R u84 Z1431 84),Z2394,Z3413⟩,⟨(R u1 Z827 1),Z1641,Z2600,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R (R Z1734 u33 33) u42 42),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z328 71),Z4078,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1107,(R u101 Z1932 101),(R u120 Z2902 120)⟩,⟨Z557,(R u121 Z1277 121),(R u60 Z2242 60),Z3231⟩,⟨Z754,(R u93 Z1532 93),Z2465,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R (R Z1791 u3 3) u33 33),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z365 71),(R Z4116 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨Z597,Z1341,(R u101 Z2311 101),Z3263⟩,⟨Z778,(R Z1577 u29 29),(R u57 Z2490 57),Z3665⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4011,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1001 84),Z1858,Z2786⟩,⟨⟨(R Z436 u74 74),Z4152,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1184,Z2059,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z665,Z1388,(R u106 Z2362 106),Z3351⟩,⟨Z801,Z1597,(R (R Z2563 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z291,Z4038,Z291,Z291⟩,Z1050,(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨Z509,(R u84 Z1225 84),Z2177,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u7 Z714 7),(R Z1443 u124 124),Z2408,Z3424⟩,⟨(R u65 Z849 65),Z1649,Z2613,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z902 84),Z1750,(R u120 Z2679 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4088 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1119,(R u101 Z1937 101),(R u120 Z2907 120)⟩,⟨(R (R Z570 u28 28) u140 140),Z1296,(R u106 Z2264 106),(R (R Z3235 u64 64) u191 191)⟩,⟨Z764,Z1540,Z2475,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),Z1819,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z369 71),Z4120,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),Z2022,(R u121 Z2936 121)⟩,⟨(R (R Z625 u5 5) u29 29),Z1358,Z2325,(R u120 Z3310 120)⟩,⟨Z785,(R u93 Z1582 93),(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4019,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1006 84),Z1868,Z2798⟩,⟨Z452,(R u84 Z1209 84),(R (R Z2086 u33 33) u42 42),(R u57 Z3011 57)⟩,⟨(R (R Z678 u30 30) u142 142),Z1392,(R u106 Z2373 106),Z3372⟩,⟨Z805,Z1614,Z2577,Z3818⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1058 93),(R u101 Z1898 101),Z2858⟩,⟨(R Z519 u3 3),Z1235,Z2188,(R u121 Z3143 121)⟩,⟨(R u7 Z723 7),(R u93 Z1490 93),Z2424,Z3446⟩,⟨Z869,Z1654,(R Z2619 u179 179),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u84 Z906 84),(R u106 Z1755 106),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1124,(R u101 Z1941 101),(R u120 Z2911 120)⟩,⟨Z579,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2278 37),Z3247⟩,⟨Z770,Z1558,Z2480,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z952 84),(R Z1843 u164 164),Z2760⟩,⟨⟨(R u1 Z389 1),Z4130,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨Z632,(R (R Z1365 u28 28) u155 155),(R u62 Z2339 62),Z3319⟩,⟨Z791,Z1586,(R u121 Z2529 121),Z3742⟩⟩,⟨⟨⟨Z189,Z4024,Z189,Z189⟩,(R u84 Z1012 84),(R u37 Z1875 37),Z2824⟩,⟨(R Z464 u42 42),(R u120 (R u84 Z1215 84) 120),(R u106 Z2145 106),(R u57 Z3015 57)⟩,⟨(R Z700 u74 74),Z1423,Z2385,Z3386⟩,⟨Z811,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2591 u122 122),Z3824⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4066,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1067 93),Z1905,(R u120 Z2891 120)⟩,⟨Z531,(R u57 Z1250 57),(R Z2195 u171 171),(R u62 Z3166 62)⟩,⟨(R u71 Z736 71),(R u93 Z1496 93),Z2439,Z3489⟩,⟨Z882,Z1658,Z2643,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3941,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z891 84),Z1712,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,(R u37 Z1910 37),(R u120 Z2897 120)⟩,⟨Z547,(R u121 Z1271 121),Z2232,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z746 71),(R u93 Z1528 93),(R (R Z2461 u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3965,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,Z1773,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z361 71),Z4108,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨(R Z594 u74 74),(R (R Z1338 u74 74) u122 122),(R u101 Z2304 101),Z3260⟩,⟨Z775,Z1571,Z2486,Z3651⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4007,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z998 84),Z1849,(R Z2776 u56 56)⟩,⟨⟨(R u1 Z402 1),(R Z4146 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1175 71),Z2055,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u93 Z644 93),Z1381,(R Z2351 u42 42),Z3325⟩,⟨Z798,(R u93 Z1592 93),Z2554,Z3753⟩⟩,⟨⟨⟨Z288,Z4033,Z288,Z288⟩,(R u84 Z1021 84),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2836 120)⟩,⟨Z499,Z1222,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3105⟩,⟨Z705,Z1432,Z2401,Z3415⟩,⟨(R Z833 u145 145),Z1642,Z2604,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R (R Z1736 u33 33) u42 42),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z330 71),Z4080,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1108,(R u101 Z1933 101),(R u120 Z2903 120)⟩,⟨Z559,(R u121 (R u93 Z1279 93) 121),(R u60 Z2243 60),(R (R Z3232 u64 64) u191 191)⟩,⟨Z758,(R u93 Z1534 93),Z2467,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z938 u3 3) u20 20),(R Z1813 u107 107),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),(R Z4117 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨(R Z598 u74 74),Z1352,(R u101 Z2313 101),(R u120 Z3298 120)⟩,⟨Z779,(R Z1579 u29 29),(R u57 Z2497 57),Z3666⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4012,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1002 84),Z1865,(R u120 Z2791 120)⟩,⟨⟨Z441,Z4153,Z441,Z441⟩,Z1196,Z2064,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z673 u30 30) u142 142),Z1389,(R u106 Z2366 106),Z3352⟩,⟨Z802,Z1598,(R (R Z2565 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨Z292,Z4039,Z292,Z292⟩,(R u93 Z1051 93),(R u101 Z1892 101),Z2843⟩,⟨Z512,(R u120 (R u84 Z1226 84) 120),Z2181,(R u57 Z3116 57)⟩,⟨(R u7 Z716 7),(R u93 Z1477 93),Z2411,Z3425⟩,⟨(R u65 Z856 65),Z1651,(R Z2615 u179 179),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3952 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z903 84),(R u106 Z1752 106),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,Z1120,(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,(R (R Z3236 u64 64) u191 191)⟩,⟨Z765,Z1543,Z2476,Z3612⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3975,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z947 84),(R Z1839 u164 164),Z2748⟩,⟨⟨(R u71 Z370 71),Z4121,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),Z2026,(R u121 Z2937 121)⟩,⟨Z626,(R (R Z1362 u28 28) u155 155),Z2329,(R (R Z3313 u124 124) u126 126)⟩,⟨Z787,(R u93 Z1583 93),(R u121 Z2519 121),Z3696⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,(R u84 Z1007 84),Z1869,(R Z2804 u126 126)⟩,⟨Z454,Z1210,(R u121 (R u106 Z2096 106) 121),(R u57 Z3012 57)⟩,⟨Z680,Z1393,(R Z2379 u126 126),Z3382⟩,⟨Z806,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2586,Z3820⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4044,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1060 93),(R u101 Z1899 101),(R u120 Z2887 120)⟩,⟨Z520,(R u57 Z1239 57),(R Z2191 u171 171),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z725 7),(R u93 Z1493 93),(R Z2430 u107 107),Z3449⟩,⟨Z871,Z1655,(R Z2620 u179 179),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,(R u106 Z1756 106),(R u84 Z2689 84)⟩,⟨⟨(R u7 Z341 7),Z4103,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1125,Z1957,(R u57 Z2919 57)⟩,⟨Z581,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3254⟩,⟨Z771,Z1559,Z2482,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R Z1844 u164 164),(R u62 Z2762 62)⟩,⟨⟨(R u1 Z392 1),Z4131,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨(R u93 Z635 93),(R (R Z1366 u28 28) u155 155),(R u62 Z2343 62),Z3321⟩,⟨Z794,Z1588,(R u121 Z2532 121),Z3745⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4026 u107 107),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1017 84),(R u37 Z1876 37),(R Z2829 u56 56)⟩,⟨(R Z465 u42 42),(R u120 Z1217 120),(R u106 Z2148 106),(R u121 Z3036 121)⟩,⟨(R Z701 u74 74),(R u84 Z1425 84),Z2388,Z3388⟩,⟨(R u1 Z814 1),Z1634,(R Z2592 u122 122),Z3825⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u120 Z2892 120)⟩,⟨(R Z541 u107 107),(R u57 Z1251 57),Z2223,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z739 71),(R u93 Z1497 93),(R (R Z2456 u64 64) u176 176),Z3500⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),Z2644,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z892 84),Z1724,Z2650⟩,⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1103,(R u37 Z1911 37),(R u120 Z2899 120)⟩,⟨Z551,(R u121 (R u93 Z1274 93) 121),(R u60 Z2233 60),Z3211⟩,⟨(R u71 Z748 71),(R u93 Z1529 93),Z2463,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R (R Z1787 u3 3) u33 33),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨(R Z595 u74 74),(R (R Z1339 u74 74) u122 122),(R u101 Z2307 101),Z3261⟩,⟨Z776,Z1572,Z2487,Z3661⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4009 u107 107),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z999 84),Z1852,(R u120 Z2780 120)⟩,⟨⟨(R Z410 u137 137),Z4147,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1177,(R u120 Z2056 120),Z2999⟩,⟨(R Z647 u69 69),Z1384,(R u106 Z2356 106),Z3327⟩,⟨Z799,(R u93 Z1594 93),Z2560,Z3754⟩⟩,⟨⟨⟨Z289,Z4035,Z289,Z289⟩,(R u84 Z1022 84),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨Z500,(R u120 Z1223 120),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u7 Z710 7),(R u84 Z1434 84),Z2404,Z3417⟩,⟨(R u65 Z840 65),Z1646,Z2606,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R (R Z1737 u33 33) u42 42),Z2676⟩,⟨⟨(R u71 Z331 71),Z4083,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1109,(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 (R u93 Z1280 93) 121),(R u106 Z2260 106),(R (R Z3233 u64 64) u191 191)⟩,⟨Z761,Z1537,Z2468,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3972 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z940 u3 3) u20 20),(R Z1817 u107 107),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z599,Z1353,(R u101 Z2317 101),(R u120 Z3299 120)⟩,⟨Z780,(R u93 Z1580 93),(R u57 Z2499 57),Z3668⟩⟩,⟨⟨⟨Z182,Z4016,Z182,Z182⟩,(R u84 Z1004 84),Z1866,(R u120 Z2792 120)⟩,⟨⟨Z443,Z4157,Z443,Z443⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z675 u30 30) u142 142),Z1390,(R u106 Z2368 106),Z3353⟩,⟨Z803,Z1604,(R (R Z2567 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨Z293,Z4040,Z293,Z293⟩,Z1053,(R u101 Z1895 101),Z2847⟩,⟨(R Z514 u3 3),(R u120 (R u84 Z1227 84) 120),Z2183,(R u57 Z3117 57)⟩,⟨(R u7 Z720 7),(R u93 Z1482 93),Z2412,Z3430⟩,⟨Z859,Z1652,(R Z2616 u179 179),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z904 84),(R u106 Z1753 106),(R u84 Z2683 84)⟩,⟨⟨(R u7 Z337 7),Z4092,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1121,(R u101 Z1939 101),(R u120 Z2909 120)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2274 u107 107) u124 124),Z3239⟩,⟨Z768,(R Z1552 u126 126),Z2477,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z948 84),(R Z1840 u164 164),Z2753⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,(R u71 Z1163 71),Z2029,(R u121 Z2938 121)⟩,⟨(R u93 Z628 93),(R (R Z1363 u28 28) u155 155),(R u62 Z2332 62),Z3317⟩,⟨Z788,Z1584,(R u121 Z2523 121),Z3701⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4022,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1009 84),Z1870,Z2806⟩,⟨Z457,(R u120 Z1212 120),(R u121 (R u106 Z2100 106) 121),(R u57 Z3013 57)⟩,⟨Z682,Z1421,Z2382,Z3384⟩,⟨Z808,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2588 u122 122),Z3821⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4045,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1062,(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨Z522,(R u57 Z1244 57),(R Z2193 u171 171),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z728 u143 143),(R u93 Z1494 93),(R Z2434 u107 107),Z3469⟩,⟨Z873,Z1656,Z2641,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,(R u106 Z1758 106),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1126,Z1958,(R u57 Z2920 57)⟩,⟨Z582,Z1325,(R u37 Z2284 37),Z3257⟩,⟨Z772,Z1560,Z2483,Z3644⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,Z961,Z1845,(R u62 Z2770 62)⟩,⟨⟨(R u1 Z395 1),(R Z4140 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1171 71),Z2052,(R u121 Z2942 121)⟩,⟨(R u93 Z637 93),Z1369,Z2344,Z3322⟩,⟨Z795,Z1589,Z2537,Z3746⟩⟩,⟨⟨⟨Z284,Z4027,Z284,Z284⟩,(R u84 Z1018 84),(R u37 Z1879 37),(R Z2830 u56 56)⟩,⟨Z493,(R u84 Z1219 84),(R u106 Z2154 106),(R u121 Z3038 121)⟩,⟨Z702,Z1426,Z2389,Z3390⟩,⟨(R u1 Z821 1),Z1636,(R Z2593 u122 122),Z3854⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4068,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1076,(R u37 Z1907 37),(R u120 Z2893 120)⟩,⟨(R Z544 u107 107),(R u121 Z1265 121),(R u60 Z2229 60),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z740 71),(R u93 Z1498 93),(R (R Z2458 u64 64) u176 176),Z3501⟩,⟨Z884,(R u101 (R u65 Z1698 65) 101),Z2645,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
