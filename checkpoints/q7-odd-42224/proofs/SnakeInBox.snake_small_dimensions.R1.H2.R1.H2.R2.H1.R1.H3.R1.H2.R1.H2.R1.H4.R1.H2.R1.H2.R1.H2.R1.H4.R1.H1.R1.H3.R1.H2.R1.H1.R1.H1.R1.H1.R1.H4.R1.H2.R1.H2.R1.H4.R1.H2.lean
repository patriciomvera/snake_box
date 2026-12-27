import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2294912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353804124246) (lf 57349) (lf 57349)) (lf 2751782947) (lf 5436448837) (lf 16712081601)) (node (lf 2214731789) (lf 3288719399) (lf 52232641470535) (lf 3178813)) (node (lf 17593863946248) (lf 3422871575) (lf 123709890928845) (lf 15435874311)) (node (lf 18144022470681) (lf 105565935583390) (lf 7449960491) (lf 12080144436))) (node (node (lf 188423) (lf 22542605918217) (lf 15906480269) (lf 3293443)) (node (lf 5570207763) (lf 62125695688745) (lf 119311441764505) (lf 3260747)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 123710025195735) (lf 116558433779736)) (node (lf 123705863954589) (lf 1613893) (lf 892973) (lf 117660227125306))) (node (node (lf 79791760533807327459983364) (lf 10994520702001000833058) (lf 53331750363153) (lf 3227925)) (node (lf 46731190509573) (lf 132504104607919) (lf 9150593986187843240136) (lf 3244399)) (node (lf 88521223397525) (lf 12550750362) (lf 15101272225) (lf 117658213859356)) (node (lf 2886000675) (lf 98531217785703672605851654) (lf 7449960551) (lf 1695811))) (node (node (lf 253969) (lf 3288703013) (lf 1744981) (lf 3260709)) (node (lf 2080579607) (lf 417827) (lf 6241869909) (lf 12080701492)) (node (lf 4228128799) (lf 11658630516849915559964) (lf 1071984270166769830) (lf 131952670539816)) (node (lf 3020234789) (lf 7969930299079227113608) (lf 8892402629997261095088) (lf 14362992726)))) (node (node (node (node (lf 286739) (lf 131956831289446) (lf 286739) (lf 286739)) (lf 3154436131) (lf 6241755205) (lf 16644964544)) (node (lf 5435957257) (lf 7449468971) (lf 51682885648454) (lf 3309885)) (node (lf 119309428007063) (lf 3355754518) (lf 1008927827197329612) (lf 16643981319)) (node (lf 18143888220177) (lf 4362592305) (lf 1941613) (lf 116560312827956))) (node (node (lf 1237127) (lf 22542538801160) (lf 647239) (lf 3211529)) (node (lf 1220629) (lf 62125695672337) (lf 119311441666201) (lf 3211601)) (node (lf 120407194837147) (lf 1116994424494424216) (lf 1843297) (lf 131951596797976)) (node (lf 123705863938201) (lf 46734143692805) (lf 131957302051020) (lf 136351925076026))) (node (node (lf 110512261243017) (lf 96218878664867) (lf 132506252353741) (lf 3277079)) (node (lf 83418980732527781374738436) (lf 106114751766673) (lf 6376104027) (lf 3252619)) (node (lf 121506572230805) (lf 483381) (lf 1925283) (lf 136349911810076)) (node (lf 11208532131) (lf 1035941177416278150) (lf 132507192058031) (lf 15435874371))) (node (node (lf 9961593105864873607174) (lf 3984712917445207425036) (lf 51132995510293) (lf 3227943)) (node (lf 5838725143) (lf 1482805) (lf 6510321749) (lf 12886007872)) (node (lf 6375596055) (lf 532543) (lf 136904835915977) (lf 105564659515436)) (node (lf 3557138469) (lf 8560262142083443753096) (lf 16712016089) (lf 15436734566)))) (node (node (node (lf 1409359877) (lf 96218610196643) (lf 14027432133) (lf 3162371)) (node (lf 2951695242168969035784) (lf 12819243183) (lf 122060287959238) (lf 3195205)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 6510338139) (lf 94568200896536)) (node (lf 35736342700049) (lf 12953575609) (lf 7315742765) (lf 131953475846196))) (node (node (lf 22541666164741) (lf 6789194545579406164104) (lf 1695943) (lf 3162383)) (node (lf 46731190509587) (lf 62126769446929) (lf 123709622493337) (lf 3277139)) (node (lf 1286173) (lf 4228341803) (lf 53332555735073) (lf 98966515908636)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 131957301805228) (lf 13893107776))) (node (node (lf 1155085) (lf 129205167038635) (lf 8855446076609906966672) (lf 3277083)) (node (lf 117110136316053) (lf 132504104607913) (lf 14967087323) (lf 10201653272)) (node (lf 720662262378037388) (lf 4362510365) (lf 7248314404) (lf 105564391079976)) (node (lf 1400995) (lf 40136939708425) (lf 62129856946257) (lf 13893173320))) (node (node (lf 1695889) (lf 130303739125901) (lf 50583239688212) (lf 3244331)) (node (lf 117658348609670) (lf 101716973625493) (lf 6510321693) (lf 1105999)) (node (lf 12819112095) (lf 516155) (lf 136905372803241) (lf 116559775957036)) (node (lf 95119098552483) (lf 1695949) (lf 893021) (lf 117661971955796)))) (node (node (node (lf 4630683653) (lf 783718705347707014) (lf 15906480325) (lf 3227907)) (node (lf 11879587985) (lf 8781505959783715651750) (lf 122060220711062) (lf 3342663)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 6376087639) (lf 10201096216)) (node (lf 87045020344130017658339344) (lf 869299194036617376) (lf 7584194605) (lf 109963645616186))) (node (node (lf 40133852274697) (lf 8560118009301034123400) (lf 53331750395977) (lf 3293455)) (node (lf 46731190542357) (lf 97318524526761) (lf 136904298930377) (lf 3244383)) (node (lf 2214830101) (lf 104466155389082) (lf 53332488618016) (lf 109961632350236)) (node (lf 1335331) (lf 14228750533) (lf 62129856929839) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 1053937981860438178) (lf 6107619411) (lf 3277089)) (node (lf 1237015) (lf 434227) (lf 1810525) (lf 11275395112)) (node (lf 990879889489035404) (lf 532509) (lf 61029808136231) (lf 116559507521576)) (node (lf 2751766563) (lf 43985364631560) (lf 62129789599792) (lf 136352864600136))) (node (node (lf 1695903) (lf 1062946280693907596) (lf 120960776315028) (lf 3178801)) (node (lf 18143619768329) (lf 101167217803412) (lf 105180088500219139439820828) (lf 14362001415)) (node (lf 14966579351) (lf 516127) (lf 1117024664621220008) (lf 131952938975276)) (node (lf 94569275629730) (lf 1925327) (lf 901182) (lf 136353669906516))))) (node (node (node (node (node (lf 286725) (lf 126458870415456) (lf 286725) (lf 286725)) (lf 56627600613411) (lf 6241787981) (lf 16711950529)) (node (lf 5435957261) (lf 4228259887) (lf 52232641470487) (lf 3195197)) (node (lf 17593863929864) (lf 4228177943) (lf 123709890928797) (lf 15436144742)) (node (lf 35736342749209) (lf 105565935485086) (lf 60480388161578) (lf 109963242962996))) (node (node (lf 319495) (lf 26940786647049) (lf 8707854109071898083468) (lf 3326211)) (node (lf 1812127763) (lf 35737416605737) (lf 123709622509769) (lf 3293515)) (node (lf 10404369013426501156891) (lf 864792845361676440) (lf 122610245099679) (lf 117657945423896)) (node (lf 106113677910169) (lf 46734412161093) (lf 7315497005) (lf 123157785346106))) (node (node (lf 79791760605864921497911300) (lf 10994736874783114616866) (lf 62128917192721) (lf 3277077)) (node (lf 46732801187861) (lf 106114751766697) (lf 9150593986187843141784) (lf 3285391)) (node (lf 88521223397517) (lf 4362559541) (lf 8302034753247350751392) (lf 123155772080156)) (node (lf 3422871587) (lf 98531217821735768159698950) (lf 7449960495) (lf 14227767363))) (node (node (lf 385041) (lf 7315267629) (lf 51132995625029) (lf 3309861)) (node (lf 47830836387863) (lf 417811) (lf 51133398294557) (lf 12482723847)) (node (lf 6375612447) (lf 1564735) (lf 136905372803303) (lf 136350717116456)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 679987) (lf 15033172047)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354877866086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912532515) (lf 7315497029) (lf 16644833472)) (node (lf 3288604689) (lf 4228243495) (lf 51682885648406) (lf 3326269)) (node (lf 119307280490633) (lf 4161060886) (lf 1008927827197264028) (lf 16644104312)) (node (lf 35736342732825) (lf 4362592289) (lf 7584194667) (lf 117659824472116))) (node (node (lf 1368199) (lf 26391030841352) (lf 778319) (lf 3227913)) (node (lf 15944596496403) (lf 35737416572945) (lf 136903762043033) (lf 3244369)) (node (lf 120409073885339) (lf 1116998273120665752) (lf 53332690051153) (lf 136349643374616)) (node (lf 106113677893777) (lf 4899512325) (lf 131957302050988) (lf 12885450816))) (node (node (lf 756688309946753158) (lf 102816082665643) (lf 132506252353737) (lf 3326231)) (node (lf 83418980840616371454885892) (lf 132504104607917) (lf 6241869907) (lf 3187075)) (node (lf 121506572230797) (lf 483373) (lf 7315431461) (lf 94569274638376)) (node (lf 11476967587) (lf 1035945575865442438) (lf 1080995317913600174) (lf 16107044931))) (node (node (lf 1187975) (lf 97318390292621) (lf 50583239802948) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 3557187621) (lf 53332555767837) (lf 1105987)) (node (lf 6375858207) (lf 4362592303) (lf 136904835915945) (lf 11543273516)) (node (lf 3020201989) (lf 876621) (lf 16712016057) (lf 16107044943)))) (node (node (node (lf 2483101701) (lf 127004935774371) (lf 15906513101) (lf 3187075)) (node (lf 9731940489) (lf 11745452199) (lf 999917878962077846) (lf 3227973)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 6510338135) (lf 98966247473176)) (node (lf 53328528744465) (lf 12953575585) (lf 7315742765) (lf 136351522422836))) (node (node (lf 40133852209157) (lf 8560118009301034123428) (lf 1827023) (lf 3211535)) (node (lf 46732801122323) (lf 91880723694654925561987088) (lf 136903762026697) (lf 3342675)) (node (lf 18143888236565) (lf 4228341787) (lf 53332622934096) (lf 102265050841116)) (node (lf 123708011454617) (lf 117111747322053) (lf 1957999) (lf 116561118134336))) (node (node (lf 9887797121270329483268) (lf 102816082649251) (lf 5839167571) (lf 3326235)) (node (lf 117110136348821) (lf 132503030800529) (lf 14832853147) (lf 10469212167)) (node (lf 990879889489084564) (lf 532533) (lf 557092) (lf 11274838056)) (node (lf 1351717) (lf 44535120437257) (lf 62129856946225) (lf 116561655005256))) (node (node (lf 1302663) (lf 130303739076749) (lf 121510599237781) (lf 3260715)) (node (lf 1253401) (lf 101167217803412) (lf 6241820749) (lf 1695879)) (node (lf 10671579287) (lf 4228341807) (lf 132506789159081) (lf 117659287601196)) (node (lf 99517145063587) (lf 1794253) (lf 884828) (lf 123159530176596)))) (node (node (node (lf 4630814725) (lf 1035923583015338118) (lf 13758931085) (lf 3252619)) (node (lf 7674638256168252833928) (lf 1450033) (lf 123709622509781) (lf 3162443)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 6376087583) (lf 109961363914776)) (node (lf 87046200935750735069642768) (lf 565315) (lf 7584194637) (lf 12482895930))) (node (node (lf 40134926016521) (lf 8560118009301034107016) (lf 62128917192781) (lf 3326223)) (node (lf 29138736029701) (lf 106114751783085) (lf 123709622395033) (lf 3277151)) (node (lf 6241394717) (lf 12752216234) (lf 15101321425) (lf 10469629980)) (node (lf 2617548835) (lf 1630279) (lf 7584211047) (lf 131954281152576))) (node (node (lf 112160656195725) (lf 1053944579064422562) (lf 5839151123) (lf 3293473)) (node (lf 17044108140563) (lf 3557187619) (lf 53332555817045) (lf 11543085063)) (node (lf 1302559) (lf 434221) (lf 7382818886) (lf 117659019165736)) (node (lf 3020202019) (lf 43985364615176) (lf 62129655382064) (lf 14227767375))) (node (node (lf 1695919) (lf 1062944631225090188) (lf 118761551593620) (lf 3211569)) (node (lf 18143619751945) (lf 12148048020) (lf 123709890978005) (lf 14362402902)) (node (lf 14966841503) (lf 106115691405487) (lf 1925227) (lf 136350985551916)) (node (lf 98967322140834) (lf 1925339) (lf 770110) (lf 123159664394326))))) (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (lf 3154452519) (lf 7315529805) (lf 16175079617)) (node (lf 2214731785) (lf 7449485359) (lf 47834326425623) (lf 3244349)) (node (lf 101715094462613) (lf 4161159206) (lf 123709890863261) (lf 16107044871)) (node (lf 53328528793625) (lf 105015844126878) (lf 1941739) (lf 12080242740))) (node (node (lf 581639) (lf 216195324652584968) (lf 1695823) (lf 3350935)) (node (lf 5570224147) (lf 26941055115281) (lf 123709622509721) (lf 3342667)) (node (lf 10404369013426501148690) (lf 1116998273120764072) (lf 1008928926708908190) (lf 123155503644696)) (node (lf 123708011454623) (lf 5167980613) (lf 132507057873069) (lf 126456320278586))) (node (node (lf 92919001391241) (lf 10994736881380318609451) (lf 101553310987325458780586000) (lf 3211543)) (node (lf 46732801122309) (lf 97318390276241) (lf 9150593986187708924056) (lf 3309935)) (node (lf 121506840682651) (lf 4362559517) (lf 1925351) (lf 126454307012636)) (node (lf 3422904355) (lf 127008023060679) (lf 7449927727) (lf 14362001475))) (node (node (lf 385031) (lf 3020201997) (lf 51132995624981) (lf 3326245)) (node (lf 5838675991) (lf 3959840803) (lf 6241869853) (lf 12483354682)) (node (lf 6375596059) (lf 4362592303) (lf 132506789404873) (lf 98967589650476)) (node (lf 3557105701) (lf 8560262138234951729288) (lf 671794) (lf 15034081376)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 6912598055) (lf 7315628109) (lf 16107962560)) (node (lf 5436088337) (lf 7449468967) (lf 47834259308566) (lf 3350935)) (node (lf 119309428007061) (lf 34088216215574) (lf 1826911) (lf 85772107743256)) (node (lf 53328528777241) (lf 4362477601) (lf 7584194667) (lf 123157382692916))) (node (node (lf 1630343) (lf 26391030824968) (lf 909391) (lf 3326217)) (node (lf 29138736029715) (lf 62126769446953) (lf 123709622493385) (lf 3342673)) (node (lf 119857371906203) (lf 1531963) (lf 53332690051105) (lf 92369446043676)) (node (lf 123705863938193) (lf 5704884293) (lf 1080994218401956012) (lf 109964048269376))) (node (node (lf 900803498022609030) (lf 102815948431523) (lf 132506252353681) (lf 3195163)) (node (lf 99516339658901) (lf 132503030833297) (lf 6376087579) (lf 3219847)) (node (lf 88521223348365) (lf 483357) (lf 884804) (lf 98967321215016)) (node (lf 1351843) (lf 1646665) (lf 1076488969238724782) (lf 16643981379))) (node (node (lf 1302673) (lf 130304007577771) (lf 50583239802900) (lf 3326247)) (node (lf 118208171548823) (lf 3557072917) (lf 6510321741) (lf 13422878792)) (node (lf 3468267126628559306774) (lf 4228341807) (lf 128108608430249) (lf 109962706092076)) (node (lf 3557072901) (lf 876635) (lf 16711884985) (lf 16107823216)))) (node (node (node (lf 4630585349) (lf 127005338443943) (lf 14027432077) (lf 3195139)) (node (lf 10805715085) (lf 12819226795) (lf 122060287959190) (lf 3211591)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 53332690001951) (lf 102264782405656)) (node (lf 53330676293657) (lf 12953526449) (lf 925805) (lf 105565599039546))) (node (node (lf 40134925950981) (lf 8560081976655523119240) (lf 1958095) (lf 3244303)) (node (lf 15944596496389) (lf 91882494582086001678942224) (lf 119311307448473) (lf 3277149)) (node (lf 2214830107) (lf 279255615845777434) (lf 53332622934048) (lf 105563585773596)) (node (lf 123708011454609) (lf 13691846853) (lf 62129856929895) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 129205167055019) (lf 6107603027) (lf 3178785)) (node (lf 116558702772373) (lf 132504104607889) (lf 14967070875) (lf 10470088732)) (node (lf 990879889489084556) (lf 4362444829) (lf 7248314404) (lf 109962437656616)) (node (lf 24741763391523) (lf 43985364631620) (lf 62129789829200) (lf 123158724870216))) (node (node (lf 1433735) (lf 792728653582860428) (lf 120960776315076) (lf 3309867)) (node (lf 18143619768341) (lf 12349513892) (lf 6241820701) (lf 14227767303)) (node (lf 12819095707) (lf 4228341791) (lf 136904835670185) (lf 123156845821996)) (node (lf 99517413499043) (lf 1925325) (lf 7449862207) (lf 126458065109076)))) (node (node (node (lf 1105927) (lf 1384489) (lf 15906611405) (lf 3260675)) (node (lf 1543675923) (lf 26941189365801) (lf 119311441764553) (lf 3195211)) (node (lf 1269787) (lf 136902151184553) (lf 6376054815) (lf 10201194520)) (node (lf 87046201075363972919820304) (lf 581699) (lf 7584194605) (lf 13893058618))) (node (node (lf 40134926082057) (lf 1400875) (lf 53331750395921) (lf 3178773)) (node (lf 46730922074117) (lf 132503030849709) (lf 136904298930329) (lf 3318163)) (node (lf 6241361941) (lf 12752216218) (lf 15101305049) (lf 13892812828)) (node (lf 2885984291) (lf 56630687899719) (lf 62129856897071) (lf 136352327729216))) (node (node (lf 112161729937549) (lf 1417261) (lf 6107586579) (lf 3326241)) (node (lf 1677910035) (lf 3557187603) (lf 6510321755) (lf 11543830572)) (node (lf 2214846491) (lf 434205) (lf 7382818854) (lf 123156577386536)) (node (lf 3557072931) (lf 128107132035269) (lf 16175177961) (lf 14228774996))) (node (node (lf 927837191354318982) (lf 1062946280693858444) (lf 120960574849172) (lf 3309873)) (node (lf 17593863946260) (lf 4228276263) (lf 123709890977949) (lf 15033171975)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 7449976939) (lf 102266661453876)) (node (lf 1368103) (lf 128657491869900) (lf 7382745150) (lf 126458199326806))))) (node (node (node (node (node (lf 286727) (lf 136354475212896) (lf 286727) (lf 286727)) (lf 6912548903) (lf 5436448781) (lf 16644964576)) (node (lf 3288473609) (lf 4228243499) (lf 52232641372183) (lf 3277117)) (node (lf 119307280507017) (lf 4161159190) (lf 121510330736797) (lf 16107233392)) (node (lf 53330676293663) (lf 1581121) (lf 15906726059) (lf 13893009460))) (node (node (lf 1122439) (lf 26391030841380) (lf 663631) (lf 3178761)) (node (lf 3025491222364862709779) (lf 62125695672361) (lf 136903762043081) (lf 3178833)) (node (lf 102815008792731) (lf 1116998273120764056) (lf 1004422578034032798) (lf 126454038577176)) (node (lf 106113677893785) (lf 5704851525) (lf 132507057627309) (lf 131953878499386))) (node (node (lf 110512261177481) (lf 10994736881380318601250) (lf 101553901283135817486237712) (lf 3227927)) (node (lf 83417800140907063963435012) (lf 132503030833321) (lf 1794139) (lf 3342703)) (node (lf 86322065875085) (lf 532539) (lf 1892515) (lf 131951865233436)) (node (lf 225203073663139875) (lf 963883583378350214) (lf 110620845065368920025317422) (lf 15033172035))) (node (node (lf 385055) (lf 7315234853) (lf 46734814781461) (lf 3211559)) (node (lf 5838659603) (lf 3959840787) (lf 53332555767885) (lf 12885426183)) (node (lf 4228112407) (lf 4362592287) (lf 132506789404841) (lf 102266124582956)) (node (lf 2751766533) (lf 8560262142083443769480) (lf 2039929) (lf 15435874383)))) (node (node (node (lf 1327238) (lf 88859811084653856798556166) (lf 3984911095072614285324) (lf 136355549806784)) (node (lf 5436219409) (lf 7449600047) (lf 51682885550102) (lf 3178821)) (node (lf 119309428072601) (lf 106115288703145) (lf 53332690034775) (lf 92369177608216)) (node (lf 53328528777233) (lf 35738289045536) (lf 893035) (lf 126455917625396))) (node (node (lf 1122313) (lf 101716168335497) (lf 1712335) (lf 3195149)) (node (lf 46730922074131) (lf 62125695639569) (lf 136904298930389) (lf 3227987)) (node (lf 119859250970779) (lf 4228341811) (lf 53332689952801) (lf 94568469331996)) (node (lf 123708011454621) (lf 5704818693) (lf 130307833036972) (lf 12885549120))) (node (node (lf 900812294115631238) (lf 129204227498147) (lf 8855378520966094717072) (lf 3244315)) (node (lf 117108525703317) (lf 106114751733905) (lf 423388948615282714) (lf 10200743943)) (node (lf 121506572181645) (lf 4362510381) (lf 884772) (lf 102265856147496)) (node (lf 11476983971) (lf 44535120453701) (lf 1974385) (lf 13422420040))) (node (node (lf 1433745) (lf 95119232770189) (lf 46734747664404) (lf 3195179)) (node (lf 86871620378758) (lf 29140413874196) (lf 53332555702301) (lf 1695751)) (node (lf 10805829787) (lf 4228341791) (lf 136905372803273) (lf 13892943916)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 136904768684216) (lf 16644694136)))) (node (node (node (lf 2483200005) (lf 127005338427555) (lf 14832738501) (lf 3219847)) (node (lf 10805715081) (lf 12819226791) (lf 118761685827734) (lf 3227975)) (node (lf 7969822186296669536392) (lf 136901614280873) (lf 6510338079) (lf 105563317338136)) (node (lf 53330676293649) (lf 12953526433) (lf 7584194637) (lf 12482797626))) (node (node (lf 22541666230281) (lf 8560118005452542083208) (lf 1712209) (lf 3260687)) (node (lf 29139004497941) (lf 91882494649641645491191824) (lf 136903762026649) (lf 3211615)) (node (lf 1946378261) (lf 105015911211163) (lf 53332622835744) (lf 10469531676)) (node (lf 8265006124671624773776) (lf 14228717765) (lf 7584211051) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 129205167022243) (lf 5704933395) (lf 3211553)) (node (lf 116560313385109) (lf 8855301943827497287824) (lf 122060556427418) (lf 11274616839)) (node (lf 990878240020267148) (lf 532525) (lf 1892455) (lf 13892911144)) (node (lf 29139809902627) (lf 40136872591368) (lf 62129789829168) (lf 131954818023496))) (node (node (lf 1433759) (lf 1062946280693907620) (lf 990910679573102740) (lf 3326251)) (node (lf 13745439023113) (lf 12349513876) (lf 6241755165) (lf 14228185172)) (node (lf 14966579355) (lf 516143) (lf 1117020816129196200) (lf 126455380754476)) (node (lf 99517413531813) (lf 1794255) (lf 901214) (lf 131955623329876)))) (node (node (node (lf 73735) (lf 26940786663461) (lf 14832738445) (lf 3285391)) (node (lf 3422724115) (lf 35737416622121) (lf 136903762043093) (lf 3244363)) (node (lf 10404224882845128286226) (lf 136902151184537) (lf 105784551419033653416149022) (lf 13892780056)) (node (lf 106113677910173) (lf 680003) (lf 893005) (lf 116560715481146))) (node (node (lf 79790579942186610048679940) (lf 32438747488291) (lf 62128917192777) (lf 3195157)) (node (lf 46732801155093) (lf 132503030849705) (lf 136903761928345) (lf 3211631)) (node (lf 3394345040695296950284) (lf 104466155389082) (lf 15101304993) (lf 116558702215196)) (node (lf 3422855203) (lf 98530627489893313900199942) (lf 7584210991) (lf 13422362691))) (node (node (lf 139271) (lf 3020251173) (lf 102157552558725185994768402) (lf 3227941)) (node (lf 47830433718291) (lf 483379) (lf 53332555816989) (lf 12080021511)) (node (lf 2214846487) (lf 368669) (lf 6912786470) (lf 126455112319016)) (node (lf 24741763391493) (lf 8560262142083443769540) (lf 16175145137) (lf 14362001487))) (node (node (lf 1187857) (lf 1433647) (lf 1761367) (lf 3326257)) (node (lf 13745371906056) (lf 4228276247) (lf 121510733455517) (lf 15033491552)) (node (lf 1318945) (lf 105565935583406) (lf 7315742763) (lf 105565196386356)) (node (lf 25841275035683) (lf 1679437) (lf 16712081633) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p2294912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcea15ec2cd057a01f24f7c9d70dd2230a4cac271067505c60b8817502aa09ac1a0461b8242002c30d864e87030e041b182d9060e17ec06c89948703179c305437f870201dc1bf49958a1a26524f6c3ef0b8e1a7436686be93c712ec2258542932b278c4ca49eb815226ca4f4c155066e09d24f3c3f504b127962868490883f107420f827893c7129424a497b8f3a25ea4f0c4250dde1f043f6871f0eae02fc4e549df8092046a4eec3490f45272e2f9859b0b1a272a4edc3490f4d276605f894893af0d243ca49d58016188c34686a507de274e22a85e493a304b419e49cf84ea16244e6c1d30a9d272e4a4846d03c6075c22b84551055272628e851910b9205640a8068938f266423546558caa01a24e2c533079e12224e1c0690332195631886cb0ca921164228276938326d43bc406f80de01b41c249bf86ba0d2439949bd936a1d1a4ddc3490f3926e64da87a6936f03640178112936b16542f946378d8618da243c4870abd26ce0e988a2936302a44a649af85b224024d6c7a30a261e824d5c3630bf5212e4258732935300a401386d511ba1b424d3c251067526961ae873493470d8c19d49a189b2267616c899d1146267e238854b0be52676176899b8bca26662338552932f16244214995906e1ed24c9c1fd0465264621a84310ac1263e381800e931b1344248498b84ae0d024c4c02b005a15824c3c0c3126126161a4874e930707a42a7498188a612324bfc43f0bb525f6014802d093125ee372807c92f30364286849492ef0e9c2a9497583e2093413a497388b2143c24446118d96184400546938d921a4a4b8c2810bad25be07280fe92db012411c496b81ba03fa315c6c90c5525a6176854e92cf03942454965861e0bca4b1c6a507dd25860f2822c92bf0b64184495d893a11e24adc44107b12566054810292af17743034955817e040a4a9c10305de00bc0e9823092a313a4236494f81c20374419494d83ca228a4a5c3a70a99252617789478bc611b24a2c50d0931250e101855e928303941834339824e0ce249fc3bd0abd24f616482bb00f92096159882500d124ee0c68538927318cc0344937877a156a49ac0d305ed24ce0bb812e8c2f040c07e80370c2d24c6229846c925f02a4236492d861e0bd2495c0b9122124a621f8538924f1a7c1f7492588a611aa491c52d01f924861d38554923f07f4113491d805e08b248dc0c3123313ac48949178b32153a48ac3a7111d244e1d3847092230634487c03d0205243614d83988d6b077c11646a18d6a187e1f7861f0d41242e0fe855e9213016413e461785be0374070800b0c2a185c319806906db08141b68304920f081c2af4905807a03fa481c43f07b12406103830491ff0084011830891fb081c11348fb840e08a247cc4d30259184e0468227045a0a2c03486310c261954353819b007a111247bc00b01921844365863c857f0afc03e48f58daa23ce2a3800e85ab0b54160807c91e30f14248469b8c261a6c1f748ef8bca118c2a648ed8d9a1852475c5bb102123a60438085071d239e2be854c91cb05dc26a852491c7114c24548e187ae02241ea48cb8586232a46fc371060d237625d88c691b70d6439648d9902e0cea46bc24d0675229e18788a691ab16ec2ea48d3878a1262468c69d07dd21d63748874919f0d5c3ba48cd862a0bda465c1f1046123261268340918f06a408946258c4a1a921bec37b06f9231628985fa9187211419d48c182de22ce19e834102e222ca45fc2b900f922f606682f691771bdc43a481b8aea206a0e4c239039208ea45cc24d04ed22de2a483fc916b0d8c19e48b3852a01f2458c1f505f522be0fa82f4915b07dc163823a9157135c1fe48a987720f82208c3c5092d0f961f28410914f0b0c0fb823a914b12cc2f743e587ce0f941d9845091470b6417748a1836612f408c489f84ea09dc210805a86fb0df403e489d852205c403e489b885e10c41f3489983e60bd243ac81d10e9225e25f88958aea17ba449c4bf0bdd10461f383e508220ee2448c1b30225223e229846e8c9b1b34326488d8e0e003a445c6e910392226385800e910f136423c4885858607dc1878230910707dc17c488191020b0c16387ba91031da4168877890ff1b84007487d8dba003a43dc1f1001d21e627584708cdf1b34337487786360b0c1184875862a0bd2439c31506361dfa438c44b07cd21be37b87dd00f921b6374800e90d71b9400746738d8619ca434c311062a1d42433c1770259219620b83b490c7003c430c1cd05e9217e1b885fa8b7b16f42da885d80d20fbc31986cd0d39216e281847890b312dc2f7485781a20bda42ac4b108f1214e0e8800e90a305cc077484f8256135a426c5130a69212e28284fd07f9212603480430c621b2c313484781a60bea422c24d001d210e26c85f29083015413e483f8d3218ee03486250c7520f627885348437073c10d483b81520bda41cc5a10a9d20de22985e4906b07842a74833801601a430a86cd0c6520c6005861b8c361862417c49901b20c1a416c0a905f520ae00583ef0c3220a6364869e904f002c3128622856b01a415a88258c621b2c33c482383ee0bd2410c33704f1207e0d681a100f920760f9800e90370c5c2f748198f321e7c1d3846a902f072c00748158c66204e30b86150402002a408c2070ab9203e24585e3060d) (q (ReplayFast.packedGroup 6 0x21ee368800e8def1bdc00748518df6003a36ac6d5001d1b3636c800e8d971bb400746c98de60ff2361c6f1001d1af600e800e8d6700b400746b18dd6003a10dc02b04350f2e21883ca878f10c41e343c988620f22346c6f3001d0f0e21483c2878310a41e043bf88520efa1e1c39d07850f061ce83c0877f0e741df468b8d1a1a2a33fc68d0cfd19de34686768cdb1a3433646658d1a199232ec68d0cb9194e34686528c971a34325462d8d1a18b21f7c6bd07dd01a635e806880171af4005465b8d7a196a30ec6c30c391986361866088bf1b2422f46698d9219a232fc6c90cbd191e36486468c831b2432046978d921a5a357c6cd11a11a8e366887a8d231b3434846838d9a1a0a31fc6cd0c7d18be366862e8c631b2c318445f8d5e117a31cc6b308bd18d6358845e87df1a8c1f740698c7201a2318c63100d1188631a806880171884005461d8c3a002a309c4270c25212e010894e909310b44f6484580f22302414c01f109120863ce884a8d4b129c208469f85be237a34ec31f1141083e011820e88bf0e7c22f4447884e111a2e3c42d0b8d147e215851e87630e6c1d84043803e010a020c01f008100fe00f803e878700941e143c1804a0f021dfc025077d1116213844481d70084075404f804e013a025c02700950136013804c88a310bc22840f1805203c2077c02901dd086e149821a843300ac10c4525886614922e5c4350b95149e21985268b9b10d42e64149829223e2319c43311c91856014885082df0d243cb879b139617c434e85d68217042c4df810b02de09ce1ae873c82df0d74085816f04e61c3430a89530e8d188e16c88ee8c33114c4b34615817e228c1ae899f09d218143a14273821605bc4d0832d04ba0d7436987370e760b6434f8747130a1cb413980c501660e142f982ed0b36163442286190bc90e1616c817084e70b641c2835d0e761cdc369882111461d0c4e581d703c60b6439d87370da6138427985f110520ddc14a843704e6002c34e85f70bae143410f854306121294073874084e7188c30a868d0d9a1a94319827300d216dc15785d690530b642fc869d8b6e1a744148272930b0b6418d839906c60df41828307008a07f406c823113d6044234fc35d0d3d18de31b806891db03ac00588ed0c8922762fd85f9060a0c1c48085130afa081407585c70c961a343634815840a205234fc605132a1d0a30cc45507de1a7c35286c90d1a186433b800b0402071c1438244908b0c1410089d4904313a44e5427389c209ca34ec61905de078c0eb800b064f115c2f2410b821605bc2f382e9064e109437787c10e3e0b6405f83490f3a228c41087e50c0a0e14422832913c20e641b18941060a0c1c2fd85f901ba1a72422c32705b2042c38f816f017e1f0421283490f3a228c41087e5070a18143f6821d113a0d8c461482183a622ac2c48844864f0c9c410816f0c0a276c4a9c59512430b6447785f29197085414c489d817e0b6447f8305060e17e42fd89410376037414685bb041e1a7433384710d9a006c43dc61500150c9e085816f13420c9a410c10b02de268419383490e2a1e8c05f838189d21194238854b11550c9e2f3846105d20c9c1cc832908c20ba443d8380864f0c9c1be417b8152054a085c9a102160b64217843302f6150c25288370fc109ce27983ee82f726543f2410b82de042c1cc831b04e618144618349130a07940bd88a28c4b07943a7438586f20c1c0b485fa852f022411642958baa176c2db82af10b909ce139899513b9093e127827684e7230c085c16f13420d24410810b06c603cc3cb86e30e9e0b641828307135608040b481e511460314059800b0c2a1b34322883701d5042e44e8821063626544ee860504e6042c054815302ea0e1414a827703a60d240bdc7a70b2a17cc23485548217208444e831b132a2774302827312a601641b1829700fa05ec0ba81530216113c00781fd11950a5e14a89b304ed09ce4a980590b1209cc31280a902a605d41c28297046201241a4879905da2482312c3630c4a01f40bd817502a6042c11881fd089f0b64182410b8092042c22785428c4b08741b1827f06921e5c371879b0f4e0b6445183050bf217cc0dd85b70b761384279820f07de1894336495382aa254c0ba812f07e60fec2d4499589d226724a9c15504f205d414a8384913b01bc410c37d00aa0554410858900aa27344f4446589d2252204cc09911390e06422899512a50c9e02a895282e311942f2416f934a179c1748381064e275c38b89a108c205c44f789f113e605fc3d886e913e202fc4aa80fd1146074c4fa87bb02de09ec125881f0f6e09b627489b482df026437487b104da0cfc0b7807d057207943a849f580260b643d787ab0dce0b1c3a8803703ae08844a78377060927ce174895293df1c5c05f86e90f62268423082e91146074c4228589132a09d44a9824b103e1edc455c4e90be505c637487b11342118417488ab052205c403e80550132254e06b815891570d8c38b88ab02fe02fc16c830512aa228c0fe822112a61d42455c71706c602fc16c87b10f5e1eac37389a112820c1418388a301c203740e989e900b217e42fd850d115613a434e48ab8be6162413b833704a222aa34ec28d03761384279851f0d721adc36486cd0c3219a434e800b07de078c2e0820e87030e044f749f184d6) (ReplayFast.packedGroup 6 0x19f434782b7154a153456586a307620b9c48280a50bc926761a387b28aff15fc4ce467f94a2209a2bfca8306960d342f88ab114d619fc2bf47eb86e20cd22bfc0bd015e02a456f859f0fd6181437e87e30e86054c528811d001619d416f89ef06e2018c2bf47eb8fd6275233fca83069a17c45588a6b017a02bc571867e95fb01a457dc67d056d19fe2f88adf06960e1c2cf8a510666258c33f8827003e008c02f8065056e08aa199c51114be0ccc2fd49d595be1c1416f8a5113a929ae56f8a3908da11c42f1845508ae102c5358ae31442258c32983af14a6209c42e812106e608fc19a4ab18b1e2a0a535c387147229bc55886050fd629aa558ca6f14720e1c3f18a6b94d6249a4cec3470dce1eac3d785e7069a1cd454185f10b1e167c57c87b715f602a405780bd14a2054c413811d12c6115423584cf074e143428c87ad1562267257dc46d08e2115422b83af12c619744138037158e022c0814af98bce2bde294860a95eb11542354a8395ea17ca535c65d006e040c0458ac715962984418465d8d5e1adc4b1865d14d62b640ce837301fa040c2fd80310a3e114c06f8a8295eb15342318a9495e70dcc350c5c30bf105761a3815d06961a843b880a915d92bc614d85d695df0614070810095db22c437b4aeb807a0f5a53ec2a114f925ae2db85f88d430d342ca896b154a2baa27cc6a109f12bae52787db0dea29ac5758ae714b525ae2ca87db0f861bd45108aa50be613b426e896b15d60614298885d0542176a575c10300622baa4b5caa514421f6c3e186f51482079c57581850a6217542ed8a99044625aa575c7db0f861bd430b4ae989e6166e2cd85f295cf0abc572c08d0bb52b8e213842b0a652b8607b822895bf0e7c1cd846a95bb176c50f844482bb036c1a685950be613a427084f315b616e45528a3914de057206dc5950be613a427084f301b62b6e213842d0ba9036e06d85b988d2153206dcaa5151a29bc06d415d82ba0a841578a5b02be2b6c07f415d9596176c2eb808d0b72057c0ae8905088a1aac41882e708ae029a2dcc19d14b6195c2dc86ae81b7243c07e8103006200dc06d8adb8446153a06dc5db0bae111435586a90d4e20c435780db0b7218c256cca3914de217256bc5b7158116d62da855a95ab2b4c41886b580621ad2569c1d50402089a568c30513d20c1a567c697159b0efc2af4acb80622b260f3822c958f08b40dd822a8aff0cd4121857f0bca119c2a64ac593ee08b2561ca9d13dd2b061b885f8884701642114abf8b72175a1b7c0e105be0dbc1834abd86ea1a7a55dc0af01b603f255cc50d0bf52ade0548a2094eb24e453a8834956b00dc0c4810295671fb41fe4ab189461ed2557c03704592ab615382ad0ed12aae554884b1272145c0c2816c95530de41bb8938954f07942a74aa583b2153a551c1851543059c07e4a9f837221aa544c037151128b62ed8a2d088624e254ec227002608aa54dc1b910f52a663518831127216e44934a97845a03ec1c74a9585be1792549c58106692a4601e8228951f136c29a42e594ae0b942af8a10951b008400f81009517074c17d4a898322040a543c427085a1762542c403080211c2541c963104e2a0617285e494ff102c2384a7d840a08aa53dc031003608b253cc43b09ce14ca53bc6a30ccd29d62c886ae94e7295c1b88901142129c6531851e94df0e7c1cd846e94db1adc28f4a6b94ba0dd407e4a69837221fa533c2ab03220e3a532c18302d203f2531c455099211b2530c2e7064d297e22a84db0a22133a52cc4cd14b10dd60b4837494bb05840b185fa94b719540ce4a598146186a52bc42d085617da52ac39f0bc929461728a5094a7145c1ba4a5183b2266a516c5db0bae10ec5164a4f86e629362df85f8949729042aa83ad0d5d29263ab83fc948f165c4934a4586c60e62521c5bb0bed29062c5854e947f115426d846c947b16dc2c585d686eb0dd42fd407780ee01b416b404b80aa012a51dc7b107f928e6010801f01fd1a6e223869b0d4d28de0ca818b0e8528d605c84eb08d928ce1d08552946316642aa4a2f888210e45114a2d8b6e1aba515c5bb0bf128a63108a278d2e0f02512c1e512ed288e288851710b9288601b81930205287e01e822c943b040c07e80371095286e01882289433115c06e80a6942f115c2364a15806e27ba502c0311409284e102830482f704740bd4a118bf20cd4144858100d21b142e34a0f8c2a1252506c8af1119282e45786fe941322bc37b4a0781b21a7a502c0bd0205280e21d885c940316044ffc00b0cea090a4fec195071d27ee0e982f493f306541b4838e8d4b250418386a50f4127de0e9882c93df0dc416f89ef0d3d27d6457886a93e722bc36a49f1915e22224f7c9e9060927b601e890293d308144f4496788a6144c4b3464f8c9e04824f4c201109527862cc883493af0a9c2ed49cb84020754114483f885220fc1e149b38b12153a352c0d90d4926960f0822c82e705cc07846c38d621b0c419499f85860c6c1cc499d8a86112c30442db85b60b744184995883611f215dc2bb05920ce24c2c5110a26187c4a9c6350bc9253e2ca876086730df419c807c91df046c08884a101e123960f2872c91bf0b6418348d184960934346807c918320c42cf8926914309e42d283fc8c270584309484580e6211237fc6ff001d))) (q (ReplayFast.packedGroup 6 0x12f440c849f0bfe1e8c0ca803d16af17ec286849516ab03640804b53893e03ba40ccb4f055a1e9c2ff87a30f3e13a425e83cd0dc61e5c3cd89131032252c05e80af08aa26642cf8b518b1e07644154b4f897a00f41158207164b2c943d24b4d81fe2d1605780bd0d45197632e8100965b2ca41ac87329653034c42d43678bfe1e8a1b2c36706ca08a411581e703b20aac425893911272abc184456f8bd627d225ec4bd0f32224c3ca8369165215bc2b487a714561e92594c8930f2a1c5425e879916522c0a449cb2d0e9e12f43cc88930ade15a43d388eb0f49224e38a831f097a224c3cc4b2d897a1e6438a85750642224a2b1cb090ef912f638a85630e9e12f419089f50f2a2cb42ca86010f4d2cb62f9832113ea1e545968b44897b0f3425e4b4b8ad615c43d285bb0f4d2d262b585ee9623069c0678114897b12ac25e84b70f421e8c588879e8ac71c542b1831f06322d0e58187949373081c47d83d10abd158e38a8b490f46158c3d084ab165a27d43ca860113712cbe1b1817f07312cb62748b2d0f3d158e5a487a316161e941e6821d168617bc2b187a70b2a2cbc3064b498c0627d43ca4b47887e14ca5a2c6030f452d0e25e87a3096e1e7c1e68b108a1f1454287885c962313a45884b418b2a2a9a59fc5950bb52cf61d0847c967715d44524b398b7e16dc42e4b3788a602fc4a84b358b2a15ac2ba87a50f32235621f88d49667063441e4b318ad6158244ac4a711292cbe2f984d909e213a4399879f019e069c08d81590126013a596c4d909e211e40678732965716ec49b4abf87e6134455f4b298632224a593c3a10a992c962a3886a964710fc29b4b2181b2237a077c497092205e40774b1f8b76156a58ec4530911291e2c58a4696370eec2ad4a038886280a58cc0e51282178c2454b178446040a58ac3bb091d2c4e17a877c9623114c2308818961f17a423a4b0d831a03f2585c3bd120d2c260f9886a90cb219423c4b07893a11ea582c4b508f52c0e1a983470ef927d61a389f49603127c2484aff862e208a169c6a30d2a0efa149c29305a52bce0f682ee85a7073c12c42bf85a60afa573c2d906d20c1a56ec3bf0d2e249a56bc44b07d12b0e0678478957f0ed423a4abd806202d408145918b2220d2558c45908b620aa419c0e301be20ca557c2e105c61a8a54fc0d105f52a6e2ca894a95270da42fd49f586a60d5c3be89f50ecd2a0e0fa86f694e7144c2fb4a6b83ea1bfa2dec5db0bae110c21d85bc94970dc44624a1183ea21b210fc5d7043e15724eac1f51119267616f83711201251e2d0883482bf057c0b48534913b00c407f47db851a0a141134785850a21221b6c2df06d91c761508abe8cff074c2a9417b8da61cdc42e416f9516154a0aec0db0dca1e7c0ae877d06a61e540bd816f0f4e0d6c3b385b98596042a0b7c715017e1b8c372859d0ece042c14d816f05d717c44a3417b8e2a0d4c3ca80bf0f361e5c371879d0dca16e43d3835b0ece042c14d893d0bb6175c0ad85f3150a16dc2df816f09c221741758aae82bb036c38a879f02f6057232ec303045515fe3578aa9149a21720bdc57f070e0ba42ca87a70c0a1e8c2f8879b0f2e16842c7859f02f602e4495818d156a28fc34d853882f71e6c3cb873306c21a1c30f8a3f02f6297a2bfc5b90afe1e9a2dcc60511561e8a2bfc2e90be62a941c3879b0f2e13d427484e109e615fc15381e1149608b4354803715b915fe1b086870ce6187c120ca3d0b6e0a840ffc2410b0505760ae80db0f2a1e7c2f383570be21d9c2c7859f03fe02a419582f303ea21aa0ffc79b0f2e1b8c236833308aa115c4b18a9f104d057606d879f0f2a0d5c38a87950be6138427985b9154a1e6c3cb86e315120ccc0ff89630d5e209c435857f12720dac2fc85c502b915fe0c18aba83ff1e6c371886b03fe160c2fb85f9050e2994120866f127107fe2e0815d8a8e1e9206dc0db0e4207fc0ae4333875e079c2a941ff8e3a1b3c0ff87290c0a1c942748a530be60ccc2c7857f05be1a7c1b8809d113915fe38e86cf0e3211c4236840b08ae258c1d78a9b104d07fe2ca8ad7153607fa172c2df0fd507fe38e871915d217cc2708963149e1abc3678a61104e2af438e86cf0e320a5449c808f01122b220aec3470e2d036e0ae80db06921e2206dc0db068e0d2c1a4834d05ce1e4436f87810f0a1cc4302878d09d2294c2f983330b1e07fc205840508e211ac29c80a9015e02f42f1819301f6054c08e82e506e617e42e28a1085cb24e403486a30cfa0adc56341ff92c607fc05780bd0cfd07fe357869512c6194c529846d08e224c4510891308ae0ebc56c83bf0242209c1b981ff05c9036e2ca8ad706920d343c287810dbe0b9c1c38ae90be6138449380db015e02f4534883081b717cc27084e915d2197457380da85cf0d1c1a4877e82bb05742bf87f7133a18143f982e70f8617c4560857d06e217ec28887db00c600dc0c98539087a023c424820704551f6e2be87db0f861bd44ea859f144527563ed87c313a90b9e52987db0f861bd42f9834b069a13b426e873f05ce258c33b8a6b0152054c08e82df06e229cc182833500c608041214a6b94a61f6c3e186f5144218ec1b985f913ab0a341428ac285cf1cfc17380a902a6047416f8371152617e2173caf314a60e1c3ed87c30dea288403486311272) (q (ReplayFast.packedGroup 6 0x2f3c03b82bb119101de45b800d049a2f3c46b8bd5013201dc0f888bf04f6049c5e9407791ae2f3c12688b700ee1d441c185a704f607d4450c3530e990e0e1b18bda80ef01dc1c188d680ef01dc45b824d179e09e413a85a703ea10765ee87ba870701dc10e88b7001a09345e7829b01320e0c450827b083a169c0ac8809019a2f8c47e48a1853601dc0e988a117dd0e0e0068099053601dc45b8291049a2f3c1c1827b03a607d406b8bef02a2049c15e438385360d8c2d387bb10121ca41038be480ef0874006824d179e173c5e281f504ea01dc1c1833a978b00341268bcf178a2fac5f38bdf86d228aa5e2cbdf055a0d4c5f648b7978a22da5f7c8fd10112fb647e878e97d7074c13a82bb03ca1dfa5f4c0cd05e52f9e0f2878e97cb0e3c18580f904552f660f383af17952f4e20e815497a325e42fd4b21817e1caa4e7cb210221247648e809a8523151c14888d6917f00344ba82c5117d23264e7827885232f3c1268bd3052200341268bcf179a0aec45081cd04f616245ec854e85232f3c0068975058a0a445e888c897b32f8c5ec836303ca28ac3c74be38ec207943c84be18b2a20325efcb410efd2f761a9879097b71d84515875e9143093419d834102ea2f3c0068bc5057a22825ecc74d06a61d425ebc2d912812f561268bd3839a09d25e7cbc5179d2f460ba807c979f016445b48a184f2169c4504bcd83ea211a1c1c29105760e0a5e5c5950aa92f261d9850708e92db654380ff16da24e25e3c37106092f1609588c8978702bc50b45d18a2217dc2e8853297830dec19f4a31874e28c25dfc24904e90a5e0478296977b16844554bbb89d211c25dcc31105ed2ede2fd828f0bed0dce1b987db0bf12e7e01b810084ab0dec12a833a967304ac19e4adb83c6075c41846558caa066a1b2c207007a0d9456d49b99372154a56dc207007a240418588fb04560b840f382ab053e212a558c31b008a04424c2ca5513092a1e01b8b24946307845184a19873a2ac22d8c0af143116ae2d583f50b61261621589848aff295c2bf429595b60a522deca870b792a662168a98812f007c04b4add87362e7a517c42b145d288e1878822940710b459c4427884e280a287c42b0a1d205601188149067008441949c988562722361c6bd0d85226e2158a2287cb226c1f24ab188562b72347c39b0d1d1cee1cf8ab082f71cec0bd4b098b4e2c2250cc2e3143120fe012883e908b01b44224b7f97122dfa5dac0d30ded2ece066887a97631dbc1fe4b5b8f3a0ff21e5c02d07950f2601683c88f5301bc3d44ad789762b5a2dac3bf0b69025e01b803116b5013e04b804e975f09441a04b0d81ca2c321b3c20706cd2eb63c18b2b0f152eae1bd834103960962167c2cf04752b76289851115b92ea627684dd167217da5d3c029005a125a1e3c02d078d2e961da847c9747110429b4ba188820f6a5cfc3a5075620aa432c86508f52e761a68734973702a40e982f8973316ec539436b86d62e5e2e285f89117222c17a4b9585ea2e4e0f9887c972307cc4464b8f83e61bfa5c6c41907712e2e40c8398971317fc30187ba970f1ed430087fe970b21b4300888c824b13340924b838b2a153a5c0caa91272145c2fd4b7f8f6e18044024b7d87e210bc21883b907bd08ee023823a96f7033c25a847696f3013c08c4b7789ea24c25bac73d07f92dce00788510d6600a424c424f8b4a093a3cdc79b06112dc60f282dd015a0bba26fc4df0a2214d25b7cb2708e92cf659e8552930716644c14b6b827204f429c4b6989be1444299468f8c221a3c1d84b6783fa08d25a5c285050215725a1c1dd10612cd60f28554903306ac40c4b1385a20c3c1194b09858e242240cc19f00f91b9624e84908ac7021c04485da86470224042853680df0c8c3a78b4306461d3c03785e916ce180c59a87a280df01bc01783230e9e1b942b1876703e221aa2b1c3230e9e0d6c2b146e586461d3c5a7879504760b0c3b3835b162512f624f85ee80df0c8c3a78b6706461d3c03782c30ece0c741ad877d16120bd2037c6e5097a03cc191874f0c060c74037879f16d21e840728b6a80df180c191874f063a12f4037839902fe20644aa877c903312f45b7810280df0c8c3a7831d06c620645a587a100de2dc40e4886a96e30c8c3a784bd01e622540264b4b86461d3c5a585f896df0c8c3a7831d10752db605d80ad0d452dae40c8363073205fc0804b3586461d3c2f78601166a1e9a5b4c49f167617bc2b583c916a52d0e18e831716852d9e3ca8b4f93ea0c5c5814b2d81c205840804b25832604024d6c4d916790c8e1918b248f37088407f4323864623ac3d34323864618043ca456f86260bd21b3c0e5077a12342f1830886470da41b38799097a1b8c3cb879b06461e7c4d687a70bfe1e8c0ca85fb0a2e299c1c7829f127215bc2f182e1168a25424d6c3230f3e2d3c1dd83670f3212f451587a5078a1e84352c0e5130115be25e89010d4a1e92191c4bd16ce15bc1b387990966087407983870bde0c8c2fd8b2d13592d9e55c8b4f06ce1e6425983c50f4a2d9624a820701b20c2a5a7cb4f0f420d9c3cc84a716c72ae42484b6187422d7e2ca854c96bb13a429a4b5b955e24e25a7c8190bfe1e9c5158b24903323143d14367969e0ab43d388190f420da4462836696b3178c2464819969e0e245a782ad0f4e) (ReplayFast.packedGroup 6 0x32a212c8150611062e0c587870e3e0d6c3b782d917fa0d8c5f5418b8e3e062c1fb8079025a0cec08e822f0f821bcc377842500f201c44fc88470fba0bec054868d11a206e43b782a70b3a175c2ed85f309c216c42db86b5150a20aa4fcc07b07f2072c4c8825883171c7c117821d0b9e01ec0388363066e27e43d882d7045e0ab41fb83f907e20d5c1c7876f03162dd44c882fb028e09d2518c76f132209da4fcc39105ea26445be45eb87ee01e41fc8311117a0bd409689910bd32eac19e45df8622215a139c13d027214d212dc131025908662ef878717f208641b185e70bbe1e1c1a487a906b62fac3b7421984b61fa410e82190ad217a42f585df0f0e0b64139807111be2ff406c871f034e2de212dc22f0b76081c4fc87e50bbe1e1c16c8431086626bc1848a7301b21f8424984ab04b61c7a4fcc5df0f0e180c5fc42738bbe09cc3c3491f95b6249a2efc5df0f622fd42ef87b1045e0ab4038821d0b9e01ec16b85e70de601e41fc83f10b520d1c3d48bd30bd608643f488fd03a62bf23f6c1cd03f1177e3f685df0edd1fb610e87ed0fd208642b487d1062608bc1fb83f907e20d7c5188b75126a1f723f6c22f0b76177c3b782a70b3a175a2efc9910add096e1bc837704b600f43e884a709661f844b387dc84b70b643e086ef084a096c072830904022db212dc43108661f8458084a70fba28943e8422f8bbe096c117871f06321e1c48f8bf8845f08bc3f6842f086a177c12d85eb0bc20a6c2ff87e5123e27e43d8491f8bbe18043f6425b8bbe1fb412d8bdd06ae2f4c3b745df886a10bc11787ed0bbe178448f8c010596182a600c7e507ee0fe41f8876f17ea1ec41ca835b0f0e0d7c5ba8935177a1f7248fc7ed0c0a1ec45fa822f0fda10bc21a85df0bc20b1c30287b1123e0d4c3c3832b17a5247e21a842f045e1fb42ef85e1123e2fd43d883950ede0fdc1fc83f106b61e1c1af88bd16e9247e3f685df045e10bc21a85e105961ec41a9878705961ec4163875705360fdc1fc83f106b22dd40668a8b11fa247a5fec941105e1f825f9cb5b17d7235c3464bd588d2154a419c0410c5618822efc8330bbe2f725e9c8af0d192f3e0e988468bbf20cc11787ed0bbe0fdc1fc83f106ae0d1c3b78b5b13221bcc03c807115fb234413b4ab7840e0c2a419c22f0fda1ec4419875705a21d5c3d883f707f20fc45f8878706b60d243b78b5b0de601e4038868d11a207c413b48338f621fb441986050fc920ce3f78bd310661c7c5e780e50fda20cc38f8bcf0fc22fac2fc882f089e1e1c55b85c5050a1fa41158565007a1f4255bc0e10f82109404b822903a62bf417d8ab717a92fae419871f179e0384377842506ee2fac1148227006e18c433c8839056d2fae5e782ff06ee037407087c10dde074c57e8bd51442064c01b80a90cba023c29c82fb09ba13a43c381d717d52f563e0842503b2212a57ec6ef084a005c54e81df14422bf25e7c7c10dde1094184830b150e0ddc1bc8b81012e2abc114801701fd20ce3f687b1179e08bc41987e117aa1e1c18883f700e20fe41f888bd05ea2dd41af805b0d1a1dbc0e5827897ab1ec4379843107ee0fe421983f105b20c2406c849309421f741ae835b17e520ce3d88bcf118a0ddc419878705b20c245ea87e917f71794242855e97ab03cc3d886f307ee0fe41f885650fa20d6c1ae8bd517e71dbc5ba81a7021520ce188883297ab1bbc21282d9129a2fbc1ae8309006a00ec04e8b810c7e03225e9c20717fd2f3e1658b7d928e1dba417c431086620ba597c5c10d5d26460fa868c906723141b185dd179e0e622eec513118a2cbc29a422f8fda177411785890fda20cc30287e511561f741fb83f907e2153c0e981e50f0e17cc2788bd290670fdc11787b10b121f04218842507f210bc1f8835306b21e1c5ba8aa50be62ffc2a7836b0a9a074c0f383a117aa211c3f287dd129611a43e88b7d09460f8c25d87e1005e1c7c07f8a891065247e3f4891f1321086603d89910a8e08625f7c1e50451096e30087b0845f16242a7825b0eae1fb45f982c703a609d411783f700e20fe41f885dd113e2fbc3c38b130f620d1c5ad8341028e0bea5f7c75703a61fb45f982c7045e177411a802f04662fbc3f485890a9a006c3e0842506a607741768bfb0f620834302831b0fca1c7c07f81030326212a117c7570fda2fcc12d8bfd0f0e1774163858907ee0fe41f881f7045e1e742f9834d068e2dd43d8860512ca1f9406984e90fb908be0fb807104ea227c0fb8589086210bc42387dd171a0d040a382f3045e0f8c4a587d097fb07f45fdc5890fda0fdc5f985f306a61ec430287e509d213741f883f906ba2dd41a48b5b0eae0b1c12d82d9089e0c241b1833f0bca02942a781d317fa09d431c814301ca2fea5ffc7e90a8e1a325fec7c10dde074c0ee81ed04ea209c0a180dd17f7267c38f4bf986a61ec25fbc09d06112fd61ab876e97e70fe41f885ae97e32f143464bef8ace264212dc07b07f2096c5f6c1d104b1096e5ed825a97d718744a94be785c62f9606e830897bb0d4c3c34bdb849a1a325eac8ab0fba0fdc1fc83f106a60d643c38bd3908e2dd25e7c3f707f20fc40d981a70fca13c45ba425b80f60fe40e8825a978f0b7c5e34bc5861e2262464c94b0f0522fe25e88a5078d22de18b88988707151c03bc00d049a)))) (q (q (ReplayFast.packedGroup 6 0x15840fe855585f6074c636440d881a1552636c3690bf60da4113854f0aa60aac14f85f90afa0eb44e4460f8eba1edc1b48487100615943074487840e17ec2438ab698cf1f5463187f298bb0da410389010bf62adc40882e105c605a42e280eb0c8a192462e86a2821317b40844a8398ce1db2084c3250212155c54186e70ea21ecc63684c10f6a0f3428988e3145203a44628377060610a4191822b187b022c61e4c6d821a12a43d687b318da31963b48a1194220bea541c369118a2a0c3ad84a90eaa0c940868c648c8311ac493801708ae19040634a8398560da45414c6d83c225da444c1f511112a0e0848a83064931ae4588850950704340798a8309821fc41e682fb0df21f7c0e9818705461dcc634c1f510a1061e1c78227045a061c0cb82050c4218ac1998040950704342548a8298cf01c43654a8385f631a45418c6698d30bec63381f50d96074c4bb4c678a8e07e2630c3a70ed90426084851318c21ecc22985fb11c60bfc2f24c61821230ae2898a928213042463087b90ffa12a41b483c9185531866308c670f5a12a43da4c6781e6319c2548c5f0eb5319e3aa8c5f86d2317a630c325021a318463187b298c33184632c75918c70e9c0b74c6186d203cc62fc20712022adc408855f05c617ec010842d0b8a0e7428b80eb0c8a19245578c5d8c6e0aac54e481d903a012462b481d81a2045c17c80291039316e013811698b3282c3ba4c5781a2219262ac73d0e61314e3b9876d16561de2628c3230455313e43f8071180131363c783430f49312e3c7834f18931ddc623c077131d306660c878e988b0a946104c4386b21d02219c4330ef5310647c8478987f102c3474c3d811e14da547c511151d1346319852509a2054a61dc45b013a1232612c51318492eb65d68790987307cc37b4c37877a0f5a61ac3530f1530ce1a98730986322f43a14c2589d23092617c749096e1cfa616c801096e1fc2615c9450bf530a65db85350a662974613c08d138530962fd838b0a69308e148885098430c8c1164c1f873a0e7c3e285130911307628a848e8cab021432a4c1b804200942474345868a21aa4c3c4eb130d30662a3887e9747063c5d14c178eea305660887a298271dd4608c0710dfd28a62898b1c885310a45144c0f8f3e30366038770981713ac48c8bff01620304604c1d91061301e03886f6980b033c37b4c038a4a1262600c35306ae1d925ffc3a7138e244a5fec1870a692fe60638a510c7b184431e4bf590ae1fe2504ca090ee12fce5db88490bed2fc61a7874a97db01c44284beb913222225eec1dd0d452f6e1eb88e1007d2f4e27e850507f92f262a283fc97571dec5c5c4330e912df60d881a300f92dd6067886496db15ac2ba83c896b71ee42a3886c960307744134afd85d20b9c1a9879494630d243cf442f885e200a4fcc3530f6526ee3d983430f3d26464c488f2927b04ac1fe48b388120f52452c3df10b30ecc1fe482f893a2f222d6c5ad0ef5207e0e982289033111c29947e58e921ea43f2877a8fdf00bc1f047e98fc21e523f2c29111111f8638f87688fa302a41d087d08fbb02a407f47d189b211da3e0c1e903ca1d2a1c1c6cd00e301c41c1407780e201da148c07105211ec60388b8a8f3b01c440c42bf80e20afa3c3c07112790aee03882ba867301c419c43fd80e20ff204cc07101310af603882bc85ab01c416a476f80e222ca1bec07106f901f6038807c8eaf01c440f473d80e20e0c007471f80e20e0c43646f386a60d6c3b446ef86ba0d4c39a46638a8e1bda2f5c3430e9d16b61ae83490e92120e21987a8886b15a4452443380e20e0c44444318a8e2232217c5470dfd0fe629a84030a6d0fde2be854e866f09140e342d78ad60c8442c4293802a20a2117c8270d3101ee0d3899e80e308bc2e782930c0e1fbc03887b100f61bcc21784330b2a0cdc3c385f306b60d7426c876f0e7a0b0c0d7854302161f7424d84ad0fc21f4416b8bfe87e30b0c085433780e21ec45f8807a85af2cac117429380e21ec414986030fc90a4e11782930b760b5c53987e085af10c42198491086210cc58087dd045e129c54d87d0852701c43d8822f086210cc3f486030fca0a4c3f08b0104da1f72149c0710f6201ec18e84350ad610c430187e50bde08bc2ca8b3103fa17cc27487dd096e2fc438f878701ca257a03cc2930675002e005866303dd01c611785cf07f20fc42d4834706a60d5c1ac879d0f0e1dbc39e807b03ee1bcc03c807105f623441a0814704f501ee03d8756809b01341184219810a0f6a097c3bd091101ee10c876f00f61ec409783f707f20fc41a3848316b5086603d83570f6101ee1fc821900f62fb416b421984321bcc03c807111a20b5e10c812f0681086616b878704321fbc117812f043a0fdc1fc83f10f3a0d2c1a6876f16ea26442ca85f309b2211c3ee88ab066e1f9216bc9bb05b20b5c097833c89072f6c1a04337835e0574066815283170a2c113412f87ee01e4096818b0f0e0b6409782d786c6237c41787e10bf6120c2f2412f83161e1c1ad876f07f20fdc1f8812f17e5062e377822f031603341fc83f707e204bc5ad85cf066e0bec2f589910b5a08bc10e85cf00f601c43d882d706ae28c2377c18b019a0fe41fb83f1025e2d6c17d89f9067504be1fb8079065a04ba0c5c3f700f2062c097468d8c86) (q (ReplayFast.packedGroup 6 0x31761ab872e97fb0c5460048d98e7222543a041978376083a04ec369032e2364182809d060d236628b8bfc832f065c1c7808f0a71222e0628af2902f22ec3c445fd91321bda285c87311161dfa04ec487013a11b42858a28813b121c04e80eb0a17192431b828d0bf1121e216842b0bf9042608487b706b21d0c20bc3570eea0d1c60a413386d2121c62e410998be04cc08488d9082d11ee22c84ce882f1cd41ae877f01a21ba423c847b082e142c1a684d30f2a2a7c40b834091b3317c37387af026604240798131019e23643da8513110e30a246cc0cf0ea21ba463a877f18e60d8c1b8879511b20bea639c0cf0bf614345b28c730f7131d663883710f2a0a4614886f298e30b645e84291852221b2635c34700dd31a606888b10da904b619d812d068121e6068887892f317ec4bc8ab698bf04cc1a98c5f18d630ac1ab877318d22a7a635cc2b0f1510f621385c710921b1c21e863a98bf0d4c0998c5f0e9a0d643968847039a1b3262fc13306a6042462f4bd197a20c1a241c35909061d2262fc35901e6317c1b48c6b01a231c43a28c738f7e2192638c0f318be03441b488650f7e263c1ab8bcd0eed31b61a3876698d71cc46008b03052221fa0b7c0d108f60e840b74c5f86d2121c62f4c67819e1bba605c6e911d6302a626c35d188b198c39a4c27915e21b2431c3190dd2218a605c8f30f7129d650185f89453114c22b80ea942f02cc50b412d82ea04b2512c9f30e5d19f6192867c91e31de445cc071111919f63b2860f80e221fa1d4c01f004608aa192c0cd10f104ce08481330ea20c941d4837906ee183c28685130bea1ed440887b90cfa23c43d6467d826231143d9460f87520dc43ca837706f20d8c3d984eb0dce1eac3d785350a66063c318863b0c421a9c34c8c0b0cfa0cf4319860e8cfb28a449283c1075a23ac223460f8f5a1ed41df890711710ea609885fb0a1a144c3da8b650f721efc1d4432582661ecc3a886e70f561ebc08480f30c1e0de41bb84e9184e143428985f50f6a19f419287ad102222e647887b88cfb0b640f2899b1299183e3d986e70f5603cc2fd850d0a261ed45b287b90f7e1eb4512860e8cc731e457e418783ea22e2099c359021203cc1b481330e5a1b4c39b873f0dde13a44628c4318be1d143df8a748267198c63d866306d219f43318133019a03cc54982fb0a2610ac1b485eb03a625dc0c382a318d61dca331c66318ed10ce21987a889070d5c3bd83470905198e33183570ee2312e1a38c070f3d2fc65e8869e96c70d5c43e46638266042433183cd06d217ac079847f18be033417d8a9308561efc0e9818705461f3e3bb88b1131d198e1b485eb0cc61f3c06680f305f6074c0c382a30eda22c43654663819a318a099c3690266198c5f846f982fe0aac1c746638266198c639467d918a1fc2331c369026603cc331867d144a23143c5466386d21be2099c8a10cc603cc23f8c5f06d2042463381330f7f0f145b1466381e611fc62f86630fe919f61b485eb0f7e1f3c63887828267312c6264109821204cc59787b6826704cc25084b5021231b43d786e70ea21cd43da87ad0a262e8c462837906ee18ec03486c70cfa31d43bf835f09e217cc2fb8b470afa2a7c15b85c703a623f263ac51304e62532636c109026612841ac8c2b0e813096457800e826704cc3db8109165f0d643a1413382123094099875090f30c6417b41338f661cd427586e70f561ebc43c837906ee31b43d684a90f6a144c2298925145214d4299846d0802063c0998aa90852297c59785f698db21e41bb83790f661cd4622c6e70f561ebc636818f188931b63d9873509d61b9c3d587af0a721104622cc0b0c4121e663a83a98f661cd427587ad075217ec29783a717fe11ac1ed85e304420c121d4c7b30f5a0ea427587ab0f5e14d429c851708820e9c48c846b016231121d4c0c1075221e2622c5e3102a0c12612c109184a1cb43ac84eb06a231b43a68755123227dc5ff4c2582121bbc1ac80f30da61cdc39f84e9184a310c2548a75864a1ce22f5c02100460c2a084c1090bd61edc1ab877514ea308e1a387a294eb0a4437f45eb8212128409880f30bd61ebc3d586e70ea21ed428988c5176e30a41bc84ed09ba308c3bf884703a621b45e68769188a29d2611c0f30f5e144c09886e71852079460bc5f10a9d17ae0848c2b09420d5c3b9834718461e82084c5eb021222f43c687b706860d3c60b4c7b98561d6a63bc34706ae2f563a787df87061d2a2f5c109117a1f7c3a8874d17aa17aa636c36909522fc6462875a97ab1d343a8838317e11f7e0848c770fbe2f5445e877e97ab0ddc1bc87b30dce1ebc09880f318da12a43da8513184e07945ea894c984f14d4613853298f31c7c3794c7786d21f7e08488bd0fbe1dfc6368c75895223143da4c6d8f6628943d647df98da12a43ef8c7398561fc23efc4a90df108be11783c08df30f3407988c50f161f7c37c87c518e3113c102820118e131b66368c0d8f120d3c60689ba98e307944a681870166031415586a3170131b609880f318cf0d4c36f87810f06183e27483248aab2ba45014325874e2ffc489846b03b2079c22b861d0c86031a084c5ed021a04243f9832518ce12a43fd860f0eba1edc37e87c70aaa0da42fc85b308a631b41dd8c6f93020c042f24c6d86d2121c40186fd0f8e) (ReplayFast.packedGroup 6 0xd9e2ff834706ae0d641b387a88bff17fc03b83690bf216cc2b489908bff17fc1a3835706b232b41b48a2b17bd01be03783570ee20d1c1ac8c8d0f51161e2c383409633144c58c4b298c2a135a51bc49b1651168e2d1859312c527f63bd835d171501de03b848291eb32cc23e442b8242194c31c418381ca060a03bc35300ed060e5ac894080ef0d1c3d4807706b2060c1ac835708560c5c3ef4077868e1ea41ac8357199a1f9403b849f174e315424f88f519aa127c39c8a37007a0da45ab48f5893e17fc5948cd10e5e16542f984d908ea32cc1da86d5083207d4126827a80ef0d640c1835906ae01dc1b3c36711ea30ac4fe48f598561d0a1b3cbed0ee501de1ac8357095e337466b836700ee2ca447a4cdd96521d0266dcabf0a49315662a8c0099b317d42ae4cd796521ce266ac0d310c93346668879099a711642454cd196521d1a667c4c908b21222211c4490b4e108a666c06f18970d5c3b8835918961cfa64dc82d01fd23de47b80a10bc900ee01a803a8fcb1f944664105820a125a64ac771191b301c39f4bf596da03ba4f9cc950e291f9664d89f317ea1fe41ab834706b21f925fac3190e420c641ab83590e221c345e6887a93e727cc6468c9b17e927ce64682e906ae0d6445e89f2999724d43864cc9868e1cca663c0250046157a662c59f0a990a4e07e80ff0a9a252c0c88292998707dc17d4cc19302040401e8037085127d64fa82f6997f0c5465c416582ca17ea65ecaaf0bc932ee2e78c9c899f11542674cb991321b52571c7770a8e21f2356cc950e2110f657186ac885b10b421e4c23843a308a509c3771425057610e815c885300942144ab183622ac265bc0cd10fd32d61888be89967106c1da4c99955e0c1a56cc4bb1931298e5328a6315b132c61ac8baa90470c5445e88230e5d32be1a387148c171c440fb860a9933012464c4b178be615342a78469162d322e1ab8347191532b603b87a49953328c3be4655803e195264ec06f070e182264dc06f0905323e4ac82fa990b1f7c3a74bdf86ae1de41ac8747068e22e43d3467d89e632122aac35906ae1cc43b2860f169d10c6646871280df01bc581806f19350ea645b888c80df01bc18b8357000d0ab614688488307323c600407798921d12037c06f0bfe0012037c07708622f7c52b867d06d20d5c1a3806f0b2a0d6415685f90b6e16fc6548ae90be613841c78183032205ec64e83a90aa932ae1cd854c99530ab43b586db15d217cc2708963071e060c0c8863a994f0b8c1834ca58496325e3ab81548cfb325c1a98357068e0d64037867d13e71cc4397831913e5328e6478764988f00f41154bdf86b20d5c1a387df00dd01de03b8bdf06b21d141ab83470eee311c0374ca1988e1d12635c29f05e901de1ac874706ae1de463580771119326e600835319212fb65f6874093ab27543bc423b8ae60afc11d807c993306a4066811a9913011408d419b80c6066a639c3590e89308e0e9829f122e2e42609c73906ae31cc3b648718ae621c25cac453025d27461fd89d085f30be414fc29f172707dc5c9429f853e1d2a444c8890ef500161ab8005172a308a148c2910eb907460e88276972b00146098b2e93fb304446749f588c20352320c64108e1182e0388bb305f510ae1ab835913ea001c3ef400586d2001214fc1f50d9900161c38c9906b20e1c305891f103a179c1ab83470f52326c17a8007000a1f7a003c823172900160ca835705ee328405485fb0a2e10ac51089fd053e32240008005000e1b6c0fa86c299431dac0fa86b099370e1c48f860b103a179c1a387a906ae0d6418b8c9b0fbd327e478874699370e1c30585e7068e1ea41ab835919361dac39b8c9d80e21ac264dc195151a17ec28b842b13fa0aac14f8c88993332643054c8d86b21c341ab89f505ee32343884c99813a325e1ac870d06ae0d1c388806f192b01c443d4c9386ae1d94648c359191f183c3984c8d80e22eca645c74f06b21f7a644c4e9151e321442e8c878b1e17ca642c59f0be5320e1a387a89903101429c4c7f840a025a3efc7df0e5931f65578ad098f70b842f24c798d16258a48fc3531899206605f8a3f1786247a356c63b11361ab440c4c7785161572633c5b30bc10f4e23885390206022454283d3088e010c31686ac98bf0c8c0804c4f84e20d02621cc110e8530a646b86d48877139c21d853897fb14442fd440d88121032084c109130100ee01d881482131a541e0409d813a1edc441810897a30b642f2488386b21d0c1a9878d062a033444188ce8a1707c41098234852322dc37f409d8212142c43a809d0a161dfc3748291118a0d8c1b8879511861bca148cbfd17a20dc43ca835d05221cd25e8c2d917a21ed25fecc670dce1ebc07984a1096a0d743da87ad0a2630a446285f7176e136427684dd06f22ff423e86e70f561ebc1d088e7087a217410c853697fb0ef424783030abd27e641386388a170274084850b119b0d4c40ec3590e62313c5814817862a2072285c0d11199027604e8109102e02744fc41c9839221fa04ec109013a142c63b409d86b202746158c43186a0c5406682f306ae07dc3b9409d88fe0da407985eb17fa0d4c62f831503ee0bcc054895109d2178c04e4bfd98022ff41ab88bd0e5d142e1ae850a98ef31142854c7586ae1dea639c1f717d1317e398860f1605))) (q (q (ReplayFast.packedGroup 6 0x30e20f6c1ed16850a4e1ac8cc882af25145ae409582ae02540a9424f85c6002a124c00d16c507de5138926839702e45bb41ad801a2dca0d0c2e1105505f644c888c829b074c48b414b85f6155417b414988aa11b20a0c1d3143d04a60b08aa081ab1354433409b98521cba04cc4e1099d012e0dc887c808f0d640258cc90096190464e88cd000a0d1c06a814103ee0b1c04c800d008e050c0be404783ee2c24163824f07fa04a4661814704fa09d42c48249129625ec3cc844d008e026a0a0c0d5068e012c3208077193a2334002846101e61d3c04c800d03ea05040ae81a1028605220a0c04b068e0ccc06a867d0f2e1b8c52b8641193a001426c882102962f0c2f9857b0b4a09c413e854b06d20a6c2fd85f9152e1f6c32c40d580ee012c1a38641193a23340028099001a07d40a082c7049e208417d80d5029a05f65df875681ab233432081f5193a2c24163824f07fa0bec05484c7043a00341a3867d0f2e00142948cbb070e055402a836906fe17ec2fc850d14ca16cc06a81ad01b205f403e824904220a620d6c5fb14ca295c18382eb052505060fa800d08c203cc3a788b1028205740d0814d02931d5c15e8bbe8283152441040998caa012e0258c5d0096327404c8127000a11841ab81ad015205240a083b710fa112c00681cb0e960afc2b98369152617e428685b30a860d445c6838e83970d5c36d8369039506b61ab88cd10fa06b40f982fa835b01dc46685e7070e03cc19582f6829f2ec42a4887c81ab17e42e2828d0b860c2c07289788133012c04c85890be613642c385af0842055400281ad06ae21f4006876e81330d5c0258c9d01aa1d2c002814f056a02a41db887d001a262c15583630bf216cc1a8809902aa13f42828bb0856b055c27e85051762262c43e414f86ae012c64e80d50e96233400282b5015205340a7887d13160cf41b185fb0a1a0e24224841b0a860edc2b9838f89461dcc1c7802f12dd0ede63084230ed90e3e25183e30ee60eec0c1438989ae0ff215ac29f05f50aae4c5800d16720cfc1fe82530a0a325a06ac0d506ae21f405486db067a0d8c0e5c6f90a8e1dda06ac21d119a0bec0fc81cb0681012e02588cd08c203cc36a80d5116109c6218855316a21532025cc9d009616942d382ab127a16242f984d914ae01c412e8005197609c435e83630bf617e4627815502ae05fc054838f02062994142808705690aae2d385a5127a16242f984d9000a09c41b18c4f02aa05fc58b838e84e32ce419f86c904e23292025cc9d119a0edc025825d053e01c436682c704fa053c17d404b89b22f0c56f80050a0a01c423085f314ae012c0a2814b024e0ee435e86b3066619f42c783890bf617e428687850a960e9c3ed86cb0cb2112c54b82ab071a272429e885107c2124c0178b548713001428284fd06c60e244d386c9057a09e413e88d103a6113448e404b94ae13642f9821d17862b7c002850500e2118407983b90d7a1acc199867d0b1e0da42fd85f90f0a152c1d387db0d96196422580a90a7e14f40a8804b07c10ede038825d193a23341db86b10256049c14f86cd16120b1c13b884104a21b2446846b180e2097400288b50bf216cc14f882d0d9a0b1c1a886cb074e108e4a585f108e10ede1b480050bf617e428685b30d6228e437c884f00e211844c785450e7a1b244c484230aca0eda358c0710d7a01c433e86b10d6602f405785f90bf6295c002873d004e1e141d083a708d21b2c2f9844b07c2163c2a584a30fb621444e48037055608b23c2c43111ce249c60485528df317e42fd836b0b82196652b80050a522a24532863714c61aec279893114e119561a3886a8c830d5c636460b98ce17da0cdc38702661c841ac873f03361d6445d8c0c833704cc1ac873f070e066c3b8860b0f12301c4dd460b8266066c3b883590e7e1c840668aec83370d641b48a6d0a52066a243c3150ae626421a8c44b0ae61782099c36902660d3c536835906a60d1c1ab8c9d0a52121c2fc864106a2182c642881d009215cc18a8ad9115a1cba320c67d06a60d1c1ab85c10c82321432a84bb0ae601244388ad707760e842af855303fa074c11b8235062a0b1c3b246558f060c546094641874e252c4bb84310be22b7c3204133869e04cc536419b890e07841518227071e08b41028a5d0ca904ce64e8359090e17ac099852906ae0d1c1a8860b0976066c1cd87c919561efc2f889250f89066e29484870bd604cc1ab834706a2182c25d85fb0a1a32b43df819b0e8206a42a28bd313c5066e29484870bd604cc1ab834706a2182c2fd850d0bf219f4229851d0336163c2e185f30666179426c8aaf13c61be449c460b8e722a0c3cc43518bf219f42fd83a711ce10c41a88adf0be232aa1a8c5f91976066c1a8443189c22bd20cdc4871976146428e861f0f0a212432c819b071d04ce099839d120d0d3e1a7835306b21c343878713068e0d5c305871486a325e40338848869f01dc2f38387043a0cac1a9843086870d0c1a8834f193e1e9a536c387013a00143904991809222b24bcca570d5e29b45f94943860a0c1c106820b109515560fb832a86cf0efc4a14077890601be1a9836700ee01bc259881b0aa91f960e6898e8bff216423a436786ce01bc1a3835706b21ea43ef80770fca03cc5a983c50776129c2ff836912f231222ffc9070e89) (ReplayFast.packedGroup 6 0x2ce434183fd06c20ffc2c985550879025e3f283110e4e0184401865d0b120c3c3af87e70f9214e429a84050a22025c3bb87e5072a061c4c7465d8fca0c4c03085cf0c0d195e26e85f28bb316744eb440786ee29320d0c57b0fca0c44393831300c2200c187875f0fce1f2438086070b9e06843d2836d06e217e42fd82a18b8e1b1c2888517085a21242768539032618ea0d0c7e507220cec12b898e8283265424140978b26155413386630d35018603086051011018645b8745035e1f94187875f0a520c4439387e70f92018404b80e50ffa28dc3fa8ae9028228140d0837106ee32b42ce82a715a6176c32e80891095068645b87450fca0c44393809701ca1ff451b87f5061e1d7c29481af00c22ba40a08a0503420abc01b822d13ee040a0d0c7e70f921c0463e8a4d127105063f283110e4e0374187875f070e1f9c38080f501f2050453e8a5a82831fd43f2831310160c3c3af83110e4e1f9c3e48701055e023456385db0b3a16343bb8ca102ba1364238814914f620aa04bc061116e1f94187875f0a520c4439383870fce1f2438081a102820a844a0830b040a025c52d80ff055e2b120a0c7e5061e1d7c18887270f921c0407e8101015200f401b8011112630ec0a042a18342018445b87450fca0c3c3af852906221c9c1c387e70f921c040ce87f505420a2c52d82af006e2f3c11642a18e8a1f94187875f06120b7c4238cad03a60a9c113419d8c32101c18485d900c60a840ce8a9d155e195a203c28b0bb1068603088b70e8a1f94187875f0a520c4439383870fce1f2438087fd146e1fd4203867106120a2c0d080fd0202281401b80af1029176652d82af011a17d42ec46718a520e1c3f387c90e020bf41bb80970456040428dc08b14b5101e29483870fce1f2438083070616081404b81010343296c157808d167d018645b87450fca0c3c3af83110e4e1f9c3e4870101c201843fe8a370fea2ba41bc8a5d0bf617e41838abb140a146c2db81a080c31f94188872701c2058c054806105c602844a0816b0915058e07080fd0252058c40740618fca0c3c3af83110e4e0dbc0308067116e14a43e48701195a0bec2ce82a715aa2b4c0e985db0ce21aac50f844507d6101c44c418983122e7a0a0c7e506221c9c072830f0ebe1f9c3e48701102a0c242f18aaf091a24e417d889305420502212c0e5156a060448280ff0062224c24685e308b61092449c3c108521a541028892916f22ec1a687a506be22dc3bb418181c2060407e48bb87221f9245bc703118522d6140883e855b17cc2fc8c870b2a0ab2456c4f513692266123826890e30ebc4184133808e04ca429c853128e1dda3f2c7e505e9219e06980cd0fea011c393485383ea263a420c37105be2f1c100869f06de0cd42fc80dd0b02090c4ff86750cde2b2c03486bf055e171a416c35b06ba0d24656482181aa125240ec44d02a90e3e0f98846849f153c2a6801b049e250a0c5c38f0f66062c45547af98f20d822aac26304ce287a0c5c38f0f6613a429486e70f5e1eac04e871717860ccc33e8c870b2a1554138854b0cc620743ed85f90506062a40ec4e9087a226c0c28b5c8cc7064c01b8539011e08b22aac67d074e09c21c7c6630efe0e3c2aa87688aa315444d685f2871f087412e838f10710ece28383b316f5206e24d885a8997132c2f24105821a04123f7c4d512650ee620d83b8886b0a84157863681db03b430084348fc312ac24b47c586b61dc221ac31f0fee1f1421a87e10f221d844d788088fc3034418f82f68f8b12dc5ba87c481db0c7c1c38785096e2e245bf88c5170e12f444a8b6d092e12440768cda8f8b21943a380d10f7f0d743c8479788b6116439d8add19891e1630087f68eaf0c24182816701d51c7e626877e8df31ba435ec3530dc10f764df834d0e6108861ee8474832f08840cb46b386e22fc2358c3c101ce260232cc039164919561dd87ee8c8303940f2894d015a02ec18482010a9e30fc2a945af81ca114c2468619061225041008207040a05ac21483c1006e2d3434a4587951608a229ec7e10e690c5e0428a5a857f081c55b881106120a3c04b42ab8556247c3bf8a11123e1dfc15582bf0bda309a15fc0a916fe2e2404e8717057e1ecc4b387b5123e1dfc27480ef07760c5c40d83c50ea2241c3dc431792261eb215fcb89013a0aac5bf853d0efe0afc3ca8a4b05be0dc43da8b53062e1d442c380d31739161e24f8865078a24043dc42bf90da02740fa82f50bda1c5c37482bf11ae18cc30a8363092a2c643da4555979a21b229ec2ab15fa1c7c37742ab96fe1da429e835f0e6a1da42aa85a1055515563b48bbd0f65152645b886c85571da423082ab0a7f20d43a8453d8de61dfa26bc9770dd9133e289848e89131c444f9870c8907034c0ac444d8f3a092c5e04449893611d2117c453045e1464493882b0d2e039c1e0848c845f114c471848901ce08ba211c48b091203a421443e388120f6a04fc0fd0202004406580a1013e17921dbc02918b50e3e3b4838983c21d421c1c0d10962046a1bfc38b138505a60b488de85d710242a642b599060bac15a838311b50bae1a982ea862f127c18b42eb89060bac5a74317862e0d465fa84bc85d7120c15a8aff19210afe4298340857b251459142b5856a0d6462e42b598ea300402383570e960aae18b82f5126a)) (q (ReplayFast.packedGroup 6 0x65c11a823705521c1c2d382390d910aa60168029057908de37686fb001a1bfc01680290b4a0af43834235801a1bfc0a286fb020a1274376807300d601d44bd8197046e17c411c82350dda0a6c165897f0e0d08e6039806b00ea25ec427850d13562ce211bc1970a6a24a42868707109e0b2c11ac90904ee0944364419789b213fc28389290d921c1c2d28251059609da0a0c051001a051437d814d0dfe00b401481410dc2074c45180a908fa0e8433f414d828a1bec028800d10f6053400686ff005a00a424c850d1666211c36a414d829a003437f887b028a1bec016802903a612642868b330daa034c59e414d801a1bfc0a286fb005a00a40a0c4d9128a14d208fc03d11f503e601e8a1f11f622d41144051801a21ec08286ff0bce05fc0c686d500a203e408f86e1029a1314069814109fe23d424141418bce05fc006887b0dfe0654374818d0daa041426281410b461b64364884703a623ec2a287028283034c2838140829b047c370800d10f6014407c80f501ba1bfc0ca86e9030a064c0a286fb020a1bac378849d0dee053436c81970666076440a8ad110960a0c11541978dd61bc4114833313d105360158027061e053411882390ae6308a0a6c0270056221436e830f147e0a6c1688707032e053411b41978dd600742b680610b3216f208fc00d10f6014407a86ff032a1ba40c28193020a179c01580270dd61bc400e88a303a6047c37b84c508e6113c0cb86d9098e1c1c268823505861b7413382a889a31bac378856d00c2222c4a144c78056009c2b982d1046911ce006887b01ba228c37586f1003a0ddc0f68620881f1b64194890d0455047e0a286fb005a00a424c81450df6041424e86ed001a21ec02880f51146074c07c80dd0dfe065437481930056009c08f844f032e1b64207823505360b4416187070dba10fc13385da881f113c0dd86eb0de200745798943104e1c0c34c85670786240c38341978dd61bc40f189e8823f0d8c03a807300d618cc1b8833d12f5014600686ff10f6063436a8185032605fc0a286fb020a179c039802d0dd61bc400e8029060e0c2414580690cd6047c37684c50f921b843e780fb1146065c24c850d09a218cc2928473098e055402885f70b82217421c84ed074a167c20747cf801a1bfc43d81450df6063436a817f00e600b401480ff01521ee23e4c6fb08c2003437f818d0daa05fc039802d00522ed43dcc4d10931168e0068461176a0c3c17b411f801a1bfc43d81450df6041424e86f703261bc40c2801d051624e40ca86e90056009c375800d09d22f0c08f834906961b8443e88850db2080440a8b451139047e2748bc3030a1bc40c9801d051618dc34386510c4218ec0c681950dd6047c2f98a5f0b460d840f689d8828b003443d81050dfe179c23f814509851e96072894106120a2c10384288f1f0c3c49a475f8dd61bc463f44938326317a1e7c54f003615320a2c3cd01ca144c58c84cf09160ddc1bc85e3061229cc2ac85b30e0610a44c48a870ada1b62082c493028a0034082887b0dfe0f3c3af86fb005a03ba3afc0a9001a2c344988bb50da90f3e3708145001a041443d86ff079e1d7a249c4930ebf2e9c37d44d381762bca1e7cbd701ca0b64184828b0dd6007428984cf06f22134299848b032611645398559085a10a41e788e6892701ac03a8073092621bc006810510f603940a286ff0dd600742898a4b1632133c1bc8377109a14cc245897b06c606342f18459067a1b5423c830914e6134c28385590d9215ec2164493801a041443d89670dfd0f863428360828b003437f810510f62e9c37d81450152136423c84e90ded0ede2ca85d4828b136403a807300d600340728b0d02c6051407f80fd0daa21bc042852d0916203c2f1845b06120a2c23c8bb50dc2228c00981bb0d85051630c80e51245041600686ff028a1bdc2748145004e00a41db81130152046400686f7005a24c408286fa876f00340a286f70dfe00b4013802902fe0edc29a85390a1a10dc24986fb124a0e841f083a70dd90ede00681450dee13a437f414580ea01cc0358027001a00a43af80d1076e044c188886d036e11e428384ff028a09243648347175e25ea3afc6e1001a1d7c3bbc35d0da91d7e0138029019e044c0d386f88e8b0d6436a4727801a04cc37b4701805a00a44a086fb09362ae4249406180c220b43c7467188c6179232ec443055e176a2c9c8a317ba2aa2273c1ed124d0aa651f842b0552164c33885bf140628b4273865c8ce317542eb852b0cbb09844a4459394f21552154c0630551155650185f68857145c55185fa872f297459142a9855228b20d0c79d089a092c0a18278812f128423c406180c21ee404b886718e5025e03087b906ae1f3a030c7e70f921c043f28311061e1c9c3af80611006197404b87a505be0dbc1b6834d06e21a7c462885f0bf2037428882a10afa160445585e508560cd204bc1a10fca0e5c1c880611006025c2f988ab09b213c43fa874501a6120c59c899507f9025e3f2806110060c3c3af809709d213c43fa874510a6211a04bc7e506221c9c0308803061e1d7c3f387c90e02025c1bb8205176e17e418583050a2215f414280dd05c22a74115882b01f2320204bc7e506221c9c03088030cba0cb40d08391061e1d7c1c382e90fce1f243808097031a064c0c287451272) (ReplayFast.packedGroup 6 0x287a02ec0510dc20b64002810d0dd201ac03a807301ae21bc00680d510f61c040d7835b10fa0d8c1bb8379026214a41ca805d09361bec0728111015202da088c6f1003a03f418b80fe80bb001408686e900d601d403980d710de01440d7800d0dc20d6c43e80d505b221ec38083630a06017445181d310b60444128811302aa09f409586c9082610642a184490a4d044e02c8b390d91044613a8147067d035625880cf01a9035e02886e1022202a445181d308c2035c37482d9000a0034302870706b621f4574814d0db2050419381e303ae1bac378801d15b61a8c49385b70b1a17e42ea85d7011e2aa2088c0050dd206bc08680510dc21bac378801d001a044405f88a303a6181438389a106b6054c0ac887d15d2047409580590b621b242bd8251022609dc16186d915b6249c0a0c4e10291044e2bd86eb0de200742c485f309e613842734111826200144d486e9035e009c01486d102220c6c36c86ed0c0a1c1c02886e103ca0e9c5e540b7934e051202ec00d015202dc36a811310f606bc2818153025605640358477174e106c37d86c900ba2f5c12889a2822712c406a40b7815201d4039806b004e00a406180b710de1b442588890821b0034435805106921b8206ac0270052231a028c00500ea01cc0358027001a00a4028886f01aa043436884b101a2044c0d486d5068a01ac03a807300a221bc002810d0da212c406880270052044c0d48141001a035436a835510fa2ebc0ab84fb0a021b220abc06b00ea01cc028886f021a1b440688855000905060398c40821b179c02880d5001a1d140798387001a2ed40a5824881ab043437d800d004e0014035807500e6014443786e902ae21ec072869f000a01ac03a807300a221bc0ce86e90a520034013815710f6043437d80e501aa04c4378801d12f6211c49a814103a60c3c19d86d906c614744a085f906161f6c3af81010a3608b20cec6e9001a1b54039806b00ea0014013805110de055c43d810d0df600ac1af887d110a1b640ce813d0be616543028706833b039437586f1003a10940b1c0ff02c60afa0abc1b306220e0a06ac10d0df601ac03a807300a221bc00285e70056009c006885f0bf625ec4d585f706f20cf419d81410daa274406a88f904b2221436c8157000a00340bf81b310f60394245848f031204042f1803d0f49055e2d986050e0e16ec38189890af212b41108542828301d4035800d0a0606bc423848304de279c02e410d80d601d4039805110de001424d8ba680a3118439386e900a21bec01680290932001402886fb0a1a17dc08686ed094600a430287070b761044381410d800a181454d870680a30034028886d008e0d6436a8bb3000a043463186ec821b011c00687450da2009c006802917662372028c0050c0a1c1c54d8005001a014436a82e9035a21ec07286050e0e2ba430c851908a61234086819d0e0e01d4016802b0dd61bc40a085f902ae1c0c1e085610d2a172c2bd86ae833b186426486ed0c0a1c1c22980e5091a0e1c29486eb0de20074279851d028217e41bb81570e0615b436c819d1981055e2ae82fd0bc9050637586f10b6e16ec0fb410d800a003417480510daa06b443d86190c0a1c1c07283870dd61bc42f985190d3e2ba42ce858d0f5d0416343836081d720c41f0405183961b4400281b3004e00a4188811101522dda002c00d02821bdc37f80eb00a2041400286e1130e1bec254891b0dd9001600686ff02821bdc07584eb00a2041400280a912621bec25489190dd900160028bb900a103ae00681410dee014407981050dfe1bac378801d0daa13a400281ad142e04341b188df089e26ac0af88c50be6144437d80eb0bf212a43228649051a15f437686af0c6e28bc1d182190a71043600680510daa00140d686ff02821bdc2748105021a249423886fb05da12a426b410d800a014400686d5035a050437b835b10fa01ec36c82d9021a06dc4e98156836f00340a083ad0ded043600680510daa00140d6835b10fa01cc37f81410dee13a416c81a7020a00b401485f30b1a1794383845305961bec1cc810d0f71055e00681410dee014436a8005035a1bfc2748a1705b203cc08285e70dd61bc400e861f124e192456d88a3018a20ac100875708fe13041e68156800b00340a086f7000a21b20d6c1a7004e003401486e1196e0c440884197844e021c11441578dd6007431588310402089c114808700810536015802710ed05060a681410dc2041402884a10df612d4376800d00ea01cc035802706ba0d241ad86d512f621f406781a711de0c6c36c8b0b0e0615140a2c14502b2054c02c812b0d91053637c814180a201cc0358027005203440a0814d062a044445e81b6829b0504006886d00a2034408284a10df612d4376807500e601ac36c8b0b0e0615140a6897b05ee043c3a2814502b2054c09586c900b209220a6c00d068e21b20a2c4ff0a0e1b220a0c5df00a301cc035807500a20b6437082e305c2178c0a286fb001a21ec08286ff02822edc2fd837905fe124c361814d017a02d400c886f0daa19fc423414d80ea01cc03580ff00660054376846f093a21ba0a0c1450299014600686ff02821bdc02881450df600b40148156829b14340d64141828201440a6800d0dfe1b841ae86d5028a1bec082849d0dda01d4039806b0df20d241ad897b10fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae03587a300fa201c148821080fb01ac3d182b903e61fcc39280470f6e1d0c2e780930eba1f8c3e386fd055a05fc03e827f140a0b14049875d0fc61f1c50a8102858b19f40578a51168a09c435f846908ce321c2e385e5065e17e2156c06b0f460ae439280930eba018c12e87e30f8e1bf40ae84d906e217cc2fd8bc706da167c15684cd10810ae6049875d00d626743d1406b83e601aa153c2030d2a2b320f9c06306b21edc165835d0f1a0d343d187f309ea17cc2c481870dfd07c65058062812b0b1415c8028812702543a18093069a1e8a049c0950e86018c0f987b705861bfc1aa81f1049a09dc44f8093054e0d743c68957114d0a9e148878d012a0d743a1409580c604c404a841084230d243c6409580c607cc3db83490f1a0c3c505402d812a00b40a941f383e6220c392406b80d61d0a0f9c063081e011c3f98b2f108e1e340e7c9dd00d73044031c77500c60d5c3db406389521e340f987f300c61dd4153830f098216843d1835f1296153c3a186ff0faa074c2b982cf1626073c108806a854f1d744a3877483e712a43c684730e86211c254878d08e61d0c3c787ec813b07cc10981b71625018e37f84a90f1a20143ba859d00c61f5404e875d171e11cc3a1884712961fca04ec775013a1c9415381e1143d018e40287750b3a27341e6880508e6131c3ae809d0e4a12a43c687430f8e1f8c3ba88470fe60a9c2ce85d70bb21ad40dc86fd05f602a45428141088a287407e806300ce037454c44458d6a023422286ab0d522b5463e8aaf01ba1e6c30944c789521e34467892d0f6d06c60d88c88813b12a43c6809d06221dd41af8c3089830d2c3ba414d829a17ba254c35b0ee9120e18d896c85ab01cc03a826b024e0b52239c35f0ee90a462f380770f6e0c4c239829113c23162239c5e708a301dc5bf444d843a0ad2224c6ff11d607da0e6c1cd0019109624e82208843086c077441b808a046220cc3770b7e25c42274413978e1a7c10780dd14ed104660a8742881f07c437f43f58a1a08e21f8c02b0679099e13382610bad0f96072869e87c3037c07f43cb843a179c18e83210f760ad439443c98072256a1e2c17d0f210d161a2888c87470d243c8434586920d143d34395840e0b6418489af02ce23f45f78283010e20ca1c1c3bb04361a943ff4355858625d219cc22904c208aa13ac7a70f760ce4446858506aa1e441c182f10b5609342d48421072a09d21c1c8b10b5504b6126807102590ce619c837d8f220d56446834586ba0d6c3a380710ef10ce617a89d504ba16aa18bc8d7001903b640680ed0e510b5e0158029108a0e62002c0050b71068600281a085ab001440e42bf800a113215ec00507e108ee002823a8577001439e4259800a3092086c00504b1042e0028b7c816f00143d8407d800a1e7203ac0050f0d01ce00282ba80d7001419c405d800a042a01bc00505a900b6002876e805700141be4029800a01f2013c33302822f0c415401d8b2a1fda007c51714ba14d2006c00f000b02dc15e800500d600b4013800d00ba007436584b300ee21b4014814d0c020f92014c00d016e1bfc02e802910a2144c5218036803b00dc02e800d079a00a442882bd016e1bfc00e802d00562cac28983b50b2a17cc26c85f70b662c3c0894029857a00b4014849f092d017600682bd00ea01cc035886f00ba1b2c086886d008e21ec15f885108a60c5c16b85ed05ee1be218bc00d016e1bfc274892e85af0af40138029022e0c6437c42bf801a21b402382bf10f5043600682bd070e2a6c5c2405d80d601d4039886f001a02dc37f82bd00ba21b430082d7094e12fc086885085af007405b806b08a200b401388a8857f0af401680290fc10af6002870a80c32f2403042a996920182137c50b00c10966479806084930b5c030423991a6018211bcb3100c108d64658060844310440304217842e018210ac21500c1084e109806084370f1403042198b9201820fbc54700c106de2b38060835b15ac030419d8ada01820abc5570aed05362b48060828f159403041458aae086a089c56100c104462a2806081af155c1e540d58aae1732028c5570791007600680b70dfe007436c8051000a1c2c035802d004e035437d80d70dda15d41f284b3097e1bdc086c96710f5035e06a86fb003a1b6402883f50e0e00143858075005a00ac2e58b2b16621c0a06ac0b707e601cc0168029180502de002870b00ba180c374405d800a01da00ec005001a0174028870707e6001438580b711d61c0c2b486ed0c06003406a887b00e61bac378801d0dfe14944be86fb01ca144c58c8379136a2a1c5d440d5800a1c2c0398027001a00a434e86ff0a4a10fc4be86fb0a26035425b86f709d214ca06ac00d000a1c2c01480270d3a1bfc18f8119034e1b542ca84f10be502de03a805107ea172c016802b0ac20184475870680bb01dc43640518b9e00de002870b001a01dc5c2400580a21af402886e1001a1ddc02886e105b20014374806b00ea01cc06b886f001a035443d87010bce06bc1ad887d06c60ddc1bc81310a521bac378805d07320b0c36c80b70152228c08881d703c60c0c4258037081d02de00680510dc20014374806b00ea01cc06b886f06b621f40d782d901aa21ec380836300ba0e6416186d905360ddc1bc81310a52206c42d86fb095a0394376811105da) (q (ReplayFast.packedGroup 6 0x16cc17f86df0f020ddc1bc837106d214ec2b685290d0603942e0830909de0d840db89470e9911ee462837706f20da428985f30a6a00ec299857d0ada10e40728cd30a5104d628984f1107a2e8c2f98533026a15f421c847b0a5100b63c086df079a1a743c488c506ee0de41b4851314e61a9426c84f109ba13b439886ab0c621abc01685950a8d00b63c083770f2200b442446af8a26231417f83e306061564247402d86e21df42d982ff0af617040a384ef061203943898b7b019e00b442c46ab8a26141428d8a030a521a9c34c85c1088e0f0429b84cf01ca15b2352cc870be600ec2ca859f08791a76462851308a60bfc2f2469b90e60e64168849a8c6f23142898636884700ec229846b138a108a348c8690e2e0c3c387403b807614d2277c1fd06062c5408944278b6e280c21383f90a6613bc2b6467f8afa171a324c223056e077c4e586a28c77144c3188c2087ef0fdc2e34637840e0f8c17fc5e305fe122a1f1cbfb06110e3e02484b50235020e1c7800c810302040418536807702342994035918a1b4c39b8b0b1496144c1b4837906ee00d424585e308b611641848a73040200ec1f184410c620f6c116801b10621a140f2894706c10f8e39b803b0da6141403485610cf21b141f185c70b2218da1f1c43f168e0f8c5014637856e2b2201ac36906ee0de436987371616292c28980e501ce0bfc18186330ada142c282806909fa2c8c34386790d8a29cc2e38581067200d441881c703aa2b6c1b0433984560ce415b46338a263144318c513187918ae10884788c430d8c01585fb0bf20c1403f857d051a226a042c0fd010a03fa30fc3770bf1185e27984e106e225041b785fb158229c42db81e38a4e1aea05dc1e30176228a309c0e501c22b3c27e4287955e326418280dd1025071664382310b3e0fbc28085850cea0eb40e28201048a0a1c18243ad906207641708201038d08c66438aa50a9a0ccc1d68584808b0c6c02288df089e03640fe8ab113d608c2306c1e71435181e16c8bef136e0c22302c1cf08f1180e20884788b7b034c2de45ef8ae60cbc1f445a986c615e603f85788a1f16a4287812e8bdb1d6418785fc8bb3074c5e541b5843626320d2c1a5036a00a22e6c32f07cd172e103803d023e311c4e581df053a0a9426845c986ba1e22016c12b005909fe13f802889ab135422444ad84361b940a384ac8b7b0ab423c45b986561d44037c5e700dd16d61d885b18d2614022a2c83109f90216042854489cf295c273439594ae0e52150ca570541164e52b8592849f295c12745ab94ae21022d4ca570f2d08be52b822e886b295c21a45a394ae291a0b0ca5702c1167652b869a84e3295c138458594ae20aa2bcca57128500ee52b803a8aef295c40c456d94ae270a2b5ca57104915a652b8adc8acf295c5d4456594ae2e022b0ca571029155e52b873a8a8f295c516454594ae296a2a1ca571555150652b8ad08a77295c554452994ae217227cca5709f10fbe52b83ee8a4f295c30f452594ae1aba290ca5712c5146e52b863a8a17295c31b450994ae24e2034ca5700d1141652b86308a07295c4f4450194ae249a27eca570c4113ee52b8a1c89d7295c4f744d794ae2302268ca571095131e52b8828898b02fc17744c196421fe225dcbc70d3e292c10088ec86030c042af402794ae13a4643867d004d074606684b90976074426044c388c2210c0ae44c18ea221b4038879503ef26740fb41d18976033425c84c10b12165443681f511020742260c0cd097612e443680710f2a08740dc87ab0dce0ba42a7854d14c2006c00544bb819a12e402380cd10f601c465744b98e22011c3b444b194ae1ae435b86970b6a1aba257c21b06ca0f7a256c32f02de111410d8111114912a60d9811486ff086c3724005870e00120b0c16106fd0af61c382bc80d715cc03541b1863606c2252c4ff109d0f7619683dc894714a4306449b8a52181a241c529098911ce2948508889714a426144498a521492031c54300c506d60da8062834b069403144458a42018a217c4fd00c5105e27d8062836706cc03144118936018a207c54100c5102e252806286cb128c03143558976018a197c44b00c50b3e29d8062858b140403142b98a0a018a156c50300c506a60d480628523181403142118962018a0f8c60300c5073e2578062835f06bc031416f895a018a0b1c02b0675024e25c806280fb01445a9406b85a2120a031c42f00fa1e340318a6b00d601f43c6809305f62a7c05481628127024c3ae820702de1f540e7806304ba1f8c3e386fd1372074c0f2878d03e21c9401e8c4704220d945a5867b056e022c64741f180d6128462b816f80d6024c3ae87e30dfa0f3424e829101e607c40b7878c8523024c3ae806b079a11fc23087c70dfa1c941038907077e1a5434882110aa6153c114840b00620ec2108c1e703b21a8c5578be483e7128443241f183ca154c45180190729058e39280930eba1f8c3e387fb01ca058a0e7c09308921d7203ec06306921e8c1ae8c4280d7018c03e87a3188601ac40288ad0fe501f61088063068e1edc1a6874300fa0c445358be880fb01ac4028291100e1fcc049875d0fc61f1c37e872515d20cb42ca8bd9154a17cc26c815d02fe185c057846904e101ae03581f30e8601f43c681cf062207c20e7c4170f6d01f60f981cf0e85) (ReplayFast.packedGroup 6 0x10a426741138e960fdc475877880f30f8c3b280f30ef612a43a585370ab21dc403c807d084d01e61f185590ee21dec1fc82a9035a127c45f87730a262c6452585f706c61ea42d98113022201e22acc5370eda0fdc54d87788a6f1dec1f183f90a6e1dc459b88950ee514de59d877a89530fdc3bc877b09521dc4475853109261db2298c4b3029912f60bc844889530fdc3bc826d07f1124e1f18765043a0fe436d87c1090b16545b88aa5166a290432b856888f716544bf4423978a21f21f1c77b07c6108c3b884e908970fdc4e044238e2210b43bd842300ee1da422588790ec9112e18f84b70e960b641ae872f034e2c4408d80d9005e0c1c1b18399053625821fbc3f70ef510b6067872f01a20d743b2442388461dec21685750ae22db43bc85bb18a612ac4f285f6885b1dec19083f9084601dc3b4842d0ee212f4300877317321de2216c26d0c021de2213c60118a5108e3bd832108461db425f82a888471dec124877115360fdc3bc43f98ef60f8e0f883e287ef18041f1c0770ed10c8e10884a885ff0294072845e85a31d8c1878bea856f15cc15b42c1980a1cfa15bc04906aa173208cc04906aa046211ac291101908be0dc800c845b0ab4561422586ca08820d8c02d052100d601680450e1a039401a873115ce1cd414881b117061d1a0d8c0350e620114386802d0da6039457388df06f20ddc1768084806b011438680e5006a0da40c185f9061615640864035806a1cbc39a8947036100d6022870d01ca1a7c39a82e90da61cdc016825d006a0d84342822514461cb2112c0e5154a153c0e981e705f620c405482e30f3500d639a8595006906c63968135978a1b5204fc35513bd0116022873101e6027c39a83570e5e31a40cd409f805a0114398831103660a443a388570e7e2ba409a836307320a6c5dc80a9126217c451e85d70b76027a09ac02d008a1cc418882910e8e215c39f8ae90bf228ac2db8bb9013f1b4c39b80a9111e1b540dc8915075e08ba022c02d013e1cb437789bf03660d6c39782c3133e0d8c022802a819306c4015409f85b200b404f88370e7d027e4a680a90dde06cc10e88e505b203cc369873708c208443038201013e006447b409f979600d61488746805b144c462836906f20ddc01682d914aa23fc04080f306ba0b4426e809f02fe14dc17f8af9034e1d1c06488e500690326016835d118a0dc4040809f15f2069c399851305b2295407985f706d20de41bb88ff05a213741ad872f0216092c0bf853705fe1d1c16085b306c61abc11a409f805a0d744628369188a2314016808106b60dc41b185e707b6027c2e783f7006a2f5401688a30a260f8c16c808101e606dc230835d118a0da41bc837711fe0d6c31d853b0a0a18fc33c80c9056e00441164035805a144c2fb85b306ba020407982d911fe295446280350e5a04d439c8637064618c40a384ef04490fde4628363005a0d7404085e707b623942f388c506c602041ed83f7005a23141b8862487ef0aec3e0802c87d71d1c3bc82d50f4d0f8e22d80e709150f6e134849a85ff144c221842714e50b4601d856d0a6909a618d860e836f00b4462837106ba1a7439f879f180e1f12040c02d05b223fc52a88c506ee0de428985f706ba020434e872101ca124c1f1895f0916123c03483db08f611642ac866b0d8a0874276820f140606ec1fb4081805a0204462835d06e21c54386835b0d5904d61bb837906d2144c0db856d12e60fe43554081810200b428985f706ba0b6447f8a55118a11fc2f383e3079a11ec2258886810300b41ae85130bee0b6447f8a55118a0dc405488a306b6122407280810376257a040c5130916116c24983e301fe14ec01986a2805b144c0168081163900b6168802d026a0bfc13480e50102133a17fc8bd10ae1cfa134cccb0e4104d628988c506d20de4016813505a20ddc23f8c1f183617dc1f18081099e25cc18186910d4a13b431986aa8317062c39a40818a2617dc46282ff08fe307c168802d026a0ddc1b88369036e00ec040863109da137413484850bc909a660d848b0612116c2ac83c10d2a1a6434185250cda16042be836104d206ec10781df0d450f8e28980e5092606dc24742d189e2144c2fb88c506f2144c0168c1b06ee00ec28286a70a6a0634299847f183e04d41b481b7099e25cc1818427088e0fac2af842c836f144c17f837706f210a42ac83e2826b06dc462837706f2144c23f8c1f183604d42fb41b7884606dc65c8034836f108c49a842315f2027c0db82d10bba13a42fe41b78a26306c23f8c1f0846027c53985cf118a0dc41bb847b09d2137427681b70f3e18dc60388490b221dc2211caf914e623141bb851306220c3c01a869b07b62e542748422806b00d439643db8a26231417f8c1b08fe307c1bc87590e4211ec01e80e501fe0404249848b061214c422d83db0032158234dc5e7079a11fc57c831108963352307c2d1073106de39689350eb1027e2f3849a805b179c24d87810dbe00b43c18a73118a0de41bb813508f613a427684dd0e620dc41b483630a2606dc29b84410a7614a431f868306c2183c38980e5013d183e3bf85e7034e1a6c2c8874c836f1e0436f802d0f0629cc462837906ee04d423d84ed09ba1cc428983690efe0dc43be83630bce05fc0db83230c62064c389869b0c1e1d344d28764836f))) (q (q (ReplayFast.packedGroup 6 0x19fc105895e833713742f8819a84470b6400480ad17ce037421580fd11be1964145851b00d219ac10785e508ba06c427681cd8a5a14a42e085f68363321c2f9859f0a4103ee16c84d3007203ec2c9419b8bca153c580863882e30b6426984610ed61b6c06e817101ea066c30e84d1176e14444a9419b85b207742a7858f0be2261429a417185b2134c3b588a3020607742978bb709a1058616c84d30ed61b6c3a587c1007a2fbc5b8811f090a2bbc10086a30ac21de434a83c900960f0a003c30f000d03ae211874a808306342788911016a040429c80a908820bec281881e807f00fc2ca877900820734074c2910ed1029e33484fc807f0104174803f0e221dac36d854f0a9a074c1d083ab07ee1dcc07280a70bc6116c23e8309015206ec482800a814f12341e88c9a808300fc3888765014e1de436d8c0100821dcc062c0e517ae257c14580e506ba16541bc8969010901063b2835d0e5e1bcc0d7803f014e1de42ca82d908c21dac208804117620ffc2f980c500c614342fb85b7099613e2062c415059e283c0aa40b3827a04ec07e40a785221da402bc1cd1801010620884451652125201fc0570ef210b401f821116c211da01fc0410ee6015c3bc842d01e62d7c1d58595087e17544bf82850db6153c0e9803f01662c8c2998c3d014e0e3409d80e90ad902ce3b586db090202cc15882af0ed21d2c4b28bd10ec902ce28a8cbd0a11029e21f86db1646122c2998c3d0276178c0b08306807f10fc2ea828507b2158c111803f0c4e14140748c1c80af01043b9804b0eca034402087730ed61b6c02b8ae3127e0ef4106820b0ab611f41d085530a9a0f5c47088e70b3e004c287405781a218aa025c07903621bca020c4a1085a11e2013c04b0cfa1dac01380410eca02cc06286db10621a8c32286b901d61de403c80c30e5e02fc38882d901520e141a485f30de61d9c0d389a102a605640d8812b024e1d5c05381fd006e069c03c85e70ed61b6c2bd83ed0afa2ec421480570c420f6c43e80290e96094c1038219053103ae0208765004e0b640b8802700821d9405986db018a1dac0258ae905b217cc2c680a793a61612020c19b070e0ba401380a90082074c00b80a708ce0bf417983110e2202e407585e485fb02bc05884930e21029e0138041002e074c053874b03361dac36d80f708d613cc27a82710e5e02bc65a871081ef115c21340418aa6153c01380191332165402081b7014e1d2c102820101ee1dac36d88310d8219fc2f282fd0bf101061d380270032029c3a5899903360e1c174876b0db60fe411481970bca2abc075862901720102213ccc504e103de01380a70e96081c1fc80f70023004400b822887f30b8c5fb40f7814e1d2c103819b070e0ba401380a905ee0c4438880b901ee03ac18440f7840e02a407b85868337029c3a580270ed61b6c0cd8469064f13cc19982f9836e09c20cdc0a70e961da43b586db068e066c218846b08ae0ccc0e2419b808e009c17483590ed61b6c063c467003206dc2f280c705c218f2053c027014e12e418a821d01520be2075c76b0db60b7c17080ea814f0c3c41d8027804e22ac013812907f2109c1748387064e1de4013876b0db61cbc0538711086a17cc1b0868516be11bc33840a7804e0fe4053842703360c3c1938779019a027c6308b5e886b0b7c30b85f2811f175c04785d4884f1d94013892087f3029c3b4835909721da44118c00864f118414881330ed1066e0d7872f025313d42f940a7804e17cc274812901e6029c3bc84610522066c3b44129804e17cc27480a708961de2053c0790e96009c3b586db0be613a427a872f014e1c4425c8047035e130c19683270e3a0fe41b086870d02109c070812901fe0c1c01882e105c61842213c4350a16176c2b1808d02050fe616c80bb098a075c3cd84fb09a2022c5724327804e17cc27a84f302821dac1f78689064e0cb40238360814f009c3a585f309ea1cbc27484f309b205043b586db0352252c5ec8b5f154e2a943b684630eca0d5421385010b0a11bc3978765019a173c0a9811d014e036408a831107f1109e2e78a4103a632d41fccc9d0ed10c9e16c876b0db60fe428040278b2a163c01341b785c60c9a013c779004e11840cd8769036e1d2c148833302821dac36d84e912a2003c22b84bb038906de230802700f205043b5842703361da436d850108de191c3bc8711097a0a4403581b712a207f422b8756897b1184013819b0ed21de46308bbb052111be2f182e105c621c42374493996a1cba013c58f028203cc25c85950ef20a44213876b0b2a009c1f786890a4a011c36d8bbb12a213a41d7854b08ae0f4c4518585031a064c1b0856504122f1a013c5950db61dac21385250ef2124c199802714420b84254c53b0a81124e079844b852212e2214c5f70bf20de428f442789e629fa1fcc2ef064e2b6a089c49d0225023e047856a87ef104423a41cd86b2073439743e38ee208863b281cd839a211a10dc511151e2edc01d800f0ad9044e10d8221097a124203cc0790ef60fe41fb84a30626044c397844b09d224d43b8411387f213c422540798eca1bcc1fb877907f201e4136877080f31dec03c831d0e960f8c0798113084e2d4c1f183f70ef20fe41dd821b13da1db2213c77307c60fdc3bc876507f22c641bc80e505b21d2c5098a870926) (ReplayFast.packedGroup 6 0xebc0e2407b80f61d1c3df807b0e8e0c0c1ac87ba830f061c013417d86c615e40154107894231c203dc10700f61e42083c35b020d045605f846509d2255400983d2820f094c4ed407b80f605f2041cb39156501ee041807b061e0aec3c840838f4e01ec18783a280f71eec1a1879100f61ca402380830fed01ee03d83150636107203dc07b019a1e4417e880d06861eec0d380cf03d21fda03dc3050f76069c08a82fd101a0c5c3c88337004e01ec1b189cf057a041c3fb849b06450cde18b835b0f210c5e18287bb172232d20f4c35b02370af40134115878a04543fb83430f762c4406c88df06c601ec1ad8026822b0c5c08a811b01b201243eb83c506861eec4bb81e91102291446f4317834e1eec182c3430f222e4417942fd8796179c17e87a902fa0df2181cbc511190bf61d483a285770d6c478424b8496009a0b9c28d051e113a0b4c16b02d103c616c88ff040e0aec4a6406d82e603c403683f085ab0d6c64a42d3873a157a167c70d01ca1d02165c4551452192c29042bb83ca00441ca4283844e065c14182b580d22bea158cc47153a0b4a154c34f0e2d0a6e18b80268297052c013428b915e009a12bc9a111560b542c481a100b904260728b450211095624e842084a70aec013423b80ee0aaa118c837100108ae24f835084470ad4387422190c61c5a0f1c3570efd06f626e85d10cad06d6276859a810f10fc29285290d2a0f0c1ec808708f5068e0a081e314e1053e21286150679044e28e85fa81272edc01d850880fb01f40a7879080fb179c03b877f03e201f43898093022612dc0d1407d812601f40d1ca9b0f1101f60d1878b01ca01f20d1c49f022501f604980f30bce01dc3bf81a313da1d3418e807d0552127c267878a80fb173c04983cd00fa2eb20d1c5cf01e6024c1e683bb18322d4c5d6418589d2062208bc5610616045c184409382261e0c253878b09661e240c2871312ce024a0c4c3a7066603dc23541858f0612fc08941818596009a0bcc1bd03dd05860b08abf0891058603681a302f22de20a7c5e70c0201dc3bf411382261dfc2f3834719261ea2089c601022504e601d8bb70879045e557853a82271e442ca81130f1215341d0884308e9044e3c889b509d207c207dc4e91786195c11840eb865e051c25740e987ba0c3c1a58a24811b00e41ec808d0201038e1de812f091e11640718528818b14442fb40b789b611aa03cc28f18ed013e20886b280971154271846a808319143ab403f822a013c08b4027807e01e4020804b0eda009c3b8814f01f61c4201fc04100961db40138771055a01e41a48767007e044c1b1807905b201040138771029e1c4414d894118e21dca03cc2230081015e565856080830a2c39780570ed20d743b280eb00ae1da41ae87650bbe1c44025876d0ed6010403c8ab5031202a407287730822219203cc76b00961db41ae876500ae1da42ef8711008200f436d8079121e060407f813b01b2039406e87730822125428685f30bf62edc2fb83030a761414548822b0cf2174c3244079807a02a405a813905f604040e985031521010601e8040809701e405b8773005a012a059c21d053e2592025c0270ee202dc3b980570ed2012c3b282530e5e177c38880e501d2165405985f28097009c3b880b70ee6015c36d835d00961cbc3bc814f018a1c4205bc0b7093a0a2a05bc18500ae1da4013877102c206d4397822106921d9c05b8391167220bc5d881138676095c43e40b780ae1da417e8779030a009c3b88161036a1cbc11083490ece02dc1fd84a502562ce429185e906f608ea05bc18500ae1da417e80270ee205840da872f029e1c4411082d909a60d243b388810ed6044c15885ff04aa02dc2d482d68563009c3b880570ed21dac36d84d90a0e17cc5d8859f04aa188405b41b5804e1dc402b876906ba1d9418782b082c31d2c1678765004e1dc402b876906ba1cbc0a78711017611fc1e6876b0db6058414381b4859f1d2c013877108fe0f3402b87690ed61b6c17482210bbe1cbc38882cf08410bf617e874b11d62b8a17ecae31456061410e83cd00ae1b6c1bc83770b762c7c047858b0b2e2864521418580ae1da4148877915c616ec58d8ae30922015c3b482910ef214345214165830a0de40b242f589e224ea074c77900ae03a2167c18d157a0a1e1038811120e2f9c1df8695050e1a8c557828f03b20c240cb86128563015c3b485df0e2206343b582f705ea21f414f80a90842074c0dc8207044e204414281ed957a13ea0dac1b5022505b635184a880af009c02b877082cf0b644af844f02ce142427e866f0d4607b419b416581c2059428b816c80330ec400c801502050a6e10884110e222f5c3b942538eca009c3b8816f0b7905860b082530e22053c145c0270ee1094e3b6821d0f82228c05482d90db613143b886410ee61274519847682c308743e0807906921d9c16c82e90bce1dac0138771029e1c4419480bb143e058414d81af07320d8c015807f0a81053e12980cf08f213fc283814e84a708442508079005a1dca0bbc17709a9088e01383e282e300b444d83770a2217e4280828d0b8a1a5c5f3830507860b84418856900660f5a07dc6db0ed601e4013877102c2087411182d909a600b40cd8c870be6003c2ca859f130a00ec2998535176e17ec2fb851b0a1203ec36386a302e2)) (q (ReplayFast.packedGroup 6 0x1c3403680450e8101b60028735008e1c34205873106ae025c03688230e59025e2868a9280db0da45b24031800a1cd4023870d06ae0d4c39888230e5a0c1439b86d30be20ccc0db81c5084e031c0a040058e6e00fc3a48387000a01b439883110e1a0c3c39686d30062267440885c1012e00d42f883610d16053421883a7050d053639b81b0812f17cc27984e106c21a2c290406d812e01b445581b305221d1c2dd8a2b06c62bc41cc409780da00fc3a480050e6e1b4c38680350be6025c2a7894b0a9a06dc1e7828708c631ec005409780da22ac148874700df16ec1338b8280db01b42ca874680db001439889f50b12001439883870e6e1b4c07985a10b1e167c0c086d50372061c399829109d2045c53083af043500161ad8005043a00fc3a4811b02fe01b4386806f034a13a408a8535125222ac21d8b1f0b1a2862037c3490e660dec083406d836600fc04d849a800b00fc3a4872d11d620444d787470bea00140bf8b5d052100fe037872d007e01f44a381d0807f059c0e7814f007e12fc0a6403f8dde059c0a782ab0e8e01bc39689bf1362179c39c8a9b0e7e30bc4da84d9012e01b401f4167839e01bc472814f0e1a05ec39f853102ce1ce20e7c2ab0e8e01bc475872c829f053c18f83190dde01f20a7c06f0e5a053c1558394829f053c39f817b85561d1c13685e700ee07c439a414f8bce01dc39a831300fa1c34037814f0e7223940b3c06f0e5a0b6415587470da6165424281cf05de2cd43e885f2829f179c03b8735062601f41c882ab0e8e01bc39685e700ee1cd40f8870d0e6e1b4c4df816709ba13b40a78741059e2c645438379140629ca0b3c2ab137901be2f3806f06420c74386844d0e6901be0b3806f0e69059e0f881670e720aac3a38a9b0e7e16540bd870d11aa09220bdc2ab0e8e03a40b3873915361cfc65c87330e6e1b4c079834304fa05ec115874082f711fc595851316320f1c4da85f706f216cc2b3823700fe085416b416782ce14c439f8895112e0d44386416785561d1c1e68b9911b1042e22080c59522287c14082b480870d742cf858f0be21654369873706920d6c007806905ba02b45b882ef0a96179422d845d014a06c429280fd01fe18b434a8093032614bc021817b07aa0f0c2e280790bf101a6007810b17fa1444062828f012600ec03486a30d8a059c10585c68217140416d800f0a4a024c27389d91309041e1ad829b137d026e1ae89bf06b6026c155835d0e920d6c0858363006a00143a081070e7d042e4df835b02160dec14d41a186b606041a483a3000a069c0d0871503ea07a449e82be87470aac21941a1834e068438a421b843616121cac8eb0e8d00960128906870b0d743bf438381560f82143c287040e1832131c2630cad0df606f80ab01f9014602880ee8557173c037860105550d464b38740869f0cdc3d4434386b601f219bc3490696074403e432788be1402050c0a10c690c8e03d8760862f0e9c13840b188ae02c42364285850a2ee443641df832614ea0e8c1df00de07442b782ab0b9e128a181c2850019095e068887a8477093400641d18bce07c411d81d10f52003408682c306c628aa0e8c34703e20c5c2f381d10606095c18241d1869a074439a431783e20d1c6324305868e2e720efc1df00190c0e03b87b284af0ab40698604804f095c01342fd9986009a096c12d004d025604a802684df09bc01341a18342009a002c005004d096612c8026857f0afc01342cd975e009a164c487004d0b1e4f8802680e301c401342c391ae009a12ec25d15590af64cf802680eb01d4013407380e6009a15dc41f004d017602e8026856325d401342859162009a02ac055004d09ae135802685070b34013425184a2009a126c24d004d09f6161802683f309740fc427b84f6009a13cc279004d016602c802684ef09dc013424784fa009a0fac5a5004d07a62d3802683bf07d401341d5858e009a0cbc2c9004d022e040845110190206040808b17be1eea08fc34b048d022e394807b0ec2251c0458026822f03d45cd8bba81eb13a44e38bba81170c4450640818fee01ec3b087cb0e0a02040458189074e0c9a045c7050f9601ec3b08031040e2f9c40880f512020c2c170855f01ca03841df82b10d2a0a1404586a281eb1c143e5807b0ec200c41038811051e03d407280e1050e022e0238a05153a022c15a40f5840e2f9c18482e1022e2d1444e86a28063081c5f3881101ea047c11481970fb600c43098ab706122abc08b411f840e2f9c0ef81d50d461a5408f830b0abe03941df411f83aa081c5f381df0d46045e34a855f077e17d430c40f5840e00f408f85cb188e272c0ef8ab7054a0a744188b2d09f902063fb80470f7601ec3b080f303d21d1c04081af01ea13640ae88b9004e042603d89470ec103d6040807b0ec21fdc07987cb0e0a03d43eb810907061ffc1b280ee81eb01ec3b082bb0fed02063fb8081057a1f5a040c4e9001e020423685e30505020607980810ffe13a45e1807b0ec2003c3e58705017a045c06c80f507ea2d7208bca87022d0af603d87610fee13a415dc7cb0e0a0622141c4e9178601ec3b080470f961c14199867d01f609c42d0854b0cc615841418540821303942d7898105c20b8c1e081090d2a25bc01886a283d31fdc27a80b902822f0c238834d06be01ec3b087cb0e0a) (ReplayFast.packedGroup 6 0x101c0f6413196b604c42a4875082630744155821d02c2081c1c4822680b704c402d400582a200120aac1550009054e0a9800484430ae4002421b885e00120cfc19f0009015602a8004835706ac00241a7834e0012066c0cd0009016602c8004842b141c002412b82560012093c1270009050e0a1800481c7306c07141a394de068a049c00f0125021651c8084823f047c121414b83a2052a104c39b0b6907e61cf82ca816f115405b41f583020faa0f4c1d1058d075e0e88baa839f0744444407b80f62f8a0d0c1d1034107163c281b8826704cc62541b998961eca0d9c28914010086010802312bd06be6078004804f0e1c1ae8026835323ac0864027804e00120d0c2c7062206843d48cb10f7906861638311068e1ef20acc159000900c607981a100610696188828a832b16b40b4418b800a094c3d4417d86ba0d241f5417b81021072021c2ad008505de27f800482e70d6c1ae8349074600120b5c13312961eb20b4c07d0f25059e040879113421fda0b0c2a304ba1eea077c18b0ea100de4a785f309b20c8c23086d70ea613c409e835f027613dc1ae84e50e9a177c38786cd006e06e4077854d0dae1d4c1d0801b07ee002c1be875a81df2904077857e82b711f417d83a10bb1053e3b1806785560c8a01bc7590e1e0de4089875b00ce00dc2cf85f309b213dc30180d381a60012033cc870b1e136459383f6806f0de40708ca702b60de43a9806701c2044c117816114560c8c01b85270dae161431a85e505be1d3c1e785890b42053a0b0c5250cce083c185411585be147c35b864d0a4a04842c087ea80e71c3c08a85b900e61d8c36b875302c2063459982f509e2137c2f98c870b2a167c09a859d0112323a0b0c1650ea60014423875909d222ac5e185890b42253c0c08277047a321416f83710fd62ff409086530361045608a829e826b11040b8411585e2074c2d088ab0aa21d62039c115063201ca08ac1d1022a0d5c3a8411590c215bc0fc81d080e7179c18982230ea100fe039803f00fa0aac1a2408f87de19d2039c07304da023a07bc26f001903d60b48396811f07c4039808f00fa179c03b8c4c81db06a4002408f8bce01dc079822103e207442cc88aa81071fa400240738bce0aac03984bf096e12ac3e987f7185a2cac08640738bce01dc03980830f6608b42f3807710c61bbc3bf407980f205ac047408383e201ce03985e7066e1ea4041835d05a9020e01f807c80e70aac25185e701e603d4076836301ee0d3c155887900fa0d6c039817706ba0b3400283b3010503de1b182ab094603dc18f85e702c20dc43d48073822a0aac18f835b06ba00140d38ac3094a141c1cc8ab304a201ca08ac87900f903de155807b01eb16542a68595074217cc26c84f108ee033e067800481df158c08140e983ae08044518ae112bd01c60388004818f0ab4002409b83a6211c002409589d203d423581e701ed01fe05480d3121e04ec002404f835e0012021c359000900fe01f8325000900fe1af81d0806b0e1c18d88690e990016002873f007e1d240278731012a04d451280350e82045439680430e8e23ac188870d0e6e1b4c2ca85f309b201fc1fb8411074203bc21083bb15d61ce203fc4070cae05942768547052a0abc2958554809f010c3a3804f16821cb2027c043007e0254002873f01d21ccc027870d06b601fc15e849b036501fe1b1802b0726237c24d80d9018d013e02782d909a5013e01f8749000a1cfc03f8363009e00d43a0841118e101fe04d8166809f00fc3a480430e8e05cc04a80e90e6608741c380050e7e1cdc3698363005601fc01a816512d62ff416c817d089e237c3a080d901ba109439c843f009e165c29482090b0905ce02189830e8d059e04a80e902cd041e2db8086813703cc30a809b007e1d24002873f006a1d042088820813703cc30a80430e8e025410e803f0e920e1c002873f0da600d40b281770e82126424a83bb093a1ce421f898307921654027c4190ad6176a021c0430e5a04543988107012a0a440278733012a00ac03f89ab02d21b4c1b185f902e613f446f82d9000a2ff4018870d05fe1792021c09500860e4404d4043800a1cfc09a80950522289439881e5129a02a4018870d0176010c2a8409b821a001439f803f0e9200d43a089070776026c0bd86150932125c0bb841082f7013c0b3c33d0e65026e04a831101361cc209ac35b0e6204544a3872c822b04d404a404f807e1d24002873f022a00d40278740822b00fc3a48a530da61cdc1a487310b9e0254002873f0696289418783110e5a1c3401a885f15821a7c5e3899d06da08042d580dd0e821434288837f0542186c39c83ab11cd031e108831b0835025604a83570e69025608a80950b2a1d1c2c480c7144a00fc39a834706561ccc0ea814f830e003204ac0050e7e00fc3a4854d074202542f984d907ee00d43a04095812a04543864095818e00fc079814b0e6a0a4c063800d049a06e401f81950152040c51282f101e60ba408687370da60cac10e82c306820d8c0ba88e9012a093c0a6c58904ed045606380050e7e04340688115197e074c396855313720e845828738822b031c0028a9f0e7d031e6198734812f333c27c8403116501b605484690bb20bca022c11502fe0172018c09b0ddd001608680050e6a0d4c01888ab007e1d240028735008e)))) (q (q (ReplayFast.packedGroup 6 0x2cc5c980a9162609dc51c8a3f12a207f411e85850bc6071a042c4e915be17cc2c7867d005a011c36f878b054a048c04281b0829b13a456f802d008e2eec05b80a9036202cc345878b02460d82090c4e915be19f40238cc7054a04e40d88a190ca619dc345855b0abe04841b085c50416090c17241458ae6011c0c0871317262c4c0b68047028a053445540e18646011c0c08045004f011c1a480270e29002e06c84e90646011c079831b006203840a783a717fe22ac08b858f0b3e1b7c3c0800f124a244c23580b7036e005c2f181f903621494005862d0d2a024c0dd8bdb061a33641e1414f8062011c0c0878317260b0c36588ab0b120d340c3879881c30c6c0238181059215cc02481c881b32be403340858d160d82033c0d9029e019c02381d1010a05a4136872103fe08140d686f50f8626d427684dd03da11fc11285bf0b6e1484292869507860f2429d851b01c2237a112c43f076d08162ca88d483ff053c033804703a20214099813102d209b4390831d0fa615d40ff889503db07b43f841ff80ce1f0c09985bb03fd07ae2e7849a829f04cc0988047029e001c0b4414f8ff202142608380810b021406cc14f04da1d62042c08500ce04cc098804704fa06840b4826d06ba069c51882bd00ab00ac02a800505620b02042c1330ff2011c0d08169026209b4018832280970c6c0254047808e0432037c2a9010a036407282250f69011e037804683c721d43a841e196d214a20edc53b0bf505ae16881308213252c3ec40c583e204c2048c3650841012e0d382ba808f04240628291008e0d7c0f04047809602440238b5a8123012c02386e70f5616842a785f304be076c0f584e109e603a40db85848097012c062829080970aa42d0804b06ae14fa025c5a1018a0244025816b049e06e20b5c46102d5012e0488315018a0d7c02540c586be03120afccc7040e0b4c14340c581222ef40f180c501e608b4102815f1071081604885a10152034c3e186f50eb217cc26e84ed08561644102422d8122078c18782f70122078c1878bbd01a617f2062c09103c62ef42d0820f045a03140af8550845b02445de81e3018a1c82107c0cd01a61c820f1cbbd03c302440dc80d3151620e20e2c09d0d9505b6387809d10f5057e0e981e100e60bca091c85f045a1a7a064c37106da2b045fe884881230d7c048835b0f220d5c14740918b4220d42d082bf06b6032438985f309da137445587890f021b7c01681650f16048c12a87830a9e076c0f5826104ca097c0af80910b06170c05385448123064c01c84410121029e5f380dd041e1964053415f97e616140b880dd0cb1048e2d085f309da13741a588ab10720f3c2a681db04be03a42938525041216143288be701ba048c10686590a8503a62e0858281930afc1ad81e30b421e4441a88ab0f12033c0d3874d069600b43be878b0942032413440bb85b203a405d816c827f0bfc280412586ee131a051c1c50ff1014e17a818d107a13c41a68abd1222288407e815f04ce167c22386a90c5e1934029813f01460492039c30f00e50b5618889fb17050b36166870f0e420b3e06980b2859b0a7c161414382860cfa078c1e501e10b2e3898349091103c64dc80f0858f2d9c2af42c3870e096a15fc35b02d10aee067838e85732e4c54f404d848e09dc02a8145009900560c680b909d2040c1e980151775099e32b8539190e099c2a642b38b6200620e7c0d3039e0bea156c4f1031a14e464380b9125622b433e8141156a1672087c0d108f212d423e8857021e032c1da42a381a20a1214ec34902d1030e061894c852728c43c442638d1e15320a5c1d103421caa060c35901a6052a04fc20b0b09012e07680cd013d010627a83a700821c5c05c8470808313d41d389250f561b9c079894b08d611c402580b10b1e167c2f180c11332135c29281bb0081096e066886905e5056e069815a826304c43de407186a621fc0388b02844703b4111412b8256049c239802904960aea11dc12b07f901860bb8060800b01540ac8005025611cc11d82ba81f3069c07c839880c71fbc0314223818e0844067822281f30a4c03a40c58622033417b407f82ca00b403f858901f20314054891101a503160b2847d09b20bec0e98663018903e601e83a119662e841eb824703a603e203fc5f309b213c403f825a840b1404131829d040a2f9c56a426384c61ad456982a2854b13742888138854714a42c280dd150d098e15282630a51094e0698227018e11f40b782528197085402c81588007000c00480ca84bb034c11380c702de097214ac2010b0902160428a5d01f90a4e093833c851f0a443bf428b8a3a14644e4851b0b3e0bac0d84011840e0fe40088acd0d2a1a64557864b0ead04e60078138850310dc297860a84df0334179426b986a1ed2111c2530445099e200820884bb11f423c8cb3081e0562113c0d3044d096e23e825399660562127c21118ad09261a6879484730cbc0a383e8846f0a344738848845f0cd452c85fa845b143406c8238845701540ac415582aa09ac19f417584a20fec166833b02ea096a113c0c708f1088e06780c708ed07fe2ca81b50cae0d241ad85d50886175c20c855d0566082c33d866f03fe1492098c1310e3d07b628981ed0b6617da0f6c0e50a262c64277895e817f02fc2bb894882c304ac096886c82a3) (q (ReplayFast.packedGroup 6 0xdc0d1405b808e041402386730482149a02ac69f06e20dd411740438086000c099871f00aa004402780470086000c09985950be6136402d874d00ba0d240cb80750e9e049c015815480b7016c2ca85f309e61384008804f0086000c099804702361c4c02b894b06360d843c18a070231016e2ca85f309e613843118595195600440018133008e015c02d83608087010c0088047000604cc3a88823055201bc33e888117261eac03c85f30b1209dc11e808300e21e52041c85f00b6133417240798086000c008804702661d4441182a90cfa1eac270805b010501c60c3886c80df010c0088047000604cc3a888230dce0ba454d85950cfa1eb42f984e116be015c2348361149e00e4037404380aa011c00880030266010c14f825a8087000c09982e9008e00442ca85f309c213cc02b83611956010c348805b87ca0dbc34f885f1582037408a404385d2011c2ca84e109e6015c1b0832d0085015e65580470d0a1a1c32f8527148215342db8583003605e2021c595008e252c021870f0d9e1c5438d827d172600e45e3819d1325010e023806d0b2a252c51c8b5f00720ebc23180430e9e1e6413e8b93033a08cc109886a808716546558a4f1502104a008c00300861724021800300220a443fb82d50086000c00882910fee007402b8aa50be61c8409d813d0f86054202bc0430006172402180030bda0042021c0110006010c45680498522020201bc8eb006e168c55281b7005d00de34b86b1006d010e00888ad011900de2298c7b1061004601b8003026600440f183848023000c09981b90022030c3bf4011800604cc6058010805f1614351896b147a0abc29d4011800606e404084f50be6000c0dc84f502660ccc2cf858f006e03cc37387ab01620c5c13887ad0742152c1aa832f0022051c075823907be1ed401783bb08a631bc114401189ea0ccc058827107420c5c0208999026e179400881c3045219542af40118b0a026428c8010808324c40a085850a4a0a9a01bc00302660e14023800302660aa401b8751172606e427a85f3069a16242ca879506462204020824704ee072c3d683b9049609443da832f0ae603ac06a85e0806f000c0dc84f5017204cc37387ab115a24c42f9808b0f6a163c2cf833303122f0c0a484710f5a14942c283a10d2a0d9c0754003808e010c0638003021e01c402d40038006016c01b82a906a601e4208816f00921e043c58783007a0da4072894114ce044c185810105c60e3402b4079806e010c113805b06a602140238ca280b700dc38f804984ba010e1ac8003006e010c10882a90dce10443da816f0f5a00f41c18b5b007a24dc49f8c370b82080c1d58569074a155c28c812e808700dc0238049082e0b14021834d147605d43ca404986b200dc06c80490f7601e4023847904b20bc400680d7049a11d41d0854d0b12061c13d828300b503661ac8384811b0d7404640d787e604b2060c52503b5025e0f88234806f012401b8003008e025c148888d03ee1e9a04bc291065a0e1c4468275049a061c0cb8162806f012401b808d85221e42028c5bb043e153a024c1a9000500de01b8291068900de5a080038006012401b87510b2a17cc450835909b2056a01bc0490006173c01b804f04a61d341a4874f008e1f7a024c04900a201de03b813080a301240288002810b01e411382e70ef901e61ac824880a3179c2e78608809301240238003070e001c36f80448093000c1c38021008b043401cc595008e16ec51580791485000e001805519161d42001c323008e07540018211007215cc02482b70bde0eec1d080f70aa6074c1634039800600e41ac8222807301540018211102e1c7a001c055008e0c8c0ea82a900060f341978573007201440868461008901465ad87b501ca05bc02380d7123e0f9c3bf802f0fba0bf201cc573065e0f3402381d508c212b401c804595260da42fc85b30b8217842c485f30a9a0f3c2648409041100e60b7804703aa247c3bf8227069a1e5443681870b12265c5b7400380aa011408682a908c2011c01c83530182000c1354045808a043201cc7ad0f6a0ef449b80e500a1000e663877f0f021e0c1b583bd126e17041ac80970be6167c01c85f50a320a2c293819111d2023447086430206037c0018568807324dc2e083bd06d617ec09780e30716116c22c803911c2149c08183ab0d190156148832280a3123c2fa8182809b08ac01540458822014201ac2d909a600d426e84ed0be2153c4b4854d03ba082434785c101ba248c2fb403585b217942f98c870b3e0a9409c850114320bfc2ad85f5060d00561918047001606e40c0875901e600543c482cd0dee13c41a685f30f3e16240c3401583720c6c023818106920d743cf81a700aa03e2005c32300ce04cc02380d90302002c01a870f008a1d34039809f0eaa1c3c36b8753008e00b4042875b002a048c64240358016011c06c804d0e9a00d4635409f874e045a042c4e91156045c2c7859f02720ebc50c82a5036e027c2af404d864600c406c400b808e036427480670266002c070804d074e2ffc56f8913016e02a400b81b10166199453481ee809b04cc03380d9001603841918047030213a404287830e362e4c18785f3002a162402681c4810b03841918047030213a42b981450be600540b2867d0b12163c56f8bc3024205341d7854b010a) (ReplayFast.packedGroup 6 0x237c07f81930249009e0058262803b002c00280f30006059401687f10dea179c1c38047003a009c10382871022311c1e685c5056a30f4241850d0bea2d92013c3870006002c37a801d005a1fc4013803f09ba13b4008879f05be2b040918bc7019208dc3e982010b020eac02a40278016011c17481e500620a4c4d98022803b00dc0f28026802b005400e8169008e073a011c19f035601d401580290496050c13c40158016000c02387f90146019c0e88b4100f90046005804719290016023800b000a004416682ca802300140868047133a1222002c10d000a011c005800300460044166802d0086011c0d380cf01960e1c16c85e500420d2401c8323002a2e940258c84802b011c0c08003005a069c06780cb001613640bb85f3190e16242cf8015057a0d8c1838bfd014a0c9a00ac0470e9e00545244011821a001408680cf008e0e1c078899d050a0042011c0470296011c011401584a204b40fd8276800b011c00580030e42069c02485e7002a23ac078899d0fee1e243cf8181041e0c4407c8005005501260058003014623ac03340458006165421f81bd083206d407a81070ba9010e067874d0f16012c0f94015800607ac00a4041809a0e6201fc037000617cc643803b0b3e032201dc003008e17cc64383610b3e1a1c341803b0a4d00de0018595036a2a9432b865d00b6294c1b88a748063002c17481e511460a4c054803117061fda018c047000606040888005005600c40ac815300b208ea018c04700060014095833c804f000c2ca8407148206d40de865d1136030200ec3490039008e01f8194803b011c0c54011808e32a2005c00b008e074403e82ab000613a44da83448017002c10e84610266000c008801d01de1eac15682a8803b0044005800309d200c456f801d055a000c274801d069a0d740238037030217cc2c487130e2a007e0c3887a803b000c274800b15be17cc2cf858f04da1184099801d004e007c011805f00ca08a419c854b0cf602dc29240278016000c2748adf0be6167c2c7826d08c204cc02380bf030a018c15281390cc606c444d868b06e60d8200ec00b0006009c00e4037800609b42748461006e020403d89d90e5100c6008872b00621c243e6834d017219f4001800b09d2011c199809501f602c451a8a3f190e06c42a585e30b0a19dc10081c7048a0a2430f403180221cac38487cd0082173c0b980308083002c008872b00061c243e68be101f500c602080310b3e163c005800309d21184099804706662f0c4a88a3f0362178c28085850d160eb41b08331047e2b044808848808300c4005804103b20b844cd4041815e02f42cf858f000613a45a28585007714440494031801603ec00140118016087400184e908c204cc079801101de1eac373826d0be6163c2cf8333030a0254058854b001e00c2005c461000609b4005401181e6000c274801104da17cc2c7859f15be003c01d833301620104188809f022e152c0184041800613a4058833306ba003c56f85f30b3e163c13686df030a018c018c02f006100ee001826d01e611840998047034e00744d0834903ea0172018cadf147e11b42f181f911fe0a54184402f800609cc5b58511052e167200ec00309d2003c56f85f30b3e163c13684610266011c00e8361133a032200ec00309d2118409986870d12149c32d8511151e00ec0cc4011800613a402381a102d200c44da880c8007000c0998011026200740f887f8803b000c0998011026207c40088047003a06840b489fd008e004400e81a1053a1ea200ec0030266007400880c4803b000c008813302620a445f085f3008e00440178003026604c400e84f309c201041e681d702d20b6404b87cd008616ec2f28453096210a2021c041008e0044017801d03ae05a416c8091046101060088003026604c41488be10211007600887a9053a00443d48003026604c404b872b00822a6c3ec83e5003a2002020c011000604cc0b5402f8252000c09980110262165404b401d933a048a008c011000600bc02381af00820044001802f03721f0c1a4878906220a44024826f003a074c2f98a41081a13e4264885e80830044001802f008e32540218011000600bc0dc804f02ba136402085f28087000c01781b90dea04cc14880450fed0106148801c805f004402880ed005e010c0018133008e01042f984d9154e1dfc0668153023a05843ca85f309c22a9433e87ab06da2b041728581011e047a020c003026600bc626802f000604cc020801100d9018e0f3854b05f10106017800302661e543bf858f008619f402880f30dce1eac008806f00c61364110821b147604444bb833314c22fe40204063805e000c0998051002203342ca817b01da054c4bb87ad06aa0cbc031406f83ce152c530842680db011c29e40518022011c028802f000604cc29e4051805e0aa402180030cfa04cc3ca83330dce1eac00880470d3e2f1c560808301ba08040d9402f8022013c0018133008e00bc1488167006e05f402e403781021e42017c0430cfa00440278003026616542f98cab154a13642708aa700b6036c00181330022010c33e859519562a942f984e1154e016c0288bd9006e1b7c017869f01ce1e2c09188c8806f000c0998011008619f42ca8cab154a17cc2708aa700b62f64188826f00da252c0e983710d3e217c52085eb06ea))) (q (q (ReplayFast.packedGroup 5 0x26d4023818d0a7217cc202858f151a2ccc42680050a1a001c0044001800201dc00085e715ee000a000c00100161f0c1cd839f0bca0b642a9809b0f0100263c5837f0f05001600181390eaa000c286851306fe1d6a000c0150022011c000800d000a1b5c16786de800b000c0028001001a0e1c0058009002e004c2f9803b0b3e0dc434f8a9517fa04fa00bc0470b1e1704074854f079e157456081c103de0d8433086868027000c27684dd005a002c29385010a4a1a4c34b801b003a179417082e31062004c1d58033002e154a009c003005a002c1df80190602154c009810080130e1c0028001001a002200ec2ff014203f200dc003032614b40ed4009803a000c01184dd004213b4016800b0036163c5f985010a5a1a4c34b83c3001200641e48170801314843328bf30012154c0098017802e040a004c0030016011c2a981ef001206fc4c2401b80060594016804706c21a14343868300361a5c29383c30792142c29d86a08043000c0b2800b05be2b0434f80210b02179406e82e505fe193a00dc00b0d0a1a4c2a6854f00360ec2011cc87007600860018ac1178e217c14682a0803b000c0b2802d0016011c2ca89b5037a06d402b836106e2293c42f8a2b12d617ac2a6852d010e0aca006c005070e0084001800b005a059416c84d3001a00e401a85e5003a137427685f10a9e25a40ee89f901ba2f9c07e8659041a073200ec2d900061794005803509a605942f98c87004a167c06e8be708ba19641068528801b007400182d909a60594016800b001a008c0cd802580060d2402385f3190e167c03440238006002406e80a706ee237a006c2d90006134c0b2802309da17c44b4800d0a9d008e00182d909a60d2402385f3190e167c03482a5015a037429280fd03be237a00ec00305b2134c0b2802d0b2a06d40228b8305da00360ee8026800300740028003070e00b4000899d040e20440af80250c1a2f9c54885c10076076426e84ed0b0900061c38005003a00040238023001a034c654402380060594023837115822f1c34f885f06da2ff42f5820101ba0a842d5858f0c36079c2a7400d870e001400e8001000605940168047001a1e9c3be86e30f42060401f84d908fa25741d08799007a01fc1eb8ba1033e06ac13f883e801b0e1c00280f3003a000410e85e7008e003410a8060801b0e1c0fa8031033e06ac0118029005609d410c824b0532085c006403180820c0c19440018006165401b81bd036a2a9432e800109d6016a00ec005000607945b880210176305c3314011800a000c00a80f3001600743ac80110f1201cc2fe401180160d24008879e804f000c01380dd01fa) (ReplayFast.packedGroup 4 0x179c006821d0be6321c00785890b3e0a8c36f8791021a060448388110b8a00441e6801302ae063c14081e08023000c50c8138801b0014000800309e226d4000800309e217cc2cf8047001a003c643874d0dbe0c8c60c8011002605fc0c7826906c62ff42fc85c50a51004e000800309e217cc2cf8c8709be20f429c8525088228bc29d8b9680231b7c0018783027201ac50c890a801b069415c86cc800b0014004c35d00010016001800109e20014154818d0a7217cc202858f0012003408640058002000c278800b008e26d400286f50e421e240c685f30a72163c2cf8b3309be002409a859d0eb202244ac80b2800b000400184f1136a011c002834d0be616242c7859f0022002439487130e2a00b40c081870e46095c17d81d30aa626e41d08b070e350046023800d0e1e001c389400d8006331c00084f1136a063429c883d09be04d40d886650a021a4c0018001031a002c0238a190b3a00642af80890aa606ec08180b503dd0016000800309e226d40238005069a17cc2c4858f0b3e002439487130e2a060400f40098006000427889b50016011c0c68053157a14e454684df001e02ac2c281d9021600ba002c001000613c44da8047064600240c680050a7217cc21c858f151a04d459940098e1e1c4c059809d04ad0016000800309e2)) (q (ReplayFast.packedGroup 2 0xc38c85df000d000e00080050006001e3c082d914a9000e0018001000a00b43d58047001a04340af80070ea5003600080050f560e6c1ce83d70aa600f40e9892d0ea500061ac8000800b00340028009001606e4023878906222822006c009000a00343bf80d1008e0a12006c047000a000400184f1136a) (ReplayFast.packedGroup 1 0x1000600240b44003800201dc02381d105a204344ce87a903d20e4414d40018016000400287c30f56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294912 : (runProg 6 (evenMask 217) (s2294912,get4 s2294912 0) p2294912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h59 h62 h63 h64 h66 h73 h113 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2294912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4144,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z919 27),(R u37 Z1906 37),(R u128 Z3308 128)⟩,⟨(R u7 Z336 7),(R u7 Z1135 7),Z2181,Z3598⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u27 Z1355 27),Z2366,Z3929⟩,⟨Z759,(R (R Z1602 u91 91) u127 127),(R u37 Z2716 37),Z4020⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z973,(R u101 Z1941 101),Z3325⟩,⟨(R u1 Z396 1),Z1189,Z2253,Z3666⟩,⟨(R Z621 u5 5),Z1440,Z2409,Z3951⟩,⟨Z788,Z1712,(R u62 (R u50 Z2771 50) 62),Z4057⟩⟩,⟨⟨Z163,(R Z1044 u5 5),Z2029,Z3415⟩,⟨Z458,Z1217,Z2270,Z3821⟩,⟨Z679,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u128 Z2480 128),Z3972⟩,⟨(R u1 Z823 1),Z1788,(R u63 Z2817 63),Z4082⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1087 30),Z2117,Z3493⟩,⟨(R u27 Z499 27),(R u57 (R u27 Z1250 27) 57),(R u62 Z2335 62),Z3904⟩,⟨(R u7 Z713 7),(R u30 Z1521 30),(R Z2645 u123 123),Z3995⟩,⟨(R u50 Z877 50),Z1866,Z2908,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4158,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z928 27),(R u37 Z1910 37),(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩,⟨(R u7 Z341 7),(R u7 Z1145 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3603⟩,⟨Z582,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2376 u126 126),Z3933⟩,⟨Z769,(R u30 Z1608 30),Z2753,Z4025⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),Z3352⟩,⟨Z440,Z1198,Z2258,Z3690⟩,⟨Z629,(R Z1444 u91 91),Z2435,Z3956⟩,⟨Z797,Z1727,(R (R Z2800 u114 114) u126 126),Z4062⟩⟩,⟨⟨Z187,Z1050,Z2051,Z3427⟩,⟨Z462,Z1222,(R u37 Z2278 37),Z3854⟩,⟨Z685,(R u62 (R u30 Z1507 30) 62),(R u121 (R u113 Z2532 113) 121),Z3977⟩,⟨(R u65 Z840 65),(R Z1814 u97 97),Z2839,Z4093⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1099 u150 150),Z2135,Z3501⟩,⟨(R u27 Z512 27),Z1288,(R u62 Z2341 62),Z3910⟩,⟨(R u7 Z723 7),(R u63 (R u27 Z1560 27) 63),Z2681,Z4002⟩,⟨(R u50 Z882 50),Z1870,(R u128 Z3095 128),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z944,(R u101 Z1932 101),Z3317⟩,⟨(R Z360 u136 136),(R u71 Z1163 71),(R (R Z2217 u105 105) u123 123),Z3633⟩,⟨Z593,Z1432,(R u63 Z2385 63),Z3941⟩,⟨Z775,(R u128 Z1639 128),(R u50 Z2760 50),Z4030⟩⟩,⟨⟨Z155,Z1017,(R u101 (R u71 Z1997 71) 101),Z3382⟩,⟨Z447,Z1202,Z2262,Z3703⟩,⟨Z652,(R u30 Z1449 30),Z2450,Z3962⟩,⟨Z801,Z1734,(R (R Z2805 u114 114) u126 126),Z4069⟩⟩,⟨⟨Z247,Z1058,Z2061,Z3446⟩,⟨Z482,Z1226,(R u101 Z2304 101),Z3896⟩,⟨(R Z699 u94 94),(R u30 Z1512 30),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3984⟩,⟨(R u113 (R u65 Z856 65) 113),Z1822,Z2862,Z4104⟩⟩,⟨⟨(R u71 Z322 71),Z1112,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3521⟩,⟨(R (R Z545 u73 73) u91 91),Z1328,(R u62 Z2345 62),Z3919⟩,⟨(R u71 Z739 71),(R u63 (R u27 Z1566 27) 63),Z2691,Z4008⟩,⟨Z891,(R u101 Z1889 101),(R u62 (R u30 Z3178 30) 62),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z964 u91 91),(R u101 Z1937 101),Z3321⟩,⟨(R u71 Z368 71),Z1177,(R (R Z2222 u105 105) u123 123),Z3651⟩,⟨Z597,Z1436,(R u63 Z2394 63),Z3946⟩,⟨Z779,(R Z1653 u94 94),(R u50 Z2766 50),Z4053⟩⟩,⟨⟨Z159,Z1021,Z2022,Z3388⟩,⟨Z453,Z1209,Z2266,Z3753⟩,⟨(R u30 Z664 30),(R (R Z1494 u89 89) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3968⟩,⟨Z811,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2810,Z4074⟩⟩,⟨⟨Z293,(R Z1072 u69 69),(R u57 Z2076 57),Z3472⟩,⟨Z493,(R u57 (R u27 Z1239 27) 57),Z2329,Z3900⟩,⟨(R Z704 u94 94),(R u62 (R u30 Z1516 30) 62),Z2613,Z3990⟩,⟨(R u50 Z868 50),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4111⟩⟩,⟨⟨(R u71 Z331 71),(R Z1126 u94 94),(R (R Z2166 u105 105) u122 122),Z3545⟩,⟨Z551,(R (R Z1338 u89 89) u122 122),Z2351,Z3923⟩,⟨(R u71 Z749 71),(R u63 (R u27 Z1572 27) 63),(R Z2699 u114 114),Z4013⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1896 101),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4148,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,(R u37 Z1907 37),(R u128 Z3309 128)⟩,⟨(R u7 Z338 7),(R u7 Z1137 7),Z2183,Z3599⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u27 Z1358 27),Z2368,Z3930⟩,⟨Z764,(R (R Z1604 u91 91) u127 127),(R (R (R Z2722 u49 49) u61 61) u181 181),Z4022⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z982,Z1957,Z3327⟩,⟨(R u1 Z398 1),Z1193,Z2254,Z3668⟩,⟨(R Z623 u5 5),(R Z1441 u91 91),Z2421,Z3952⟩,⟨Z790,Z1723,(R u62 Z2773 62),Z4058⟩⟩,⟨⟨Z164,(R Z1046 u5 5),Z2031,Z3417⟩,⟨Z459,Z1219,Z2274,Z3823⟩,⟨Z680,(R u30 Z1501 30),Z2483,Z3973⟩,⟨(R u1 Z825 1),Z1791,(R u63 Z2821 63),Z4085⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1091 30),Z2122,Z3495⟩,⟨Z500,(R u57 (R u27 Z1251 27) 57),Z2336,Z3907⟩,⟨(R u7 Z714 7),Z1553,Z2678,Z3996⟩,⟨Z878,Z1867,(R u57 Z2928 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4159,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z932 27),(R u37 Z1911 37),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩,⟨(R u7 Z342 7),(R u7 Z1146 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3604⟩,⟨Z587,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2379 u126 126),Z3934⟩,⟨Z770,(R u30 Z1609 30),(R u50 Z2754 50),Z4026⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),Z3353⟩,⟨Z441,Z1199,Z2259,Z3691⟩,⟨Z635,(R Z1445 u91 91),Z2437,Z3957⟩,⟨Z798,(R u50 Z1728 50),(R (R Z2801 u114 114) u126 126),Z4065⟩⟩,⟨⟨(R Z188 u66 66),Z1051,Z2054,Z3430⟩,⟨Z465,Z1223,(R u37 Z2281 37),Z3866⟩,⟨Z687,(R u62 (R u30 Z1509 30) 62),(R u50 Z2560 50),Z3980⟩,⟨(R u65 Z843 65),(R Z1817 u97 97),(R Z2856 u127 127),Z4095⟩⟩,⟨⟨(R u71 Z319 71),Z1105,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3505⟩,⟨Z515,(R u30 Z1293 30),Z2342,Z3913⟩,⟨(R u7 Z725 7),(R u63 Z1562 63),Z2682,Z4003⟩,⟨(R u50 Z883 50),(R u37 Z1876 37),(R u128 Z3096 128),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z947,(R u101 Z1934 101),Z3318⟩,⟨(R u71 Z361 71),(R u71 Z1167 71),(R Z2218 u105 105),Z3635⟩,⟨Z594,Z1433,(R u63 Z2388 63),Z3942⟩,⟨Z776,(R u128 Z1642 128),(R u62 Z2762 62),Z4031⟩⟩,⟨⟨Z156,Z1018,(R u101 (R u71 Z1999 71) 101),Z3384⟩,⟨Z450,Z1203,Z2263,Z3706⟩,⟨Z653,(R u30 Z1450 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3964⟩,⟨Z803,Z1749,Z2806,Z4070⟩⟩,⟨⟨(R Z270 u5 5),Z1060,(R u57 Z2067 57),Z3449⟩,⟨Z485,Z1227,(R u101 Z2311 101),Z3897⟩,⟨(R Z701 u94 94),(R u62 (R u30 Z1513 30) 62),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3985⟩,⟨Z864,Z1831,Z2863,Z4105⟩⟩,⟨⟨(R u71 Z327 71),Z1121,Z2156,Z3522⟩,⟨Z546,(R (R Z1335 u89 89) u94 94),(R u62 Z2346 62),Z3920⟩,⟨(R u71 Z742 71),(R u63 Z1568 63),Z2692,Z4009⟩,⟨Z892,(R u101 Z1891 101),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z969 u91 91),(R u101 Z1938 101),Z3322⟩,⟨Z386,Z1182,Z2250,Z3661⟩,⟨Z598,Z1437,(R u63 Z2398 63),Z3948⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),(R u62 Z2767 62),Z4054⟩⟩,⟨⟨Z160,Z1022,Z2025,Z3390⟩,⟨Z454,Z1210,Z2267,Z3754⟩,⟨(R u30 Z668 30),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u128 Z2469 128),Z3969⟩,⟨(R u1 Z814 1),Z1765,(R u63 Z2811 63),Z4075⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1075 u69 69),(R u57 Z2080 57),Z3473⟩,⟨Z494,(R u57 Z1244 57),Z2330,Z3901⟩,⟨Z705,(R u62 (R u30 Z1518 30) 62),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3991⟩,⟨(R u50 Z871 50),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u71 Z332 71),(R Z1127 u94 94),(R (R Z2167 u105 105) u122 122),Z3546⟩,⟨Z557,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2356,Z3924⟩,⟨(R u71 Z751 71),Z1581,Z2700,Z4014⟩,⟨(R (R Z914 u66 66) u114 114),(R u101 Z1901 101),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z922 27),(R u37 Z1908 37),(R u128 Z3310 128)⟩,⟨(R u7 Z339 7),(R u7 Z1139 7),Z2185,Z3601⟩,⟨Z575,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2370,Z3931⟩,⟨Z765,(R (R Z1605 u91 91) u127 127),(R u113 (R u101 Z2732 101) 113),Z4023⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z991 u28 28) u148 148),Z1958,Z3328⟩,⟨(R u1 Z402 1),Z1194,Z2256,Z3670⟩,⟨(R Z625 u5 5),(R Z1442 u91 91),(R Z2432 u127 127),Z3953⟩,⟨Z794,(R u50 Z1724 50),Z2783,Z4060⟩⟩,⟨⟨Z184,(R Z1047 u5 5),Z2033,Z3424⟩,⟨Z460,Z1220,Z2275,Z3824⟩,⟨Z682,(R u30 Z1503 30),(R u121 (R u113 Z2525 113) 121),Z3975⟩,⟨(R u1 Z828 1),Z1799,(R u63 Z2824 63),Z4087⟩⟩,⟨⟨(R u7 Z312 7),(R u30 Z1093 30),Z2124,Z3496⟩,⟨(R u27 Z503 27),(R u57 Z1253 57),(R u62 Z2339 62),Z3908⟩,⟨(R u7 Z720 7),(R u27 Z1558 27),Z2679,Z3999⟩,⟨(R u50 Z879 50),Z1868,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z935 27),(R u37 Z1913 37),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨(R u7 Z343 7),(R u7 Z1148 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3613⟩,⟨Z588,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2382,Z3939⟩,⟨Z771,(R u30 Z1620 30),(R u62 Z2755 62),Z4027⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z3359⟩,⟨Z443,Z1200,Z2260,Z3696⟩,⟨(R (R Z647 u69 69) u73 73),Z1447,Z2439,Z3960⟩,⟨Z799,(R u50 Z1729 50),(R Z2803 u126 126),Z4067⟩⟩,⟨⟨(R Z189 u66 66),Z1054,Z2057,Z3443⟩,⟨Z478,Z1224,(R u37 Z2291 37),Z3868⟩,⟨Z689,(R u62 (R u30 Z1510 30) 62),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3981⟩,⟨(R u113 (R u65 Z847 65) 113),Z1818,(R Z2858 u127 127),Z4097⟩⟩,⟨⟨(R u71 Z320 71),Z1106,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3506⟩,⟨Z526,(R u30 Z1305 30),(R u62 Z2343 62),Z3916⟩,⟨(R Z728 u143 143),(R u27 Z1564 27),Z2683,Z4005⟩,⟨(R u50 Z884 50),(R u37 Z1885 37),(R u128 Z3097 128),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z950,(R u101 Z1935 101),Z3319⟩,⟨(R u71 Z362 71),(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),Z3644⟩,⟨Z595,Z1434,Z2389,Z3944⟩,⟨Z777,(R u128 Z1650 128),(R u62 (R u50 Z2764 50) 62),Z4050⟩⟩,⟨⟨Z157,Z1019,(R u101 (R u71 Z2000 71) 101),Z3385⟩,⟨Z451,Z1205,Z2264,Z3746⟩,⟨(R u30 Z655 30),(R (R Z1473 u61 61) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965⟩,⟨Z804,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2807,Z4071⟩⟩,⟨⟨Z287,Z1064,(R u57 Z2070 57),Z3469⟩,⟨(R (R Z488 u66 66) u73 73),Z1228,(R u101 Z2317 101),Z3898⟩,⟨(R Z702 u94 94),(R u30 Z1514 30),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3987⟩,⟨Z865,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4107⟩⟩,⟨⟨(R u71 Z328 71),(R Z1123 u94 94),(R (R Z2164 u105 105) u122 122),Z3524⟩,⟨Z547,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u62 Z2348 62),Z3921⟩,⟨(R u71 Z745 71),(R u63 Z1569 63),Z2693,Z4010⟩,⟨Z895,(R u101 Z1892 101),(R u63 Z3231 63),Z4135⟩⟩⟩,⟨⟨⟨Z88,Z970,(R u101 Z1939 101),Z3323⟩,⟨(R u1 Z389 1),Z1183,Z2251,Z3663⟩,⟨Z599,Z1438,(R u63 Z2401 63),Z3949⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R u62 Z2768 62),Z4055⟩⟩,⟨⟨Z161,Z1023,Z2026,Z3412⟩,⟨Z455,Z1212,Z2268,Z3756⟩,⟨(R u30 Z671 30),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u128 Z2473 128),Z3970⟩,⟨(R u1 Z817 1),Z1773,Z2813,Z4076⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1076,(R u57 Z2083 57),Z3475⟩,⟨(R u27 Z496 27),(R u57 Z1245 57),(R u62 Z2332 62),Z3902⟩,⟨(R u7 Z707 7),(R u62 (R u30 Z1519 30) 62),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3992⟩,⟨(R u50 Z873 50),Z1856,(R u128 Z2896 128),Z4115⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1128 u94 94),(R (R Z2168 u105 105) u122 122),Z3550⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u27 Z1352 27),Z2359,Z3925⟩,⟨Z754,Z1582,(R u37 Z2703 37),Z4018⟩,⟨Z917,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4150,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z926 27),(R u37 Z1909 37),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩,⟨(R u7 Z340 7),(R u7 Z1143 7),Z2188,Z3602⟩,⟨Z581,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2373,Z3932⟩,⟨Z768,Z1606,(R u101 Z2736 101),Z4024⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1962 7) 37),Z3351⟩,⟨(R Z410 u137 137),Z1195,Z2257,Z3689⟩,⟨Z628,(R Z1443 u91 91),(R Z2434 u127 127),Z3955⟩,⟨Z796,(R u50 Z1726 50),Z2795,Z4061⟩⟩,⟨⟨Z186,(R Z1049 u5 5),Z2034,Z3425⟩,⟨Z461,Z1221,Z2276,Z3825⟩,⟨Z683,(R u62 (R u30 Z1504 30) 62),(R u121 (R u113 Z2529 113) 121),Z3976⟩,⟨(R (R Z833 u49 49) u145 145),(R Z1813 u97 97),Z2829,Z4089⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1094 30),Z2126,Z3500⟩,⟨(R u27 Z509 27),(R u57 Z1254 57),Z2340,Z3909⟩,⟨(R u7 Z722 7),(R u27 Z1559 27),Z2680,Z4001⟩,⟨(R u50 Z880 50),Z1869,Z3052,Z4122⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z940,(R Z1931 u166 166),(R u128 (R Z3315 u127 127) 128)⟩,⟨(R u7 Z344 7),(R u7 Z1149 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3632⟩,⟨Z591,Z1431,Z2383,Z3940⟩,⟨Z773,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u62 (R u50 Z2758 50) 62),Z4029⟩⟩,⟨⟨Z141,Z1004,(R u101 (R u71 Z1988 71) 101),Z3373⟩,⟨Z444,Z1201,Z2261,Z3701⟩,⟨(R (R Z651 u69 69) u73 73),(R u30 Z1448 30),Z2444,Z3961⟩,⟨Z800,(R u50 Z1732 50),(R (R Z2804 u114 114) u126 126),Z4068⟩⟩,⟨⟨(R Z190 u66 66),Z1056,Z2060,Z3445⟩,⟨Z479,Z1225,(R (R Z2299 u61 61) u173 173),Z3895⟩,⟨Z696,(R u30 Z1511 30),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3983⟩,⟨(R u65 Z849 65),Z1819,Z2859,Z4103⟩⟩,⟨⟨(R u71 Z321 71),Z1108,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3519⟩,⟨(R (R Z540 u73 73) u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3918⟩,⟨(R u71 Z733 71),(R u27 Z1565 27),Z2690,Z4007⟩,⟨Z885,(R u37 (R Z1888 u5 5) 37),(R (R Z3102 u122 122) u123 123),Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z956,(R u101 Z1936 101),Z3320⟩,⟨(R u71 Z365 71),(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3645⟩,⟨Z596,Z1435,(R u63 Z2392 63),Z3945⟩,⟨Z778,(R u128 Z1651 128),(R u50 Z2765 50),Z4051⟩⟩,⟨⟨Z158,Z1020,Z2011,Z3386⟩,⟨Z452,Z1206,Z2265,Z3752⟩,⟨(R u30 Z658 30),Z1487,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966⟩,⟨Z808,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u63 Z2808 63),Z4072⟩⟩,⟨⟨Z288,Z1067,(R u57 Z2074 57),Z3470⟩,⟨(R (R Z490 u66 66) u73 73),Z1233,(R (R Z2325 u105 105) u125 125),Z3899⟩,⟨(R Z703 u94 94),(R u62 (R u30 Z1515 30) 62),Z2594,Z3989⟩,⟨Z866,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4110⟩⟩,⟨⟨(R u71 Z330 71),(R Z1124 u94 94),(R Z2165 u105 105),Z3525⟩,⟨Z548,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u62 Z2349 62),Z3922⟩,⟨(R u71 Z746 71),(R u63 (R u27 Z1571 27) 63),(R Z2697 u114 114),Z4012⟩,⟨Z901,(R u101 Z1895 101),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4136⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z971,(R u101 Z1940 101),Z3324⟩,⟨(R u1 Z395 1),Z1187,Z2252,Z3665⟩,⟨(R Z620 u5 5),Z1439,Z2404,Z3950⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),(R u62 (R u50 Z2770 50) 62),Z4056⟩⟩,⟨⟨Z162,Z1034,Z2028,Z3413⟩,⟨Z456,Z1215,Z2269,Z3820⟩,⟨(R Z674 u142 142),(R (R Z1497 u94 94) u125 125),(R u128 Z2477 128),Z3971⟩,⟨(R u1 Z819 1),Z1787,(R u63 Z2815 63),Z4079⟩⟩,⟨⟨(R u7 Z303 7),(R u30 Z1081 30),Z2086,Z3491⟩,⟨Z497,(R u57 (R u27 Z1248 27) 57),Z2333,Z3903⟩,⟨(R u7 Z710 7),(R u62 (R u30 Z1520 30) 62),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3994⟩,⟨Z876,Z1865,(R u128 Z2903 128),Z4116⟩⟩,⟨⟨Z334,Z1129,Z2170,Z3551⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u27 Z1353 27),Z2362,Z3926⟩,⟨Z758,(R (R Z1601 u91 91) u127 127),(R u37 Z2710 37),Z4019⟩,⟨Z918,Z1905,(R u128 Z3307 128),Z4143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294912 ok2294912)
