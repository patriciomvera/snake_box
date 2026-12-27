import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2485736 : Store4 := (node (node (node (node (node (lf 286739) (lf 12819243183) (lf 68725718605853) (lf 139105067180221)) (node (lf 5435957257) (lf 139101174472877) (lf 57731139018789) (lf 3309863)) (node (lf 120407060603027) (lf 12101532530700077023240) (lf 7449960547) (lf 3514795)) (node (lf 3020202019) (lf 14698569875) (lf 62129856913457) (lf 2031623))) (node (node (lf 10000343173) (lf 132503030849709) (lf 53332690001951) (lf 1148555360443678910)) (node (lf 10134659219) (lf 21475369008) (lf 57731273252903) (lf 3473719)) (node (lf 846764701413228684) (lf 6241787981) (lf 68727060930637) (lf 3211631)) (node (lf 6912598055) (lf 52232641470487) (lf 1007715) (lf 16107372656))) (node (node (lf 1630343) (lf 20669825044) (lf 53332690051105) (lf 3449251)) (node (lf 86321931657349) (lf 55530505183301) (lf 9076870067985174806694) (lf 3227975)) (node (lf 14966579351) (lf 1958095) (lf 139104396091597) (lf 3539315)) (node (lf 1400875) (lf 136903762043093) (lf 16712130791) (lf 125357211287616))) (node (node (lf 112710479126669) (lf 103916399648923) (lf 7181492323) (lf 3227925)) (node (lf 88520954912905) (lf 125907840311429) (lf 15638257865) (lf 3424597)) (node (lf 123705863938201) (lf 132505178546321) (lf 110620845065368920025317422) (lf 3473791)) (node (lf 59926672416811) (lf 136903761928345) (lf 17114833147) (lf 16107823216)))) (node (node (node (lf 1597573) (lf 16040452267) (lf 68725987057741) (lf 139105000063164)) (node (lf 14026940557) (lf 1135012671898615964) (lf 13134550210374361710628) (lf 3178801)) (node (lf 981871590655615122) (lf 8560262138234951729288) (lf 15906726059) (lf 3391845)) (node (lf 6778298373) (lf 1531274456545771540) (lf 111225344864161882050265136) (lf 12483493946))) (node (node (lf 11074117765) (lf 11879686289) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 12013756563) (lf 12953575613) (lf 13208364209916567371846) (lf 3391803)) (node (lf 2214846491) (lf 100344827939109294114897932) (lf 68726792429613) (lf 3342703)) (node (lf 15503581351) (lf 1540282755446358038) (lf 2056439) (lf 13087506460))) (node (node (lf 10268778629) (lf 2539542) (lf 1585320401457250336) (lf 3547567)) (node (lf 702645114753925252) (lf 55531042086981) (lf 62129454243913) (lf 3457353)) (node (lf 53330676293663) (lf 53331750395921) (lf 139104127590573) (lf 3219847)) (node (lf 10994736874783114616866) (lf 136903762043081) (lf 16577781975) (lf 14228676692))) (node (node (lf 918828891648401540) (lf 9224227824150620029098) (lf 15772459235) (lf 3293463)) (node (lf 14563942553) (lf 8412634141899923931268) (lf 136904835899593) (lf 3359063)) (node (lf 123708011454609) (lf 1728595) (lf 140203907735787) (lf 10470088732)) (node (lf 130303739125901) (lf 6376104027) (lf 17114816747) (lf 125358553464916)))) (node (node (node (lf 1597603) (lf 1450033) (lf 51132995575837) (lf 210015244730478)) (node (lf 14027202705) (lf 140200686117039) (lf 130307497435301) (lf 3391797)) (node (lf 51129505521685) (lf 1679555) (lf 1941613) (lf 3359079)) (node (lf 125905692565667) (lf 119311307530437) (lf 132507192107217) (lf 13423018056))) (node (node (lf 13221798021) (lf 12953460881) (lf 123710025162911) (lf 3252619)) (node (lf 5704425491) (lf 680003) (lf 13208364209366475784230) (lf 3375425)) (node (lf 6375596059) (lf 13758931085) (lf 139104396091627) (lf 3482023)) (node (lf 1450151) (lf 122610110881991) (lf 2056419) (lf 16644276252))) (node (node (lf 13490069641) (lf 2039961) (lf 1013431976446263456) (lf 3162383)) (node (lf 5838725143) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3260747)) (node (lf 53330676293649) (lf 62128917192721) (lf 9298240007368015970476) (lf 3441021)) (node (lf 129204227498147) (lf 136904298930389) (lf 8389615723) (lf 16107724912))) (node (node (lf 1302673) (lf 9224227823600260169882) (lf 15772442787) (lf 3326235)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 16712081641) (lf 3211615)) (node (lf 2885984291) (lf 6107619411) (lf 140203907735727) (lf 13422878792)) (node (lf 8707655931444491223180) (lf 8255135771) (lf 16846119099) (lf 16644833376)))) (node (node (node (lf 1409392645) (lf 62126769446957) (lf 53332690034775) (lf 140204578693311)) (node (lf 1812111379) (lf 864796144299262110) (lf 1062975421309026468) (lf 3522869)) (node (lf 103914654638235) (lf 1925315) (lf 68726792478765) (lf 3506535)) (node (lf 125905692565637) (lf 972894631594852500) (lf 8892402629997261095088) (lf 14362542166))) (node (node (lf 319495) (lf 12550824083) (lf 140202699579551) (lf 3318163)) (node (lf 10182981046450943836164) (lf 1728707) (lf 9076870068535266394278) (lf 3506497)) (node (lf 10671579287) (lf 909391) (lf 139104127639725) (lf 3391859)) (node (lf 1351817) (lf 9076770979996205891734) (lf 1859763) (lf 16644522042))) (node (node (lf 24740957888517) (lf 172631513325610) (lf 1859683) (lf 3293455)) (node (lf 711652314142883974) (lf 117111478853765) (lf 132506789404873) (lf 3342673)) (node (lf 123705863954585) (lf 132506252353741) (lf 69826572574823) (lf 3359103)) (node (lf 837765199746654370) (lf 136903762026649) (lf 8523833435) (lf 131954818023496))) (node (node (lf 1695903) (lf 103916399599773) (lf 57731139264549) (lf 3178789)) (node (lf 10404369013426501156891) (lf 8486466157489704943750) (lf 1925227) (lf 3375457)) (node (lf 11476983971) (lf 14698586323) (lf 8855513644349823500462) (lf 14362402902)) (node (lf 3288719399) (lf 68725987057755) (lf 208915598884972) (lf 16644882534))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040468655) (lf 53332555767885) (lf 16980590828)) (node (lf 3288604689) (lf 139101174472861) (lf 59930162274341) (lf 3326247)) (node (lf 120409073885339) (lf 119311039013063) (lf 8255299691) (lf 3539297)) (node (lf 6778298403) (lf 1744981) (lf 62129856716849) (lf 2031751))) (node (node (lf 11074084997) (lf 12953460911) (lf 69825498701855) (lf 1148555360443547838)) (node (lf 10403094675) (lf 21475368992) (lf 61029808365607) (lf 3506487)) (node (lf 846763051944411276) (lf 7315529805) (lf 68727060930605) (lf 3244399)) (node (lf 10847144907794593103878) (lf 47834326425623) (lf 1007699) (lf 2031768))) (node (node (lf 40133315338245) (lf 20669825044) (lf 1585320401457348688) (lf 3457285)) (node (lf 117108525703317) (lf 55531042054213) (lf 1908841) (lf 3375433)) (node (lf 14966841503) (lf 1712209) (lf 139104396091565) (lf 3252619)) (node (lf 32438747504683) (lf 119311441764505) (lf 16712130775) (lf 16644571200))) (node (node (lf 95118293049477) (lf 105015911276699) (lf 6913024035) (lf 3211543)) (node (lf 10805780629) (lf 125908377182341) (lf 136905372803301) (lf 3473749)) (node (lf 123705863938193) (lf 132506252353681) (lf 110621361578709332567638062) (lf 3539327)) (node (lf 11068532859376786292772) (lf 9150593986187843240136) (lf 16980599019) (lf 2031695)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 53332555702301) (lf 16980476092)) (node (lf 14026940553) (lf 106115691405487) (lf 13134568224772871192612) (lf 3244337)) (node (lf 981886983952621714) (lf 8560262142083443769480) (lf 16040943787) (lf 3424613)) (node (lf 10773348923200854310916) (lf 1531270608053633044) (lf 13577312605488510795824) (lf 12886147136))) (node (node (lf 13221601413) (lf 16174686381) (lf 140202833862875) (lf 3162371)) (node (lf 7748434236364146507923) (lf 869299194305052832) (lf 13208364209916567371814) (lf 3440955)) (node (lf 2214846487) (lf 14027432133) (lf 68726792233005) (lf 3375473)) (node (lf 1035923583015338118) (lf 1540278906820018198) (lf 2023651) (lf 13892812828))) (node (node (lf 110511187370117) (lf 20804059158) (lf 1585320401323032608) (lf 3383707)) (node (lf 1237015) (lf 55530505150469) (lf 62129454227529) (lf 3539273)) (node (lf 35736342732817) (lf 62128917192777) (lf 130307497500845) (lf 3375485)) (node (lf 96218878664867) (lf 119311441666201) (lf 136905708339416) (lf 14362894422))) (node (node (lf 253969) (lf 9224227824150620029082) (lf 15369789603) (lf 3195163)) (node (lf 14563877001) (lf 8412670172895966150788) (lf 16712016101) (lf 3408215)) (node (lf 8265006124671624741008) (lf 5839167571) (lf 132507192090799) (lf 12483354682)) (node (lf 130303739076749) (lf 6241869851) (lf 17114816731) (lf 16644735060)))) (node (node (node (lf 873787397950718084) (lf 35737416622125) (lf 68725718556701) (lf 210015244730462)) (node (lf 7674638256168252833928) (lf 140200686117023) (lf 1062977070778040516) (lf 3424565)) (node (lf 10478164982626875818004) (lf 1794253) (lf 62129722712165) (lf 3408231)) (node (lf 11611185285) (lf 117112149942421) (lf 132507057660081) (lf 1245263))) (node (node (lf 7231862348606289805445) (lf 16174686353) (lf 140202833862815) (lf 3260675)) (node (lf 1946329093) (lf 811075) (lf 131407277777063) (lf 3408193)) (node (lf 6375596055) (lf 663631) (lf 132507057873069) (lf 3506545)) (node (lf 1368201) (lf 9076798002144061571270) (lf 2056403) (lf 16644407340))) (node (node (lf 13490135177) (lf 16644571288) (lf 123709958062240) (lf 3211535)) (node (lf 10256777031044682629126) (lf 125907840344261) (lf 128108608659657) (lf 3293515)) (node (lf 10625756950164884652048) (lf 101553310987325458780586000) (lf 9298226494919463764140) (lf 3473789)) (node (lf 129205167038635) (lf 123709622493337) (lf 8389615707) (lf 2031683))) (node (node (lf 1433745) (lf 106115557187757) (lf 8634112179769926238370) (lf 3490077)) (node (lf 32437539397651) (lf 127008023060679) (lf 16175145161) (lf 3277151)) (node (lf 6644080675) (lf 5839151123) (lf 140203773485287) (lf 1695879)) (node (lf 8707709974640019669132) (lf 14967070875) (lf 2072701) (lf 131956697071716)))) (node (node (node (lf 4630618117) (lf 62126769446929) (lf 69825498701915) (lf 140204310388927)) (node (lf 5570207763) (lf 1144019871287591070) (lf 1062977070777794724) (lf 3359031)) (node (lf 6936696433977169445004) (lf 1925339) (lf 68727060930661) (lf 3539303)) (node (lf 1368103) (lf 117112082825364) (lf 1085498367919390896) (lf 15033630816))) (node (node (lf 581639) (lf 102266595197074) (lf 8265145767599913156766) (lf 3326211)) (node (lf 86321931657363) (lf 1859779) (lf 8781695141208057757862) (lf 3522881)) (node (lf 12819095707) (lf 1712335) (lf 139104396091621) (lf 3424627)) (node (lf 1908901) (lf 9076798002144061472918) (lf 1728691) (lf 13087801408))) (node (node (lf 9887797121270329483268) (lf 172631513325594) (lf 6913040483) (lf 3326223)) (node (lf 963857191810515078) (lf 125907571875973) (lf 16175145191) (lf 3227987)) (node (lf 123708011454623) (lf 132505178579089) (lf 62129856897071) (lf 3383707)) (node (lf 1053937981860438178) (lf 136904298930377) (lf 8523833403) (lf 16644636744))) (node (node (lf 927837191354318982) (lf 139100906021037) (lf 59930162520101) (lf 3227941)) (node (lf 102815008792731) (lf 1646665) (lf 7449976939) (lf 3408225)) (node (lf 12013854883) (lf 14295916691) (lf 9372026984762365821102) (lf 15301927012)) (node (lf 7449485359) (lf 53332555816989) (lf 208915598884956) (lf 16644964464))))) (node (node (node (node (lf 1106053) (lf 11745452199) (lf 68725987057749) (lf 139105000063164)) (node (lf 5436219409) (lf 139100905906333) (lf 13134568226422340206660) (lf 3326251)) (node (lf 120409073868947) (lf 8560262142083443769540) (lf 7449960491) (lf 3342691)) (node (lf 3020201989) (lf 51132995624981) (lf 13577312605488510992464) (lf 10470227996))) (node (node (lf 13221568645) (lf 16174686383) (lf 105784551419033653416149022) (lf 1148555359906676926)) (node (lf 10403111059) (lf 175926222913568) (lf 56631493189671) (lf 3522871)) (node (lf 846764701413179532) (lf 6241755205) (lf 62129722466349) (lf 3285391)) (node (lf 11745419427) (lf 52232641372183) (lf 811091) (lf 16912679036))) (node (node (lf 1188959098322862084) (lf 20669825044) (lf 1585320401457348640) (lf 3482023)) (node (lf 117108257235077) (lf 46734143692805) (lf 62129454243941) (lf 3408201)) (node (lf 1318945) (lf 62127843418185) (lf 132507057627309) (lf 3449251)) (node (lf 32438613270563) (lf 136904298930391) (lf 17114783975) (lf 138551351017536))) (node (node (lf 112710479093893) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3227927)) (node (lf 10268876937) (lf 8412670172896167502018) (lf 132506789388489) (lf 3490133)) (node (lf 123705863905425) (lf 8265082710607389065360) (lf 110621361574202983892762670) (lf 1245191)) (node (lf 11068532859376786243596) (lf 8265118743802991411352) (lf 16980599003) (lf 2031823)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 68725987057693) (lf 2089087)) (node (lf 11879587985) (lf 106115691405471) (lf 13134568226422339960868) (lf 3309873)) (node (lf 1286173) (lf 8560262142083443753096) (lf 15772442795) (lf 3457381)) (node (lf 11611185315) (lf 12544200348022960848916) (lf 13577312605488242360368) (lf 1245251))) (node (node (lf 11074183301) (lf 132504104607917) (lf 123710025195679) (lf 3195139)) (node (lf 1220629) (lf 565315) (lf 13208337187768711561254) (lf 3522875)) (node (lf 6375612447) (lf 15906513101) (lf 110016382146554406048989228) (lf 3408241)) (node (lf 11879637157) (lf 1540282755446259734) (lf 2023635) (lf 116558702215196))) (node (node (lf 13490004101) (lf 1581209) (lf 123710025179345) (lf 3326217)) (node (lf 2080563219) (lf 55531042021381) (lf 1621353597059760200) (lf 3195211)) (node (lf 53328528777233) (lf 53331750363153) (lf 139104127393965) (lf 3391869)) (node (lf 102816082665643) (lf 136903762043033) (lf 2056315) (lf 15302418532))) (node (node (lf 385055) (lf 9224227824150619963546) (lf 15772475619) (lf 3244315)) (node (lf 7969714099905612644488) (lf 1630279) (lf 15638241481) (lf 3424599)) (node (lf 1335331) (lf 6107603027) (lf 140203907735783) (lf 12886007872)) (node (lf 6936768500368374268044) (lf 8255168603) (lf 17114816699) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 62126769446959) (lf 68725718491165) (lf 210015244632158)) (node (lf 1204243) (lf 140200551866543) (lf 1062977070778040484) (lf 3473717)) (node (lf 10478164980977407000588) (lf 1925325) (lf 68727060930667) (lf 3424615)) (node (lf 15369347237) (lf 118761551708356) (lf 1085498367919587536) (lf 1695896))) (node (node (lf 73735) (lf 132504104607889) (lf 140202699612375) (lf 3285391)) (node (lf 5704491029) (lf 1614019) (lf 131407143297191) (lf 3440961)) (node (lf 10805829787) (lf 647239) (lf 139104127639781) (lf 3539313)) (node (lf 1908903) (lf 8191327264458147414166) (lf 2056371) (lf 13087752250))) (node (node (lf 1155085) (lf 1531963) (lf 123709957996704) (lf 3244303)) (node (lf 118207768879251) (lf 112713432342661) (lf 15638257893) (lf 3342667)) (node (lf 88521357631641) (lf 101553901350691461298487312) (lf 1957999) (lf 3506557)) (node (lf 102816082649251) (lf 136903762026697) (lf 8389615675) (lf 2031811))) (node (node (lf 1302663) (lf 106115557187741) (lf 1876069) (lf 3178785)) (node (lf 50031738724379) (lf 7896134315035445444742) (lf 16712016073) (lf 3318163)) (node (lf 2886000675) (lf 102157552558725185994768402) (lf 140203773485231) (lf 14228185172)) (node (lf 8707709976289488437388) (lf 1126021967331868826) (lf 68727732019293) (lf 16644866148)))) (node (node (node (lf 2483200005) (lf 11216124826914795126800) (lf 53332690034719) (lf 140203773386943)) (node (lf 1812127763) (lf 1581121) (lf 1892455) (lf 3408183)) (node (lf 720662262378037388) (lf 1053962173398220994) (lf 62129722662989) (lf 3309929)) (node (lf 3154436131) (lf 118761551593620) (lf 1085498367650955440) (lf 15302066276))) (node (node (lf 1237127) (lf 2523172) (lf 9371954918371161129118) (lf 3350935)) (node (lf 117108257235091) (lf 1613893) (lf 9076843046387410583718) (lf 3547567)) (node (lf 14966579355) (lf 1695943) (lf 132507057823949) (lf 3473779)) (node (lf 1450121) (lf 9076798001593970114710) (lf 1126035161941164210) (lf 13893107776))) (node (node (lf 86321394720901) (lf 105016045559987) (lf 7181475939) (lf 3358995)) (node (lf 10805780631) (lf 125908377247941) (lf 136904835915977) (lf 3375445)) (node (lf 88521223381137) (lf 132506252353737) (lf 69826572574767) (lf 3408255)) (node (lf 1053944579064422562) (lf 123709622395033) (lf 8255266875) (lf 14228774996))) (node (node (lf 1187857) (lf 139100906021021) (lf 59930430971973) (lf 3211559)) (node (lf 120407194837147) (lf 12101532530700077023300) (lf 7315742819) (lf 3440993)) (node (lf 8338730055520019054755) (lf 14698602707) (lf 9372022478413690945710) (lf 16107044871)) (node (lf 3154468903) (lf 68725718605909) (lf 1711436586065690716) (lf 16913465468))))) (node (node (node (node (lf 1335429) (lf 12819226795) (lf 53332555767837) (lf 16980590780)) (node (lf 10805715085) (lf 864795044787617948) (lf 13134568226422340206628) (lf 3457325)) (node (lf 837756402579759250) (lf 8560226109437932765320) (lf 16040960235) (lf 3375461)) (node (lf 6778363941) (lf 1531274456545771588) (lf 13577312605488510992432) (lf 11543969836))) (node (node (lf 10000375941) (lf 132504104607919) (lf 105785658228184424664121374) (lf 1148553160883421374)) (node (lf 12013723795) (lf 175926222913568) (lf 61029808136231) (lf 3359035)) (node (lf 1302559) (lf 7315628109) (lf 68726792429645) (lf 3309935)) (node (lf 15503515811) (lf 1540282755446358086) (lf 203417839222866) (lf 17046896766))) (node (node (lf 9731907717) (lf 2539558) (lf 12986944728738600452128) (lf 3514795)) (node (lf 117108525670533) (lf 55530236715013) (lf 57731273498697) (lf 3424585)) (node (lf 35736342749213) (lf 62128917192781) (lf 139104127590605) (lf 3187075)) (node (lf 58827831877675) (lf 123709622509721) (lf 17114783959) (lf 13423370312))) (node (node (lf 112711552966797) (lf 7010609527555859234970) (lf 15504023779) (lf 3277079)) (node (lf 14563877013) (lf 7822338331541218279556) (lf 16175145189) (lf 3539285)) (node (lf 123708011454617) (lf 8855378520966094717072) (lf 132507192090855) (lf 1245319)) (node (lf 103915728511147) (lf 1794139) (lf 16980598971) (lf 117661971955796)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 68725718556749) (lf 1720444884832075870)) (node (lf 14027071633) (lf 140200686117051) (lf 130307766132933) (lf 3375413)) (node (lf 18143888236565) (lf 12175328519692063703106) (lf 9224444023324234498218) (lf 3539301)) (node (lf 15369281699) (lf 1531274456545656852) (lf 13577312604388730732592) (lf 1597592))) (node (node (lf 13221666949) (lf 132503030833297) (lf 140202833862871) (lf 3227907)) (node (lf 1946329107) (lf 581699) (lf 13208364209916567142438) (lf 3350935)) (node (lf 2080595991) (lf 15906480325) (lf 132507057873125) (lf 3457393)) (node (lf 1368229) (lf 12617996332616565440534) (lf 2023603) (lf 131951865233436))) (node (node (lf 10268844169) (lf 2040001) (lf 123709958062288) (lf 3178765)) (node (lf 5838659603) (lf 97926681079912863791333380) (lf 132506789404901) (lf 3244363)) (node (lf 53330676293661) (lf 62127843385361) (lf 8855504637150434525356) (lf 3416479)) (node (lf 102815948431523) (lf 123709622493385) (lf 8523849851) (lf 16107044931))) (node (node (lf 9961593105864873607174) (lf 9224218816401005428890) (lf 15504007331) (lf 3277083)) (node (lf 1269787) (lf 56630687899719) (lf 136905372803273) (lf 3490135)) (node (lf 2617548835) (lf 5704933395) (lf 132507192058031) (lf 1597575)) (node (lf 8707709976289488486564) (lf 6376087579) (lf 16846250171) (lf 16644751446)))) (node (node (node (lf 4630585349) (lf 35737416605713) (lf 1826911) (lf 1720444884832075870)) (node (lf 1543675923) (lf 140200551866527) (lf 1044961022799544484) (lf 3506485)) (node (lf 10478164982626875768844) (lf 1794243) (lf 68726792478821) (lf 3457383)) (node (lf 15369281669) (lf 118761551708308) (lf 1085498367919587504) (lf 14228324436))) (node (node (lf 188423) (lf 12550824099) (lf 140202699612319) (lf 3293443)) (node (lf 5704425477) (lf 1630403) (lf 9076870068535266394310) (lf 3473729)) (node (lf 12819112095) (lf 778319) (lf 130307900350637) (lf 3359091)) (node (lf 1450149) (lf 9076798002144061571222) (lf 1859795) (lf 13893058618))) (node (node (lf 24740957921293) (lf 172627285327898) (lf 123709555343520) (lf 3260687)) (node (lf 118208171548823) (lf 125908377215173) (lf 136905372803303) (lf 3391821)) (node (lf 123705863954589) (lf 132505178579145) (lf 62129856929895) (lf 3539325)) (node (lf 129205167022243) (lf 119311307448473) (lf 8523833451) (lf 117661166649416))) (node (node (lf 1433759) (lf 139101174472891) (lf 57731139264581) (lf 3244321)) (node (lf 10404368998033204142098) (lf 8486430125394151096454) (lf 9150666052579048063176) (lf 3342687)) (node (lf 6644097059) (lf 14430150867) (lf 140203773452463) (lf 14362001415)) (node (lf 3288719403) (lf 53332555817045) (lf 1711436586065690716) (lf 138553766936676)))) (node (node (node (lf 78582687194285503361908741) (lf 11879702701) (lf 69825498701911) (lf 1148555360443678942)) (node (lf 10109185061857406386195) (lf 175926222913568) (lf 61029942616103) (lf 3424567)) (node (lf 846764701413228692) (lf 1679437) (lf 62129722662957) (lf 3309933)) (node (lf 6912532515) (lf 1761367) (lf 1085497268139327664) (lf 15436284006))) (node (node (lf 1368199) (lf 2523156) (lf 1843297) (lf 3416479)) (node (lf 117108525670547) (lf 46734412161093) (lf 9076870068535266164902) (lf 3227973)) (node (lf 12819095703) (lf 1827023) (lf 132507057823917) (lf 3506547)) (node (lf 1044931881714614408) (lf 123709622509781) (lf 17114800375) (lf 116561118134336))) (node (node (lf 95118293082253) (lf 105016045559979) (lf 6778806307) (lf 3178773)) (node (lf 14563877015) (lf 117111747289221) (lf 16712016103) (lf 3391829)) (node (lf 106113677893785) (lf 123709085524113) (lf 69826438324327) (lf 3441023)) (node (lf 1417261) (lf 136904298930329) (lf 8255135803) (lf 15302516836))) (node (node (lf 2214731789) (lf 106115557073053) (lf 59930430971941) (lf 3227943)) (node (lf 102814874558611) (lf 12101532526851584983048) (lf 7315742763) (lf 3490145)) (node (lf 1351717) (lf 14430134419) (lf 1974385) (lf 16107233392)) (node (lf 7449468967) (lf 51133398294557) (lf 208915598770268) (lf 17047683198))))))
set_option maxRecDepth 524288 in
private def p2485736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195e392865684db15b447f895e84cf09b42da826691e323c445642eb856a0baa4cac4d90ada16724c9c0b512b526462e785fa8d331af434c823e931f03541db498d8336091a4bbc195117908c62e78976844708c41114627830e1e72312c6270b5218924c5c4e7131314bc44dc46909291b96372889b0bfd261e2fd89858b460e1a4c1c36b075526061a5858e92ff06a42bb84b892fb25dc11f497b81960eda4bcc46712bd25de34988f10bf525d60658417076d25ce28581da92e3065c24a496f831a073c0f6496d839e05f24b5c0ff023d25a61b88419074d259e2e7861292cb1d1c31580028d7f1d0c35f496383f2161a4b0c2510f15257e2e2856d096d224e2a086028e9b224c3a6495d816a0dac4adc23f10960e224acc5d5081a17ea36ac6d5061d255e2d6839492ab13241628953095a12a40cf8557102d254e2308463102d25462d18388927b0b0c49e494f8e1612124a6c4eb092d229e17784ac8e1b229c386469b89be172a329c65300dd192e34d864b0d620a8a4a5c2ef1293116c254494784a21ffa4a2c5b308ae0cac1ca410b827a042a26ec4dd0b95250e267849492830d2c22546cf8d9e0c3a49fc36b070d24f622d848492730b0c265848c8d2302d449c463f847e1a4431f86b3054524ee27a85ca911f0b0c4474939880e24de161838e926b086415349338bc224c63ff892f84a21e9a496c195092924ae27485ca9253151c24a46d185ba126231ac30f0c6a1b420eec06703e905e6102817903b9249e2d88602924b0b6c24b492384f6074c0f9490588ce1354482484782b2211a490c4670b920bcc26984bc923f0864291891d8baa17e448dc8330541246601b80390495245e24389158b4217e2374c75b0dd1197e00180b90c561d1c32f491385ba0e52488c3790735243e0cb82e3092d24362b485310b29242e214837d076524260a282a2909b2134353490786f20e52482c18f09291d663ac875b0d1d0896112807a920703141cc490188de069c25e48ff8b62188245ac5e1116908d6279859e844f08d4113807a91fb156420f861491f7092412380cf0342067c41348f98e9218b247bc21b06a2163a47ac2f909c20bd2479c5cf0bf123c63a2875091a7182c30385310a82234a458c2f3116216dc25e443d827a0fcc21e408185fe020417e48ef8bb60962476c645091122ae2b882250b391b863a886478e8a1b82320c6930d2e190432387510dca22aa475c2d7092523a6127878a91cf1b3418746738c8e19ca472c295052e01ea471c64b0d4e096a470c1cf04dd18f60618377072d0a3631e86d485170a2c14648df883e184a46ec135118709ac13781371185236e10f807a91b309f430348d789de172a46ac5b7072d234e2f2831c91a30d741ee8456919f0a44149807a919b220c465c78b049e1e8a464c84b0715231e2df85ca918b212c12148c3840e01ea460c467092522fe2a48494917b119c24b48bb8a76125245cc22b0a86167a45bc32f0c0522d62b6862091671784301486390c61a42458c2f30b920ee2431c63f10c522be2e785290bf122b62ea85fa91570e342d185fa915316ac24a48a78e621d4a452c2d7092d228e0c6821f114306940df489f80260ad415b8308851b0a3403d489d8e1a1cc4371489b8e021d5244cc201026e01ea44bc18f092d1a1e39886868447088c03d472d8e5a1c263a78708912b1c2431f872d0b1d224e31f86fb089522462a186048cd30de41cb46398c7219a243ec5b708d621f41cc488f86d60e2a432c6630cd71d2433546df90ca1b7a446c5490c09222e0ca84ed037d222640686b28f931f24009488786ba0c2a442c3e107ae1faa441c251110309343e1487f86ba115a43ec0bd00251ed61bd80aa8e171d14385476b8f6a1dac009449f893e184243dc3e107961fba251c4a30c2121e62e084d10b9521de42f86f890eb01bc18786530e921b321c8c5b70722125a439c2a3105720ac124487187a20e5a437c833054d20b641682a090db1114435c6b90dff1c0437f4869888a219e3a688658e9e1bea431c6b3054d2156418872c8e57217c395471590aa1d62352c7450e29192632486a490c313ac24a485f8eb61d6242ec7150e8a1d7a42dc46709aa12e242cc75f0d3f1d1434f46ed8ebe1d14376485786f216f242ac75b0d61214e324869890a30ddc1d9484f8b22115239bc5a70bf61cdc426c75b0e9511f623e87510c821a4c370823d09020e1a23ec5ff08fe11f411e8387109720e434b4849817a0dec1cb484782ca01ea422c64b06d2210e39b85a69083017c0fa465b80de18f432d483f881a11123ebc187047906ae0bc81aa83c309642fc81e105410f361e687d6907b08fc41dc8130ea120e632386e4906f13c42cf4835854620ce35988318e9e1d32417c3810b791c463ad8710905b091c415c6b110531d6c34d4827800601bc31687490ca518c6001862f8c6218ba412c69510471cc438646458e1a191434a823c90431f6c40fc2510f2120761be83bc8d77192435d481b8e9e1b7a40cc07100e60a6240bc003061e18bc3a186ce902b1ad411e88138c821a4a408c0030c7a18ea407c5d50bf120363a786908d1308ac2cb455b80de087432887470d110c6618c8012895706842ad84aa90170344124440b868e102c225480987f61064222480785ae0e52402c7b310071fec400c2190541) (ReplayFast.packedGroup 6 0x8924f8c35d06191a8636986a093df0e541cb89ed805e0ba24f5c37106e6205a4f4c1d702f9279e16b849710df16dc1cc485590de17fa395c72b0b0915d62ba86208b0f23cc42a858693cb1554254460f883e183a4f1c83b047927862e183c50b9519c624285a5070d13fe12d809d04b2096c27f80f70ce21b524efc36d07fa27742fd45018a0208ba4eec7510c8e0e1a4edc36f0715276609581330889275e151812904b527560fd828c8e3f1174242452d8ad217a430f445f8d9e117c318430f8a5a0c3c38f466b8cd603da4e9c12f04b526de15882ad070d26c623384d309291fce23584988fbb26c44db851d0ddd19e63ee86788eff17942f1879500121dfa3f0c53b0c050cf619e853b0a8e1f7e3f080110012003c009433d8fe61f7c2a0801100120cf23bfc7950bc617943bf49d1829e0a8a4e7c3f70889273615c82bb0b79272e1c4832507152726316867c938f0db41f48388938b176c0998612938704b430949c186720cdc30749bf85620acc11749bd8bb626ee21186129373176c2ae8610936f26c424682c90ddd26d628886029367147436747338e6616324d8c51308ba121a4d7c7e50c16181c29885410bca1dea46ec5e30a6a182233cc0090cf11ef63de88dc8ac300242b0486390c608fa4d6c6d30d2926ae38486c49353141c1a0472d8e5a161a399c6ff0e65269e2ed88de934b119c26884949347176c4aa499f896e12f410684728ddb183c37683a6932f080c1a0497f858612224b9c3f708061b524b2c5db05421c544aac5590c21254e22d84ac92470f24495476b80121daa3e4c5430c151dee004877a8f1f1f943e4878e8837106c2118874867b003c19e48f586de0e22473c72b0b1d2376008800f00121bd2432c8590c21210628f89388fab0f242e547d18b62187a3e6c34710e91f2e1da83b700820df41bf801105711f26303860b0bc617942a680088f8f071c40b44dd8b8213723ddc0f710ca034a3d4c6a90d651e3e303860b0bc617942a6877a8eff004400787168ed70044007876a8ac3004400785608cf3004433c462f87de18ba3bdc011001e1c023bcc5c10b861fb23bac4d108ce1dce24b8495065e0b9a3b8c5c109ae172a09cc5c50ae612da052c139014a00f23b7c27900be07b23b6c5b3072d039607281be8ed3085428a88748eb7066c12580cb036706cc076474f84f221023a4c0cb132d1d1e0e7899f00211d16124823f101a1a723a1c5f107e91d061da83b70b920bc239fc4690b791cf611c8237062d1cee197839a8e7308e43da47318bfe17e420084150ba21b3a397c23704dd1c962dd839a897712ec2d584be8d5f041418b4679801e1aba03cc9650c6219e43678527031501d603a807880271dfc00947178ece1cc2380c7830e5d1bd63b687248d5f1dd43e445658ef21c5a2b0c7690e010cf63bd86f4866b1dc4357431d8bca159217cc33d0ac10ade3b9831c8357010415b403f807e06aa17bc33d05f10bd619e82f485e30cf417b42af866a0abc178431d8ede0c72008c01106390026004831c801f003c18e40138fa2004a398c78f00251cbe3ea80128e4b1eec00947178f96004a380c7a900251bd63e680128d5f1f1c0094317862e004a15bc2b700250ae615c801286230c4400942b5856a004a15dc2bb00251a0e35786828ce31abc338464d8d5e1932187c6f5061d01be37a806e80071bd400146338e4a18ca1bac74306e919fe3a1867e8cf71d0c33d46658e861992330c7430cc11b063a186c08ddf1d24473462d8e9218b2321c7470c8519563a286548d8f1d1436346518e9e1942194c74f06511aa63a786a88db71c04377401f8e62007a36bc7310e5d1b4e39887168d931cc4364409f8eb6027a2d3c73d0b4d197639f85a68cb31d042d346558e76169a328c7390b4d0dd636d837486531b5c194430f8da60c3a04fc65d013d01be32c806e8c87194403746378caa01ba00fc643003d000e31b80028c6718cc00142bf857e2552146c3390519234e159895291630ad4469407980f2237243ec2bb10f915ee2e488b08af317144bf456586f20fd22b1c5391245158615b88f4834700e40d1437585620dd2213c3390ac50b3e15682ce884b0ce42b04367867215921b2c33708490b4619b8426808b0ab41684035806a0112178c03b05e10d4e199835286ab0ccc1aa40d3806e034a173c2b505cd0cee19d836681b70cec1b2403d807a036a06cc03d01b106ae10281aa86830d042bc42e5856a0b92174c2b505d111ce1a0857a88770aec239433f867e10ea17cc2b705f10bd615b82f48afb0d042be42f7856e0bda104c20912e510f619f843c934325442fd48f98b920bcc25b48db8cce195e32b806e917b034c00188f90cc50eee20983ba9133135445e484388ce1252316c62d00051c163ac823e8d7b1aa43a7875c8d5b1af435646a78eb61a9a046c08d113118ee11488da8c57000c0c5862b0e8e19e2117c75b10850886117822100f5119600184650c761abc382499f8bde09a2478c1d102f91b36114807a8d0b02dc317c0f7000618bc336428d861e158436687490e4107260e4830f051a1a12349c8f10d2526762b48620933714fc24d49998bde141c28489990c4105ee0bd85bc933316bc13446758cea01ba4cbc0ad01d919d632887470ce925f629f88ff832a126a1ddc0b512f90ed61da85ad0775)) (q (ReplayFast.packedGroup 6 0x63c43048d98bce23624b7c3db078a0bd24b6c40510a9245e34a881310461d4448b48e18eba18423a3c82910be09244ba86128c7726dc058862c83d7069c4b6400b839e002c00388e104f207ac3a3826700ce03ec005863b12dd29de3fa87fb0a361ff23b7c5e70c0d1b4642f8ace8d9b06442a586d083d7002c0f5876f011a080453b813b0d992b3e2e788de94ef09e4090472f8a6e2b3a0f5c1cf0016001c4708279046e019c02f801105162394238872f0bde04ec14d8a77041e07ac287476f839e002c00388e104f208dc0c6896f0ede019c00884710e5e29dc09d807a95a3153429c8010959f152c00848e184f2040c2f8873d11c12b361ea88069597167419685969593075c3974ac780de1c9a4cec5e913391cbe2f7872e958b07340f6498f86fe263a561c527081217fa560c80d047919d633a815292db08dc237818d12d92afe2e185ca957b09443d24abb8206048a4aec40712b914262f7850904e11d0e0818742952f16dc2494a6b925e172a522c86f0925160e499860286670ccc2c14a198b82286250ec53d143921a61bb8868924711c4491476b8bda17a42f5876a945f10142e785fb0e96217c46f49eb8436291215fc2ad057d27a61568a968e1b131c38647cd86661f3220dc3370835011626780448283001c0a042b1856227aa3a3c2370e8d252e262894a84db171413649df8ba6277a49ec4c71279250e2338942897f170425f4923846e27a203ac07100e923e626c88f88f6f14ec535477b8b86248a09cc46d02711dae3db876a89fb1f943bd4041808228ba17cc04105f10bde02082f685e30104178446589fa119255cc3dd13e124be2df892e956f1a3c11f4ab583a609ba559c2d707312ac61a584c905f9192e3258246907720ec2ff4489858e06242444aaf8dee0b42556c7eb06ee1fba555c45b098e121a554c0c70e011cae3958614954f13b42494a0789aa281a50cc467096e267c18a850714310bd602082f4954b0a0c3054a7f830e147c53f45a5899215642d24aa388b2066c25e4aa188de069c25c4953898e254a4bfc4c708b625fa1a6c34d02a2112a54fc34d08912a7613c80ff02452a6e263845b114d2a665398a4c952f0b041638816952b107c46f85a3074d2a4e21e83bc8ce30eac32ec6db0cb917f62fe87510c8e1c2c3384a9185de1e62547c05d02351d36206814f0e99261e40d8831130d2a361718a8c8e1b1c3449e4a8d921e031c2db839a95170bbc17e4a898a4623ca543c5110b152a1619782ea9507155425d495190721d444a84a818ae21882386c4050e1926ee4dd865294ff116c262848694fb054412c817103ee209a4d0c6570cde21d407b85dd04b521a61df8396804b009417547ab8d2e204c41c875113411bb605a87968c1f103443445618f5615822d2c2ef083e183c2d085a50dd929ee3f285350a8e1dea53cc7e50a8214c43bd4a77840e082c0be4a75802229d2051c38101460fd253ac00f00120adc11d89cc90ff0f3c43f495192a217da539c5d10a2e17e222fc38b0b4a121222ec45d08bd294e2008a52916b171445a4a718306062431680af047d29be0c1863094db061c10e4a6b899e230247cc56708da23e2496c56708da12e2022c4670a7e24b200bc017008925e626789788f7328243dc4a698ada171430f81430c4103f607e83f494cf0144183474d8e9a17fa532c62d02de08f2531c37707820e5a530c5d10a3217e252fc4f10b951da610d85210ed1297637882d0875b1ba41d64a49949208fa52dc6a1095921de3098877088929661bb83c10b8603641cb4865897a12dc0cd855510ca091a525c0c3073926ae24289ab05f925a62e98969149617ea52bc4050bf529561fc8a538ba617ea528c409149f14842ff4a4d8bf617e419383f90d9d163e2c787358e6a1aec1504a3d8ab228f2525c8310dd5279620b89e4949302b41cb48d787aa235a523c5230bfd290e28a8a42948b08543b48875148717442fc486990d217ea25fc4df097d219e43385fe9483121415e8394947f20c44794a3d92aa21742574a3b89920bbc1804a3990ce110a4a4c4c50ab225224a5c55912951c3638685fe941713bc5054a37906a23ca51ac4050bfd28ce30485b1092905062358497092a151c17340d987720ecc0a080a101b128c60cd821910591a8e4aa85a10951160e2c187cd0bae18421d4c6a30d3e1b6c3af83a8945f0bdc1e482f0945b119c18a85351433269450c84929457086c15346df8dbe0e1a511c5d7144528a61b583a6944f0bf425487110d8526ce28989b28e670d440a8821b0e661122512c3770729288e2ec887494430b6448147cd86a21f3250fc23d0d1e20a41244a1d89c6124c195857d8b3e1654101857c8fab13bc3ea43a98752168c46f4a1b892a22dc50cc03105cd20ae41582a490d721ac1524a17901a08fa431c14f016a218a444c889047d183e25487190d4a1b6c3af83a70b46183a50ac5070c411f562e187d4942717843034a11830e0912507c22f0d1d28362f2860694170f6c2e548b18a76181445885b109251a6e2e0869a93cb279430f4a0984a21e22503c4670979281606584170e81280e2dd8396940324cc3f048bb89ce22ea4ffc3d7073127f632a875093f7052415149f9909608fa4fbc6d70d6d0836105820d0c4109060c4824093eb08e407f826a93e702d43a242258466) (q (ReplayFast.packedGroup 6 0x2daa4a1c54913091ede1e5839f028227dc50f87b71286091a3dbc7db0fea0b0c3c087e3047a1a5c40988390d6a27ec15082a303f205443db49f78a9208f440986b513a21ec44c2c2850c15250e560869c866f0ce419b8614828305043f548a98302061432f41418f661f0c0a083e30d1a1f8c3e9887b083e0ea406880cf104e20a4374885f0eee091c56f861509c222a2413c68f0d6208fc11e82a1016e060410b8213104d1dde20f88290dd2217c3bb824715be1854454c4a70ff105061e587db073e05043f187810fea061c161823d0d1e1a5c409882910721ad4124824713f60a8410b81f90f6f195c33380d3150602c41c541418796039c07480eb01be05043db87fb0ff220041a5821909aa119c2e486b30d6e20b440686d7033608f442d817f0aaa2a1c24a47b78a761fe44a187b70b9205fc0d782bd047a216c34786971026155442f88390d6a185430882a3087b11044c2414182821fec400834b099208642ac89f682831274178839f0a76139c3f18b75047a08fc0bf80b50f621e0c4548495093605042db85b9077a2a4c21e82bb005604725bac7810d1e204c41486b50492091c4fd82a10336068410882170c6e06fc3328197031e034c04a870096bb09f45ae4895830e147c10c889510812dce0ca88a8958b087c5624b718882288c3094b6f830208f25b6c4bb0b920bd25b2c2390b792c860b780cf164101a61988068827709a409d826e869307fc25387cd084a0a3439483490cb52816414885f049228144b34b61829e10345b243a9875209223bbc8290dd2217c3bb4a8386d60dbc06948f5816223d24fac829045e091c0d08a2290ef1b741c346df90ee11142d186de827704ec084482f847220ba3bbc24715be2a0c30a429b8bce09f405d823901fe27d413781cd0536047a346cb610eed0cce11c80ff156a003a10ec36f12b50216042806f06661a3410e4b6b8fd618fe05a863e92f716bc2dd897b04912b8e0608ae285ff02ec17f4b6989c622c25b3c0b5047d2d9641a899091bb181c46e85b30bca2c141cd4b6380560ba25b0c0370752246217fc23901aa0bfa14dc13705352d7e193848c96bb040c08f4aa38bb6091c551865096b716c42e6886496b315245764b5780c60492549c37f152602aa17fc37f05fd1cb62ac872c96ab014c16b84ed06112d4e4b882e709252d46062870088d311a428749ef86f227ba5a5c0c316952d3e0e0817c969b030c142876d0c0d2cee07d8b3a86430c84404887496970a143b6860896930b640194b478caa1aaa5a2c81505452d0e1b9809707552d060b784ac802716940094b3f85460a8404182130ce92c8600e865e91c30554590455f88c2157c32888e0941f283c11e4b3d850a1f22576c5e715d91eb63d883d90f591f9e3f783d90fcd2cee0aa811a967316a4303460f829e183a54fc23f021f043c12d414d812e197a07cc14d153d027e07c809e966f051c0a5863695bf107c5144a198a9a2b7a473ca7d05411e3e03281248e77052422246d18fea1fc43ff87c30ff60d2c265873b0a3623cc368874a8e771fec3fa87fd0e760a1413e87b30f72086428f88e7134d1cee3fe86070f1e182c2d985e30e76153a4e9c4d114311c564e88715134d0b86170803289ff274c27f42ff81fe02aa01ac2ff010200d2591c00900222c8a481c2e312052c4e2f58b12966b2b2c27e4b33816a1ec2598c7a3053a220a597c5ed13e90666171819909311a2626d8688965b14f429784fc965717ac21a861e85ab0b5427e46c58d8a0bf24d5c2c313552ca60cb818f0e0122fe0ca88be964f152c29b84fc964b220c3c54b23801e1c5a590c15d00f52c7e2718a6a963b000c3934b1b818202ec38042f98aee0be2048c5950122165a39fc73f160929f60a48a7c9633137c27a82f0962f0e5c06187b0962b053c31f4a8383360bb454149d594e62752589c4350c450be626082f909712aa605f8aa8962314e427e4b0f8a22148c24a81950f652c362f58b0b960a125a584c41312b52c1e15a8496960b0b8c16e82b7001e004415a4b038a8e22ca580c2dd0a96126a48bc9170479257e26c895e95ff0b641ce4afd9266181a40ec43510392bee2b684b8911b0a1444647958b6e144424a42238f2a088a568c79515a11cbe3ca872e80171e540054a758f2a29d2458c795116108963ca822480131e54004400f8f2a003a3e5c7950f9500463ca8010811b1e5404648e58f2a2392467c795119d08863ca8220844f1e5411348478f2a211a461c79511850a2e3ca828a80f71e5403d4af9842a0a8257bc18300f12bd61ca802f072d27b61ca8397116e27b24cfc46711ba267a118c23104792bce2f185e509f92bc627189e095bb144456e87b895df205415349218ff21fbc3ed89210fe9224616b839c8643111419084488fcb1ff43d987fb0bce22423cac7950fc90ea620f83a895db09ec3044aeb857a2ac61778ab0945705445154ae98bb6096a2c3c2190a46161a573c2ef074d2b960b7882695c7018c0914ae18a4210542ff4adf8bce1822370c2c30a360e1c37085f693ef27dc2c64add84fa182a56dc19f0c592b6604b824a95af085c43a4ad58dde084c10b86528f2b09443ca4ad3854220cc479486188d6218253fc18f031a153a44ac4cb06962252396c2190a3e1cb24dbca7f12eb1c3c42987d68e5b29fc262872c90c3) (ReplayFast.packedGroup 6 0x99a3bbc36b045d1b4603487a28d4705fc45d4325864a2d7a34cc9fb0d3101a603489468d332b54150468d8fae14a441d456393f6298456b82a08843007412480970ac50eb64fd80d108420eb4358463d818a21f21c5c0b1071515ee26f89008ac70a841518247010607e457243a18b9e20a442f849f04920e844b343f78b9e0eec2af849f0d1e1ac43a5823d047e0fdc4798991003a02c41fe840f00f2234c0b7865909471924123449f9052217c11784a3048d1126414885f093e091a1fbc2a3167e04ac4e1885904910f8e15082a315f2020c0a382fe87131564388885f0d450d260c681a7037d03be2ed89a312ca1d8c10d82150d76214c35682a3047e275c07741f78b46272c511406984a201a20dac829154501a603487f081df02d433a406984a201a43e1406b836a248a034c25100d201ac0fb83830fa61e043fe80ef0fdd07de035837700d207dc3fe8b61162d0c863478a4883ef0f0c1c1868d0fa61ff43f380ef96c207da034c251064201ac1c4868d0fc61f4c3f7841f075203440658069029e274432586b10d721ba442f86ff11be2a5430a88090892175c1a440698f62030c5258b4d0eda181c13e87b90bb6269c3b186bb0d5a0a8c12d814501de03b408e8049009e01a21c4c3770c7a1ec44e886b3101a2922190c06b07060f0c34687e30fa61f9c1eb87db01f21eb41d480cf064209f414287b90f66269c21e818503021d8c32f869881f30ea4068841f01f10c86035838307861f9c1d480cf07ae1f6c3e987e30d1a1eb406188dd0da21fd42b1857f0be6179c3f28609030e29e41f18b4485ff194c538823c80d701ac12887ea83ef2b3c3b188530c9208fc11e824716420922035c25103ee01ac3e183f705fe0e2439d8279064107de128806b0f861cec2bd839f0ffa1ec420282ff064226440fb875701822d5c35d89088e77053c31f457b8fde0fde51787fc85ff1ff451782fe86431ff42e784050bf61ee436f874a85ff1ff420282310f66061c43541f785fe002c38040f9829e274432586b10d72217c37f88df0c2a03e42eb81ff0641050635d88530d5a07da035c2510fd61f0c0358141050a0e264c287b08283050420387e30fa61e043d987b104fa1ee4172c5db054a217c46f86de828308740a083a901a21cec3d94141930a1ecc43587b1030e09f411e87b90dbe1a3a035c1410fc61f4c3c089850f6201ac3f7841f06d60ea406780d101961cec3d989430fea0b343bb868f0d621b7437c838908060fdc172857b0f710e261c48387088a02b416181450fb6014c076477790be269c17287b88e77107c3c087d30fc6209c41486e910be1ddc1238adf0c2a129c3fc84d509c2136c3fa87db112a1fea36fc5db10521a9c42f824904b626f4309809d07de1eea152c68f0d6208fc4fd80b1104d01ae4c287b10f021f4c3f18141117a1ecc4a187f500d6100c1fb82a50d1e1ac43db82e50f7208fc1c280b10af7176c22e8b4703ed0b964a182d500160a6c380804903260304031803314320b92152cb3912861fd43c087d30fc620a43538249054a15ec166845d010a173430342cd816e0b3446487b68af7250c3fa809d0af60b5457487b88af702c43ed82c3071727e41c542a586d2168c3a34085908a1d1a035c7f50f660e7c4c287b10f021f4c3f1819d00d61a3c35886dd0df223d4152857b0d3a021435482d503ee1ee22bdc2490af6091a152c4230e7507de2ed82a311ce08f2042c69f0ebe1a7435488f50fea06743d989850f621e0c3c087d30fc61f6c1618937069a0e1c05683690b460db43098611082e1d0406a8085028a2d5c380816d001618b43dc89bb04b207dc1504085854a112c0fd808480d71fd40ce87b3073e26143d8882910be0924123806b0e061bec429881b11ea15ec2118149137a1b7c3dc82c305aa1f6a2bdc7810fa6034c532866280d720a4123824910be1fd40ce821d00d5067605b82cd0f6e212c1c7406b93b2066c065839f0f021f4c3f1806b033a067c1a687f90fb613842bd48bd873e1e043e987e311b61fd40c3823d0d1e1a5c409882910be20e435a824905420a8c4fd88bd042e084c058836f11ea272c5b848db8c0e179453d860a90d71e043e987e3043a21ac35889fb104d21ae10e87810fc620a442f8249048e22f435986b9142e1bfc05b886a917b0a844fd82170426236c069486b83361e043e987e313b201ac0ce819f069a248210ec0b10439067603580d3033a236a3dbc0b704811d664358940828305043f543e3828a2d720a0c1410f850e2e05889da80d72044319862d0cce034c036806b13b226ec2eb8972828305041c583e30d1a1f8c3e9887b130a0ea406787b112861fd416a85638f7211062ed89a7087a1d8c0c486bb0d5a0a8453e82a285ab0a14029800b05361c040c980630ac62b8c08180c105aa00ca21ec23d0eb2269a1c5c141073e0f2c3e987810f6e26143d889430fea060c0c4843d0716091c34e8829101a1ac411f89fb016222f21c5c7db0fea0b0c3c087d30fc627dc11f868f0d2e204c42f88390d6a24dc1c582a30882168c30949f78162000c40886330d02199c069806d084627ec0a481a30dbe1ad422d838512e6175c32a443d8fea06240c187db05861e043e987e304921a74414869f10361ac43af874513f60a8415180b102a218c431b81fb0c2a10f43084985829e)))) (q (q (ReplayFast.packedGroup 6 0xe5201dc3c107aa1e642d28790807300ec01c84ac8a0b195c03786670d022a0c0d181770ca9109641486a710be091c477861103fe14141b284250d061ca214dc527090907de004801113990506203814f0eb104c60fb829b02821ac435986a710be20340984141853607dc0a0843f004a1af219bc85f066e20a448c82a10546086c3eec6650ce91af615182a115f2020c317429b83ee15fc0da80250282183414e87a30f62058414d87b310021acc406827d0bce08f411f8187015a1fd45ae87e6853709f414d46658256092214dc29b001603be58d80ee8c73176c12489b906ca2714340863904b60274069458190521a9c42f8919066e2cdc33f89a306cb176c415824683ef07dc359880d16cd07de40082a10546051c10a821b016a050421f857f036a00943c087d30fc61ecc4f9823f166e194c32d868f0d2e1a5442986650cfe1bdc414885f1072208c541824706ca16040fb861086cb217c3f187d302e21fe40d1863b02de05dc3fa87dd0bb219620b8c8290ab20d944aa413180b600943dc87810fa6176c11f823d0c26096412d80b702e204c231dc4d5101118be15187b90f021f8c33a812d0bb6184c35e89d6826304c4317412d85460a84041812c8baf02dc31d455f8bae157a46fc91911f523762d48b5a91b70fe44b4445d8566117245fc4d1145922561eb8a20866709e4199488989aa25da366c46b0d9915ee2e0857a90b3171c595484386622d8a404c467117d016e058823e8037006c02d47e794f6182226fc21b02960a9a0dac1b5004a1ff21b2c6150712176412483a506c906d601287fb004a1f8c3c085cf028210fc1dd855d11e6264453b84df036a1fe226fc0250fc61e043e98141087e0fdc1c2870489bb135442141b589aa119c58741af8432246c54440ef824a018c38040258282009426e825101de1e7c2e0887912de281c0cd81af048e16644d2869d036a1e9226ec0ef004a0504306838304a213743cf82fb101103be01281410c1a0e0c24e80ef15e20bdc3f385990a761eb40cb892709bd1f9e0a0802501de2bc41288141087e1e943b2878d0f2621643cc40ef804a05043f3825101dd21ae2a48927117d03be21f83830f421d943c980ef141223645ac87850f0e1bb443547e7828210fc12887a10f4a1d943c687930b9e1f9a42cc36b07ed137e42282e707b606e436f41b58a2228fa012c8af112a06d401284de8ef3150c57644df828213c44f084df05f60bd4128879f0ef217041b5884b016a1e1420188d9050a28243c385db030e08f4507868f08b220a44c684bc909708fc425888e804b050444a81b509e227841288383093a0bdc42c879109e2009242cc2c3098e116c3cc88ed05de061c3c38543045622e42cb83430aaa289a0dac89510b206d426fc14104a213763cf84dd0f2106d60a088bd036a278426f87ed84a21e7a0dac2fb02820bd43bc836b0fda094446c8a090f3e170426f8b5b036a181c40082850f0d1fb612883830eca1e343c987850dda221c373888e8ef31fb43bc879909be0f7c2e54859912a0504128843f0f421d943c6879301de28244448858804b0f6c1ae86df14160c142d488b700492256128879d04a21e9446d88948e8f1d1c11f48db828209443c9878d0eca173c278857f087e27843cc836b07ee1e7c2e08a0b0f220bd4161886513be116441d48d38b9e146c479874b10be27043ab87650f1a2326443855c912b225445ec2510f41225644a88ae8e0b173c3828954915f09443ce44dd87b6137244ac141087e09443d287650f26173c28d88f307761572444c0b5110e1b9c3b189550b46175c2ec823f10261ad415082a3043608540a38875059210441c648878d76214c1f1486b9112200242ec95510ba252a2b0c5e30bca15820dac6b1036a1aca404c80910f1216646c8784908b0c5450e47478e8e1a3a41dc5cf0ca21cdc32a86b30eba103c3a882a113aa1842096c12d0ce920ae12c882782ea068a40dc2ad05661212404c96f13a515762e7874b0eae217c35d861112ce0a84151855d025a086c33a47e787ee25543b1875d10a620c411f83850bf50cce19985ef001d1f9645785290ea21c2c49e47c98b5216ac273853b14361eb23ddc7f905f6130c26384c90fea1fec29d87ad124e25c4173831506b215f23d6c4e70a76249c24946df89e6221a368c5f90ea21c2c49e87f48c9b0dac57345998a76249c45d402f87fa17ea010c021005e27c20a0c60d053a0e0c0a044b580560b9a211c53f0b3d108625a85988807181c3bf85410c15050603481410f150b9632686d88283050403487968283050403487930f1a1d943cd87a50b9e10144c8874b0eae20a442f86bb10a6184c21182a5847e108411e414180d21e5c03481410f35099e201834708950506152806902820a14133878482830a9436880690ede1e24133878502821f243d042678dda2c520a0c10d05ca05fc36f879d03060504133823e82831d943c68793016e02c431986310cce05043b189a7137a26e4069863702a2086c41546df8a9213ac51942e5847a099e133868e854b01a43c3873b0f0a0a9413e87890eca1e343c982e4854b01a436887870e761dbc3c487650f1a1e4c3d687a116d21e740c382a5087a1b7a3d6c8010d62099e42f89a70dbd07a640a880082d7179c304854d0a722c8c0818b5d0246017c0f4816b026e) (q (ReplayFast.packedGroup 6 0x54e00c80850ffa00843f581310ff6183414e87a300d214ec49384e70b321eb44b887c905ce0c541ac859f0b2a15f40d68153140e0f1c17a4085804211d400c87eb0c1a0a743d18069087e1f8c3c087d30b9e02141dd80f9101a20c411f805b11e617ec1c280b70ca20fdc0b9846481f31acc34e82a10546091c04181f90fb9012e272804b05b62ae2042c0190fd6183414e87a300d210fc3f187810b9e08f41dd868f102620a442f86b5048e184c30881ff0259008600c87eb02621fec306829d0f4601a43c180210ff2136c04283dd06ba054c2ce822502b22342042c0190c1a0a743d180690fd604c43fd808500421fe426d87f50f061f6c07c81870f66150c45c868906c60d642b3856f00f613f4423842d0c16114c14283c70f621fbc05a884a81f300643d1860d053a01a43f581310ff6008404287f909b61e0c11e868f1052217c123819b039203e422c85a10482172425c85550ade185c423841708a5090617a84bb097a054c2d485910c0503e60e480190f46183414e80690fd604c43fd8085047a1a3c41480210492032c123819b0d2a208c42f87f50fb60b0c3fc84db0916144407c87ef0b9224b4120822f0b9a180a120c78306d2168c3a08417085210c430b84fd044a155456540f980321fac3fa87db05860dac42580f91665072600c87eb0f46183414e806902621fec0108085047a1a3c41482470336217c3fa87db05861fe426d8783078e1fbc17a836b109612ec05a85550ade1ec442380f908b2168425e86170b52105c427860281f30064042823d0d2a208c3fa848b01f22b72042c0190fd604c43fd80210ff2136c3fa860d053a1e8c03487e30f021f4c3fe824102fe061c3d9822b0392144423f847b010a120c3ed828d00a60d7436f8421037d07262e788f315a628dc3a58751010620a412382490cca07e4282408580321fac3fa80210ffa1f4c12082c3051a060c0c481870b9e1fe43f1878105961fbc2e480850d1e1c1c3a5805b090a29cc0e442cb858604c41b589df10750a3600c81890b9e04c4306829d0f4601a43f187810fa60f1c1c589df0fde0dac41d847b08f2117420785fc8483173c098823d04621a3c40983fd081e20a442f86b50ea2091c30882a114e607e414641538f0615bc4238456804300643fa87eb02621fec306829d0f4601a43c1849d08b609043fe832102a6014c279835d13e222e415e87b3030e08f434786951052208c124848b019614442ca857d062a15ac1758847004203b20a9c60d00321e8c3f581310ff6127422d8321053a01a43ed82f10f760b0c16588ed0fde00640c387b303060624306829d0f4601a43f581310ff610fc3c087d3064a1a3c358823f00b60a8415180b50c62020c33b868b14da01b40a943258a8620a442f824901960ed420b86130bb62bb43dc4321853a01a43f583dd078e1f6c3f787bb05970b0c476884b030e02d43d98b3d0f61090600c87f50fd604c43fd860d053a1e8c034843f0fc61e043e985cf07ee0dac3f783c70482014c27986df13e20bb415e82cb08921a3c3a5823d08fe23ca165c45b11da05fc0c387b3045606fc0cd8a5b048d090600c860d053a1e8c034843f0fc61f4c3c083f706d61fbc1e3836f06da0da42e787f508b61e0c3ed8a05098e0b0c36887e50d1e23b428b87b715ed07264ef807881f3176c50740d98ab2161c2e789a3071228f43b1874b0d5a23cc521899104b6096429083eb02ea07f40e4403b86f22c141ce80c505721b340084025960a0e5200cc251007603e43d28019004a21e43cf402581b21e6427580250f2e172c43585ad0b521e1c40387e10f221e8417784c910020e2435840d989d62afa00cc0f90f4a00ec3ce80190d361e7a00cc0250f2e1e4c3c6876501b21e6c0b5879900321e842018785029e1c545a28789030e1de43c34019883e116c2ac84c511fa1d8c3ae876110a6192438486d30492252425580d107461ccc2af865111be17645118189048200643e6851d064a0b2c194416b8b86296458c85ca81b3116c0128797095a03643cc816b0b9616b42d48871072a180c05682bd0a2208fc34a8823090a122c26281870f42150c3c3416b89ea13c43c887a10e5a21743c385db04f61e2206cc37710d2170c4f08b1901b103e601d80250f2e173c07c879d09d605ac3cc82a51052217c1d082470c221e7c0cd85550b82216a152c68f0e9608f452488f302fe1e520b5c5c302d503e601d80250f2e03e4152879f0b8205ac34142a5807600943cb80f90b9e116c152879906ee170c042832082d7173c1bb8a63015a1d1a07cc0250f2e1e6c46987a109e21dc44f085cb0f3e1e642d683a1064100ee01287970c1a0f041ea82f50eb21e9407c879d09d600ec3d087e10b621dfc46e8844807700943cb83d10f360f541e082f500761e7c2e0863b140e28c43c340f98eca1e343c980250f2e0f443cd83c10f320f543c880f90f0a0ea406784030f42132c0b584410f1105ae01287970eca1e343c983d10f360f043cc83d50f2203e43c282f500761e7c2bd86570696107c14e827d0c1605ac28887870e5608642aa882d033612fa201c8d908061e24142843d030e1e1a3acc0250f2e0f443cd83c10d071e64152c7930f1a1d941d48acf01a21d8c35d88530c920a9232bc0bf018e1c5a2d2c66914f21db430144ad8c0e182c2d9877f065e) (ReplayFast.packedGroup 6 0x18404942d5881e0b2e29585fe854b103c527402f8ba600ba0d2c1c511dd05f60d2817c851b17bc55a4245953a019c1994203866212d20fdc85316cd072e0d681af816e061412241ad96de18c207cc2d301f105de14e825282d70f5449d4153830e07a2012c5b30bc617940124111847206aa07cc53d0935039629585190da9038e29e849281b317c4582404b88c212a2010c3c102d5001e306829d00321e8c034802101c603643fd8007035a1fd4025818706ba1ecc27988b880970f4c2d2810f018a05fc3c187f502a6061c2d985e30bca1ecc1ca84fd045625140d781cb108d001e00c80d90ff6038c0bf87a30c1a0a74034802107a61e0c00380e505ae1394025887d092d039600380190ffa173c06c87fb01c605fc3d187e30f021f4c3fa81870f66014c279822b037e066c123864b0d3a20a434f88310d621d7c47985fb14e60a844b386111386149c04183e903f621d2003c0190ffa03643fd80e302fe1e8c306829d00d200841e98783000e139c4c4808508d6125c24a8b050a220de447983970e9620a44c680e50b2608940ac8456800f00643fe85cf01b2038c3d1860d053a01a401083d3070610fc3c187e30f021f4c3fa80070f7203e4414885f084a09244b383a10196105c3f78aad0e8103e60c181890b9e1a3c358874b047e0a8c47985fb08f6044407c865f02e3026c32840078032038c3fa81870f66001c3fc80190f4600840f5810f01b21fec26d87fd0b9e183414e806907a623541cb85ad06ee0bd4432400780321e8c306829d00d2038c0bf87f5030e1ecc06c87fb04561ff421f87e30f02116c0b8836902ee001c0e781af040509060cd82319052091a101c0190f46183414e806900420f4c1ca41af90860ba419781f082ef00643c087e30c1a0a743d18069087e1ff401087f508b605c41b483d3021e0e5a0b8c5cf093e1cdc328868f0d6203e411f81110545043e05e8b5081b3038c0bf80190f46183414e806900420f4c3c180d910920724380805302961fd40c387b3021e1fe427083491146084442382a10d621acc414880d04921d2411f410f803218343d1802101b2043c071829d00d20f4c3c1817f02961fd40c387b302e21ee421f87e30f021f4c4d189650ec6086c10a86bb110e18ba0b8c29d00d20f4c0e488490e021f8c3c087d303d60b5457687f90f621444568845b098a221c1bc870f1481043e06c857f01c605fc00c87a30c1a0a74034802107a610fc3c187e30f021f4c3fe814b021e1fd20a5c2d709da229431e89e681b300643d1860d053a01a401083d3029603640b887b90bb605dc31d85490ff22d2c4d187b10ec61aec42986ad153e0a8a0bbc0190042052c3d1860d053a01a41e9808502e21ee40b6857f01c61e043e987b3100a061410c86b112ca20a4353885f0c7209244dc820282e300640a587a30042183414e806907a60364042846b0fb615fc071817f0fc61e043e98b59046e1ecc10c882d0336248c0be81d508e605c43fc84d516da2a820b8c2a10d6220a412486b70dae217c2ac84c90712255430a858d094a168c0998345069e27d206cc1710f7200643fe802102961e8c306829d00d20f4c21f87e30f02021423580d90ff213541528b0f10be23cc51b89b90b02157206cc0190ffa05c43d180210c1a0a7403483d30f721f6c1c187e30fa61c1426480ad01b20e5c1778aac82e3052c00c87fd0b9e038c0bf87a30c1a0a74034802107a602142358237035e1ecc0f581cf0ff205f44aa819b09461d8a042c08510921c020a5c0e300321e8c306829d00d200841e987e30f021f4c3fa81870312060c3d9814b02e22d2c3d88aed0f72221c3b189a3137205dc41486a7049218e4101c365019e27220bbc68f0d620f8a0b8c54d0a7227bc27e414b80321fd42bf87a30c1a0a74034843f0fc61e043e987fd021f29dc47988c90ead038e00c87a30c1a0a74034802107a6052c087820302e21fec2d280e310fd05c600c860d053a1e8c034843f02ee006408787f503d21ecc3d180210c1a0a7403483d31092080c0e4870102e207ac26287f8821f00643d180210c1a0a74034814b07a621240428701031e16643fd82310f6618ec2a48b590ff22d2c3dc89a30f62176c3b186bb10a61ab4151810f048908c600c814b0c1a0a743d1806900420f4c42480850e02063c2cc81e90ff5080e00c87db0f460084306829d00d2052c1e988490fea080c3fd85a5135e054c06180c5047a16cc2f386010e021a3c1ca87b9050e06343538843045623bc0e081f084070064306829d0f4601a421f84cb02e205de3dc823d168a1a3c409885f0d6a26e42c086bc82e3052c2f380190c1a0a743d18069087e1f8c3c0823d0d1e1a54409882910be208c35a824705422be440082a3066e086c3d98147166e196c13d867f0dee18240b88511034605dc24341ad8fc2179c0d641c9818a2bfa0d6c3d31092021438085a5135e1f8406182870bc6179436684fc810b0b8c042415393da180c1bc8a7882970064306829d0f4601a421f87e30f02052c11e880d01f1052e00c87fd0b9e1f8c3c087d3047a08c4347881308021054414885f0d6a1d44123824912ce184415188f303fe04cc27d814b10e90216062839c806300c415a4021803202143fe80210fd604c43fd860d053a1e8c034853b0f06054c272835d0b3e1654101884711a1))) (q (ReplayFast.packedGroup 6 0x11461e587fe86930d5c1a4443f89ce25f20e4c3d703910f9621f83e481b710fc06d433f887e0cfa0bec45102f9115622a817c88a7114c0be444f889e05f222bc45702f905960b2817c82d305a40be415782ae05f20acc15902f9056e0ad817c885310a40be416782ce05f21dfc3bf02f90f1e1e3817c87bb0f740be444d889a05f21b1c36302f90d7e1af817c86bb0d740be4433886605f2215c42b02f910be217817c86b30d640be416182c205f20b1c16302f90f4e1e9817c87bf0f7c0be43c5878a05f21e8c3d102f90f3e1e7817c9077172417984bc8fc7065426e47938b6206a4395807a87b70f6c0be46838fc609443c9414b87ae052a187c683061d1e7e16b83d70f3d08a616188ec843f08a410f807a884b1b8c2d088230c2905e628884248117022404581f102f206fa3d6c0470f5a047a3a7c2790e9e1f245974835963a109a094c5d5123a18e41a281290b0120ce11f823d105b02bc07e468b89da24920a5c2d700a6052c345818f032e0bdc3e68377017a0e623f8c0b516110aee23582ba82fb05f43f8482b85ae279c1c8839a901317142b68620900b119c2de47ff85e60ee23fcc56d0c3d1fce26d84ba8fdb178c23685670a1d0e561eb83948fcf258c12347e58ada136c3eec6210c3e165c04881430f92080414c479b851609aa0eac535116505f6128879a827708dc0ea817c801b00340e7800b02751f461bb85c90b791b4636888e080631b4401843958da20e521c2c6d1070911e6368847886431b44190414b8da2052a01dc6d10075089636882248d5f1b44357473d8da21cf215ac6d105690aee36882ba862f1b4418b47cd8da2227a18cc6d106310ae636882b886231b44188408d8da202323e4c6d111c91eee36888ce84431b4411042278da2089a3d6c6d111850a2e368828a8f3f1b4443e407b8da201ea111c6d10445199628886648f2b119c26884968f0713cc1b08a668eff15c414886248bef104c05a82430d2e204c4a8449d893a265a17cc2f90bed137626e85f68a0b14142fb44fb89f617da3bac49d13510d461a885f686670ccc2fb469b8d3617da3b8caa10bed18ee31d85f68edb22642fb457b8af617da3b3c85b0bed1a2634485f68ec3257c2fb475f911217da3aec99f0bed07ae0f585f68eb3281c2fb47498eea17da022c0450bed010624e804084db09b42fb4747918217da3a0c8f90bed1cce45f85f68e5b22d42fb44bf897e17da395ca690bed1c564bc85f68e0b26c42fb4139827217da37bc7710bed15e62bc85f68dbf26542fb46d5920a17da0d4c1a90bed069e0d385f685e70bcc2fb456f8ade17da259c4b30bed15de2bb85f68ae715cc2fb45678ace17da237c46f0bed134626885f68b8b17142fb45c98b9217da26dc4db0bed135626a85f689c313842fb44d389a617da26cc4d90bed00fe24e803e868312741a044c1898217da25dc4bb0bed12e625c85f6897b12f42fb44b7896e17da2b6c56d0bed10ee24e843a88db11b42fb446788ce17da17bc49d05ed13de24e84f685e3127417844cf899e17da26bc4d70bed1b463c182510ecd1b1629785948957061c255404f809e03b2212c2bd0abd0ed621283b48d7b1eac11f46a9880a22b2232c14f08c91a2e1eb8b548d0703f436746778bce09dc3034665907a17fa324c37707860e5a2fbc7ed0ff1010e2e983f90bed007e021801e895712ac420463d8a220af4246463984b621342fc462f880a1a3230bc72f0fe5185628d861389961212194c05b06510ece53082d5005e1b3a034c37d0766242c21a806882170fcc08543b986fe03541dc45db881a291a1b8c7090ca2122414dc37306e20ac44f4829a8aeb16fc46b43b18bd215d21cac14b09da2d54487818f03550ade15b80110012003c15a82b90729081e103850e84e30ec417a41e784d6079c13845d9882e28a20fdc1fb0dcd03662f780d88b9f261c36245c18ba2145c2fb45a586c216722ccc00b0f0d161e3568649048e09640cd8b4e8b03086c10a86748097155c025414794a60a84151814713d515f60a782a68abf13ac47f41d783ae09a22aec0070f4d154e12f820703b10ba617489568a0b136c27dc5c515f512b6189831b0aa512ae44e888e8847139c21142f983520be2253c3790bd60fd2251c13304910ce619c8ac7084d127e0c2823c85bf084c15040758c1a10c2019c60d163d001613c819300c62b1400282df00661c94092807500f5120e29b889a88f3065454682bb160d11ce253858488cb10344a044498a9a2c42026c04d169111064ac883313a1038e58280e2887b20f44564431925e235c1e0877105e22962216c3c1118e2c6452c442581961d12210c6b513a1107e0cf8630882b16c45864403830e191455544018d9e174c52643f790320cea1f4c5e10fc10f8e0b7862a875318341d1c92f14bd0e862948187155507862ea869d10521aa441886b103c10e260c3891681fb06245374087886e03f2023c123010e047a019c047032600ca1c2c07b11ca2a021b7c86d05450db61b0823486d3061c49c4365826e0a621a8c77109ae15b425d84b907621f421a7c13305a10d2629e84e50b290d1641a85f8866f001c3ff4333916e151c460433186a2112a0fbc2b7001e07da089c40702250ca60178816864b1f4c3c087e309fa0c7c43a4321844a20da175cb270f65024e291896c80c3) (q (ReplayFast.packedGroup 6 0x231c3d083d507a21e442ca82f50f0e0d9440084c90d6209043ac45958a92160a1b2c0070f4e0fa43d0878704320d52180c8290d4e091c0fe825684e70d742ca422d885e0d920d5c4e716e5005e180801705f906461168273055500460c88786801f0044004800f03551c863dc86938d2608f2046c35d07ba167404684568dc30bec1e687988b9706543c345c386ba113a2cac85d02f9158e16f85630597102416544258b860f142e5441d93361e1a20dc2ef0dd21c444f2864c877f0dac1618387084a1b821aac8b30a221cd44c042e58a661cc2104caf911321ac2102c40d029e2152100c5710b3a080431041d98412076410284b8806b0d54172803481a318c406881a482a30efc428414982920544140403988b600e44a984a903fe106c21383390e421074162433f8ad20cfc29642278e5617142b68597044e1f720abc1570b29226e42e845685cf0d7417347b3831e1eca32dc23715521c92281c1c70bba09620ebc5ef046e075a01ec37b06ee00f21e7c3cf0cb514062818500913320a40d0824686630544198488f96ba030439e48898cfe0692443c46b046e16f219fc62102860cfa38fc4850e3e116c1b3487f854a290c194487d8ba2174c0dd48798026181a402c013100921d626d859c90e30d8c22a477f8efe056c22a455b8ab60e7241dc4e110751ece23587688bcb17941bc89ec8f0f1ecc128878688bf1a5c34a88391046117a185c4f3061513ee27d856d09b20bd4260486d9396271c435c2c514b90c2e02983dd061521a64ee86a890cf168412d47b5817a1ed21e6c87b079a1f6a432c10f0fd520ae276882a90bf0bd409c485d82ca056403d42b986f60ae242dc83103960eca41fc23d13f606043188629842e0a821b2c5c7078e18a430f884706ca114a412c1df050d205e30f862306cb1f24107836486bf0d7c22b463d8c7a180a403c3dd067504861e981210676113a10bc217042606922adc37b05b20ae209bc13700f5020e40986b50d1e20a4124824701a20a8415181f90106156a3fcc4ed13cd1f7e1e988488b331e243c285990cad04861eb8806804f047c01381208d17065c34547c780261f82379c31f0de50e26294838885cf0d6417347bd859218423d7c4ef14d51eb62068867107d158605785608ed313b445241cb80b6072a3b1c1ad07651d76311836508a91cc62b4852d086605a22cac16300f50cae249832b0b291bd621586528ddf194c395833e8d9f13cc45540f581e603d430846c585ea12da11ac22b04691a262b6868882d308842cd415b82b605a403d430b86ba0c2a356c825074118a62e3842f0c451876128879683cf10cc30e82250b3904f610f82970c5204f40f34699847a1a5440988230ea22454245468387b60f1417a46798be2040c3d6467593122c2a32dc379100d159e2b386c48ca717143fc464387b624aa31bc6310349009615e817f118a0e3a009c9330026001c12789608027009400987c288031a0c200430f8d060c3a094c68302510a6e341829a86531a0c19445818d0616021d9c683076518d634189b286e31a0c1b841478d06051a072c68301c9184634188168c171a0c443412d8d0604b217fc68305fd156e341855a8c031a0c34c45638d06158a22ec68308b9179e34186748b531a0c54c45658d0629f22b0c68313d11566341897289ff1a0c4d0433d8d0627aa19ac68309fd0ac634182b0864b1a0c43a431f8d0618d2162c6830ddd0afe341865a85031a0c329406f8d0601ba121c6830c8506ee34186ce834b1a0c31b40798d0601e2098c6830ed102fe341873080631a0c15f402d8d06237a012c0071265007e1ac8456802700c405f828105060c7c009802d004a05fc49985e50bc6179c2e685b1032e063c188809502621ee43f587b30f621f6c05a82430d1e1a5435386830f021f4c12d8259034a03c407a81c3038e0c9440b8057058a007a098c2d3154d00c601680250bca178c2d8800f002200c40dd8492817f182c016c5e50bc6151c0078009002224cc23a833d002619e409886f5049e29ea012c5e70f72004c49985e50b9a16c445d8025049e1fac53d8af30fa61e043fd84dd063e1564552860b0f620a0405a87b3005a1d8c308402d8d06214c356824304b609640d2818501ea03cc3e340259266001c2f285e30b621f0c3de84eb1251004e009885d0026178c2f28b050b62124c24b890f0a8e14ec53f800f004a0cd41ea885a8027178c2f28b05126617842d485b30b6202fc2498497121e151c300853b14fe003c1cd81ab000e1d745928013005902fe2f185e5160a24cc2d985b109aa139c0dd84990a8e003c00880090736004c00386f5005b0324086802c8027178c2f28b05126616cc012839b07a60f0c05e80130ac900b62f185e5160a16c401685610a8e124c27587b0805b178c2f28b050b6200b42bf85b3073602fc24984970a8e29fc1278aa8817f178c2f28b050b660e6c2d884eb017e29ec24c40bf831e2aa2016c5e30bca2c142d9839b0b6211d419e8499092600b4273818f0f5e1f7c05f831090bb13ac27687da90b7179453d484f880a291a3ddc3630f7521364f18a4689a7134c23388ea908f114c047844e908b171c217852c9083113c1ae853b0b2227b42d6861e907711bc0d3883a907b0c2c184832b00111ffe217861e8c73175431c40e38626038a1b4c51f06d1) (ReplayFast.packedGroup 6 0x1ee40bf8080856717a43068a6b07be0cbc3ce408186d60bbc507823d0566118c230868f0d2e1a9c37488390c9a260c099886d016a096c1f7848e806b00d403cc64512fd00d62df818900f200d42f08abc806b131c161845b05de117c20d8369064e1b0c040803505f901e61618339071601e219cc2510ec901e626382c308b60dac177860d00f217342d3865107d21b2441186d30d3a128c040893d153612a428b81a1067101e60c181870312131c2df845f06d20ff428b80790dfb09443c6432f8b6217ac24b8495065e2c8a1edc60d07b61eba37cc56d09ae2b2a371c60d07ca2c7c3ce4471863617a419f41d188e2074428746dd93b2092233cc7a500461e12268c5eb10ad10563ca84d109062c1420a88568ab7156c1cb445f86d6116c161841b10ed091633c824483bf117c3c341ab83561e1a0c8c1910f0d07660ef81d88d9b250c3c3413d827a1e1a0b4c1690f0d0b961728786846b08d43c3419983321e1a122c2450f0d1a263bc87868d0b1a243c3400d801a1e1a10fc21f0f0d022e04587868cef1d3c3c346658fc61e1a31dc75f0f0d07ae0f587868aa7077c2a944ad83be12b22afc55f0f0d0c8e19187868847108c3c34005800a1e1a313cac50f0d1126224878688f311e43c3448389061e1a21fc43f0f0d0a361468786807700ec3c340ef81de1e1a30cc63b0f0d185e58087868c1f22343c34045808a1e1a005c00b0f0d176e39787868b831b343c3422184421e1a0eec1dd0f0d165645c87868af3222c3c3405f80be1e1a0e9c1d30f0d07460e887868aa3077c2a845398a721e1a29bc5370f0d153e0ef854e80c7018c3c341cf839e1e1a142c2850f0d076e0ef81da83e707cc3c341f183e21e1a033c0670f0d152e2a587868a9b15343c341ef83de1e1a0fac1f50f0d14ce29987868a8b15143c345438a861e1a2a4c5490f0d09ee13d87868327064c3c3418d831a1e1a115c22b0f0d09fe13f878684f309e43c3428983be0a2229fc5c70ffd141645e87fa89eb0f1c22944e98c46134e10783408957201c22a432388e223c201cc2ef06d6101416184c7070e1b7437186470dd21c4436488230ea2193404082fd127a17041918038891f02c43424465878611920e6c1cd0f0d11961bb8a2510922bd415a445f8f12002c38b41ff83fe091a0a5c4ed029507b60f68786888b16dc44a879e803f217400f43f78c2e1e1a1f4c65d074d0eee51583a593f60a8410a81a4850f2cf450086270f0d07563d18137849e1e2c00387a7126624bc0ea8787050e180c29c854d164610ac311861f08a6211c1078136850f0a1c3ce83d10f2e0e943d083db0f22132c16181d50f0e093c3c5800712661e9c3018a130a220a143c286ed08be08fa143c24f0f16001c0ea85950f0d0756127878b000e24cc3d382870f2e0f443018a6b07762c0c0ea848f120e2c8a1ddc2870f2e0f443ce869b074a26dc3d04287849e1e2c00382870f220f6c27a8a6a86d3116c1f44287874a1e841438799084a13ac1b4879c850f093c3c580070f4e0bec4978933074a1e84143878511b2180c1b4879d03aa151c591842b0c46187c107815707ee11521b4c97506d10a1e1c183a50f420434376828709561e72143c1df049e1e2c00387a710f20d5414343a5874a1e9c00388ca874b17843f0879d116615042988b230856194c22d8511074a18341dd844f0f4624bc1ed842507a21e443cc8797098e0fa649e841b0e0d0eee2a08531164610ac2f0860d0b22187c49787a2874b13c43d140f58bba03d20f3c5c50ada136c0f386530a5a16c42f58b230a0a06c456541e789b6171430c81e7085e10ac3f2832d06ba217c591432b8a7a0caa1b7c51b0f4214a43c38511045620dc3d14195881a053c3a6844b0a4e145c38186fb10a620c450b823d105a1002019c417000e1e9c497814f08821ee44e888730bda1ac41d2861f0ca61c442aa845b098e12a2011c78b032a008c01987a0854f14fc3c34033800e1e9c2ba803307820bd438a87990f2224bc206814f08821ee42f683e90c46105c30784450b461be43748ae6832b06543cb41798f0e05e44c34195881a264c2d183ba80471e2c15382190f0e065420680230f220f5416b87f90abe02b433240238f160a9c10c8787081a053c1a580230782112c3a687990dfa1444363855f15d61f8a153c40d029e0a9c43186b30d721e5c41886ff0bfe176c28887870abe0b5c232879081931d943c6851b0bfe0286305875680471e2c206814f000e1e9c497878d13a20dbc35886b30d72105c38888310dfe17fc225832300461e843d780330f2229ac37b879d069a130c17885c110a22a4401c4023881a053c22583430bfe1444003892f021a119428d87910f3a134c16b84e9060a0c34522849b152e0bdc01180c901420eda1f4c8e90f1a10b43cb83e907aa0f443d287910882274417787b90d621acc50b83ad0f9220a4059802d80fa00b2216c36b0fe21f843d243558f0a07545ac87870f2e004c33b87e10f161e8410c857f09d6001c49788c700262d9c347882910c61a0c3018547164610ac311861f052a1dd4123819b0eb105062ae8007028228043d0821909920d520a0c55d09d6231c17d83e50f2e001c497801306661f1c23387330f4215e4591821906fa10d40a086230f0a021c14c436589d62c94003892f04a21e5c3d3842d07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc2ce856900e900e600287970f1a00cc2bf803500c21e9402087910c1a0f943cc8b1f00721e72023c0470ad201d42f685bf086a10e4591838506b60c8203ac061000a1e5c01980350f4a01043c8860d0a221c343ce8b1f0a7a01e41f240478bda093c03080050f4a00d43cb80410f2216fc27880330fba188428882970e1a08943ce86e3159614bc42c8b228067093c01a8061000a1e942df856d09ae00cc2f687dd0e56194c2888417044a1e5c2ce8405068628e42ff40338f72001412780410b7e00d437b83e5164a0d440cd856d10b2135c03087a50362091c37c859703c214cc59140058082093c2df860d000a10c417a80330ada135c13684b7097620643c94033800a1ee4127857f164a018401a85bf0c1a10c4238838300821d943c8878d0f4a1e642ea844105de236c1d684f100661e7402381e10492091c06781a100ea146429586010f520cd203ac5d5068a18e43358148808f08ac2e58617054e108c04580da80670bbc2ea84c708b60e24041823d047e06240c1865f16860dcc32e40058bda01840208035049e2c942df860d086211c417a80330f221e943cc84f10752001413682270dde1c542bd87c9020612b432b8279008d001608685ed04aa0bbc46d80750f3a131c1c4859904f2002c21d8081000a018c55d80088103002c12a81df05722d9203ac78d0eca2a3403a88130d6a1d442b18255054e08ac2e5867703bd01d6546878d0eca04342f68383047e08f40bf801d0722221c38b80950cbe0604153822b0ced00ce0208791006a18342188799049e2c943c2814f00c21e943c687650cf21e740ca834300660dbc3d64061808218340308a090d12020450080750b06179428883c105ea1e443ce87d7030e1a3c34a882910462aac2b684d7131a12ea03ac0751166150459140758102178401a85bf00ea0cfa040c081024e1e7422d80410f22131c0308a090d12061c1148796824f018450484e3116209f41aa406184aa1784020824f0c1a0184500843105ea049c2b684d70e5a1cac25d81a90531049e3c8879d11661444201854280c3020412a80610f2d02062f08041006a135c37b82270ca60f94298854100f310d45914061849e2c940208791006a01840a0879d030e01e2020c0350b7e18342ba84ef00820d841ab8251024e02042f087d5118e11c43cc830316461e5c4ae836b0f0a28341428a0111660a1c3ce85110b2206dc11e861f00f61a3c34a8417041a20a43748823074e12fc12384a50942121a093c25100820d5c1b085bf14121dac3e481268103093c592857504a21e942ea803500820d5c2df808107921b84181847116460f9c22083390f1a1e5c0dc84050d7a0dac3a587550e6e20a435386ff08b2091c43386dd0ec2067c2474127933a18843118b230ae210dc03d404184a208041278b2503ee04dc3dc804109de15d401a87a50baa22ac3b2878d0f2e01ec2028a57024e10f43ab80b701621aec42981ad0c5104de10081f7008213bc2ba85bf0bda1f241c2899d0c4610dc12887a5164604dc2cf853d0f3a079c01a4137808217b43e488090b7e0e14311843905ee09444ce8437164615d43cc81f709de080401a8137037a0c1a09bc7a5057a0b4c09b85290f39080602084ef0aea16fc11a8533054e151410085ed0f920e144048623086e10e4591800905ee0f845428304840309443dc81f7046a151415385330a2215d402084ef0b7e1e943ce8b230baa0f9c2f5880f04021d2c3ab807b0d4e26fc4298127047a08fc0c186ed06721e5c247825a83ef13bc2ca80410b7e13bc2f0820100f6231c1f087d50dc224342ba88b3036f178439585bf0a2214ec2a0879d1646116c1f384370c460a5c3dc83390f1a1e5c1b581870fae0b34507868f0d2a177441488230492091c24580cf033e1ef2020c4ef00e202041f08051036e1e740fb82210462144411986df0082116c18382bd030e25d4245423180e20c82110c2210a86167a0fbc57501020f8402883c90dc201c4277803503ee088436f859f0082144418382bd026d07de01a857501020f843d281b70f3a079e3178796836f01c40db832083731e943548796836f014404083c90dc200d42df847107c213bc2ba85110a7a14ec59185eb0f4a1e5c09b8405057a17fc183874b05da0bdc3748a29082e194a09bc7a50f2e10141b586e5070d020630687ae806b0f6c01a40618bc2150c3014035903e018401a82510101021e177845b0c1a061c3eb88ed0d1e0b1c414871104620924254819f0342033c41a40818c1a1e5c1e883a280c3093c26b86f707be1a0c0f3826c806b00d412885bf0f320f1452f40358afe093c19c85bf006a13c417e82510f3a01844c5842d0f0a04dc30f8623010215c414c875d0b220d6424a8a750b6e021a09bc60d163e10ac2268433164614f419040818c3e188c2b887c902ae21c2016c8290dd2193420b84a30c4600b43e440618afe00d4128878d0f3a1834278813706d60ce40bf8061032e063c2e885d30e2e08f404a868f0d2e20a437488390c9a128c43682d1048e02dc56d86f080c318342bf8339006a13c409b817f0102282417e836b0b7e1e740db8197031e06e438b842d047a08e43c2868f0dd208bc3268459082e16f4296861f0c460e042b887c903ee055c1b1806081031754040413794d60f7c09b87a485fb18342e685ed0566) (q (ReplayFast.packedGroup 6 0x1d5c00f8075026e02fc4098832808f1e043e9860b00ea007e13c8161008d002600281bd12620024049801f108a0f1c21784fd06b2113a00fc0050126021c17b801f06161f6a00fc0870012001403484fd06b21fbc04981bd126201743fe82ef098e02342a2801f00ee15c40b4401f90ba151422d8359000a08ac2cd855509521c6436d801f08aa17643f5408d830e1ab411e40878012001403484fd012606f449885c50ada021c3478829048e066c27d85b11012039c26c808c81cf091c0cd82f50fe5021e3eb85450d0901a600281bd126215a4073852d0866089403484db08da06e43624069800a06f449880e7133a14b421984170f0201743fe80930fde17a42b484f90fa615fc22d82f706161f6c263808705ca14cc0e88363089a0e1403d87b900d217542db80e9033e0dc4375864d0fd621941cb40e995361a8412340e7800a01743fe81bd01261fbc49885e90ad216ac2e282f706161f6c0738183033e08f44d68a9a81cf131c22d84f9000a1e04073868f0d2a208c1d08489053614cc117850f0baa074c3dc40e789f200143c0823d0fae0624299850f0382074c3dc85d504b21aac385829b0ca9002600280090f460d7400281bd126210ac1ee86cf04e5002600281bd126210ac2f5831308ea00243f5809307a6114c4238669102e03141744009800a1f6c16180090d1e1b0c55b80ad0f4602d403a816101ce1fbc08d8455068609340de893101d2131c545411b88560fcc498811f037a1f5c13f40e7885213d2004c0050fb600143d1811b0f7217c40a2816702be01d4004810304ea1e6c08f836301ce115a0afc00500ba1ff405a815f0852212c3f7415f88aa0d8c14581b1032105162f8800500ba1ff40de8931085603a411684c708b61fbc1b5841b0b5a1d0c3f88074823700143d1805d0ffa175408d81bd126217ac074822d08b61ddc3f7411b800a2cc2074c5eb0de901760ea824d000a017410040d9838a071c308401f87a6007a034c56b040d01961e982b680bb0014459805d085629e202ec05d0efe1eec074405d916601942f0800514f210ac42085c3089e114c42380e90fd61f6c1a1805d102d0196032800500d210ac459854109f901a62f0800500d20d0c1ae809307a6208407487eb00ba036430f405d8bc21f8432980050c3622cc02e851105de1fd422d84c7135503a631280d98b2222ca049c00504a501a60ea80e908a9019629888b280bb00142f0853f0fdd00b601680418f4200143d1402d8f4a08643c6876500521acc1504029901a216a004c239046e00241288700801309444408251053a002401680c1040216d42d780690c4500260608009005200ac3924029818200b40494009818200b408d80690082036412885b50b5e16e43fe87eb001218bc3fa809300ca00a40158145093228542a84009823610cc21580c1005a16bc049806500ba00240fb807a828b00a401584e7092d046e1288337110503664418221018200b4447827d0f1e002403485b513321812049c12504c20472034c7c904ba098c547404184f2018c060802d0236099459d821f032607b2016c6d103ce23640b0802d0082141400287f50ffa061c294869903c20af432d4041805a057c46c8161018216ec02087c50f8201a43df839707b21f0a034c187080a2132020c8d9005a05840a2821900822bbc0c380930fed010610c80c10b762bbc0c387e9072e0f643fa402d82be236402481df02ba058406085b90d16065c1138009045201042a884dd0932094417187eb0b5e06d449887c901b21ff43e987810fb600b43f7404182c223642dc815f03be03040248197044e002434586d10b7616bc002804109ce0bc424b8a8d01d20af40348743082e1fac3fe87db0fde101432689870dd508a612887c2844f01941704221800e24c2106c4db097108060de893083bf1b440ae85af03be24c40fbc7c90761079e13c80630326189a0f0c7fd0fd618bc3fa41df82be09440dec0070f85004616b83cf002106e61ae86de836f1bd449840898796014c27987410b920bcc0448069107906c629481870bed065605a8a10828f058403a4141800a1412061c0c300e904de35a875115c2051a099c2d7072a02f41bd89fe824f063c45040898b92022207bc6cd00e903be0ff87e681b3171c589408b89e61692000c18b000202e2044c4e100a620ec22887cc80db1a9c4148247034601b418081fd01ee177c12c40838832273a040c13310d501d603a87b080f3083c42e407584a21e12030c17308ba18aa023c00b163625ac077401180220fda020c56f03521d9a002c251000a093c2ae8b24807316a4561887c806b036411c8739020a1cfa019c2410d1d00b62f684050d7a087405b802d0d1e1d2c3b1400584a2010401982f1006a018400287a50f2216fc3b2878d0f2e101410e8039008e14b403a85ed0c460a5c3e482250d7a02b437680b70f0a01e441b85110e1a17fc3ce874b0a7a20a459182490196207203cc35b011e02245918103103a046c065827904921a7440688310ec501d6002824f164a1e5c03080410f2200d43d28405043a1e343b280330f721754354843d0e961d5c3aa80b70d4e1aec42986ff047a20fc1158075106e0d0c2258565054101d628882a70e1a1e72023c03900c200143d280350f2e101427884170872011c11287b90d521d5437f84430686) (ReplayFast.packedGroup 6 0x73207dc12501f609aa02fc05f00f5048e28287f509961f6a063c063018e064c11581ed04ca048a143c4b703ee0bd2134c1ab045107360e6826883f308d430341f7817e05cc1184151817e05cc0a841b783f207dc03d400f850a06dc0c8800e850b06442d8818b02f2003e00784b682f711bc0bd42838fd625743f7427f8c7a24420cac6910dce214c0ca4253846a1dba048c1ab0fe500ce2618207040201ec0b7800500a21f6c1298091013a14ec2a187f5098e064411881e705ea1fcc01987d684a700143ed81ab098e1f1c3fa405184020014103807b06c2022c09c85950356144429d87f5030e116c028836104a61f5c34a882309160af43c1830d07960bda13ec3d301860e5a13cc1d109660c8a13ac0c30c9109ce28885230b961252136c1b104c1073e09281cf001a040c137426781fe0a32131c46d041608c426080bf05e9098611884d3045909760e98228821b0434144411d821a2092084c10d0211041e086810680eb047403a4123824601d208fc11f00e90916142807482c7058c03a415582aa01d202fc05f00e9018e03180748183030403a40c7818e01d20aec15d00e908d613e807484670a0c03a40bb817601d2033c06700e9040e08180748233046403a40fb81f601d2080c10100e903fe07f80748463187c498422d8c4624c2114c6211261089e3128930844310cc498420b8ae624c2103c2951261080614b893083f30a4c49841f7852224c20f3c4351261078621c893083bf15dc49841dd851e24c20e9c5711261071e2b48930835715b449841918b8a24c20c5c5eb126105e62f4893082e7171c498416f8bda24c201ac37b006900ee1bd803a80d3004c03441678be220ba045c2330115003611b800c82af133c2b3414d8456108a09ec005135d04e6119836c8103178c04040f989ca03e2099c005165904ae15381aa815314c43f640a183fa209a04ec00514f1020629a846880ef1114099406d8302200435886b3105220340148249029a08fa013c5d5004e1ac405082a313ae04ac355869f0491009e2ea88290d4e009c124809d04b500b611e88130ea21a3c35388290baa1a4c12d880f04920fac2908334804f091c48f83e28047104c05a8b6710261904156813680170944005401982de05cc453400b803224c4005892f0c8601b43d2800508ea13ac2128a6b0f320f4430e802d06d6172c3f882b300ea008c3c4827900ee137423382f90e9206440ab8103004d01de2e5848300ee064421584e90c3d01de13c85cb0906125403b85b9093a04f2011c019001613ac53583d10c3a01b43d284250f320dac3f8802d0b9624bc3218791000a1e843c687650baa04a428885210a2a13742af849505de0af422c83e90ce2277c040400b80da1e9400287a10016008c48f87b8804713ac0bc8145053a0064498806d0cf224bc2f680230cae11ac4438393112d008e00c89310bda00143d0806d0f4a002c291821902f2051414e8679125e2a34054846b110e08dc0c78769129a13441bb8791160a0bd41a58023027102a600c89310bda00143d0806d0f4a002c291821902f205144978717057208e42de839708ce0f543c8834b004713242c7400b82f2051403687a5053a008c33c80a904aa09e4005859902ce13ac23c40a980da1e943dc85d502f2051414e80191262008c33c80050f421e343b2892f08ea13ac2e584830c2e2c8c1f38379159a1e44054840900021b2c3ab880f14861444200866510c2157c24a8479057a116404a8ab106ea1962000c6bb10a60eec11f823d0cc219ec00e8000815300143d085cb09d6120c30b8b2306f22b343c8834b0f7210f445680ad0ea21d541cd8a630d8e1bfc15e879905ea110c558841708ce10542bd84a7015208ea0bcc06d0f4a1014016818b0d6620c40bc85fe831701b43d2878d0eca00143d081c10eae214c00287a10eca1e3403687a503821d2c4148af913f628ac0d2867b005a11d411f823d016e062c0e2c16f048d07064fd802f14a20cf4150406d803224c400285e10382187412887a10eca1e340ea81c500da1a74414880d0d62072c1dd41c58c1e1cec03a41c187060a741b241b98fb600143ec41b58f0200143be41b1885624c20c8c54b0a6e2c8a030c19106f20f9c0ea87650f1a001c49887a30082284c142860300ea14442a4814f13a21e7435986b9101a1c2437f823f047a02b400e80af073619a415e83d508161e44030861283230644591854d0c05064629c860282d31f4c00287ce82cf08e412240e3816602bc3084083862a038a036c14502ce001c49880050b7e05a435886b30d721a9c40686ff16ce06bc3eb805b047a072c28281810cda18b4408867d048e0644281806d0ab206840a4894104a21e743c8892b0ef61b84198880b04ce020c27f419182d20514359880d16ce01d43dc825111b200b20b4c005100214120b3c6fd0fa5058620f81a482bf246412381f90291051630e87ea826300fc0f8412584f201d208dc813026d03a62ea89be81cf27f42fc40bf885e24c2050c5d50d621d2c15182a10bf6203c2c083f90261024e1bc83d3072d02360928074810f15bc10584ba80ef126c0ee84b503e901a630185470a6a019200fc463168100262f987810fa611d43e180090ff629dc02387b902a6007a023c80f014204a200fc7c300121fec3d185f308ea29dc3c087d3008e))) (q (ReplayFast.packedGroup 6 0x6d40b480410a0a103401c874b0eae20a4429804d047d00e620680c3101e00e43dc80fd041e049404a8701018e017a04cc1830312025e2ff874b0eae20a435d8853047e01fe4e8804d836a05a432f80970491010e0da8169080a010c026847f047a204c3a885fb0b4611f2026c4050bfe1d2c3ab875110521aec429864713f608f402d87b703061204319893f0cce034c1244043836a05a402085050456010c0dc805309e6013428b852700fe1d2c3ab882910a608f40bf898d037d01fe0da8169039a29543478813058a20a435a806f8542057c151404d880a245c2ff817f0e9609040df4043880a0b0c0ce821d13be010c28b8527061e117447640438bfe17f43a885a1129d00b6592800903da010c26584c500de1e440268145005a1034064402d8f4601343b2878d0a3600b41ea825503d616642ad404d8eca1e3428d8a350eae214c02d86bb14560132037c1ed0086132c59280090a3601bc20685ff0eae09443e987810c1501be28d806f028a09443e987810fb60f5c0b1802d8f720264016406f8a3628d43ab86bb10a628ac02d82510fa61e04026c0fb0479010e0f68009164a010c28d840d0bfe1d44385881b0eae1d2c41489190c15010e0f68b250012146c48b8183031205fc085838300fe1e343b287a301421ee42cc820f00de1e441ea80430eae1aec51583a501fa025438b80630099010e3b2878d0a36010c5288a730c2202541ce82d90e2d01be1a5851b122e060c2c782150436033408a874b0eae1d4c41486bb10a61b5c4fd83a5047e1614140806f0cfe03f456c87270136068c38f850108b60b0407385d3058901fe59281ed0012042c091851b122e060c0c4838302d61ee4407874b105203a448c807e82d709443ed83d702c704940618a0300bd048e0f6851b122e060c0c4838302461ee4407874b01d201fc12887808247002410782510f021f4c1a582fb03da146c48b818302fe15fc2c78211042a086c066874b0eae20a435d8853074a08fc33f80fd15b202540cd81a30e0213dc02481be819b085428d804314a200e453982c5067a03f40a480cd10e50456387870b0d761d444fd804314a20cf2085c51b028a28d43a986d711ee1d44385881b0eae214c35d874b1052245c02d891901f703f41d240a3832209a202fc07900bd028648b80998312060c03fc5d5101e1d2c3ab8853047e197c04c88e280f3057407d406584460884116405583160de433480a3020e0fd2023c25904b6070c05080f111110026004802f849e2cc2010c19102f2082c114401b82f213f2004c00903aa0024128801b0fbe2c9402e85050042086449986070c0614440f681870fae26dc34a81910d0e208c0f28055005e047402381c909c20564380877104020a3a023c01b00120f4c0c8807904a22c9401089330c06144402e81ed05ea048c4f6848d0b6e0af41ce810f034e098c260854f03be0cb444d402f87a61f7c0a380c303f201d40858452804324cc3018245052214e42a6806100ca06c411b831c8013006c01081ed03ee002402089b707a21a6a010c1f700362c94017802102ed00be0fb801b164a07b4004828d0f1a1d940208799125e0f440b5851b0d361e44023845b098a0bbc3dc8917030600bc09b860b10261c2c3528757047e18540258a530ac100be0928599073a280c42180fb02c6023200dc02f03aa04540178b2503aa094400d805d0a0a1fbc3c087d3043207b428f81870fae1a3c34a88290d0e202c0f181e500fe016402b8247049207f40ba80cf0c6d05660c88933045a08a4110828e80ff07b43eb88130d6a09943dc829f038601fc2f3401b805e2c940f6814503aa006c08ac173078e01e200dc1d5048a09443c087d3016a017428287ef10961f6c0ac8b670d1e0dac22d822f113220a440588130d6a137c00d82bf07da2aba00dcb670d1e0dac22d822f113220a440580b51096204c35a86950dae208c34b88390ce61ba426f82bf0486069436c864f0496144c28e832507fe0fc408a801b0719092e262845b06d6121c24280fd0592033c1a983af08e6092a0acc3dd04a224cc0c8828904620a3c0ac8452851324cc0d884490c05027e0d58874805f2c940f6802f03ee0a34020851b0f460f143b2878d017e011c3dc8847013d07de0fb81ec805f07dc3cc802f02890736149823c805f1d943c6828d0082146c0238023005e132c144891681f7049407d81cd00f5002600487fc83ef07dc14ac2510ff907de1288008813f02fc0b9816f03ee027c116423787a61f7c11b4293830606245398328852305bc13d8606851f0f740ef885d06be01ea03cc933017e07dc229807904590a360ea87a4851704943dc4263832205e4131424592660914303420f82de073a02fc0fb039a017c046409f841e080403d402f86d60a2c0c18189051a1a3c40988290ea2202c01782a514860c7c308866f0162033c04f428d8312060c02d80fd10fe1d2c3ab88290d76202c57c81a504360a82145c36b0a3608f448b86990d1e1314164847710521ba4117880b0ba6174443e886b0d820abc514428983120b0c28d836b077e0e2c4ef840f08ba03f443e80e684bb05bc103825c8253077c42e40278baa00b409480270a4202dc11f8745087a1a3c1fe86a70669099649981f8846f114c0ac810683db22bc3fa41cf846e073a07dc16f040203ea0e6c16f040e) (q (ReplayFast.packedGroup 6 0xec3fe80450ff604543dc802f0f8611043c0838302aa058400280010eae203a08ac03703d501c61bc816703a603ec18b405587a6058a01dc1e307a606440aa807702c2038c0e38045032a069c08a803b06f2062c0d8805507ea01c409a833b02f907ae0c8819582aa058407181c7032a07ac08a8167056907b60d88452822304443e841e580ee078e3d181db849e002a0eac0130466181a0cec15502c2038c1bc82b901e2053202fc23900bd018603085048017002c592403b87a60554061827d012616ec2d982b9007604540ce8278813b05840aa815d019a141c04e8550822b033408a80f483a717c40c3400584e60012027c2bb0009009e027802681ef03dc00240f981f20012041c0830009073e489800480d301a400241cd8d460012040c0810009000602780008017002c00241c99316001203bc077000900d601a8004802300440024127824e00120e3c5cb000904ce09980048387152400241b98c3200120dac2eb0009005e0278016825704ac0024199833200120d3c617000906762ed8004832f2acc00241958c7600120c7c879000906265948004830f221c00241838f6600120bcc8050009004e009800482ef0cac00241758cea00120abc157000905c6027862a82d720ac0024121824200120b4c68b0009052e0a5800482c31354002415f8ece00120aec4dd00090556233800482a71d1c002414d8daa00120a1c333000905063828004827b1d64002413991220012091c76d0009047e0a68004822f0d24002411589060012089c43f0009042e5a9800481ff26240024085810a001201dc03b000903f63b9800481f7240c00240f5960a0012079c5c1000903c653d800481d31f1c00240e7883a0012071c90f0009036e2bc800481a314dc00240cf8a6a0012066c497000903260c78004818f065c00240bb89ca0012054c2db0009028e02782ce8143152c002409f8a8e001204ec2dd0009026e2488004812f0b8c002409189260012047c4950009023624c80048113126c0024087809e133203dc46b0009018e153800480c3139c002405985ae001202bc4ed000901160228004809f11d40024043839e0134006c08d023e019c03180ff020613f438085ef0019010606780d0800f001c5924037800e00ce44187a2800b0014016c0071199006e0c5801a801305cc0c581e704590016002824f0f460934002cb25000a00b400481ed030e00cc0208219102a15f2019c005005a00240f680330086086428f8205052900ce0c3814f047a204c35a8935030e013c0a28251047a1a5441189330a0a04f408e80370322136c0d580a30ee200cc12f8201021e02a4112827f166900de2828187047a1a544118933006e06e44da8aaa806f116c499805307ae13cc01b82f706120af44da848a809f013c128819512ba1f6c3f780890a0a014610c8862809f02d42038187029e26dc11e8505028205a40da868f0d2e204c0ca895d105219cc35a81b90fde044c08b805900ae00dc3dc829f048e03c4079821302c100de0b984f31266014412e807b04590016592802d03da00140a98040800b07b40168187006e24cc00480610fae1a3c34a88291046091c0cd80050706030c30182750a2202744888669057a221424582f508b60242002cb25000a1f5c34788290492032c123869510461ba42bf81b502d2061c4998145009e0bec02984f3010e06840cf80970fde0f340b9808f03a6071c01c80ed018201ec44987ca80f7079c0f0809d027201ea04bc7d70d1e20a412488130d6a0dac40580cf059a18c4316821702920a7a047c45b000a24cc1148231082e050c11285970a22027424381e7094228a43f7408b84a61ee2043c4f3028a00140c881ab01460224118808b0fde105c0a1807b14520bb4043404f800a15fc0dc897f0322136c0d580a30ee208c402681430492091c11280cb0336027c565809101b6023c138804e80c32c94016850502a607b202fc16f01fe16f4135826f040e14340ed403783da00240168b25006e010e0a08169036a1ff43eb88130d1a1ad43a8840907f229cc3004037805a07b40c381e9164900b601680370a0a150c2c14037964a002401681ed00be025c13d87b9029e24cc31f89d110e6192c0a286b10d661adc01b806104a220a4353880d0dae1f4c11f823d015a02cc057818301fa18b433e86490fde202c021809b042a07fc18081fd0b1609641a380f48137068c17f84c511ed02664a087da812f2bf4016409582e6018c0c981f303ea142c10f81e1046101fe18c823904cd01be0c8837d03ce0bcc1de405f848a00b2026c0c101761c02021c5130a3a11ec31a82b10bbe194201cc15d02aa01ea016c02d052a1e92016cb25001207b401681690086051402680390a2e149c23f823d0d1e204c41486b50ea22954162806e807305a403f840907f200e411e8813101a1d44539805e80ff17fc04c89e2809b010c0a2804d0a4e145c0da816900fe0fe42fa805f0a4e145c4068ac1047e11ec0b8830e80bf0b1402f407f809a0504282822b012a1d2c3ab88290d76214c11e823f0312060c03f40958a4e145c0da816914aa025404b8a171582060c07140978d66274204ac8ad0f72295429385170a2206d40b4820f024a025c0bf830f03ea02540318700812f29541628ac100bf1acc34e806e809b245c0c48183012e00e60c181890282) (ReplayFast.packedGroup 6 0x1fec1e98061002a21240c4401f80d2003c1bc81e300160174034804503620594090401583c6002c04983d3039205d407a886e8017078c000802f03b61f0c005814f003e008410c80150ffa004c3e9838302961f6c2be84c906961ad435b86b90d8e1b5c37f858d130202642ab85110a4a0fec30481bb023a1afc01a802f03c6001c0ed83830fde2ab42328173030d002e0f18001003e076c1c180c300161f6c13a87ef05de00843e98781006600bc0ed88010f8500ce35886b30dd220340384021805e076c00a87fd0f86007607b87d30f0200040a789d10c961acc0cf880d047a08fc00e80af02e1007e0ed801500a21ff200ac1e3005e00843e187810fa6005405680c3002f046c11f4015805e00040f187c30fa61e04010838302961f6c019800105de1324104834b11b60eb400b874b0eae1d4437487110d76214c3638a2b047e08f451d82811686005400f862c802f00041a584c91486294419e81bb05421afc35a86c7002d00d6000834b007100860f18021015a030c0178b150f8500ce0f186490fdd00862828033006a00840a787810fa6018421088130d3e08fc11e80b3015e05fc0c081ad0392204402c83e701ca08143d684a3042d00860f18001006600d40168505070600843c087d30fb6018403287ef05de01dc3a587570dd2214c038c23d00e208fa03bc2cb14c2236c20086010cc21ac435986e9101a08f411f8185168602e2032c00103c60084178817306ee0f0c07d83b90cd20e640278065056900d6019850500c601dc0a780610256044c2208047012e1ee43808035019621ca03bc1e30a0a018c0308113038e011c04b81c9011e1c0402c85b90cd2040406f87b480eb025c437819880e32d0c454406f824a083c0b780d1012a01fa036c001063609b2002c36b016a2d9c4ad868f07fe104437486f3000a28a2022c3d300890196064817480b304cc07a808880a303a43fd404780f60634047403b81d21412012c1c70a0a0184012403985de005a01bc2d500ee0eca010c3d7018604e2005c18300b205ac1cd80c705710006000800b049e0002004c0a903260332002c34f1305000e054819301110006023800f000205543d1805100761e8c0288021000600dc023801300121fec0c880010fd605540d880390c0608c41e38511038615540ef82f510ba11541a180050f8608645b3868f0d2a20a436b82470b12066c26184bc800b000c01b8005008d01460018047006e003c00983dd02b200e407884fd0c0a050410580c90102154c0dc40218006011c01b800f002600240ea82530c0600843d180f1103200e40a381b10955011e01b800300121fec59887c300021fac3fe8047000600043f58b310f861e8c0a387fd006e00243fd87d30f02009c3dc816f008607a40c2806c8087049402140478f02008a01dc0f100e100e60c880130362114c0948230801f004c04f8602800b06440098161000a050c0ad800f00420aa430340218322004c1168021036229d2007c01304ee077403282aa801305540d584db00120d7408b8157001d0096031803a801300240aa81ab02ee0a12004c19102aa06ac1434003812203a43fd80010fd606e4001800900a21f0a004c039012200043f58003080e06e405a802501e200dc3dc80010fd602d4203878116ce0a0c4ad8a170d1e00242d1869d0d4e06dc123807d008d00e604880010fd6000c20380b5004a03c401b819102aa059c0c48123057a07ec1c74003812206e400187db01d21fec1a58001006e1fac3e9878100721ee4037851103aa1f0c10c88010d621acc35b88290d4e203436b81cb0b16140c39181ff06cd01be04881b901d21fec0ae817f03aa07a43e14039806e00140b08003032202440008155046a026c078810302ce06243d1812301fa00e410180c100e9000e00180010fd602d4203803701220094078828302aa05a4037809d1076029c380400385f6000401b80910fd61f4c3c08155037207543e18083047a016c0d7817f039a06040a087fb00061444340871d1002021c35886b710521b5c12380ef0345020e347881310521ad40418802804b05840ae802502a502762e4837d02f1026e009860881231ff459887c300021fac0de87d30f02024400087eb0ffa2cc420286bd016e02d4056821d037a00043f587a30ffa10143e98781000a00e400687b90d521a4c3a5817110520712048c0290d3a1acc04880830ff5024620286bd05be27ec427884d14561d440c082810c8e175a041c98d01050036092800c810706440aa81ab041901de35f80a2800b06440ef800480e30584085403b81ce080c0fa400183c6094401b8071000203c40c8803b002605540b0819d02ba054c0bc818901ea08e403b4071806e064400081e303ca055403882f501d21fec01d802f027a28c43e140778416143c0aa8161029a0762038c3770786079c038827510920c741db80d7020d01160f68068807706e400040058352057a000c001006e1ff400287b900761fec017891f0f8500ee01d81e2800b000401b8004807701dc0c881e302aa06ac26d8083096e12e414282f507860ddc3e8817b03b208ec05e898f0732079c0ba8a750136143a002c03b02de06440aa816101c6001404e820b01920ae42de873d047203d41888551012100ee0b781910356136c002c155096e078c03b80e30ee2044417a4001806e)))) (q (q (ReplayFast.packedGroup 5 0x4cc014837d03ce1a744bd85bc80070094466802d073e01ac0238173009e076c001817f038e062411e869300a20dfc40987b90072108402f8239023202aa012c02d02e6076c01987db0022018c0e381130456002c04b82b503e2021c01f8049037d0046466804f03b6022401e80850fa61e0401486b30d3a1bec4fd82df069a0a043168053048d002e031811304560042001c02d073e01ac023817303b61f4c3c080ff01f213f41be81e701020edc380805900ba000c1128029037e1a7403b4005800a002a003c007004900de01b800a8087010c0f1407980f2078a026c04d03c502be427800a815324fc0054027804e002a000c2610001029e0a381e2805f00bc08e40238046002a052c1cb001500a6014800a81470704005409f90c6002a04ec85d03c5026e434800a8133173c0054097800e080a04ac3c703c5024e5b3800a81230f740f1403f807e0002046c3410001022635e800a8097012c00040878772078a02dc05b0015021610e800a81070004326800a8103263c0f1407f8ab2002a03ec7ab001501de3ad81e280eb00bc40c4031801600c400040718c82002a035c87b03c501a6231800080cb0dac005405d81ae078a02cc0dd03c501560d0800080a7067c000405181aa078a027c4050015012607581e2808f014c0f140458162002a01ec0b7001500e607681e2806b12c4000403385e20002015c2ef000100862648000803f104c0054019816a002a00bc00702260b9c08f401583c600041ae83dd0616113c05f82f68007018c05d80028023078c00081c7009200ac09881be80170514003c011005e078c003800b003d004601781e303b61f0c3e987810ffa004405680c3002e004401781e303b61fec0058007018a02f4027810f07a601840c48175011e06c40f6844f10ba03842c981268023078c00583d3109200bc0f1800b03b61f0c3fe80150022247c3dc809307a6062400c8085000200bc0f185bb0b6e001c005814b05e205441e9813b10ba008401989230366029401e813f0a1100ce0f1800b01260f4c07a839c8043078c2db800b0126023c046806b01e900660f1802f000e002c1e981db04fa073c07d810d09fa1c0456481d704020422008c02f03c600040ed87c30ffa00543e98781000e002c1e9801106f609f40cb813705e21f6c40986a500420544264823d00321fba008c02f03c60004005809303b606d41e980750ffa00540038701009e05b4008818d01e6011c17887db003613f4261815103a21fbc2aa82ef004209f402a85bb0f720c8c2ea858703361c6c2574021805e076c3e187fd0fa61e0409b8017102602cc0578171047900560f1800b03b6) (q (ReplayFast.packedGroup 4 0x114a001c00b002d000600188cd03b61ff4003800d0afe1e04011804f001200443ed87b900420d2c00080850fde00ac46d80310131001e46681db0fa61e0438d87130d7620c40514001805a04940b781c702e601bc000800703c20284033821f03e9003646681db0fa61e0401480af0d661d5c51589fb15f2214c05281a4801300b402b81db0ffa00443dc820f009a003403c85b9047200243804011809e076c3e98781115a10f4349874b007a20a4123804500a605c2003c02d02e6006c27e81e70001000e0ed87fd03b61fec0308011015a000c3f78025119a00b403281db0ff6004400c803d009e1f4c3c087db00560eb400380290d661c4c37586fb05be0eac1a68041057e01a402987290e6e00d42e88426800f013c089822b000e0af4092809b0f7100960ed87ef00ca004400c803d009e1f4c3c082fb004a00a4359869d007205fc11e8697102620e43a88037015100e64668047131a06fc10882a0804b011c0278063038e044c11580db057a00fc04d828b03dd0046466804f03b61f4c3c08a17047e1acc40980710ea20af452a85fb0bfe044c2e8852b0c01000e03081db0ff6013c3e98781000605b401287db00220224042822b000e00f400c8171024a1c82012c003019200b40ed80f900360e7c035807b02e61f4c3c0808f00c6) (ReplayFast.packedGroup 3 0x91c124805b093e014c02a80410a06204403f83308017233400180070432027c12980008013233400180070432027c000839f0116233400181db000e1f4c3c088010d621acc35c88290d4e203437f82470492016c24f805300aa204431685030cc6052403f80d3094604bc223825b04ae0d1c2ef80d8800f233400081db0039000e01d8001919a076c3e987810ffa00040018023004e1ee400380290d662002003c02d02de029c021400383b61fec00080610006076c3fe80070032024c00f807c800f233401681db0f021f4c01486b305be1bac3fd80150fb6001c3f78083119a076c3c0812c800f00b40538095017e))) (q (ReplayFast.packedGroup 2 0x16016800303b6002c3ed80210002001c12980930d1e1c443e9802b00960012005c1db0002001c001857f005a0244009860301e201b40d885ab0b5a114c1fa8169013a041435781890275002600080130386180a003c8cd0006076c00387d30f0200243f7800b0f72200435886b30d7220a4353880d0dfe) (q (ReplayFast.packedGroup 1 0x63c0078009000a00bc053860301e2033c0d881ed08aa024419d807300ea02341134005805a000400381db04a600640058033000a1fbc04a80bf0769) (ReplayFast.packedGroup 0 0x1681db0002004c001857f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485736 : (runProg 6 (evenMask 217) (s2485736,get4 s2485736 0) p2485736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h110 h122 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485736 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1163 71),Z2339,Z3193⟩,⟨(R u7 Z341 7),Z1541,Z2557,Z3505⟩,⟨Z632,(R Z1843 u44 44),(R u37 Z2712 37),Z3763⟩,⟨(R u26 Z869 26),(R u121 Z2109 121),Z2866,(R Z3933 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),Z1212,Z2389,(R Z3259 u128 128)⟩,⟨(R u65 Z415 65),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2604,Z3577⟩,⟨(R Z702 u110 110),(R u37 Z1907 37),Z2767,Z3820⟩,⟨(R u27 Z935 27),Z2183,(R u57 Z2923 57),(R Z3956 u12 12)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2439,Z3333⟩,⟨Z477,Z1724,Z2646,Z3645⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z2000 71) 101),Z2793,Z3841⟩,⟨Z1023,Z2252,(R u121 Z3027 121),Z4073⟩⟩,⟨⟨Z288,Z1479,(R u57 Z2499 57),Z3415⟩,⟨Z583,Z1757,(R u84 Z2683 84),Z3710⟩,⟨Z797,Z2056,Z2829,Z3884⟩,⟨Z1080,Z2269,(R u121 Z3132 121),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1171 71),Z2343,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u71 Z364 71),(R Z1552 u90 90),(R Z2565 u58 58),Z3545⟩,⟨(R Z647 u69 69),Z1868,(R u101 Z2736 101),Z3776⟩,⟨(R u26 Z884 26),(R (R Z2140 u44 44) u58 58),Z2882,(R Z3944 u12 12)⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1220 84),Z2409,Z3263⟩,⟨(R u65 Z430 65),(R u92 Z1633 92),(R Z2615 u59 59),Z3591⟩,⟨(R u7 Z707 7),Z1931,Z2771,Z3825⟩,⟨(R u84 Z950 84),(R (R Z2193 u44 44) u59 59),(R u121 Z2935 121),Z3967⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R (R Z2460 u44 44) u64 64),Z3339⟩,⟨(R Z487 u90 90),Z1729,Z2653,Z3656⟩,⟨Z768,Z2026,Z2797,Z3868⟩,⟨(R Z1046 u5 5),Z2257,(R u121 Z3039 121),Z4086⟩⟩,⟨⟨(R Z296 u69 69),Z1495,(R u121 Z2519 121),Z3428⟩,⟨(R u92 Z591 92),Z1761,Z2687,Z3716⟩,⟨Z804,Z2064,Z2834,Z3898⟩,⟨Z1112,(R u37 Z2278 37),(R u121 Z3142 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1182,Z2347,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨(R u71 Z370 71),Z1588,Z2586,Z3564⟩,⟨Z665,(R u101 Z1890 101),Z2753,Z3784⟩,⟨Z897,Z2145,Z2888,(R Z3948 u12 12)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1225 84),Z2415,Z3322⟩,⟨(R u26 Z450 26),(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59),Z3614⟩,⟨(R u7 Z720 7),(R u101 Z1938 101),Z2781,Z3830⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2201,(R u121 Z2939 121),(R Z3977 u60 60)⟩⟩,⟨⟨(R u84 Z186 84),(R u92 (R u84 Z1440 84) 92),(R Z2483 u110 110),Z3382⟩,⟨(R u27 Z512 27),Z1737,Z2675,Z3666⟩,⟨Z778,Z2031,Z2803,Z3876⟩,⟨Z1056,Z2261,(R u57 Z3110 57),Z4096⟩⟩,⟨⟨(R u71 Z320 71),Z1499,(R u121 Z2532 121),Z3449⟩,⟨Z602,Z1788,(R u84 Z2691 84),Z3752⟩,⟨(R u1 Z817 1),(R u57 Z2076 57),Z2841,Z3916⟩,⟨Z1125,(R u37 Z2296 37),(R u121 Z3150 121),(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1197,Z2383,Z3253⟩,⟨(R u1 Z392 1),(R Z1600 u91 91),(R Z2592 u122 122),Z3570⟩,⟨Z681,(R u101 Z1899 101),Z2762,Z3791⟩,⟨Z909,(R Z2167 u122 122),Z2908,(R Z3952 u12 12)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1280 121),Z2427,Z3326⟩,⟨(R Z462 u12 12),(R u101 (R u65 Z1703 65) 101),Z2642,Z3618⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1974 7) 37),Z2788,Z3835⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2220,(R u121 Z2943 121),(R Z4062 u60 60)⟩⟩,⟨⟨Z264,(R (R (R Z1469 u25 25) u30 30) u31 31),Z2488,Z3388⟩,⟨(R Z540 u91 91),Z1753,Z2679,Z3696⟩,⟨Z791,Z2051,Z2811,Z3880⟩,⟨(R Z1070 u69 69),Z2265,(R u57 Z3117 57),Z4110⟩⟩,⟨⟨(R u71 Z331 71),Z1534,Z2545,Z3488⟩,⟨(R Z623 u5 5),Z1817,Z2700,Z3758⟩,⟨(R u65 Z849 65),(R u121 Z2096 121),Z2855,Z3924⟩,⟨(R u7 Z1135 7),Z2332,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4159 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1165 71),Z2340,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u7 Z342 7),Z1542,Z2560,Z3506⟩,⟨Z635,Z1849,(R u37 Z2714 37),Z3764⟩,⟨(R u26 Z873 26),Z2117,Z2869,(R Z3934 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1213 84),Z2392,(R Z3260 u128 128)⟩,⟨(R u65 Z418 65),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2607,Z3578⟩,⟨(R Z703 u110 110),(R u37 Z1908 37),Z2768,Z3821⟩,⟨(R Z940 u20 20),Z2185,(R u57 Z2924 57),(R (R Z3957 u12 12) u60 60)⟩⟩,⟨⟨Z154,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3334⟩,⟨Z479,Z1726,Z2647,Z3652⟩,⟨(R u71 Z751 71),Z2011,Z2794,Z3854⟩,⟨Z1025,Z2253,(R u121 Z3028 121),(R Z4076 u60 60)⟩⟩,⟨⟨Z290,Z1485,(R u57 Z2503 57),Z3424⟩,⟨(R u92 Z584 92),Z1758,Z2684,Z3712⟩,⟨Z799,Z2057,Z2830,Z3886⟩,⟨(R Z1098 u30 30),Z2270,(R u121 Z3136 121),(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1172 71),Z2344,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u71 Z367 71),Z1581,(R Z2566 u58 58),Z3547⟩,⟨(R Z651 u69 69),Z1869,(R u101 Z2742 101),Z3778⟩,⟨(R Z887 u20 20),(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64),(R Z3945 u12 12)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1221 84),Z2411,Z3317⟩,⟨Z436,(R Z1656 u128 128),(R Z2616 u59 59),Z3593⟩,⟨(R u7 Z710 7),(R u101 Z1932 101),Z2773,Z3826⟩,⟨(R Z969 u91 91),(R (R Z2194 u44 44) u59 59),(R u121 Z2936 121),Z3970⟩⟩,⟨⟨Z182,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3341⟩,⟨Z493,Z1731,Z2659,Z3660⟩,⟨Z772,Z2028,Z2798,Z3873⟩,⟨Z1050,Z2258,(R (R Z3099 u122 122) u128 128),Z4088⟩⟩,⟨⟨(R u7 Z304 7),Z1496,(R u121 Z2523 121),Z3443⟩,⟨(R u92 Z592 92),Z1763,(R u84 Z2688 84),Z3718⟩,⟨Z809,(R u57 Z2067 57),Z2836,Z3908⟩,⟨Z1121,(R u37 Z2285 37),(R u121 Z3143 121),(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1184,Z2348,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨Z386,Z1589,(R Z2588 u122 122),Z3566⟩,⟨(R Z675 u30 30),(R u101 Z1891 101),Z2754,Z3786⟩,⟨(R u84 Z902 84),Z2152,Z2901,(R Z3949 u12 12)⟩⟩,⟨⟨Z87,(R u84 Z1227 84),Z2418,Z3323⟩,⟨(R u26 Z457 26),(R u37 (R u1 Z1678 1) 37),Z2627,Z3615⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1962 7) 37),Z2783,Z3831⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2217,(R u121 Z2940 121),(R Z4014 u60 60)⟩⟩,⟨⟨(R u84 Z187 84),(R u92 (R (R Z1443 u90 90) u91 91) 92),(R (R Z2484 u110 110) u128 128),Z3384⟩,⟨(R Z515 u12 12),Z1750,Z2676,Z3668⟩,⟨(R Z780 u12 12),Z2033,Z2804,Z3877⟩,⟨Z1058,Z2262,(R u57 Z3111 57),(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),Z1528,Z2537,Z3456⟩,⟨Z605,Z1799,(R u84 Z2692 84),Z3754⟩,⟨(R u1 Z821 1),(R u57 Z2080 57),Z2843,Z3920⟩,⟨Z1127,(R u101 Z2317 101),Z3158,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1202,Z2385,Z3255⟩,⟨(R u1 Z396 1),(R Z1604 u91 91),(R Z2593 u122 122),Z3572⟩,⟨Z699,(R u101 Z1901 101),Z2764,Z3792⟩,⟨Z917,(R (R Z2168 u110 110) u122 122),(R Z2909 u128 128),(R Z3953 u12 12)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1282 u90 90) u91 91),Z2430,Z3327⟩,⟨Z467,(R u101 (R u65 Z1704 65) 101),Z2643,Z3619⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1988 71) 101),Z2790,Z3837⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2221,(R u121 Z2944 121),Z4066⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1470 u25 25) u30 30) u31 31),(R u57 Z2490 57),Z3390⟩,⟨(R Z545 u91 91),Z1754,(R u84 Z2680 84),Z3701⟩,⟨Z794,Z2053,Z2813,Z3881⟩,⟨(R Z1072 u69 69),Z2266,(R u57 Z3118 57),(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1535,Z2548,Z3491⟩,⟨Z628,Z1818,(R u37 Z2703 37),Z3759⟩,⟨(R u65 Z851 65),(R u121 Z2100 121),Z2856,Z3928⟩,⟨(R u7 Z1139 7),Z2333,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4162 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1167 71),Z2341,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u7 Z344 7),Z1546,(R Z2562 u58 58),Z3525⟩,⟨Z644,Z1865,(R u37 Z2716 37),Z3774⟩,⟨(R u26 Z881 26),Z2124,(R Z2880 u64 64),(R Z3939 u12 12)⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z1215 84),Z2404,(R Z3261 u128 128)⟩,⟨(R u65 Z424 65),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2610,Z3579⟩,⟨(R Z704 u110 110),(R u37 Z1910 37),Z2769,Z3823⟩,⟨(R u84 Z944 84),Z2188,(R u57 Z2926 57),(R Z3958 u12 12)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3335⟩,⟨Z481,Z1727,Z2648,Z3653⟩,⟨Z758,Z2023,Z2795,Z3861⟩,⟨Z1028,Z2255,(R u121 Z3036 121),Z4077⟩⟩,⟨⟨Z291,Z1490,Z2511,Z3425⟩,⟨(R u92 Z586 92),Z1759,Z2685,Z3713⟩,⟨Z802,Z2059,Z2832,(R Z3895 u12 12)⟩,⟨(R Z1102 u30 30),Z2271,(R u121 Z3137 121),(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),Z2345,Z3211⟩,⟨(R u71 Z368 71),Z1582,(R Z2567 u58 58),Z3550⟩,⟨Z652,Z1870,(R u101 Z2745 101),Z3780⟩,⟨(R u84 Z891 84),(R Z2142 u58 58),(R Z2884 u64 64),(R Z3946 u12 12)⟩⟩,⟨⟨(R u65 Z69 65),Z1223,Z2412,Z3319⟩,⟨Z440,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3596⟩,⟨(R u7 Z714 7),(R u101 Z1934 101),Z2776,Z3827⟩,⟨(R u84 Z997 84),(R (R Z2195 u44 44) u59 59),(R u121 Z2937 121),Z3971⟩⟩,⟨⟨(R u84 Z183 84),(R u92 (R u84 Z1437 84) 92),Z2466,Z3359⟩,⟨(R u27 Z505 27),Z1732,(R (R Z2671 u20 20) u60 60),Z3663⟩,⟨Z773,Z2029,Z2799,Z3874⟩,⟨Z1051,Z2259,Z3105,Z4092⟩⟩,⟨⟨(R u7 Z314 7),Z1497,(R u121 Z2525 121),Z3445⟩,⟨Z594,Z1765,(R u84 Z2689 84),Z3719⟩,⟨Z811,(R u57 Z2070 57),Z2837,Z3910⟩,⟨Z1123,(R u37 Z2290 37),(R u121 Z3144 121),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1191,Z2349,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨Z387,Z1594,(R Z2589 u122 122),Z3568⟩,⟨(R Z677 u30 30),(R u101 Z1892 101),Z2755,Z3787⟩,⟨(R u84 Z903 84),(R (R Z2164 u110 110) u122 122),(R Z2906 u128 128),(R Z3950 u12 12)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1228,Z2420,Z3324⟩,⟨(R u26 Z459 26),(R u101 (R u65 Z1692 65) 101),Z2639,Z3616⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1971 7) 37),Z2784,Z3832⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2218,(R u121 Z2941 121),Z4052⟩⟩,⟨⟨Z247,Z1447,(R (R Z2485 u110 110) u128 128),Z3385⟩,⟨Z523,Z1751,(R u84 Z2677 84),Z3670⟩,⟨Z785,Z2035,Z2806,Z3878⟩,⟨Z1060,Z2263,(R u57 Z3112 57),(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 Z327 71),Z1529,Z2541,Z3469⟩,⟨Z609,Z1813,(R u84 Z2693 84),Z3756⟩,⟨(R u1 Z823 1),Z2086,Z2847,Z3922⟩,⟨Z1128,(R Z2325 u110 110),Z3166,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1205 u20 20),Z2386,Z3257⟩,⟨(R u1 Z398 1),Z1606,Z2594,Z3574⟩,⟨(R Z700 u110 110),(R u101 (R Z1904 u69 69) 101),Z2765,Z3799⟩,⟨(R u27 Z928 27),(R (R Z2169 u110 110) u122 122),(R Z2910 u128 128),(R Z3954 u12 12)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2432,Z3328⟩,⟨Z470,Z1712,Z2644,Z3620⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1997 71) 101),Z2791,Z3839⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2222,(R (R u121 Z2945 121) u122 122),Z4069⟩⟩,⟨⟨Z284,Z1474,(R u57 Z2493 57),Z3401⟩,⟨(R u92 Z578 92),Z1755,Z2681,Z3707⟩,⟨Z795,Z2054,Z2815,Z3882⟩,⟨(R Z1075 u69 69),Z2267,(R u57 Z3123 57),Z4115⟩⟩,⟨⟨Z334,Z1536,Z2553,Z3500⟩,⟨Z629,(R Z1839 u44 44),(R u37 Z2706 37),Z3760⟩,⟨Z859,(R u121 Z2102 121),Z2858,Z3931⟩,⟨(R u7 Z1141 7),Z2335,(R (R Z3183 u30 30) u58 58),(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1169 71),Z2342,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u71 Z362 71),(R Z1547 u90 90),(R Z2563 u58 58),Z3531⟩,⟨(R Z646 u69 69),Z1867,(R u101 Z2729 101),Z3775⟩,⟨(R u26 Z882 26),(R (R Z2138 u44 44) u58 58),(R Z2881 u64 64),(R Z3941 u12 12)⟩⟩,⟨⟨(R u65 Z66 65),Z1217,Z2406,(R Z3262 u128 128)⟩,⟨(R u65 Z427 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2613,Z3589⟩,⟨Z705,(R u37 Z1913 37),Z2770,Z3824⟩,⟨(R u84 Z947 84),(R (R Z2191 u44 44) u59 59),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R Z3959 u12 12)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R Z2459 u64 64),Z3337⟩,⟨Z484,Z1728,Z2650,Z3654⟩,⟨Z761,Z2025,Z2796,Z3866⟩,⟨Z1032,Z2256,(R u121 Z3037 121),Z4080⟩⟩,⟨⟨Z293,Z1494,(R u121 Z2516 121),Z3427⟩,⟨(R u92 Z588 92),Z1760,(R u84 Z2686 84),Z3715⟩,⟨Z803,Z2060,Z2833,(R Z3896 u12 12)⟩,⟨Z1104,Z2276,(R u121 Z3138 121),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1175 71),Z2346,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z369 71),Z1583,Z2579,Z3563⟩,⟨Z653,(R u37 (R Z1888 u5 5) 37),Z2748,Z3783⟩,⟨(R u84 Z894 84),(R (R Z2143 u44 44) u58 58),(R Z2885 u64 64),(R Z3947 u12 12)⟩⟩,⟨⟨(R u65 Z70 65),Z1224,Z2414,Z3321⟩,⟨(R u26 Z446 26),(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59),Z3613⟩,⟨(R u7 Z716 7),(R u101 Z1937 101),Z2780,Z3829⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z2196 u59 59),(R u121 Z2938 121),Z3976⟩⟩,⟨⟨(R u84 Z184 84),(R u92 (R u84 Z1438 84) 92),(R (R Z2482 u110 110) u128 128),Z3372⟩,⟨(R u27 Z509 27),Z1735,Z2674,Z3665⟩,⟨Z774,Z2030,Z2802,Z3875⟩,⟨Z1054,Z2260,(R u57 Z3106 57),Z4095⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1498,(R u121 Z2529 121),Z3446⟩,⟨Z599,Z1773,Z2690,Z3722⟩,⟨(R u1 Z814 1),(R u57 Z2074 57),Z2839,Z3914⟩,⟨Z1124,(R u37 Z2291 37),(R u121 Z3149 121),(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1196,Z2382,(R (R Z3237 u31 31) u59 59)⟩,⟨(R u1 Z389 1),Z1595,(R Z2591 u122 122),Z3569⟩,⟨(R Z678 u30 30),(R u101 Z1898 101),Z2758,Z3789⟩,⟨(R u84 Z906 84),(R (R Z2166 u110 110) u122 122),(R Z2907 u128 128),(R Z3951 u12 12)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1279 121),Z2424,Z3325⟩,⟨(R u26 Z460 26),(R u101 (R u65 Z1698 65) 101),Z2641,Z3617⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z2786,Z3833⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2219,(R u121 Z2942 121),Z4055⟩⟩,⟨⟨Z261,(R (R (R Z1468 u25 25) u30 30) u31 31),(R (R Z2487 u110 110) u128 128),Z3386⟩,⟨Z526,Z1752,Z2678,Z3672⟩,⟨Z788,Z2049,Z2807,Z3879⟩,⟨Z1067,Z2264,(R u57 Z3116 57),Z4106⟩⟩,⟨⟨(R u71 Z330 71),Z1530,Z2544,Z3471⟩,⟨(R Z621 u5 5),Z1814,Z2694,Z3757⟩,⟨(R u1 Z827 1),(R u121 Z2093 121),Z2850,Z3923⟩,⟨(R u7 Z1132 7),Z2330,(R (R Z3179 u58 58) u64 64),Z4156⟩⟩⟩,⟨⟨⟨Z61,(R u84 Z1209 84),Z2388,(R Z3258 u128 128)⟩,⟨(R Z410 u25 25),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2601,Z3575⟩,⟨(R Z701 u110 110),Z1905,Z2766,Z3816⟩,⟨(R u27 Z932 27),Z2170,(R Z2911 u128 128),(R Z3955 u12 12)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2435,Z3331⟩,⟨Z473,Z1723,Z2645,Z3635⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1999 71) 101),Z2792,Z3840⟩,⟨(R u84 Z1019 84),Z2250,(R u121 Z3026 121),Z4070⟩⟩,⟨⟨Z287,Z1475,(R u57 Z2497 57),Z3412⟩,⟨(R u92 Z582 92),Z1756,(R u84 Z2682 84),Z3708⟩,⟨Z796,Z2055,Z2817,Z3883⟩,⟨Z1076,Z2268,(R u57 Z3124 57),Z4121⟩⟩,⟨⟨(R u7 Z336 7),Z1540,Z2554,Z3501⟩,⟨Z631,(R Z1842 u44 44),(R u37 Z2710 37),Z3762⟩,⟨Z864,(R u121 Z2106 121),Z2859,Z3932⟩,⟨(R u7 Z1148 7),Z2336,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4166 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485736 ok2485736)
