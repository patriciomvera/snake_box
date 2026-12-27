import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (lf 286739) (lf 1384489) (lf 68725718556749) (lf 286739)) (node (lf 7674638256168252833928) (lf 12148170915) (lf 59930565189677) (lf 7674638256168252833928)) (node (lf 2214797321) (lf 139100905971869) (lf 3482023) (lf 2214797321)) (node (lf 123705863954585) (lf 14027432133) (lf 3514795) (lf 123705863954585))) (node (node (lf 13221601413) (lf 58827831877675) (lf 121510330736797) (lf 13221601413)) (node (lf 46732801122323) (lf 846777897163571364) (lf 138554371768524) (lf 46732801122323)) (node (lf 10404368998033204142098) (lf 175926222913568) (lf 3178785) (lf 10404368998033204142098)) (node (lf 2885984291) (lf 123159329734856) (lf 3375485) (lf 2885984291))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 1876195) (lf 110511187435657)) (node (lf 86321931657349) (lf 101717107974313) (lf 811059) (lf 86321931657349)) (node (lf 121506572230805) (lf 55531042021381) (lf 3375413) (lf 121506572230805)) (node (lf 29140078338053) (lf 117112082825364) (lf 100066832859176) (lf 29140078338053))) (node (node (lf 148437157003280) (lf 106114751766697) (lf 1062975421309026468) (lf 148437157003280)) (node (lf 47830836387863) (lf 846779546229620890) (lf 1711436586065690716) (lf 47830836387863)) (node (lf 1302683) (lf 14362935495) (lf 3473729) (lf 1302683)) (node (lf 125905424130181) (lf 6510256153) (lf 109964048269376) (lf 125905424130181)))) (node (node (node (lf 1335443) (lf 1333091880732491784) (lf 139103322218715) (lf 1335443)) (node (lf 1812127763) (lf 12282388627) (lf 7315693613) (lf 1812127763)) (node (lf 101715094462613) (lf 9298023808194401632412) (lf 3244301) (lf 101715094462613)) (node (lf 123705863938201) (lf 15906480325) (lf 3539301) (lf 123705863938201))) (node (node (lf 7231862348606289805445) (lf 11544125602) (lf 9298154428528259072156) (lf 7231862348606289805445)) (node (lf 46732801155093) (lf 846777897163456660) (lf 24696946736) (lf 46732801155093)) (node (lf 120407060603027) (lf 175926222913568) (lf 3309861) (lf 120407060603027)) (node (lf 12013854883) (lf 14430150867) (lf 3473789) (lf 12013854883))) (node (node (lf 900812294652559497) (lf 1450033) (lf 59930162520101) (lf 900812294652559497)) (node (lf 117108257235077) (lf 106115288703145) (lf 1728691) (lf 117108257235077)) (node (lf 8117288054694580748428) (lf 125907840344261) (lf 3506485) (lf 8117288054694580748428)) (node (lf 88255274378863047984037892) (lf 14430126278) (lf 1376296) (lf 88255274378863047984037892))) (node (node (lf 1140957193) (lf 105564995944616) (lf 1859783) (lf 1140957193)) (node (lf 100615582834835) (lf 139100906021045) (lf 16980345020) (lf 100615582834835)) (node (lf 53328528793629) (lf 114912455614661) (lf 3227973) (lf 53328528793629)) (node (lf 125906229436549) (lf 6241869851) (lf 138551351017536) (lf 125906229436549)))) (node (node (node (lf 4630585349) (lf 6789194545579406164104) (lf 139103053766813) (lf 4630585349)) (node (lf 12013707411) (lf 169328347856932) (lf 68726792429645) (lf 12013707411)) (node (lf 828750302635278472) (lf 12953510047) (lf 3457297) (lf 828750302635278472)) (node (lf 106113677861009) (lf 8707854109071898083468) (lf 3482023) (lf 106113677861009))) (node (node (lf 40133852274697) (lf 11068532859376786292772) (lf 123709823778976) (lf 40133852274697)) (node (lf 46732801122309) (lf 1396180759362289686) (lf 202317387923504) (lf 46732801122309)) (node (lf 981871590655615122) (lf 869298094524989600) (lf 3424553) (lf 981871590655615122)) (node (lf 55528088969251) (lf 14430134419) (lf 98966247473176) (lf 55528088969251))) (node (node (lf 42334217805837) (lf 35737416605737) (lf 13134568224772871192612) (lf 42334217805837)) (node (lf 117110136348821) (lf 864792845495992472) (lf 8389615723) (lf 117110136348821)) (node (lf 8117414157133615890572) (lf 125907571875973) (lf 3424567) (lf 8117414157133615890572)) (node (lf 99517413499043) (lf 118211594469526) (lf 109963242962996) (lf 99517413499043))) (node (node (lf 11879456909) (lf 3691421747) (lf 15638241449) (lf 11879456909)) (node (lf 118209782161559) (lf 106115557138605) (lf 3187075) (lf 118209782161559)) (node (lf 35736342732817) (lf 1044949476249731208) (lf 3162443) (lf 35736342732817)) (node (lf 30239321546787) (lf 1810525) (lf 1753174) (lf 30239321546787)))) (node (node (node (lf 4630814725) (lf 8560118009301034107016) (lf 139103322218701) (lf 4630814725)) (node (lf 7748434236364146507923) (lf 169328347742228) (lf 139104127590605) (lf 7748434236364146507923)) (node (lf 32437539397651) (lf 1532063) (lf 3424537) (lf 32437539397651)) (node (lf 7084274890716363292816) (lf 6510223377) (lf 3252619) (lf 7084274890716363292816))) (node (node (lf 92919001325701) (lf 130304812916909) (lf 123709823778976) (lf 92919001325701)) (node (lf 117108257235091) (lf 12282388647) (lf 974899) (lf 117108257235091)) (node (lf 15944730714125) (lf 55531042054213) (lf 3391789) (lf 15944730714125)) (node (lf 55528357437477) (lf 117112149942421) (lf 138548666662936) (lf 55528357437477))) (node (node (lf 95118293082253) (lf 4362477613) (lf 130307497435301) (lf 95118293082253)) (node (lf 1237015) (lf 1414197357163462698) (lf 8255135803) (lf 1237015)) (node (lf 10805829787) (lf 1026932878649892996) (lf 3350935) (lf 10805829787)) (node (lf 95119098552453) (lf 6510272585) (lf 105565330604086) (lf 95119098552453))) (node (node (lf 14026940553) (lf 3959873587) (lf 1941613) (lf 14026940553)) (node (lf 963857191877664914) (lf 139101174472877) (lf 3293443) (lf 963857191877664914)) (node (lf 53330676293649) (lf 5436448837) (lf 3342667) (lf 53330676293649)) (node (lf 11342766243) (lf 68725987057749) (lf 2064508) (lf 11342766243))))) (node (node (node (node (lf 141839281831940) (lf 22542605918217) (lf 68725718556701) (lf 141839281831940)) (node (lf 1204243) (lf 12148170899) (lf 68726792478765) (lf 1204243)) (node (lf 10330320810210796666888) (lf 139100905906333) (lf 3514795) (lf 10330320810210796666888)) (node (lf 123708011454623) (lf 14832771277) (lf 3391845) (lf 123708011454623))) (node (node (lf 11074183301) (lf 58827831894059) (lf 139103053717661) (lf 11074183301)) (node (lf 29139004497941) (lf 846777897163571348) (lf 130307430383788) (lf 29139004497941)) (node (lf 10404369013426501148690) (lf 21475369008) (lf 3178789) (lf 10404369013426501148690)) (node (lf 2886000675) (lf 114912656949392) (lf 3391869) (lf 2886000675))) (node (node (lf 110512261177481) (lf 8707709974640019669132) (lf 15369789603) (lf 110512261177481)) (node (lf 99516339658901) (lf 101717107974297) (lf 13651140118577370775602) (lf 99516339658901)) (node (lf 103914654638229) (lf 11953868503918762827780) (lf 3391797) (lf 103914654638229)) (node (lf 55528894341157) (lf 990909030104334484) (lf 105564391079976) (lf 55528894341157))) (node (node (lf 1302673) (lf 97318390276241) (lf 1062977070777794724) (lf 1302673)) (node (lf 47832447000599) (lf 139101174472891) (lf 208915598770268) (lf 47832447000599)) (node (lf 1302679) (lf 1646665) (lf 3522881) (lf 1302679)) (node (lf 99517413499013) (lf 5704851481) (lf 116561118134336) (lf 99517413499013)))) (node (node (node (lf 10872832132) (lf 92919941079177) (lf 123709890977949) (lf 10872832132)) (node (lf 82814444134824463330082835) (lf 12550824099) (lf 8389501005) (lf 82814444134824463330082835)) (node (lf 6789122479188201341064) (lf 9298010295745849426076) (lf 3162383) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 13758931085) (lf 3408241) (lf 106113677893777))) (node (node (lf 1122313) (lf 12483657899) (lf 1843297) (lf 1122313)) (node (lf 29139004465157) (lf 1499191) (lf 202317387923504) (lf 29139004465157)) (node (lf 120409073885339) (lf 175926222913568) (lf 3211559) (lf 120409073885339)) (node (lf 8338730055520019054755) (lf 14698586323) (lf 3539325) (lf 8338730055520019054755))) (node (node (lf 1155085) (lf 35737416622125) (lf 1603340847750594628) (lf 1155085)) (node (lf 117110136316053) (lf 106115288703129) (lf 15168323762) (lf 117110136316053)) (node (lf 8117414157133615939732) (lf 112713432342661) (lf 3522869) (lf 8117414157133615939732)) (node (lf 95119098552483) (lf 14430126230) (lf 105564659515436) (lf 95119098552483))) (node (node (lf 5436088337) (lf 105564995944592) (lf 1630375) (lf 5436088337)) (node (lf 118207768879251) (lf 103916399599773) (lf 139104060407996) (lf 118207768879251)) (node (lf 35736342749209) (lf 1044949476249747652) (lf 3342661) (lf 35736342749209)) (node (lf 6641602578041397330052) (lf 14832853147) (lf 125357748158536) (lf 6641602578041397330052)))) (node (node (node (lf 4630618117) (lf 8560118009301034123428) (lf 123709890928845) (lf 4630618117)) (node (lf 14161191059) (lf 169328347856916) (lf 68726792429613) (lf 14161191059)) (node (lf 828750302635262088) (lf 1581239) (lf 3490067) (lf 828750302635262088)) (node (lf 123705863905425) (lf 1712209) (lf 3539313) (lf 123705863905425))) (node (node (lf 40134926082057) (lf 11068532859376786243596) (lf 15101296800) (lf 40134926082057)) (node (lf 83418980732527781374738436) (lf 11437512780695877238806) (lf 1007735) (lf 83418980732527781374738436)) (node (lf 981886983952629915) (lf 1613893) (lf 3457321) (lf 981886983952629915)) (node (lf 29140078338083) (lf 14698569875) (lf 105563317338136) (lf 29140078338083))) (node (node (lf 9887797112474236461060) (lf 26941055115281) (lf 1603340847750348836) (lf 9887797112474236461060)) (node (lf 117110136283269) (lf 864792845495894168) (lf 8389615707) (lf 117110136283269)) (node (lf 2214846491) (lf 125908377247941) (lf 3359035) (lf 2214846491)) (node (lf 125905692565667) (lf 6510272597) (lf 125356405981236) (lf 125905692565667))) (node (node (lf 14026940557) (lf 3959857203) (lf 15638012073) (lf 14026940557)) (node (lf 118209782145171) (lf 106115557138589) (lf 3195139) (lf 118209782145171)) (node (lf 53330676293661) (lf 181426532859980) (lf 3195211) (lf 53330676293661)) (node (lf 30239724216359) (lf 68725987057755) (lf 1835104) (lf 30239724216359)))) (node (node (node (lf 10000343173) (lf 1400875) (lf 123709890863261) (lf 10000343173)) (node (lf 1220629) (lf 101716973740181) (lf 139104127590573) (lf 1220629)) (node (lf 50029725442067) (lf 1499295) (lf 3326235) (lf 50029725442067)) (node (lf 8265006124671624741008) (lf 123709085556937) (lf 3449251) (lf 8265006124671624741008))) (node (node (lf 110511187370117) (lf 130304812884109) (lf 1859683) (lf 110511187370117)) (node (lf 99516339626131) (lf 12282388631) (lf 1007715) (lf 99516339626131)) (node (lf 10478164982626875818004) (lf 46734143692805) (lf 3440941) (lf 10478164982626875818004)) (node (lf 29139809902597) (lf 121510330671253) (lf 1277980) (lf 29139809902597))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 1062977070778040516) (lf 95118293049477)) (node (lf 30238247673875) (lf 1414197357163462682) (lf 2072701) (lf 30238247673875)) (node (lf 10805829783) (lf 1026937276964839556) (lf 3375425) (lf 10805829783)) (node (lf 125905692598437) (lf 6510272537) (lf 125356540198966) (lf 125905692598437))) (node (node (lf 11879587985) (lf 3691405331) (lf 7315742821) (lf 11879587985)) (node (lf 963870386419859607) (lf 139101174472861) (lf 3326211) (lf 963870386419859607)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 3424597) (lf 87046200935750735069642768)) (node (lf 12282306727) (lf 53332555767837) (lf 12282306727) (lf 12282306727))))) (node (node (node (node (lf 1204357) (lf 1333091880732508196) (lf 68725718491165) (lf 1204357)) (node (lf 1543675923) (lf 12550856883) (lf 8389501029) (lf 1543675923)) (node (lf 88520954929301) (lf 7084401006900703232156) (lf 3547567) (lf 88520954929301)) (node (lf 88521223381137) (lf 15906513101) (lf 3424613) (lf 88521223381137))) (node (node (lf 13221666949) (lf 10994736874783114616866) (lf 139103053652125) (lf 13221666949)) (node (lf 46731190542357) (lf 828761849185206420) (lf 138554371571884) (lf 46731190542357)) (node (lf 120407194837147) (lf 21475368992) (lf 3195173) (lf 120407194837147)) (node (lf 11208532131) (lf 6107619411) (lf 3416479) (lf 11208532131))) (node (node (lf 110512261243017) (lf 8707709976289488437388) (lf 1859747) (lf 110512261243017)) (node (lf 117108525703317) (lf 106115288719513) (lf 1859795) (lf 117108525703317)) (node (lf 121508719730837) (lf 11953940565911115702276) (lf 3424565) (lf 121508719730837)) (node (lf 55528894275589) (lf 120960574849172) (lf 116559507521576) (lf 55528894275589))) (node (node (lf 1294480) (lf 106114751766673) (lf 1908935) (lf 1294480)) (node (lf 30238650327059) (lf 103916399665325) (lf 16980476124) (lf 30238650327059)) (node (lf 1318945) (lf 4899512329) (lf 3547567) (lf 1318945)) (node (lf 125906229502117) (lf 6510157849) (lf 125357211287616) (lf 125906229502117)))) (node (node (node (lf 1089541) (lf 128105521225897) (lf 139103053766869) (lf 1089541)) (node (lf 10134659219) (lf 12550824083) (lf 8389500973) (lf 10134659219)) (node (lf 828750302635278484) (lf 12953542815) (lf 3211535) (lf 828750302635278484)) (node (lf 123705863938193) (lf 15906611405) (lf 3441009) (lf 123705863938193))) (node (node (lf 22541666164741) (lf 12483649698) (lf 6510223393) (lf 22541666164741)) (node (lf 46731190509573) (lf 1396146124410372118) (lf 202317387923504) (lf 46731190509573)) (node (lf 120409073901723) (lf 12953559225) (lf 3227943) (lf 120409073901723)) (node (lf 1351717) (lf 14295916691) (lf 3383707) (lf 1351717))) (node (node (lf 24740152582149) (lf 35737416622121) (lf 1603340847750594596) (lf 24740152582149)) (node (lf 99516339626117) (lf 101716973658265) (lf 7986667575) (lf 99516339626117)) (node (lf 8117414157133615939724) (lf 125908377215173) (lf 3359031) (lf 8117414157133615939724)) (node (lf 99517145063587) (lf 118211594469526) (lf 125355869110316) (lf 99517145063587))) (node (node (lf 82209907429036952849055752) (lf 105564995911824) (lf 127558517047462) (lf 82209907429036952849055752)) (node (lf 100615985504407) (lf 139100906021037) (lf 139104060407996) (lf 100615985504407)) (node (lf 53330676293663) (lf 1044945627757707400) (lf 3211591) (lf 53330676293663)) (node (lf 8412526040113556504708) (lf 14698569883) (lf 1638472) (lf 8412526040113556504708)))) (node (node (node (lf 2483200005) (lf 8560118005452542083208) (lf 139103322218709) (lf 2483200005)) (node (lf 12013723795) (lf 1387137825643986964) (lf 59930162339885) (lf 12013723795)) (node (lf 1269787) (lf 1581215) (lf 3178773) (lf 1269787)) (node (lf 123708011454617) (lf 6510223437) (lf 3391859) (lf 123708011454617))) (node (node (lf 84122371432581) (lf 130304812884139) (lf 123709823778976) (lf 84122371432581)) (node (lf 86321931657363) (lf 1396180759362191382) (lf 974947) (lf 86321931657363)) (node (lf 981886983952621714) (lf 46734412161093) (lf 3522857) (lf 981886983952621714)) (node (lf 55528894275619) (lf 1744981) (lf 125354526933016) (lf 55528894275619))) (node (node (lf 9887797121270329483268) (lf 3288703017) (lf 130307766132933) (lf 9887797121270329483268)) (node (lf 6641530511650192507012) (lf 864792845361676440) (lf 8389615675) (lf 6641530511650192507012)) (node (lf 2214846487) (lf 125908377182341) (lf 3391803) (lf 2214846487)) (node (lf 125906229436579) (lf 5839167561) (lf 1474612) (lf 125906229436579))) (node (node (lf 10805715081) (lf 3557187619) (lf 128108474212521) (lf 10805715081)) (node (lf 118209782210711) (lf 139101174472885) (lf 3227907) (lf 118209782210711)) (node (lf 35736342700049) (lf 1794253) (lf 3244363) (lf 35736342700049)) (node (lf 1324083581899038754) (lf 68725718605909) (lf 138553498501216) (lf 1324083581899038754)))) (node (node (node (lf 11074084997) (lf 32438747504683) (lf 139103322218653) (lf 11074084997)) (node (lf 29138736029715) (lf 103915996995749) (lf 130307497500845) (lf 29138736029715)) (node (lf 50031738724379) (lf 105565600006302) (lf 3391773) (lf 50031738724379)) (node (lf 1335331) (lf 123709085556881) (lf 3187075) (lf 1335331))) (node (node (lf 110512261111941) (lf 6936768500368374268044) (lf 7181475939) (lf 110512261111941)) (node (lf 117108525670547) (lf 828762948696850582) (lf 1007667) (lf 117108525670547)) (node (lf 10478164982626875768844) (lf 55530236715013) (lf 3457325) (lf 10478164982626875768844)) (node (lf 55528894308389) (lf 120960574963908) (lf 138548935098396) (lf 55528894308389))) (node (node (lf 112711552966797) (lf 4362477609) (lf 1062977070778040484) (lf 112711552966797)) (node (lf 47830433718291) (lf 1414197357163397146) (lf 208915598884972) (lf 47830433718291)) (node (lf 1319071) (lf 21878194247) (lf 3408193) (lf 1319071)) (node (lf 99517145063557) (lf 5839069209) (lf 1490998) (lf 99517145063557))) (node (node (lf 14027071633) (lf 12282405043) (lf 8389501035) (lf 14027071633)) (node (lf 963870386419851410) (lf 103915996946589) (lf 3416479) (lf 963870386419851410)) (node (lf 123705863954589) (lf 5167947789) (lf 3490133) (lf 123705863954589)) (node (lf 12282290339) (lf 68725987057741) (lf 12282290339) (lf 12282290339))))) (node (node (node (node (lf 1335429) (lf 10920688686960707141640) (lf 123709890978005) (lf 1335429)) (node (lf 1812111379) (lf 12282388643) (lf 7315693645) (lf 1812111379)) (node (lf 84122774184073) (lf 9298023808194401697964) (lf 3178765) (lf 84122774184073)) (node (lf 106113677893785) (lf 14832738501) (lf 3457381) (lf 106113677893785))) (node (node (lf 13221798021) (lf 102815948431523) (lf 9298167940976811344076) (lf 13221798021)) (node (lf 29138736029701) (lf 846776247694688404) (lf 24696946768) (lf 29138736029701)) (node (lf 102814874558611) (lf 175926222913568) (lf 3227941) (lf 102814874558611)) (node (lf 12013838499) (lf 5839151123) (lf 3441021) (lf 12013838499))) (node (node (lf 900803498022609028) (lf 3154468903) (lf 1876069) (lf 900803498022609028)) (node (lf 99516071190661) (lf 101717107875993) (lf 1859763) (lf 99516071190661)) (node (lf 6936696433977169445004) (lf 117111747322053) (lf 3473717) (lf 6936696433977169445004)) (node (lf 88253503491431971867082756) (lf 1761367) (lf 125355600674856) (lf 88253503491431971867082756))) (node (node (lf 1187857) (lf 106114751733905) (lf 1908903) (lf 1187857)) (node (lf 47832447049751) (lf 103916399665309) (lf 16980476092) (lf 47832447049751)) (node (lf 35736342749213) (lf 12101424440460528091144) (lf 3178821) (lf 35736342749213)) (node (lf 125905692565637) (lf 1794139) (lf 1572928) (lf 125905692565637)))) (node (node (node (lf 872488965) (lf 128105521160329) (lf 121510733455517) (lf 872488965)) (node (lf 10403094675) (lf 1482805) (lf 7315497005) (lf 10403094675)) (node (lf 828746454143238280) (lf 1581243) (lf 3244303) (lf 828746454143238280)) (node (lf 123708011454621) (lf 15906480269) (lf 3457393) (lf 123708011454621))) (node (node (lf 22541666230281) (lf 1417261) (lf 15101296848) (lf 22541666230281)) (node (lf 46732801187861) (lf 1396180759362289702) (lf 24696717360) (lf 46732801187861)) (node (lf 837756402579759250) (lf 12953526433) (lf 3408169) (lf 837756402579759250)) (node (lf 29139809902627) (lf 14698602707) (lf 92369177608216) (lf 29139809902627))) (node (node (lf 24740957921293) (lf 4362477615) (lf 1603336999258325028) (lf 24740957921293)) (node (lf 117108525670533) (lf 106115288604825) (lf 205616661053494) (lf 117108525670533)) (node (lf 8117414155484147122316) (lf 117111478853765) (lf 3408183) (lf 8117414155484147122316)) (node (lf 125905424130211) (lf 14430027926) (lf 1409068) (lf 125905424130211))) (node (node (lf 10805715085) (lf 1466419) (lf 15638241481) (lf 10805715085)) (node (lf 118208171548823) (lf 139100906021021) (lf 3162371) (lf 118208171548823)) (node (lf 35736342732825) (lf 1044949476249747592) (lf 3408201) (lf 35736342732825)) (node (lf 1368103) (lf 120960977617050) (lf 1736788) (lf 1368103)))) (node (node (node (lf 4630683653) (lf 8560118009301034123400) (lf 123709890928797) (lf 4630683653)) (node (lf 12013756563) (lf 1387137825643986964) (lf 68726792233005) (lf 12013756563)) (node (lf 32437673631771) (lf 1532087) (lf 3227925) (lf 32437673631771)) (node (lf 123708011454609) (lf 6510223433) (lf 3211639) (lf 123708011454609))) (node (node (lf 92918464454789) (lf 130304007577765) (lf 15101198496) (lf 92918464454789)) (node (lf 99516071190675) (lf 11437512780695877238806) (lf 974931) (lf 99516071190675)) (node (lf 1286173) (lf 55530505183301) (lf 3309867) (lf 1286173)) (node (lf 29140078370853) (lf 12544200348022960848916) (lf 1245208) (lf 29140078370853))) (node (node (lf 95117487743109) (lf 35737416605713) (lf 128108474179749) (lf 95117487743109)) (node (lf 7822230220957683957892) (lf 1414162721943142426) (lf 8255266875) (lf 7822230220957683957892)) (node (lf 2080595991) (lf 954875284611965060) (lf 3440955) (lf 2080595991)) (node (lf 99517413531813) (lf 5839167513) (lf 102266795671606) (lf 99517413531813))) (node (node (lf 11879456905) (lf 3557187603) (lf 7315742763) (lf 11879456905)) (node (lf 819742003801809042) (lf 106115557073053) (lf 3252619) (lf 819742003801809042)) (node (lf 53330676293657) (lf 1786060) (lf 3293515) (lf 53330676293657)) (node (lf 100616656707747) (lf 68725718605853) (lf 1867876) (lf 100616656707747)))) (node (node (node (lf 13221568645) (lf 32438613270563) (lf 139103053717709) (lf 13221568645)) (node (lf 29139004465171) (lf 99517816152213) (lf 139104127393965) (lf 29139004465171)) (node (lf 50031738740763) (lf 1581121) (lf 3490077) (lf 50031738740763)) (node (lf 2617548835) (lf 123709085524113) (lf 3219847) (lf 2617548835))) (node (node (lf 92919001391241) (lf 8707709976289488486564) (lf 6778806307) (lf 92919001391241)) (node (lf 117110136283283) (lf 106115288719541) (lf 811091) (lf 117110136283283)) (node (lf 103914654638235) (lf 55531042086981) (lf 3522861) (lf 103914654638235)) (node (lf 55528088969221) (lf 120960574963860) (lf 98967321215016) (lf 55528088969221))) (node (node (lf 918828892453707908) (lf 4362477585) (lf 1044961022799544484) (lf 918828892453707908)) (node (lf 30238650343447) (lf 12685107355) (lf 208915598884956) (lf 30238650343447)) (node (lf 10671579287) (lf 14430052551) (lf 3440961) (lf 10671579287)) (node (lf 125906229469349) (lf 6510256201) (lf 1523770) (lf 125906229469349))) (node (node (lf 14027202705) (lf 12550840499) (lf 68726792478821) (lf 14027202705)) (node (lf 1253401) (lf 139100905971885) (lf 3449251) (lf 1253401)) (node (lf 106113677910169) (lf 7315628109) (lf 3318163) (lf 106113677910169)) (node (lf 100066833784994) (lf 68725987057693) (lf 100066833784994) (lf 100066833784994))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xef22fdc2590645 0x5f403245fd869a 0x16942a1417d831a 0x17fe26a84dc831b) (w 0x1392300c4ff0a89 0x16642ba4603882a 0x1816001837309ea 0x181e18983170609)) (q (w 0xa4a2b1c5050ac5 0x9cc148460984e2 0x18362c885868c17 0x1846226860f8a8e) (w 0x13d600184f709e9 0x4ec02a81190a12 0x167c2864055827a 0x4f6001806109e6))) (q (q (w 0x153227bc59b0abd 0x15362ad85098b5a 0x168a309c3b30995 0x185e2ae86158b4a) (w 0x157230cc32509be 0x185c192461b8b4a 0x18660bb86188c3b 0x15f230fc2730525)) (q (w 0x18042d3457d8a06 0x188e27082930c43 0x6f4148462584e6 0x18a61d483d08c4f) (w 0x18ae0c1819700c9 0xa42316c1c30521 0x344153462f836e 0x18ce0c980648c63)))) (q (q (q (w 0xefa31ac40309bd 0x168231bc0b9075a 0xea41e446398b5a 0x1416282854a8c77) (w 0x152e20d840b06ed 0x154231ec47909cd 0xea41e545518b36 0x19060b7832a8c7f)) (q (w 0xa8a321c3ad0995 0x162a322c283017e 0x157419546478c2a 0x192e30b832a8c93) (w 0x13a2326c415077d 0x105c1df464f8846 0x194e22184ca8ca3 0x195615e816301f1))) (q (q (w 0x15ca32bc38d0949 0x1841b9850d0b3e 0xb340ef82148cb3 0xb342e4465b88ea) (w 0x197e17a84e88cbb 0x2622c2c59b0b09 0x2e40054661875a 0x116c26283bc8cc7)) (q (w 0xb3c2f34665869a 0x19a616685d48ccf 0x15722e6c1d70b99 0x126c273466b831a) (w 0x186e30d85828cdb 0x19be14180b70545 0xf0229cc5a50a71 0x198e26284430cc6))))) (q (q (q (q (w 0x19c624d82f909cd 0xdbc1b6838106b5 0xe061d583be86b7 0xa82339c2810541) (w 0x86c1704675839a 0x19e62d285828cef 0x164429e467b8b16 0x151a33ec5a90a7b)) (q (w 0xa1c15e467f8a02 0x574032468183ee 0xc3618680648d07 0xa52342c271055d) (w 0xd3422f468784e2 0x1a2e2c885a88d13 0x19f6119867d09b9 0x100c346c4d509bd))) (q (q (w 0x1a461d683c08d1f 0x186e195861b08a5 0xf32349c49309b9 0x13f4324469586be) (w 0x150e14c84fd8a86 0x852324c2ff0541 0xe1c272469783f6 0x169428e46998712)) (q (w 0x1a6e0e886488a3b 0xa9a34ec49b08b9 0x110422d469f83a2 0x14042a382988d43) (w 0x89c11f46a38b0e 0x85c0d28218847f 0x1a9e18a80648d4b 0x1aa621182fb09d1)))) (q (q (q (w 0x13a2355c39b0871 0x124c27146ad8602 0xbbe17784e88d5f 0xea41df46b18846) (w 0x31435ac4230d67 0x1ae611382e08d6f 0x19235dc1cb0421 0x9cc14b46bd8632)) (q (w 0x1b060ef82a48d7f 0xb6a281c5030a3d 0x15cc1b9451f84f2 0x19ee33d84b08ae7) (w 0x116a361c44308b9 0x12f426f46c5869a 0x1b2613086ba8d8f 0x137a2bdc59b0af5))) (q (q (w 0x17da365c4d50c96 0xa42366c5d5037a 0x12f4227860f8c1e 0x58409746cf8976) (w 0x166e2cd85a68da3 0x9cc14b862109b9 0x97c1cc84b08da7 0x13c42b883728dab)) (q (w 0x15c61af863a89e3 0x117236bc0c90781 0xeac1de46d9839e 0x18e631c85528db7) (w 0x117a36ec3af0791 0x117a36fc1e106aa 0x1b86220834d08de 0xef2371c3ab0785)))))) (q (q (q (q (q (w 0x167428a46e586a6 0x145600180b309de 0x4c2373c1e10429 0x1b8a374c08f07d6) (w 0x192c26e46e3881a 0x1372376c1770dd7 0x168c377c44d0976 0x185c19145838b06)) (q (w 0x12342d1c4d509ba 0x11bc23646f184b2 0xaf2379c44106be 0x60431946f581e2) (w 0xe2400f83568303 0x7e10a845d08be 0x1b62319c6df03c2 0x18ba36cc44108e2))) (q (q (w 0x12ec22646f784e6 0x161c37dc4e10df3 0x151c27f85010b4e 0x13dc28c44ff8a8a) (w 0x1bf61a8845e8a33 0x118237fc1f3055d 0x11c422e470186a6 0x1c1619c84528e07)) (q (w 0x1c1e22986790a5d 0x14c22bac57506e5 0xe2c23044f789ee 0x14c60f282a68717) (w 0x14ca27bc4f70411 0x143403045018a02 0x1c2624284dc8a1b 0x112a2c3c68b0b0d)))) (q (q (q (w 0x994032468b890a 0x38c26682b08e17 0x1c3e0fb86548e1b 0x1374388c6470961) (w 0x14ce33f85328e27 0xa4233fc1bd0d0d 0x1141b6468784e2 0x161e2c3844c8e2b)) (q (w 0x1c5e25e84c109c2 0x1c6615284c90781 0xfba38dc4170789 0x16942c1471d881a) (w 0x1c7e0de82088b07 0x1c8613f82e5054d 0xdca391c54d0649 0xffc26f45798af2))) (q (q (w 0x1114265472589aa 0x1ca61fc84e28e4f 0xa2b4c5990ad1 0x542395c59d09de) (w 0x52a396c059030a 0x89c0d5472f824e 0x1cce0f0845c8e63 0x137a39ac0d90795)) (q (w 0x12cc2a2c5450b36 0x15162a282928b37 0x137a01ec03d0dcd 0xe5c25846e78966) (w 0x1ce624684e28e6f 0xa4a39dc03f0101 0x3c4088473d8136 0x1d0618d80648e7f))))) (q (q (q (q (w 0x18ba3a1c26700c9 0x13fc148474584e2 0x8c06b44ff8e2e 0x1d1e074810a8e2f) (w 0xf2a3a4c47908c5 0x4dc214474b81d6 0x1d3e02c81468e9b 0x1492213c38d084d)) (q (w 0x2bc2a245258b3e 0x142c2ce85208ea3 0x6a4265452180c2 0x1d5602281128ea7) (w 0x724277859d0a45 0x130422644ef8006 0x1d6622181aa8eaf 0x154a3adc07b0d05))) (q (q (w 0xb6c2a085538b5a 0x1d7601b82108b5b 0xa3afc22d0479 0x6ec27a44f389e6) (w 0x1d423b0c27704ea 0xd7c38a47518806 0x5060a086e88e2b 0x196a34dc2810d35)) (q (w 0xeac38e465b808a 0x13ee27d80028dd3 0x182001c4f90005 0x142c03044f98a1e) (w 0x1b6288806c80c3 0xdca045c5130115 0x165426143738aee 0x133e2cb84ce8987)))) (q (q (q (w 0x1b2285c5910b1d 0x1604045406d8b22 0x143e2d285548117 0x14fa261c5a50985) (w 0x159429a45118aca 0x1862ce80608a27 0x15ca279c59f09e5 0x166428b45358b3e)) (q (w 0x149e2cc85268a2f 0xa296c5990a59 0x15fc1b940038afe 0x146e2ac851a86e7) (w 0x1b4a27dc55909f5 0x12440e4453f89aa 0x1cac27a85230aea 0x155613882b08a47))) (q (q (w 0x15d22acc4c90785 0x13741fb840509a2 0x12142e3456589c6 0xc36132830c8ae7) (w 0x15de1c683890785 0x15fe13a827709e9 0x1606146828b0015 0x1554149818d0a9d)) (q (w 0x11f432c458f84e2 0xe241ab4591849e 0x12c22cac45f08ba 0x944191459784b2) (w 0x16761ca86588b33 0x167e14081d10541 0xc8a2d2c4890e09 0x2a414946d384ba))))))) (q (q (q (q (q (q (w 0x33405d800a8e0b 0x94c02782328177 0x3360198208809f 0x1c7605080b10c09) (w 0xaf40b1808d01f1 0x1d8e0dc844c81f3 0x187a3b2c1b70a85 0xc44385476789fa)) (q (w 0x13c428343118662 0x8cc11880530442 0x1da6335829089e3 0x116a3b5c06304d9) (w 0x11323b6c34908de 0x17723b7c47b087a 0xc0c2dd47718626 0xc4617c83108ee7))) (q (q (w 0xaa23bac4870ae9 0x934191477783c6 0xaa413e82d28ef3 0xafc151477b854e) (w 0x5cc192477d84fa 0x9f415f82a08eff 0x6c60d8844c857f 0x172e12a825d0b95)) (q (w 0xc92129c2530411 0x6b4104478182ee 0xb40df82088f07 0x1e161d784ca805b) (w 0x1e1e220846f08b9 0xb6a0d8c43f0361 0x6bc279415782ae 0x9e406f82b08f13)))) (q (q (q (w 0x1bfe13c86fe8f17 0x1a323c6c15305b5 0x1e34192478f8c2a 0xecc14184ca8f1b) (w 0x135412e86ec8f23 0x1e56140800a8f27 0x97432047978506 0x3cc1d886948c83)) (q (w 0x123412a871281e7 0x146e28d85788d2b 0xb6416d84770242 0x11b2090c2db0112) (w 0x1884346479983fe 0x1e4e24287928f37 0x13743cec6210521 0x1e8624281bd0f3f))) (q (q (w 0x13743d1c647094d 0x18342d484dc8f4b 0x191e32384a88f4f 0xf02325c64b09c5) (w 0x1ea61a6845f098a 0x4f23d5c0cb0e41 0x18a206ec0e101ba 0xe9c30240e181e2)) (q (w 0xb0c15e413d874a 0x101c21943a584fa 0x18a60128358874f 0x13723d6c15b01ed) (w 0x123437547af8c2e 0x142c2b046eb84b2 0x1ece0b683248f63 0x13b23dac3550015))))) (q (q (q (q (w 0xefa22cc3c308b2 0x13dc19547b78992 0x1ee6220846c89ef 0x1c6414182810f69) (w 0x25c1f74719854a 0x1ef612e80cc8f77 0x1c3e14082c10e1d 0xcc2299c5330199)) (q (w 0x5dc19447bf84ce 0x1f0e1c684e88f83 0x189a3e2c4e70946 0x1224254462784e2) (w 0x1f2633582928f8f 0x1f2e0b980af0656 0x16723e6c397095d 0xd3c36b43998732))) (q (q (w 0x1f3e20683be8b3b 0x1dd23e8c3a90779 0x141c029477588f6 0x75c324405380c2) (w 0x117424c835680c3 0xefa283c44308be 0xa42324c2930136 0x1f4e2ae84bd031a)) (q (w 0x1d7a3eac3a90bf9 0x8523afc1d900b6 0xa4a3ebc01b0046 0x13723b0c2990ec2) (w 0x164432c87d989a2 0x11f43ec47db849e 0x114c36787a688fb 0x121422646cf837a)))) (q (q (q (w 0x1c4638884e28fb3 0xa4a3abc7570521 0x13e4279857f013a 0x105c21947dd8a1a) (w 0xa44053857e8fbf 0xfc41df47e18532 0x95438847e38136 0x96c0bc832a8fcb)) (q (w 0x162428286268fcf 0x1fae24284528fd3 0x12c42c985630645 0xdfc1f985748fdb) (w 0x137a1bfc4df09ba 0x1fc61f987ef89a6 0xf123f9c3f309c5 0x58c07b47f5818a))) (q (q (w 0xf3e1e483cf0762 0x1f8e14987e309bd 0x164612f848b0b21 0x1fde268848309b9) (w 0x1bca092c12507dd 0x105c1e147f983fe 0x1ff60de84528ff7 0x113a3ffc1b509e9)) (q (w 0xa4a400c2910982 0x15fc2798803813e 0x1922402c1b5038a 0x56c08746498972) (w 0x97c19548078226 0x1a5e16386969013 0x159e39585670685 0x13fa1fbc3f70fdd)))))) (q (q (q (q (q (w 0x12fc22544ff8386 0x134423f84dc8e57 0x1fbe17e863088ff 0x202e1d9808f07dd) (w 0xe2a339c1d50ce5 0x12641bb438b871e 0x20360e7800a871f 0x1dc10a480f83c2)) (q (w 0x6c08848118426 0x7f415e401b821a 0x88c27c4813850e 0x10c10c42238aea) (w 0x205e17e82a8902b 0x20661df80bf0015 0x206e2d3858508a1 0x86233ac2810ce9))) (q (q (w 0x13141e1481d83c2 0x86240fc6df019e 0x7410b482183b2 0xe1c1ac401d8426) (w 0x138a1acc3c1077e 0x103c1bb438787e2 0xd5440f88238842 0x7340ee800a903f)) (q (w 0x209426482a4904b 0x70c14b4827875a 0x20ae17f84e69053 0xaf2416c02506ad) (w 0xcf4302416382c6 0x11fc1bf4337866e 0x20c611c84a4905f 0xde13380370431)))) (q (q (q (w 0x852103c513040d 0x1ee2023c811008e 0x11d422d47b988e2 0xf623a803c9067) (w 0x173a3aec1d90eb9 0x33c00548358386 0x20561338814906f 0x2a41cc1fb0f71)) (q (w 0x3842f7483b8512 0xf641ef85b70be2 0xea42f840e187ca 0x1214367483d8bde) (w 0xfc07e81108d9f 0x11e4271483f80c6 0x210e39186849083 0xa4c14880ab0f11))) (q (q (w 0x211e1a683c0908b 0xa9207ec80701f9 0x81a0eec0c703ba 0x18c34142078056) (w 0x1db6220876c9093 0x18ca3aec2630eb9 0x24387403d807a 0x1c3e003875e8c67)) (q (w 0x1f6a283c0070a0d 0xea4326475f84be 0x1f6e20684e48c9b 0x1cc2425c12b07dd) (w 0x1cc614584450396 0x10ba426c1410871 0x11941e4484f873e 0x14840bd48518992))))) (q (q (q (q (w 0x6ec0d784f482f7 0x214e1fe84e28a43 0xec43a544918922 0x10dc03c86a68e97) (w 0x215e0e8800a90ab 0x135435f862109c1 0x21660ea82a68d7f 0x1ae242dc3550ab1)) (q (w 0x1ae6175812b0b02 0xa8a42ec0ab0afd 0x1b1c149485f84fe 0x1372363c18d0c2a) (w 0x1f0c27348618966 0xc8c33586268f87 0x28c0b7854290c7 0x121438380cc8a87))) (q (q (w 0x17842f485e50b86 0xa642e945b38b66 0x174e0c686790fd6 0x1ef42e886cf0bd5) (w 0x16d2297c5d30a5e 0x14be29785b10d9e 0x16fc2e386a30fd5 0x10841bb452f8a5e)) (q (w 0x16d624e83768b63 0xdda2dfc1d10fdd 0x108c27685c7893e 0x174600386b905d6) (w 0x1c35c805d06ed 0x1786138870c8ba7 0x5322f4c5b102a1 0x1c35c82eb0b62)))) (q (q (q (w 0x74c24e87008b63 0x74c2da82428bd7 0x17dc24285f88d47 0x1c1e0d6844c8e03) (w 0x179a398c1f90e61 0x17542fb85dd10c6 0x7f411e8249061a 0x1ae411386a3034a)) (q (w 0xa2c2df82eb000e 0x1ef639885d30b92 0x16ca431c5d10bf1 0xe4419983470a5e) (w 0x26c062814106ee 0x58422281ab035a 0x160c2ae41418bd2 0x504431452f8da6))) (q (q (w 0x16c40b0806500fe 0x92418682370eb6 0xbac00386b90d46 0x1cc42e985d10b7e) (w 0x89c22287bd0356 0xc3c2f341418516 0x90423c85f70a5e 0x11143de81ab035a)) (q (w 0x1cc42e4828b0282 0x1ae411385d30d46 0x17442fc82eb000e 0x1ae421283768283) (w 0x17e417584eb000e 0x8dc2e385f8846f 0x19fa11bc0070d72 0x14142f185d90e3a)))))))) (q (q (q (q (q (q (q (w 0x134422685890a5e 0x90624284bb09a6 0xaba186c28b0e4d 0x1574284861510c2) (w 0x9240f783230ab6 0x1962275c23d0356 0x134c200855502aa 0x138c23e8861049e)) (q (w 0x169c191832509ba 0x150430085090abe 0x19c27581ad0522 0x89c14585730d7a) (w 0x17041388731088a 0x1a8c11b85c50b86 0x1c35c82270ba6 0x1cc418b814105d6))) (q (q (w 0x9043d0452f861e 0x17bc3678271067e 0x1bba120c5f70bba 0x151c300860d0b4e) (w 0xc5c120852e8ae7 0x1a8c0a08237061e 0x89c00386b90ba6 0x1b4a120c19d05d6)) (q (w 0x162630085838abe 0x9c427545b18522 0x90c2f285db08f2 0x14bc12081ad037a) (w 0x89c2e986a30516 0x8dc17580070d72 0x90618b830f088a 0xab2136c26d0479)))) (q (q (q (w 0xdda15ac2b50972 0x21340a884eb871a 0x16ce1f085b68a5f 0x17cc21381510186) (w 0xb8429785ef09b6 0x9b43b5807b00fe 0xa2c0e8823d0486 0x1c35c82270ba6)) (q (w 0xc3c398814105d6 0x19ac3044141846e 0x9040a085d4846f 0x9061cb84a68283) (w 0x128a136c3970cf5 0x8c2145c1cf0396 0x1c62213c251036e 0x214159452f8196))) (q (q (w 0x9f416182a28b7f 0x17160db82988b83 0xa922e8c0e90579 0x12ba2e9c27d0586) (w 0xfa430245d98f62 0x6b427b45db8916 0x17961d6800a8bc7 0x17022f4c1d503d2)) (q (w 0x217414c45c18186 0x1a8e24684dc8cf7 0x1016245840509c5 0x214a35cc48b09c5) (w 0xfa42c846cf8916 0x1c7626f82db0646 0xe0018529038d 0x193a0e3c1791011))))) (q (q (q (q (w 0xbb427345298606 0x170618085c08c9f 0xca23b5c2e309cd 0x107c1bb45d98bb2) (w 0x17e2404c40d0f7b 0x21362f785bb0846 0x17da429c34d0789 0x21762f885ed0de6)) (q (w 0x218e25984b90f41 0x1da625c87690655 0x12e405187c90c81 0xd2c1cd836a8f93) (w 0x106420483768697 0x1d8a432c4e906d7 0xd4435047638912 0x1b74079800b071e))) (q (q (w 0x21741af846f03fa 0x219e2fb85f10bda 0x21a6010838b06ad 0x85a3b1c4b50ec5) (w 0x11a435c07900fe 0x11e220880f007a 0xef41df86990c51 0x28c35a85ba8c53)) (q (w 0x941df46b58136 0xd2c00543bd877a 0x1b74236844506ee 0x7ec23980f306be) (w 0x28c32885ba8697 0x6f43ec46518136 0x5441f581348fb3 0x142c120486d828e)))) (q (q (q (w 0x21c6308829090df 0x12ba439c50b0959 0x1f8a43ac5470a16 0x12cc25c818d0c2a) (w 0x21de09483ee8fc7 0x18f243cc3f10789 0xc0c336463d85f2 0x21f612c87c090f7)) (q (w 0x21da43fc32d09d1 0x10441bb4877875e 0x220e25987089103 0xe3c1d5840d0bf9) (w 0x221623784410d8a 0x1da2443c3ab06ed 0x1da2444c17704ba 0x1b140d6849b0b96))) (q (q (w 0x179c23784410dc2 0x172c36688888b97 0xa3c2f385f302ee 0x222620683768b97) (w 0x222e1d488090bf9 0x17b22e5c5cb0b91 0x223e2f9888d87ca 0x11e43cf45cb8b96)) (q (w 0x110437086c5035a 0x224625984b908de 0x17da2a2c09b0a89 0x12cc25c88910f42) (w 0x11e40d684609127 0x20ee143883a912b 0x17cc2fc88931119 0xa1426545cb8b96)))))) (q (q (q (q (q (w 0x148423e8574912f 0xff41f9875e9133 0x172c2e4489b89be 0x220621288808b97) (w 0xf842f7489d8b76 0x172c450c5f3113f 0x18bc2d685de8b97 0x1ba42e7811505be)) (q (w 0x180c274838f0936 0x16b625984b9082a 0x17c41af8867079d 0x17bc1eb83e30bda) (w 0x172407f84470b5a 0x11e430845ad8b96 0x12d425c86030522 0x1c7c08083208c23))) (q (q (w 0x157c2a3850104ba 0x2a425c82950c02 0x17dc36686110bde 0x17242e5828f0b5a) (w 0x20f432840a98bce 0x157436941018bde 0x20f42c486488b5b 0x224420b85ed07ba)) (q (w 0x218c3e485f70b76 0x17e42e485cb0bde 0x1c12054c5e70152 0x179c05484b90b12) (w 0x10543ea40a98b92 0x2340a180d48b97 0xf2c1de84e90866 0x50e1d484150c9a)))) (q (q (q (w 0x22222b9c5730521 0x17e2308c4e90f86 0xf6c2f8464d9126 0x173a433c5f30f93) (w 0x12d43b1844d0c7a 0x1d8e2a3860d0c7b 0x1ad42fb86cd052a 0x193414784b91116)) (q (w 0xe3a14ac5ef0152 0x1ad627484e7081a 0x22261a9849d08c5 0x17cc43382951119) (w 0x1f6214ac5f307c2 0x126427247d9896a 0xdda451c41f1127 0x106444948a586a6))) (q (q (w 0x229e04b812e9127 0xf3a3b8c4cd0ee1 0x104c35543cf86be 0x22a620983768d57) (w 0x18ae3158433074e 0xf3c2f648ab8bde 0x13342f883cf87c6 0x22ac07f83130bba)) (q (w 0x2a62e480a9052a 0x1b7c407883b0c85 0xa5623984410dc2 0x53c0ad806f0335) (w 0x9643b4406f8296 0x20ec265414f8386 0x11c422086df0c87 0x219c2b8888c9157))))) (q (q (q (q (w 0x20242fc48678be6 0x22ae1d488aa915b 0x229a3b8c7710be1 0xddc17186e902c2) (w 0x110445186b50996 0x173a354c6a90752 0x123422e86b583b6 0x7441d48a788f2)) (q (w 0xf842f9401d83f6 0x219e43388a0915f 0x213e3a08415109d 0x17b205ec0bd106d) (w 0x219c427883787ba 0xf8c2f6484f8be2 0x213c1eb85ee9143 0x22842f7484f8be2))) (q (q (w 0xa3c42781430696 0x213e43380a901fe 0x1c6c1a3c34706ed 0x28c32885bb0756) (w 0x220c2fb46518136 0x18042d382951163 0x219c25c86510526 0x1fec2dd42958152)) (q (w 0x112c04d80a30666 0x169c28285850526 0x131438088830b56 0x219c25a84b908da) (w 0x2a43dc85f70bf2 0xe4411a81aa8ca3 0x54401483930016 0x17410787a502fa)))) (q (q (q (w 0xeac1d683770caa 0x105c1e18559098a 0x6b42e783330b76 0x18b4225809b0146) (w 0x14142c282930522 0x1c0444185ab0b4e 0x12d425984b90ca2 0x1ee42fb886701fe)) (q (w 0x7ec2fc829506c2 0x22ac458420f8152 0x40414986010b4e 0xed443380a90972) (w 0x4062fc820f078e 0x2282107c3d70be1 0x2a4433820f0696 0x40642781010bde))) (q (q (w 0x2c04ac0950995 0x20f42f883cb0dbe 0xd7c0238009076a 0x17c41da883d0792) (w 0x6b41248212808f 0x141428586870952 0x1c0444185ab0b52 0x11a423280470bee)) (q (w 0x50c1e485f908d6 0x177426685f1107a 0x3fc16888670152 0x11e1da8101051e) (w 0x13342f880ff079d 0x2a608085ef0bba 0x18ac4334047808e 0x2a023c0a9008e))))))) (q (q (q (q (q (q (w 0x2a637980f303fa 0xefc079c0c50b75 0x2a2080c3f107fe 0x2a6220846f0dfa) (w 0x43c3ad80230421 0xf200dc0390036 0x1d6c085403d88e2 0x7ec15e801d0fae)) (q (w 0x1f3200ec039058e 0x191c26e421384ba 0xb460208064852b 0x21d201ac0350225) (w 0x1e221a5c25d072e 0xa4c14880150142 0x7f423643cf8972 0x10c41d983690016))) (q (q (w 0xddc41d840b0996 0x6b422f83510692 0x62422085890522 0x12e43a885bb0be6) (w 0x10c602385b70966 0x16c2181c3030b9d 0xa3c36684698972 0x12e41a582908b63)) (q (w 0x20ec44384ca8c57 0x18b6220835506a6 0x12741bb84070db5 0x6dc2e7864788c2) (w 0x1104234862d035a 0x126c23046518be6 0x18ac31781ad0b9e 0x22142f6862d0696)))) (q (q (q (w 0x1c4a32ac4410972 0x9741cb862b112a 0x17e444885ed0c5a 0x18ae22084b30caa) (w 0x17bc316c3d30be1 0x1944315c62b0cab 0xe4c25646518b92 0x1024272843508f2)) (q (w 0x224c2a3850b06ee 0x2bc3b98864886b 0x10d437b861f0b9e 0x97418b85df0302) (w 0x18ac2f980470b6e 0x10c62378430886b 0x17b236dc3170bbd 0x17e4218877387aa))) (q (q (w 0x18ac32885ef086a 0x17242d885f10b92 0xd5432144318bce 0x40221ac5ef107a) (w 0xf1c1fc85ef107a 0xf04064883a8203 0x17bc41e84350996 0x6b40544435878e)) (q (w 0xf3c1a584690bda 0xf1c2678441086a 0x16c402385b70556 0xddc20c84328153) (w 0x17cc1e583af0302 0x11c2db80f10152 0xd2e41e83ca8153 0x137c2d58505079e))))) (q (q (q (q (w 0x16dc07884b30202 0xf1c15584cf008e 0x10d61ce8436879f 0xebc3a0818106ee) (w 0x17e41e785f30796 0x3c42e485e70152 0x2a602385b70862 0x129a1e7c4230fe9)) (q (w 0x12d422685850b1a 0x98c35d800a8863 0x122421844698eba 0xd841cb87b90bee) (w 0x4c02944318bda 0x6c41d401386fa 0x133e16382bd0037 0xd3c1dc87270015))) (q (q (w 0xf4c2f742bb8576 0xdc408982bb0773 0x11410b886b00f6 0x3a42f882c708e6) (w 0x16dc0fd84cf0e82 0x1a641e742bb808e 0x18a41d583770c0e 0x17ba1e7c6111012)) (q (w 0x1ee41e7858d87be 0xfc23485ed06c2 0x133c07487410576 0x11c2db82c7051e) (w 0x10c42e742bb83f6 0x1d0400e875d08e6 0x7ec16382bd1076 0x11c40e185f6803b)))) (q (q (q (w 0xfc23488110b9e 0x7ec16380e90e82 0x20d42fb45b1835a 0x20ec3a0803d0eba) (w 0xb1c2d882bd098e 0x206c26e403d83f6 0xdc424685f70666 0x11cc34b886b101e)) (q (w 0x11a42e784b50966 0x10c416381fb007e 0x1d0401f84690b9e 0x7415d80e90bf2) (w 0x16dc01e81fb058e 0x7ec267401d808e 0x107420a80d68577 0xaf623984330fae))) (q (q (w 0x17dc1e785a50bdd 0xaf42f683610f72 0x26c14b85470c1a 0xf414784b90226) (w 0x3a423485cf0326 0xaec3a0803f03f6 0x17cc02385b7058e 0x26c08942bd803a)) (q (w 0x13742d58505052e 0x64c23485cf091a 0xaec0748741007e 0x742f982bd0bf2) (w 0x12cc25c81fb007a 0x7602385b7058e 0x88a01ec0f10575 0x46408e811709ea)))))) (q (q (q (q (q (w 0x12cc25c82db05b2 0x16dc01e801c8447 0x64c2f9401d808e 0x30405a800a807b) (w 0xaee0c2810b0327 0x1ef200ec01d0151 0xdda054c4e50fb6 0x157c19142bd8f86)) (q (w 0xf3e25c82910c02 0x157c2d387b31135 0x12e414883cf0c02 0x1fa43ec43cf8966) (w 0x133e12783228863 0x44c077803f00c9 0xe3c3c345b1821a 0x1bcc0d481a50f0a))) (q (q (w 0x117a0d4c4410ff2 0x2024324462b8692 0x5cc195855d031a 0x16dc1d486b70b76) (w 0x13342f885e7008e 0xf7c2f7801d0bba 0x1a72321c5e704ba 0xf7c2f641db83b6)) (q (w 0xebc1e4835f0c93 0xc92328c49f06ee 0x2bc14986010abe 0x4a34bc4b902e6) (w 0x157c1198451099e 0x151c300853d0c1a 0xa440b6817902e6 0x70c244814f04b2)))) (q (q (q (w 0xf02009c4b50972 0xccc19c85ef107a 0x12b20a7c4b50896 0x158422e850b08f2) (w 0x9643b4832b035a 0x172423881db0b9e 0x17b40b98643072e 0x16dc35b888b0b76)) (q (w 0x179c26685f1008e 0x112e00e85dd0882 0x179c43d86970b75 0xddc43b800a88a3) (w 0x1c54440869906a2 0x1bcc0d4846f03f2 0xf2c0af831c896b 0xebc20883ef1096))) (q (q (w 0x1ccc212835682bf 0x57c1c784e50d42 0x17b432185c908e2 0x9643e585bb096a) (w 0x112c2f784510b9e 0x11c2db84b90882 0x742ee84cd0be2 0x15c4314415f8bce)) (q (w 0x1392212c3a91012 0x17bc3288697113a 0x17dc00985cf084a 0x13342f885e702be) (w 0xab2009c01d0bba 0x1b4c06c81c9033e 0x8bc2da83af0796 0x542d08509088e))))) (q (q (q (q (w 0xf3c25c85050526 0x1ecc0e3850d0a4a 0x137c2d58563099e 0x16dc26685f10202) (w 0x742ee84b3008e 0x57e2f380130bf2 0x1722156c5fb0b9d 0x1e1c23885ed0426)) (q (w 0x142c156815f08ba 0x137c2d585a90ac6 0x16dc25984410202 0x6b426685f1008e) (w 0x17e400e85dd079e 0x17ba0afc5e70026 0x53c05085ed0ae2 0xa4c286809b09e6))) (q (q (w 0x16140e384cf0f66 0x16ac2d385630a0a 0x1c0444181c5036a 0x17c425c815f0bee) (w 0x742ee83cf099a 0x4e2f380130bf2 0x760c0836b0865 0xe9c2dd87510bdd)) (q (w 0x10cc1c183770816 0x12cc25c8181086e 0x4c2f9801d0bf2 0x192009c0470b6e) (w 0x88a0a7c19102fe 0x19342e4415f866a 0x4c2f7831f0cce 0x1a520c0c0470b6e)))) (q (q (q (w 0x17ac1bb42138966 0xab60f384608447 0x1e74346433586aa 0x21c16d43cf8972) (w 0xa4c1ae856d09e6 0x15bc2a9850506ce 0x1f8c2d085ab0376 0xe5c2ef868d079e)) (q (w 0x2c2f6819d061a 0x3ac199834d06aa 0x44c08683c10056 0xea41e384b30972) (w 0x151402385b70202 0x16dc08084b30972 0x161c26e4101808e 0x1b2408383ca833b))) (q (q (w 0x20a400585cf03f2 0x16c404d80c90172 0x172426e85ab0a0a 0x17dc25984b910c6) (w 0x4c02385b70752 0xf3e1898012820f 0x6a42f688090b19 0x4c18f866710fe)) (q (w 0x13342f8801d0be6 0x112e02385b70bba 0x14624780510465 0x17c400986a90bdd) (w 0x1922228c5dd099a 0x4c088831505a2 0x11c2db801d0be6 0x123e1e784510896))))))))) (q (q (q (q (q (q (q (q (w 0x742f981a90c91 0x16dc2ee84cd0be2 0x2a0d4c451008e 0x1a9410c84518046) (w 0x44c0d484710e86 0x3ac077844b0026 0x17c402385b7091e 0x112e1e785dd099a)) (q (w 0x3bc032803f0351 0x177426685f1091e 0x112c02385b7079e 0x1b3425c860e8353) (w 0x6a418f86670b92 0xa3c02385b7029e 0x1b342fb863d0026 0x6a418f86670b92))) (q (q (w 0x4c02385b7029e 0x10942f7444b851e 0x10432444258be2 0x10602385b70222) (w 0x12e436687630521 0x53c0d485f7051e 0x123e00980470b6e 0x8c01b84730c91)) (q (w 0x16c419882fb01ae 0x3ac24785c90e86 0x17cc18a86a70082 0x10941da85f1003a) (w 0xf3c2ee84cd0896 0x11c2db814f0352 0x60400ec28f0026 0x6061f8859a8083)))) (q (q (q (w 0x11742d4847910dd 0x1e142f988510dce 0x173c0d68223074e 0xfc40c0862f0522) (w 0xf041df83550016 0x11041e580eb0212 0xc7c33385c90972 0x133441e85ef0be2)) (q (w 0x11c2db82c50bba 0x17e400980410bda 0x10c42fb4041803a 0x742fc80410303) (w 0x177418f86670b92 0x4c02385b7058a 0xd7c1a4836c8083 0x10d42f941a988de))) (q (q (w 0x1b741bb422387be 0x6a61af82d10352 0xf2c1d7822306ed 0x6a42f686a70082) (w 0x177426685f1062a 0x11c2db8013058a 0x173c02c886c8447 0xe5c3a882130b76)) (q (w 0x199c2e484b30972 0x11c2db8013063e 0x7c419d815e8427 0x154c2be82b5076e) (w 0x187c2a085490a12 0x199c2e484b7015e 0x16dc16285dd063e 0x21b20afc013008e))))) (q (q (q (q (w 0x57c21b85bb00e6 0x84c2f9843307e2 0x88c06c80eb0212 0x742fc81a90bda) (w 0xb142ee84cd0be2 0xc5402080470b6e 0x19c18785df065a 0x17e40c080130d4e)) (q (w 0xc7c33385c9003a 0x11c2db82c50bba 0x1dc400940418026 0x17cc08085c88213) (w 0x11c2db8855007e 0x424020801d0bf2 0x17220afc0130d4e 0x204080823b0db2))) (q (q (w 0x742fc85f30742 0x4c19886a70212 0x40622085eb0082 0x40421983bb0c8d) (w 0x314005830b03a6 0x44408980eb0192 0x110400e828f02be 0x42418a81a9061e)) (q (w 0x4c19880470b6e 0xf7c2f941018082 0x17b4020811110aa 0x42400983150352) (w 0x19220afc0470b6e 0x42400983150352 0x188a0c0c0470b6e 0x94232846308f2)))) (q (q (q (w 0x35c18586dd03ce 0xe7404d81450852 0x215421b83f10226 0x3ac0c085f30866) (w 0xcc408085ef02be 0x16dc14784b30972 0x1a9c0848041008e 0x742fc8013061e)) (q (w 0x123404d853e8203 0x173c2e48113036e 0x404385874300ee 0xc5402080470b6e) (w 0x4c18785df0d4e 0x205203bc01d0bf2 0x26c14b8473035a 0xf7c2d885050bda))) (q (q (w 0x13742f785c90b56 0x12cc25c810710c6 0x11c2db81090082 0x1a9c03b85f7090a) (w 0x40600e85f90026 0x119406b87d70b91 0xe9c20586cd08d6 0x26c1bb86bf0dba)) (q (w 0x10dc1f88113073a 0x17cc3a5843310aa 0xc3c35385df0202 0x16dc009828f090a) (w 0x10400e85f9008e 0x53c03b85f70212 0x4e02385b70026 0x1a3200ec3550dad)))))) (q (q (q (q (q (w 0x9422f404187f2 0x2fc069800a808f 0xa8c22882a080ef 0x55c09040d78cea) (w 0x41e12887648203 0x42605b80c70015 0x1484090c67b0521 0x59c0b884f8828b)) (q (w 0x216042851482af 0xcaa0afc55305b5 0x1d3c032418184a2 0x98c03241a9824e) (w 0x88e0e582110427 0xa211dc25b09f1 0x6f4305425b869e 0xad61bd856684c7))) (q (q (w 0x43c08680750d05 0x200a19dc0f1021b 0x4220a2c14504ee 0xb0c078833b1026) (w 0x12f425d88708677 0x1096064800a879f 0x10a605b80e9021d 0xa940ee81cd0015)) (q (w 0x17941ac44318196 0x32c15281cd03be 0x10c20e6c0450072 0x9f416381cd0852) (w 0xd661a0844e839b 0x7fa035c06b02f5 0x18220ffc46d034a 0x7a40054431815e)))) (q (q (q (w 0x6fc1ac443583aa 0xd6c013836c837f 0x8de11b832486b3 0x74411f444b815e) (w 0x113e0f88084847f 0x1dda228c28d0c25 0x584098446b818e 0x118e1a884628263)) (q (w 0x132a098c13105c1 0x6cc148428d851a 0x9b42d2448f8afe 0x9b60e1848904b2) (w 0xaa415182831049 0x7d225ac6750212 0xe5c2cb44b7833e 0x201409044b98912))) (q (q (w 0x1f3a090c50d09f2 0x2dc15244bb8756 0x59c09044cf8506 0xcac0a2823a89e7) (w 0x198a11dc5630a0a 0x17a41e045258192 0xaa22a2c34d0dc2 0x205a2c3c0c703d2)) (q (w 0x15fc148458d8186 0x9f416080608b2f 0x3e007805280c3 0xa822cdc1410175) (w 0x16ea2d2c2e503ca 0x177a2cdc5cf0b36 0x75436145e984f2 0x184e41285c88c1f))))) (q (q (q (q (w 0xa8a311c3f509bd 0xbfc34d863d8212 0x12143d387ea8c87 0x78c42b46478672) (w 0x194607781108c9b 0x4ca33ac72b076d 0x185c31a413387d6 0x49c2a5814a87d7)) (q (w 0x68e0d181f48cf7 0x13ca34ac22f0945 0xc8c192825f049e 0x1c12279c5630a0a) (w 0x16c005469784e2 0xcaa352c1510d3b 0x9dc149417182e2 0x190a050c0a10d53))) (q (q (w 0x1ade2e785d50586 0x76a35dc4bf076d 0x4c34241db8882 0x155600985548d7f) (w 0x7722f5c4430bd5 0xb9411f41dd859a 0x10a61618428847f 0x12d22c7c0130b1d)) (q (w 0xbac33d44b5859a 0x6a617581a88cf7 0x210a007c069001d 0x9fc2d246c38026) (w 0x1b2623987148b4b 0x17520edc47103b5 0x17522e0c5bb0b82 0x19d2366c5b7096a)))) (q (q (q (w 0x1a9219fc33f090e 0x12f415846758326 0x1ae03584b08d4b 0x1c82023c0470b29) (w 0x12c62e7859b03ae 0x166e06381e90549 0x1a1a01ac0c90069 0xdda36bc5fb0cd6)) (q (w 0xf14064800b0bd6 0x2a373c3ab114a 0x14943d44027804e 0x14961a684750d12) (w 0x22a2212c0b90849 0xa0405d4705880e 0x206205dc2a90542 0x33c0a84715877a))) (q (q (w 0x5bc0518236819f 0x1cae051858e846f 0x1f84290809d0ec1 0x18c617386308e67) (w 0x35a21dc43b0e0d 0x120c2bc40d78c8a 0x19ec34e4483892e 0x15e60a082eb02a2)) (q (w 0x150a318c27f0c61 0x2092322c2590386 0x344318814b024e 0x9f416080d68297) (w 0x15e605e857881af 0x1c52335c66b0301 0x2a33dc4c5088a 0x118e307843508c6))))))) (q (q (q (q (q (q (w 0x183e26287050bf9 0x17c234ec1d705a5 0x69407c470581c6 0x10d401182d50016) (w 0xeac1c784611066 0x17f41e284c9075a 0xd3420a85cb0c1e 0x6960e186d681f3)) (q (w 0x13d216ac0af0531 0x70414c448f891e 0x188a2e5c48f0162 0x100435c460f89a6) (w 0x100424b84e28c47 0x125e2da85ce8803 0x16d62de841b0be9 0xa8a2dec2ff0cd9))) (q (q (w 0x17ca2fac2a70d3a 0x1264350466d90ca 0x127c27246998d32 0x29409d469d8832) (w 0x152c21940a582de 0x4ee45785bb02fa 0x6aa0bec61d09b9 0x1a5c2ee454b8456)) (q (w 0x57418e461d8baa 0x9c413985d6863b 0x1a5e18e84328baf 0x13a21f5c3eb0649) (w 0x10241d783ef05be 0x36c28d812285bf 0xac4052862301be 0x1354284851d0c2a)))) (q (q (q (w 0x12f425984d109a6 0xc941f5855b0aba 0x5bc2ee85f90806 0x48e12c84fc814b) (w 0xbb417485cf0c3a 0x1a5a15ec2df057a 0x5bc18f82bd06d6 0x296107813b014a)) (q (w 0x83e3ad8075042d 0x17e41f584d50db5 0x10641bb42bd82de 0xd7c1cf86dd085e) (w 0xf5c2f685f10e82 0x4ec05282bd07c6 0x146419240a5915e 0xaf6242864a8277))) (q (q (w 0x185415884bd0e11 0xb7e2ad855d0a12 0x1bea1b5c61709c5 0x1ffa1f1c6790c2a) (w 0xd2c2f843eb838a 0x15521a5c0d901c6 0x13f619284b38a9a 0x209411881270ced)) (q (w 0xb9c13f8631035a 0x146427e85d48a33 0x1234195855d0a72 0x17742fc834b04b2) (w 0x2942e485ef0b9e 0x1c3441e83be8a33 0x156c2ea850901a2 0xd2c20b832509fa))))) (q (q (q (q (w 0x17bc2ee85f304f2 0x146628c85df014a 0x17ea0a5c2e70295 0x7043ee44b38966) (w 0x12cc2ea451b8d0e 0x5942f784170296 0x17cc2e780a50696 0x52e2ee85c90a32)) (q (w 0x52c28cc6f10bbd 0x146a0a5c5f90b9e 0xdaa28dc6870366 0x1bc249832507e2) (w 0x77c09386610bee 0xb9c13f8631104a 0x1be06885c9063e 0x13d4018804d00d9))) (q (q (w 0x15d432c80db0bda 0x1e2c15887d50732 0x21841f883fd07e6 0x17bc246825909c6) (w 0x2942ae86150ac2 0xb6410e821f0442 0x1c342f884d50aa6 0x5dc192855b0a12)) (q (w 0x1a4c2fb403184f2 0xc942ae86150062 0x3fc03785df09aa 0x2942f781770856) (w 0x18141fe864a8063 0x13ec1bf84d30906 0x6cc0e0809d09ea 0x185434386090fee)))) (q (q (q (w 0x5dc3e0855d031a 0x15740c6851a809b 0x1c8c158832501be 0x9c402682570496) (w 0x17e401885d50026 0x52c0bb85cf0bba 0x13626a86a28063 0x1b6300855f10f9)) (q (w 0x123a037c19f09dd 0x1a5a06dc293013a 0x136c426831f0d62 0x37e05285ef026e) (w 0x4dc26d884d0d59 0x1f54446414b814a 0x12cc38280a50bde 0x4dc05284db109a))) (q (q (w 0x37c03685f2833f 0x95e0e18686843f 0x87c12b819f0bed 0x17cc2ee814b0baa) (w 0xc601885cf01be 0x146206fc5630bf5 0x52e2e785f9062e 0xdfa06dc57f01b5)) (q (w 0xc20cfc57509a6 0xd8441c414b8296 0x35a07cc8ab01f2 0x1cdc2f6421f8602) (w 0x1d9c04d83c5069a 0x142c0bb82590846 0x87c2ea887d0ac2 0x95e2f980a50bde)))))) (q (q (q (q (q (w 0xf942f684750cc9 0xc5c2ef825708f2 0xc7c07f80f90be6 0x3e605285ef0846) (w 0x12ac1bc833d00a5 0xe9c1bb405388a6 0x5d402985ed0d56 0x874190816502d6)) (q (w 0x157c12c82330462 0x180429e860d0a16 0x11e42ef860b0a8e 0x17bc09b8603062e) (w 0x182a029c1c3014a 0x70c18b85df00da 0x3e42fb80530be6 0x2942f7821f0baa))) (q (q (w 0xc42e485cf0296 0x14e3d884b88063 0x185443086a509b9 0xc942ad855d0a12) (w 0x3e6052834b00db 0x17e4246816f0bba 0x52e01885cf0b76 0x17bc20a831f0d2d)) (q (w 0x1cac2ea4175814a 0x1054274817505d2 0x2942f785dd0696 0x17bc445888e82eb) (w 0x15c42f6421f814a 0x17bc10f85f70972 0x21f42b0850b014a 0x17cc3e481750be6)))) (q (q (q (w 0x222c2f6417582ea 0x5d42dd421f87ca 0x52e0a580310b9e 0x10cc07a807d0331) (w 0xffc2f9842f0796 0x157430a84e307e2 0x3fc12c848d0656 0x16ec0b785cf063e)) (q (w 0x17e405285ef0752 0x1a34310861e81eb 0xea433d84ca82eb 0x9f405285ef1012) (w 0x666018814b01ea 0x17cc322821f0bed 0x3fc0cc85d50286 0x2942f785bb0b9e))) (q (q (w 0x3d6018814b01ea 0x50e06b83170611 0x63430a80db0ac9 0xcac2a1855d0382) (w 0x50c2ea8259091a 0x17bc2e4814b063e 0x16ec0b785cf014a 0x1c5206dc5f90062)) (q (w 0xf6c2f94143882a 0x18cc03b88270286 0x17bc2f880ff0582 0x181c3084143814a) (w 0x36c05285ef0286 0x52c01885c901ea 0x1fbc38787968063 0x8bc2dd84b105fa))))) (q (q (q (q (w 0x185c3bf40db83ae 0x207a0a1c72501eb 0x1fbc05d8797041a 0x17bc2dd80db05fa) (w 0x229c03640bb83ae 0x2941a584710882 0x52e05280bb02de 0x36c2ef82490b45)) (q (w 0x3e20ccc22f0962 0x52c380819902de 0x17e42ee80a50bde 0x52e452846081f3) (w 0x8dc0b287df0b75 0x2942f7834b09fa 0x5dc39a84fc8333 0x3e42ea81990be6))) (q (q (w 0x17bc2e480310752 0x15e207cc5dd014a 0x168a0ccc4170282 0x177c124820d8e02) (w 0x8bc25880db0176 0x17c205dc5ef0bf2 0x11d43a440db906e 0xb7c2fb806d069a)) (q (w 0x2ec0b780db064a 0x17742f880e3099a 0x2942f785f903ae 0x156c38e84dc8177) (w 0x142426a850f0c2a 0x6642f085df0a9e 0x5ac0bb85bb0be6 0xc427e816502de)))) (q (q (q (w 0x9c407180a50bde 0x17c405d85d50bf2 0x17742e4803101f2 0xbfc11b85d48177) (w 0x17bc30885290b76 0xc405d85dd014a 0xac09d81028177 0x1a040b180d90446)) (q (w 0x2fc0b7800b03ee 0xa942dd809b01a6 0x9f416081d705fa 0x35e05285ef01ae) (w 0x21c1f480a70a45 0x1a3426e81a108ee 0xb6416d861f0c16 0x15742a9818d0c2a))) (q (q (w 0x9cc26a83250ab6 0x35c2ea822f0db6 0xc42e480bb0bf2 0x16ec3ef85f281af) (w 0x35c0b2816f02ee 0xefa06bc0a50bde 0xeac37486d1011e 0x14a420a869d06ee)) (q (w 0x187a047c61105da 0x17cc3c0855d031a 0xbb405185df011e 0x14a430885d50b76) (w 0xc405d80d700c2 0xc605285ef0b92 0x4d2030c24b0645 0x1b82047c3ad0756)))))))) (q (q (q (q (q (q (q (w 0x1e4c2ef40bb886a 0x3e62b1859881af 0x43a081c71b0be5 0x124c37740fd81fa) (w 0x4d60fb8222821f 0x16da09dc3750945 0xb0436041638062 0x5cc195416b84fa)) (q (w 0xc940b3875e8333 0x5ea10fc3f70646 0x1c520bdc25f049e 0x88e1d484cb0502) (w 0x67211bc2810d3d 0x6762b983cf0982 0x114a101c203096d 0x92e24a823306fa))) (q (q (w 0x203212bc5a30bbd 0xb0629284750dbe 0x416082808d0f59 0x101432c875f02e1) (w 0x6720b8c47d07ee 0x1ce216fc485037a 0x3ac1e6432187fe 0x78401b433d8762)) (q (w 0x10043078574806f 0x1104381434b8fee 0x114239821486d7 0x27604e86a8842b) (w 0x185433c81b9021d 0x33e02d80ce86f3 0xdf616d863909b9 0x11a1bfc0b70e8d)))) (q (q (q (w 0x11e15482a1098e 0x21021d3c0c7054d 0x198c300845b0b4e 0xec604d80c90532) (w 0x1f021e6c0391039 0x12343f243fd84ba 0x11416782188803 0x11de12e8198882b)) (q (w 0xd1400b8019052d 0x6340a28574868b 0xfde1fb847d080a 0x2411381410261) (w 0x120e133873a8263 0x55a247c02301a9 0x516282823b028a 0x1920abc2ed0c21))) (q (q (w 0x7ec10a40ed81da 0xfc0884215858e 0x59e0b383248477 0x125622282870995) (w 0x128e161827d0b35 0xcf2255c4410995 0x78c1d3433d86be 0x12c611787c4874f)) (q (w 0x2fc2a244b385ea 0x68400140bb8176 0x137623a86fc896f 0x17421e4c35f0791) (w 0x27c1f544ef8512 0x1d0227ac2930522 0x54c0bd44fd807e 0x13542d1837d02fa))))) (q (q (q (q (w 0xedc25f868a82a7 0xb2c23543398672 0x14840588596876f 0x188c44c44bf8ec2) (w 0x185405086870c1e 0x18541fb450f831a 0x5142d5817087ef 0xfdc2ae877902ce)) (q (w 0x59e33c86f8828b 0x1e004800701a9 0x151a06ac34d0cc5 0x1ac42ef417190e6) (w 0x14761af846c8a37 0xd7c36486dd068d 0x148624c876c868f 0x17ca257c25d095d))) (q (q (w 0x10742f9418f831e 0x6260c485f2883b 0x17ca20bc4170be5 0x10642f9439b8736) (w 0x106e20d85f28833 0x17ca209c4130be5 0xe742f9439f873e 0x6560ca85f2873b)) (q (w 0x17ca203c4070be5 0x102c2f944098812 0x60e0c185f28817 0x17ca0cbc1970be5) (w 0x10bc2f944398872 0x10ce21985f2885f 0xe8221bc4370be5 0x10ac0cd43a18856)))) (q (q (q (w 0x10ae0c884828337 0xdf2241c4d50f41 0x1f4217437d89aa 0x110436245238866) (w 0x77c267452588de 0xe7c0cb84368a73 0x15ce0ef85cc8a87 0x17122bcc3ed0995)) (q (w 0x14ce12a81b70a66 0x7aa15fc2f5057d 0xe920f5c0050012 0x18dc07e43a581d2) (w 0x19ec11140fd8d66 0x15fe06582368447 0xd0e1a185690ae9 0xd342b4c6e306ed))) (q (q (w 0x166e13e84ca8b2f 0x17f2299c0a30a65 0xb6a2e6c3ab080e 0x3c03484f1023e) (w 0x1ff41258011043a 0x183438f82310466 0x151c2a985010a7a 0xf3c13182730a82)) (q (w 0x1354312400f837a 0x11c432d801e8023 0x19200fc44103be 0x1572034c183032e) (w 0x1024274411f87c6 0x8c61ba84a08307 0x11043c3886908c1 0xf8e0f2878684c7)))))) (q (q (q (q (q (w 0x128608c811d0c09 0x10da278c41909c9 0x178621985d18706 0x19cc33785870015) (w 0x172e05085ca8b0f 0xa6229cc2cd0a71 0x6fa00bc019002e 0x6605683410d76)) (q (w 0x1372056c44108b9 0x202431b41bf83c2 0x11140fc851c8683 0xc640c281a888bb) (w 0x10da0d4c0b50d7a 0xc7226ec03d073e 0x148c21987410d7a 0x14761178304863b))) (q (q (w 0xd2e30a85cb0695 0x17ba2e5c03d0d05 0x17ce2f685f107aa 0x2082301c4250bdd) (w 0xf408946058072 0x7b621481ec8c0f 0x10a601f803d0221 0x3c416382b90035)) (q (w 0x7ec37a401b8be2 0x6e2f882c70036 0xae616b84bd05b9 0xb5e08e81170cb1) (w 0xdda16ec3d30035 0x2a30ec413080e 0x18c09a81fb0eba 0x4d6163842901d2)))) (q (q (q (w 0xb1c09a80ed0221 0xb0c08640ed8b96 0x4d6220859a821b 0x1d02086c0e90219) (w 0x11a600481f708d2 0x3b2310c1d90429 0xf1c1b0803901c2 0x2c070c5ed0036)) (q (w 0x11a2076c00b0c42 0x1d02234c2c709fa 0xb1c07680e90476 0x7ec27740ed88d2) (w 0x6a11dc5c9058e 0x15c03244fd8772 0x10941a788070052 0x76407085cb09fa))) (q (q (w 0x3b411d800b0072 0x3862e482c708d2 0x10ca012c0250225 0xd42f740ed87e2) (w 0x84403d83d5058e 0x17b401c82c703f6 0x1d042e4801b042a 0x2c222854a806b)) (q (w 0x20ec18b81fb09de 0x3842e482c7006a 0xc1430885f2806b 0x13941ce828a80f7) (w 0x85603d841d0872 0x85211dc4d50529 0x12c0a44215807a 0x14443938233011e))))) (q (q (q (q (w 0x12e42f78593018a 0x8540c2888104da 0x17b411d85f900f6 0x179c2ef81ad04b2) (w 0x173c2fb848900c6 0x184438b875480f7 0x10b419340c5860a 0x1804285855f095a)) (q (w 0x26c3aa42158a8e 0x220421c8215052e 0x9cc0d68259018a 0x173c2fb84890bbe) (w 0x1ec239820f10d6 0x1d0440785d5058e 0x179c0fb801b078e 0x21b42dd40c58626))) (q (q (w 0xdf433e809b0272 0x17e418384d50a7e 0x85c1078071018a 0x6c1e3807b08e6) (w 0xfc03181ad04b2 0x177c2ea82730e82 0x173c40785f70912 0xc4c2f382c703ee)) (q (w 0xc9c02985ec80f7 0x7ec107847300a7 0x9641638165007a 0x44c18985e70e82) (w 0x17dc03d800b0046 0xd41638613101e 0x1d0401f80e10b9e 0x111c0f6403d8b92)))) (q (q (q (w 0x1162002c009000a 0x17e41d686610266 0xf4c19085ef0c06 0x5cc193855d0c2a) (w 0x10a42dd800904b2 0x142fb81df060a 0xf400480e90576 0x6c3a08063007e)) (q (w 0xc4c2f38035058e 0x1607085cf0b92 0x8c01c82c70c0d 0x1c4445640099076) (w 0x15642f683f1072e 0x96416e85ef0b3a 0x179c244883b0992 0xa1c01380090626))) (q (q (w 0x203c2fb883b0046 0x172400287410512 0xc5c01a80e10b9e 0x262bc83ee800b) (w 0x16dc18980310bcd 0x10641bb4023800a 0x157c23b40358812 0x158c1fe403d8c02)) (q (w 0x316239845c80f7 0x9d413b80170569 0x5e14888010eae 0x16fa070c57306d5) (w 0x134c2ba40e984f6 0x10d4153413389a2 0x110425284608273 0x7de29684f883db))))))) (q (q (q (q (q (q (w 0x17720fdc0cb0789 0x10d40a5420f8046 0x85626283ad0756 0x5e60b681790a19) (w 0x1b4a10bc2f90b9d 0x192a119c4e30c2e 0x1f4012423b82e6 0x961b7835b06da)) (q (w 0x173a11dc3ff0475 0x3b4270426d8c9e 0x9d618885ce81db 0x10ba13bc2ad0b9d) (w 0x20243e8863b06d2 0x1ae39b806a84f7 0xa1e1bb84190b69 0x182a145c0310b5d))) (q (q (w 0x10d415442978f36 0x214c1d584ea855b 0x74c2e742b5908e 0xaee1f185ce83a7) (w 0x1e7a163c6110bf1 0x102c14342dd891a 0xec409800a85f3 0x17c439f80f1067a)) (q (w 0x91c15c403b8bda 0xae628485530d7e 0x1bf2182c69b0b9d 0x173a183c1e908de) (w 0x77c31541e583ca 0xc8626b84a08623 0xd421985230d05 0xc8c12784f8869f)))) (q (q (q (w 0xda60e3835b8f66 0x173a1b6c2550f8d 0xbfc2e7436f8ce2 0xf8e140885885ff) (w 0x356262859d01a9 0x236088808d0225 0x173a20cc2cb0b0d 0xe0c1d1423d847a)) (q (w 0x173a1c1c4370866 0xbc129423f847e 0x94e2de85ce805f 0x2dc3c8843b054d) (w 0xbc42e7441d8506 0xbf617e85ce85e3 0x173a175c2eb0b9d 0x9942e742f785ee))) (q (q (w 0x75e0eb85ce84cb 0x173a0f3c1e70b9d 0x7442e741e383c6 0x72e0e585ce83a3) (w 0x173a0ecc1d90b9d 0xbb42e742e585ca 0x10a624d85ce85db 0xc22185c22f0615)) (q (w 0x9142e74309845e 0x10b624f85ce848b 0x173a21dc49d0b9d 0x90c2e7405d80ba) (w 0x8ae117822a8487 0x9aa114c22f0451 0x9842e7426b845e 0x89e11385ce84c3))))) (q (q (q (q (w 0x173a02dc05b0b9d 0x8d42e742398472 0x116611784a4846b 0x173a02fc22f00bd) (w 0x1642e7405780ae 0x117639085ce80b3 0x173a234c72d0b9d 0x1eac2e744778e16)) (q (w 0x9a611782688937 0x173a24ec5eb0b9d 0x5042e7449f8a62 0x128629485ce8283) (w 0x173a252c8890b9d 0x16342e744d18c86 0x135e2d285ce89a7 0x173a0edc1db0b9d))) (q (q (w 0x19d42e744e18c9a 0x13be37385ce89d7 0x173a27cc5c70b9d 0x8dc2e744fd8bea) (w 0x14361178656846f 0x173a067c0cf0b9d 0x167c2e745118e62 0x7ae11781ea8a53)) (q (w 0x173a109c2130b9d 0xedc2e741318262 0x11ae23585ce876f 0x173a1d3c3a70b9d) (w 0x15fc2e7415782ae 0xcd619a85ce8a63 0x173a0d4c1a90b9d 0x8bc0f6454b9056)))) (q (q (q (w 0x4ee117813a83db 0xf02117c6050b9d 0xbfc30843c18bca 0x78e0f185e48ae7) (w 0x90a15ec25d0579 0xa9a2bfc23f00e2 0x52a0f1c23703c6 0x78c1e1423783ca)) (q (w 0x59c2ae45598ab2 0x59e12e83fd0dda 0x161e13f82e50541 0xac2146c5e50519) (w 0x124409940e781ce 0x10241434133905e 0xa0c05f849e850f 0xcd4263849e817f))) (q (q (w 0x1cbc27540d381a6 0x59a0c9c1410326 0x1a520b3c4850372 0x53c13a44eb8f86) (w 0x131c2304275858a 0xdfe161837e898f 0x10d2143c4db050d 0xafc3be859b0126)) (q (w 0x12fc2ba40938882 0x284307862308fa 0x31419e800a857f 0x15d61c48458897f) (w 0x60e480010165 0x1842059c2810ca5 0x142c1b641c9842e 0x85e12a81990ac2)))))) (q (q (q (q (q (w 0x1da0c7c18f0b75 0xb4e27e82d30a52 0x14612a81b700a1 0x1002083c173020d) (w 0x13f61fc8401872e 0x14a612a848d0e6d 0x67a15fc615057d 0x1854399847d0d9e)) (q (w 0x9743e0855d031a 0x9cc26a82dc833f 0x163620b85ba85bb 0x1a422cfc1410b75) (w 0xb061a682c10172 0x169625f83510d91 0x1a12250c4a10b75 0x16ea2d7c5a10a12))) (q (q (w 0x101410f42f785ee 0xf1210fc55f0b4e 0x10161f883ff01e6 0x16d601f808d107d) (w 0x14da2dec1890b75 0xa2c2e1437386e6 0x34606885ba8517 0xdda29bc66b0c5d)) (q (w 0xbe22dfc40b0836 0x3e42d542f9826e 0xcac25e87ae81f3 0x6341a544bd8a6e) (w 0x14de2ae83228697 0xb6416d821d05ad 0x10f4240844c85af 0x12062e585b0887b)))) (q (q (q (w 0x56c08286b301f5 0x4160fc81aa81f7 0xdca0adc4070639 0xb6416d8225023a) (w 0x6242df8192844b 0xc7627985bb05d6 0x62617581890325 0x87c2b2860109e9)) (q (w 0x138c1f881890b76 0x1c04138831d0b56 0xb7c0b184db088e 0x13cc2d541938bce) (w 0xc7613885ff02a6 0xc742ef81a50325 0x179c38082df0062 0x9da0c9c4db088e))) (q (q (w 0xe6c1bb41a586a2 0x104c3724277885e 0xd461c780a8863b 0x16ea1b9c40f0b75) (w 0xeac2cd42f985f2 0x104620885ba885f 0x2f4048829f091d 0x7543444091834e)) (q (w 0x1d6400540bd8886 0x18f214fc797086a 0x93432c44438ce6 0x5442dd424d8646) (w 0x174c08684e082a3 0x1c0412e8294821b 0x111c2fc84d5000a 0x1adc18b85df0bce))))) (q (q (q (q (w 0x16189828f04fa 0x8d41ea82bb0bd9 0x7f4078829f0be2 0x17bc05b80c71026) (w 0x43408486730196 0x1616180050bee 0x16ec2ef81430bf1 0x2de17e82e505fe)) (q (w 0x4b4118857f00c9 0x135c113813105c2 0x744182828105ca 0x172410d8104818f) (w 0x154c2b186d305b2 0x17bc31a85a10b56 0xa9417880cb0bce 0x177c13c84d50542))) (q (q (w 0x17e426985bb018e 0xa0418281d1088a 0x84a063c0050bba 0xe4239822f100e) (w 0x38411c83cc8073 0x191a070c5f708e2 0xe42f680e1096e 0xb6436981190b92)) (q (w 0x16ac2a985630a3e 0x424147868f0b42 0x177426a800d018e 0x1dbc19b4039800a) (w 0x1132001c00308a6 0xb64001843f0342 0x47408c85530b0a 0x1c241be85a10b4e)))) (q (q (q (w 0xa3c2e480e1090a 0x17da001c4d5001a 0x157430a87090e32 0x16742f680030da6) (w 0x177c26a80390bde 0x16ec005826f0992 0x133c15482a50b0e 0xe063810909a6)) (q (w 0x1c0412e82e504ad 0x13840f285c90cde 0x179c26d800303ae 0xedc3cb82a28007) (w 0x31c084800305e2 0x134423587968007 0xc2fc400d85fe 0x94c2fc4003801a))) (q (q (w 0x1572006c2d909aa 0x17e420186d30f1e 0xe617e82ff0b76 0x1b4c2ad85530019) (w 0x79401c82430436 0x142f385dd04f2 0x98c00182cb0cba 0x422002c3b503ca)) (q (w 0xb9422e8243044e 0x142ef400d83ca 0x7941da8263001a 0x42411382e0800b) (w 0x9fc172845d0af2 0x125c2fc85a30bbe 0x97400284790852 0xb2c2f3865d0882)))))))))) (q (q (w 0x17e2002c1e50006 0x9742a5800d841a 0x177c002865d0073 0x31e00182cb0bce) (w 0x8fc12180710d79 0x6242dd4071844e 0x3861fc83f10806 0x31c038810908b9)) (w 0x121408f86d280e3 0x6b416585e701c2 0x142fb80030cba 0x1c6038826d0bf2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,397495664957959652514263631040191796518916),(1,101167217713196),(2,1031423830738509868),(3,810737553594581141),(4,1017934476763349170),(6,1135032454785490992),(7,267425576039541926634149191708),(8,4612172457768638652436),(9,974901),(11,107605761594961148317704228),(12,881516070392514679995069865989),(13,100616656592982),(14,1031441426750316677),(15,69218825421186621683056793),(17,1499176),(18,4706083592785586594267985356136584),(19,108312969625746),(22,10920927381589449711621),(23,10920675176161690722321),(24,4362403865),(26,16980353120),(27,70126147015730145602445445),(28,71335035887748003504947241),(29,6789226065828122378312),(30,1391665615533842461),(32,1711436584387780667),(35,574473397053909695618212077732),(38,208915598368813),(39,90673421170501635002310673),(40,11068393250537116868637),(41,60450017659919249269170208),(42,386576056485746841128533113405176614617092),(43,79724056453164),(44,86321394720812),(45,86321126219820),(46,112710479093804),(47,918820095353978925),(48,175926222905389),(52,12953329760),(53,7464194151256967660733752053825560),(54,4612172442924963069974),(55,30224768984009643862933508),(56,71333560175307482488021036),(59,117110136389781),(61,1950111969327783961),(66,25388696716618210167922692),(69,129660319644891343849947155),(70,828750302635253896),(71,959382731590189211),(72,959365137994809493),(73,9335083931727191007413),(74,124258908037267),(78,169328347652115),(80,169330495365139),(82,5704785945),(84,16980476117),(86,129757943210148),(89,125908175724707),(91,851279841885429804),(93,125908377215157),(94,8560320691627378516131),(95,8449568155845845475372),(98,118210990252195),(102,10920801280799883427865),(103,66498779238544706290884652),(104,117110136283164),(105,71335072925418967153025068),(106,1031449123533430937),(107,56219662753015577052520473),(109,14362935321),(110,26295833830209098598187012),(111,29058670637),(112,6899771403036078546988),(115,11437512798288398925855),(116,11437512780695071793171),(118,14020246140687303409760),(121,117108257234972),(122,209463475183645),(124,209461327536169),(125,8117526759219196526743),(126,66498779220542402140995720),(128,6368978705862759486644435649003543),(129,959374483306741856),(131,29318849441099861742297108),(132,99516675203221),(135,14021128846212858224676),(144,93091014591345406813380624),(145,169878908936224),(146,990912328638914717),(153,1783634368037429345),(154,125908175741109),(156,8449455562006669197458),(157,130307430506541),(158,3911101602428839280644),(160,102815277228076),(161,563003284097818653),(162,562985691106320413),(165,8707894651365021622436),(167,12953329817),(168,8117414157133011845148),(169,309517654360542292279459807256),(171,139102516633644),(173,120410819002464),(175,1860053720273141786),(177,10201079848),(179,37782658542144952042070041),(181,1031424932129874068),(184,169881794904112),(186,563000534916046868),(188,1765464384605634593),(189,29016617968175208131166232),(190,563017030878896160),(192,1441187617906696224),(193,139102919295072),(198,3416373),(199,106113677393948),(201,7084112729789669236789),(202,106113677860960),(203,106113677795424),(204,1441205211434975261),(205,7084274890716094791777),(206,563009333827641380),(207,4612122903328927850521),(209,1324083582100373543),(210,8707894651363880116268),(212,842259452249923628),(216,1603340847750127651),(223,1031448572972048517),(227,175928370536465),(228,139102516682796),(229,92919806844972),(230,959367338091946137),(233,125905155678252),(236,92919806599212),(237,139103590228012),(238,815249400431583365),(241,64383085267254356678443052),(242,125906229436460),(243,125905155432492),(245,810740302977589293),(246,9298190449627622572077),(251,162181052350480),(253,990909029164687513),(255,8560307172580884021413),(257,1324083581831913481),(259,15975497387372452298788),(263,442408),(266,1062975420436734133),(267,3726679187790332502045),(271,230905830973469),(273,120960709206197),(274,52174673550995853611280450884410294301),(276,11476942893),(277,12483649581),(281,563009333223759913),(283,71335072983982257131135020),(284,130304812916780),(285,4612172460517820334109),(286,6936768498718703976492),(288,202317388062793),(290,8707709976288884260908),(293,107605466447052119063502884),(294,792313664997619406184848277520),(301,64382716224268346938425477),(304,106114751733804),(306,106114751537196),(308,105564995911725),(309,105564995715117),(314,1139516820878991404),(315,120960910434400),(317,1139528917520556128),(323,139103052759068),(325,105564391800872),(326,8338887690852557283460),(331,563000534916046884),(342,8449455563656137965714),(346,1067479020064022676),(348,15237276347502231412762),(350,4612140932571649613856),(351,15385971734884177584169),(352,8449626716386238996633),(355,14295728252),(360,110511523045513),(361,4320628671379120338306127640068140),(362,1387155418031357981),(363,6368978704955548536533258097369104),(366,562982392571469860),(367,68726255165481),(370,103916399665196),(373,103916399468588),(374,139100906020908),(375,139102986395805),(376,106115557138476),(379,106115556016156),(380,121504357154844),(382,103915996815404),(383,139100905971756),(385,139100905775148),(387,1031448572972146821),(388,9298023808194401501229),(389,9298010295745849294893),(390,14094393507),(392,70126147164360480325542057),(398,1031441426750742624),(400,37177273123980122632970244),(410,8707894651364685422636),(412,881516071277998931781018525716),(413,118209782390937),(414,118210990121107),(415,107606942186586264648130580),(416,139102516355219),(417,32039855012065095822385156),(418,802278236434763903477767118898),(419,968391031363281049),(421,1878069769794920493),(423,2072672),(424,139103590629589),(428,70126110207819738898538632),(429,1783601380809252880),(436,217724777930817),(437,129757741392036),(438,202316917874729),(439,139103590424620),(441,121510733455388),(444,1878069770868596777),(446,563009331009044506),(447,6752323570481449033864),(448,120960977641620),(449,109961901375584),(451,208922041360492),(453,1031448573240443021),(455,139104127590618),(460,3911146642273739325470),(461,114912724066400),(462,114912723607648),(463,114912455172192),(464,114912656949345),(466,824258248752439443),(467,6936791021114149085228),(472,38552257076983496292845394230514196516),(476,14227873879),(478,120960574963845),(480,959374483642286212),(484,14430126281),(486,70126146975193350909665413),(487,554002134572900388),(497,1031427680908894356),(501,1787984580960362514),(507,1878069767647338525),(510,1441205211434917913),(512,4612122918173677035561),(514,7859195765048262533213),(515,121510733455456),(516,139103053766752),(517,121510732996704),(520,139103053766684),(521,121510330736736),(522,70125113998057619821199513),(523,121510330343520),(524,1031430430157873305),(525,121509793472608),(526,881479503596605664045342490725),(530,117108861247637),(531,90673421260580225223573545),(532,139104127590444),(533,7674714822310257369228),(534,139104127393836),(535,1017933926604660917),(536,1387155418165714973),(537,14765260896),(538,125906229436562),(539,13959954528),(540,120960239009888),(541,130307497500716),(542,1603340297994346532),(545,8449455563656138211481),(549,3136239256746529652765),(551,1703858592503990330643491647037444),(552,124259512311955),(556,138554371571757),(561,8707908163812030062738),(564,66497856761725583470239788),(571,106114751643692),(574,25502392427),(575,208915598762085),(576,7932928706945544781920),(577,4612140914428902522921),(584,1711436584656314445),(586,14094360739),(587,130307497607212),(589,7859155248047396692012),(590,1031441426414854188),(591,8449455562006669197356),(592,139102515462172),(593,1031424932129742981),(594,8560320691627646812204),(597,15369650354),(599,202315508752425),(600,139103523274797),(601,1139536063003795501),(602,103366241099929),(604,13577258555143807836205),(605,139102919499924),(606,309517653216790110466289770528),(607,968384432145899652),(609,15385134061506068627506),(611,1062975419295621284),(622,110511187435616),(624,99516876472364),(629,1139541013154988077),(631,69219120699712681830137900),(632,139104060285024),(635,2398292924906760044552),(636,139104127500332),(637,224852409729028),(638,4612122914325386338345),(639,4612172462718655569965),(640,3481897),(641,3514653),(642,3547445),(643,76473118411316372855619747),(644,3383607),(645,3481969),(646,138554371711021),(647,15385147554160122961961),(648,102815679930412),(649,3547433),(650,25388696716618210033680388),(651,3252501),(652,102262970523693),(653,139102516387898),(654,7084401006900703100973),(655,1414197357163503642),(656,139103590523081),(657,14765138016),(658,129757741752521),(659,3252517),(660,13577366641534864564265),(662,3252519),(663,8449568153646822359193),(664,7859159751646956953644),(665,2693463350283608498201),(666,216061149134924),(667,27917819952),(668,1031423831812808851),(670,3481901),(671,4612172439626294001684),(673,110513871790176),(674,1031441426146566292),(678,2629943),(680,3449143),(681,3383611),(682,170427993726998),(684,66498779274588898083373100),(689,3547457),(691,25390246441303525124358148),(692,1139527817404907668),(696,14430150857),(697,139102516584492),(698,138554371514413),(699,1067470223769706644),(700,124259512238235),(701,3449173),(702,3514709),(704,12550824068),(705,28186255401),(706,3449189),(708,20737171497),(710,121510329843740),(711,30240126713876),(712,4612176960269157015582),(714,70126147164364328548991108),(715,9335083942723381174420),(716,175926222889001),(717,124258908299445),(719,102815276302364),(721,563009331411771440),(722,1031442525658095769),(726,27917819945),(727,1715936332905619494),(728,7932928706946014584980),(729,10201342037),(730,64684320570949837614424209),(734,88520954478620),(736,1139511321306759196),(738,1387137825308483604),(741,10805780576),(742,1031444725486919776),(744,121509793497184),(745,824258248618221716),(747,102266795630643),(748,43984827580448),(749,309517956961058164455071956996),(752,13758627936),(753,6087718304690961907720),(754,117112149655684),(756,12482699315),(765,21475369005),(766,1031445275242807497),(767,208915598770235),(768,3449141),(769,89070710726740),(772,169328482099220),(773,169328750534692),(774,3481957),(776,16980287676),(778,3416445),(780,4612235510914415599641),(781,32644723678178389057110048),(782,14832803936),(783,169328750534676),(787,1387164214258737193),(788,9335079442972648554696),(790,14362091605),(795,120960574496915),(799,14430150806),(800,1441187617638162457),(804,13422567509),(808,7932928701998145151112),(810,14363033697),(812,3911115109377417396240),(814,101716973527080),(815,139102986444981),(819,101716168220736),(820,101716168220724),(822,16980082784),(823,846777897163366547),(828,3416421),(830,37783433354926297895436300),(831,11363649243207575085076),(835,169328482099236),(838,208915598639163),(844,139103792046285),(851,1581200),(855,1711436584656273453),(857,120960709206164),(858,125905424130092),(862,1532048),(863,170427993727014),(865,292764215905927200),(866,8707908163813708046537),(867,1878069770264682516),(868,968384433957970073),(869,4612100385331193708576),(870,103365434834968),(871,208915598680141),(873,21475369001),(874,1657384043010334737),(875,292764215905984548),(876,129757741392035),(877,1499194),(878,14698602694),(879,8560320698775009304709),(880,125908377215140),(881,1139531116543770772),(884,139102919499930),(885,563017027993051168),(888,68723839295533),(889,125908511432870),(891,1387141124380270633),(895,11437512782895236112425),(902,1396163716932059161),(905,563017030879019056),(914,1711436584387567645),(915,14094319779),(916,1711436585126076501),(924,208915598639149),(926,169334790332466),(929,106114751733918),(930,1387138925357015081),(934,9298154428528259072029),(937,124258908168355),(938,7416419872882147139732),(939,13135468948546837192740),(943,114852564954773951252668446),(949,139104060186811),(950,129757741686985),(951,195720251220004),(953,13422485589),(954,217710617993306),(956,175926222905385),(957,58035376132517817715196052),(959,175928370536477),(960,175928370536473),(961,1333156202632519688),(963,129757741654180),(966,96725650673923516201844767),(968,124259512262803),(970,99517815996548),(971,12148170884),(972,8560307172580884021410),(977,25569362000),(978,68727664902224),(985,175928370536479),(986,1031441425877975186),(987,120960574709908),(988,125907370320038),(989,990912328639078547),(991,7121289990348245041297),(993,16980222140),(997,29319587364910404303454237),(1001,176479871082532),(1005,139104060399829),(1011,1441205211434917905),(1014,59378997141552),(1016,208915598680155),(1017,1711436585126076507),(1020,8449577170191993077922),(1022,13134568224770857803817),(1024,13135468944696331903012),(1027,828749752879448200),(1028,16980353237),(1029,120960977117331),(1031,125905424130194),(1041,14832803997),(1042,99517145063570),(1043,7859263336088862007444),(1046,954875284611965077),(1048,1135037411917013169),(1053,12282388612),(1054,14160674900),(1055,529893954117221069737363128465),(1058,118788325210204992291708946),(1059,1031441426750709908),(1060,1319071),(1061,990912328639144093),(1062,121504357056540),(1069,8449599694786998206597),(1070,91266176696392),(1071,846779546632364180),(1084,117111142907997),(1088,16980353181),(1099,124258908332215),(1103,14227873817),(1104,13422469145),(1105,139103590588621),(1106,125908712857797),(1107,8560320698772056154221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a006c25d0019 0x179c32e80710072 0xe600280030596 0xb9417f800d0bbd) (w 0xb2c2f3865d0072 0x197201cc0050006 0xc16585e7001a 0x8cc32e4071800a)) (q (w 0x38401c84790bce 0xb2c2fc80710bbe 0x19e420e40718006 0x4a42dd877f0aba) (w 0x11e41f687270016 0x142fb803909f2 0xe9c00182cb0bce 0x1952002c07105fe))) (q (q (w 0x2c1d9809901d6 0xe427c83b50212 0x1403882ff074e 0x1c9c1d78654800b) (w 0xe427c83b5000a 0x142c254400580e2 0x9743bf80998ac2 0x11a40928064818f)) (q (w 0xa6c06385bb1102 0x13e423c80050992 0x197403882ff0072 0x60c00182cb0bce) (w 0xe403882ff09f2 0xeac20383be800b 0x1c605f87b48073 0x142f780cb0701)))) (q (q (q (w 0x34c23c8232818f 0x14c41f880bf0016 0x31c40485f9016e 0xb2c2f380cb0072) (w 0x142f780030cba 0x34e15e85f6817f 0x17e42dd8173017e 0x31c1f88809081e)) (q (w 0xb2c2f3865d0072 0x142f780cb0006 0x19741ff82bc817f 0x6a42dd81730bee) (w 0x142f7849b09c2 0xb1c00182cb0bce 0x17ba063c0050bde 0x3400280e18c22))) (q (q (w 0x179c32e80c70bbe 0x78a063c0030596 0xdda075c3bf0f6e 0x32c07580f18826) (w 0x2fc00285ef018e 0x1c424b84c6818f 0x14c406381e5093e 0x2fc00285ef0196)) (q (w 0x2dc18e837680e3 0x17bc24b8237098a 0xb2c2f380bf000a 0x177c00680710006) (w 0x179c03882e505fe 0xe001865d0596 0x1612883790a6d 0x192006c5a30bcd))))) (q (q (q (q (w 0x1141668807004a 0x3141af84730212 0x18242ee40258be2 0x28c2e240718baa) (w 0x5ec1f98590816f 0xc9419184df0bfe 0x2fe26a855b0b42 0x17fc05381af0bb5)) (q (w 0x182c04e847d09be 0x63430a82db0526 0x1b4c2ad855d0aa6 0x157204ec27309aa) (w 0xb9c2dd40a787ee 0x31e17585ba818b 0x1942082c16d0651 0x199c20a874302fe))) (q (q (w 0x165c22c410d808a 0x7942f280770aee 0x24208cc3070a4a 0x2460d383b50c06) (w 0x17742ea87450b91 0x47616282cb059e 0xb3c0a784250b61 0x12443f8824c823f)) (q (w 0x4a605285b6824b 0x107c272412d8bde 0x2a098c377085a 0x12ec1de80071016) (w 0xeac14784e90606 0x3fc003c131081a 0x1902098c0a50bde 0x1b6a053c031014e)))) (q (q (q (w 0x162414780710c3e 0x1b1a038c09b0062 0x17bc1fe855d10f2 0x5b60188071014a) (w 0x49623f87b30249 0xc7c1e2815b01e1 0x1c405285ef02da 0x29408185ee81e3)) (q (w 0x28c081c5bb00e2 0x123425e415b81e2 0x5b60bb803104a2 0x5f20bdc39106ed) (w 0x5ec23c87810fa6 0x1d403e8029035a 0x16c06788490336 0x3fc18f83ab0bca))) (q (q (w 0x16ec175814102ee 0x1c40b685df0146 0x3c40ad80a50bde 0x1c405285ef0786) (w 0x29441185ee80fb 0x3c405185bb00fa 0xc403d85aa80fb 0x1ec43c868c80f7)) (q (w 0x1f403880a50bde 0x21e40ba407b8206 0x1c405285ef0146 0x177a038c07b00fa) (w 0x22941d5884b013a 0x29c2fb85bb082e 0xc405285ef05be 0x17e2038c5f900e2)))))) (q (q (q (q (q (w 0x67c018407b85be 0x41a038c0710bf2 0x1c409885bb0146 0x182c2ef407d8062) (w 0x17bc03e842305de 0x15740c681b7014a 0x1c409880310302 0x46c045407d82ee)) (q (w 0x159c09e84c101ba 0x6c42f882470686 0x92c3fe843d089a 0xb40178205084e) (w 0x140429e860d04f6 0x14cc2a485470bda 0x9440db80a3016e 0x17bc054813108f2))) (q (q (w 0x17dc03e8071014a 0x3c28d402d8062 0x9442fb802d0b76 0x2a423c80310262) (w 0x3e03880a50bde 0x14cc2dd813f0865 0x173430888090bda 0x3c45183770dd2)) (q (w 0xc4038813100fa 0xafa007c0a50bde 0x54000402d831a 0xa4c14885170a4e) (w 0x3c2b1850506d2 0x4c2d7400184e6 0x1c62a685fa805f 0x1f62188601043d)))) (q (q (q (w 0x1be15786f100dd 0xac41f4848b0201 0x135414b851f0bfe 0x154c28482710026) (w 0x1a1c30085a70a82 0xac4044851e8117 0x4c284855300de 0xac2037c4d504e2)) (q (w 0x1e340aa85570aa2 0x1bc2ad80bf064a 0x9c4007801309aa 0xac4042860880df) (w 0x1574284818d0696 0x4c0d985fb0ab6 0xb02042c271001e 0x11d4188408981aa))) (q (q (w 0x29e12381a2813b 0x7a05bc441060d 0x132409c401f859a 0x24e17a8092817f) (w 0xaba067c4cd01cd 0xeb427740d584f2 0x39e139848281bb 0x16ea01dc2c50075)) (q (w 0x4ac2dd40f1824e 0x41e21085ba8207 0x16ea02ec05d0b75 0x2d42dd40c38186) (w 0x46e17985ba816b 0x16ea093c2fb0b75 0x61c2dd412b8602 0x4e60c285ba8263))))) (q (q (q (q (w 0x16ea09fc18b0b75 0x16c2dd40c18182 0x16602c85ba80b7 0x16ea0a0c40b0b75) (w 0xc0c2dd41558836 0x5b617e85ba82b7 0x16ea0a4c1490b75 0x51c2dd414d829a)) (q (w 0x4be09b812e828f 0xc2a02fc13700bd 0x4dc184417b826e 0x4de09b851c82fb) (w 0x1aca0bfc39f0101 0x16341df418181e6 0x4c4198418381e6 0x11143a94185859e))) (q (q (w 0x63c08d8330830f 0x18042c287568313 0x66e1dd882c8317 0x3440b6858d01d5) (w 0x2b622c80ac81d7 0xef20cfc00f0ba9 0xa04141800b0992 0x6860cf80a50bde)) (q (w 0x68405288090bdd 0x29430e85ee8347 0x17e426a86190342 0x67c13f85df0346) (w 0x1920d0c1a107e2 0x16ac2ff41a380b2 0x6a60958610834f 0x1efa0d8c2670d4d)))) (q (q (q (w 0x99435341b3832e 0x41c02e815083a3 0x41e18785de80bb 0x75e219815d025d) (w 0x19620f1c38506e1 0x143c2ae420589b2 0x154c080420d8da6 0x163c0ba854107ea)) (q (w 0x1bc24580b10c3e 0x9cc106808b02a6 0x10ca037c00f09aa 0x150c35340b1831e) (w 0x17dc16f85c88203 0x179c00285c882a7 0x17dc0a985d50006 0xc640d1815082a7))) (q (q (w 0x16f417c84328347 0xe4c257415382a6 0xb7c2ea4213886e 0x87e09485e68437) (w 0x3ae10f80eb0bdd 0x175400782df0b71 0xd3c2f385f701d6 0xd3c2dc40eb82a6)) (q (w 0x3ac00285f6844f 0xa2c1a785f90bce 0x172c21940eb82a6 0x8be0de82d482a7) (w 0x84a118c03502a5 0xc8c2e585610a16 0x87c109c5e704ba 0x67c113421f8bde))))))) (q (q (q (q (q (q (w 0x264320419f8436 0x121412e85b70133 0x3ac2f385f70426 0xb4c17f85f881d7) (w 0x8ce2b985f88437 0x17c41ee82770bd9 0x2a409d88090446 0x67c11982270bf2)) (q (w 0x84c075821f0bee 0xefa075c5c90bce 0x4ee06588270c3a 0x67e404834103ad) (w 0x64e2fc81930bb9 0x8a0ebc0030baa 0x179c09681d70402 0x1dca0ebc5f701d6))) (q (q (w 0x84e2de80c30eaa 0x209413581f90421 0x1d540468109107e 0x594193408d808a) (w 0x16ac2f68563011a 0x84c20186af07aa 0x64c2ea86690be2 0x179c2fb80eb04b2)) (q (w 0x3ac10080230bf2 0x84e0618480811b 0x161419c809b0901 0x100c39c85a70af6) (w 0x942f642138426 0x64c2ea86690426 0xf1c00d85f70bf2 0x17bc0eb808d01d6)))) (q (q (q (w 0xd3c2f385ef0252 0x1754334813a8037 0x8042fb80230326 0x58a00dc01b01d6) (w 0x6c2f380eb0402 0xddc0cf86e88037 0x6e1a7801a811b 0x2a421681570119)) (q (w 0x2a600185b6811b 0x187431f80fb0865 0x17c206dc0db01d7 0x38e06c80e30c7e) (w 0x3ee18785e90e19 0xb64028822105ad 0x62c1e785570a76 0x1d32028c4890372))) (q (q (w 0xb3c2da41298ba2 0x29c08b81f68277 0x29e16c82db043a 0xe4405812f07dd) (w 0x138a08bc4070756 0x10dc1f883930f46 0x65c2fb84850a46 0x6e2fc801b0d4e)) (q (w 0x1daa0abc0350cbd 0x14cc2f6419389d6 0x1a9a0cbc5c90baa 0xd3c00d419f8366) (w 0x169c3f381248037 0x177431386010abe 0x6c2f385f90b92 0x2a2092c5d50bee))))) (q (q (q (q (w 0x179c002c5f9000a 0x4962fb81250b92 0x175203dc07b0bed 0x179c2fb807b000a) (w 0x202002c1250046 0x1af203dc06505a2 0x342ef40818272 0xf0c0478148801b)) (q (w 0x20041b28016811f 0x13dc2ae818d0cf2 0x9740de81730332 0x12240c58582802f) (w 0x1454043815e824b 0x16842d585050526 0x21e13984d50bfe 0x5b4169831701ad))) (q (q (w 0x6842fb80ff0036 0x2942f7800f0baa 0x179c00d85f702ce 0x5dc06940d7800a) (w 0x179c06b801b07fe 0x162e485f9000a 0x13e2040c0810345 0x56c27384e90822)) (q (w 0x8ba06bc00501a7 0x17dc2ea80d7007a 0xf605485e70036 0x6c2fb80170ba9) (w 0xf42f785e70942 0x49200bc0a9000a 0x17dc00b85d50372 0x4ac258403d8bce)))) (q (q (q (w 0x85c002803d002e 0x6c00b85f70bce 0xccc0d6861a802f 0x125403b85590ef6) (w 0x13b423c84f90756 0x86c17f81771012 0x17bc0d084db01fe 0x179c00785d5014a)) (q (w 0x17dc00b80050036 0x175201ec5e704ba 0x2942f7800f0352 0x17dc01e82170bce) (w 0x5c2f3801b000a 0x80410740058b92 0xf61f5835a802f 0x14142b1819d0142))) (q (q (w 0x16a428586d50b56 0x2a42ea85ef0e52 0x39403640a1890a 0x14d43af83eb02f2) (w 0x1fcc367813308fe 0x3a2036c24f090a 0x182429683eb03ea 0x14242b1850506b6)) (q (w 0x97c03685a10b56 0x4c10087ed049e 0x17dc242819d036a 0x6c100820f072e) (w 0x21e04385de80db 0x1b6054806d0ba9 0x35e06380f30101 0x20c005805b04b5)))))) (q (q (q (q (q (w 0x16ac2b181c7007a 0x11406b83f109c6 0x6b4002859f0bda 0x179c00d8485033a) (w 0xed404380f30bee 0x12140ce81b5038a 0x28403680a90baa 0x142f385f70036)) (q (w 0x3d4271403d8b6e 0x179c242803d07fe 0xf62fc85f70036 0xf400282010061) (w 0x136426140318bce 0x121c2248775027a 0x2d4005403d88f6 0x34c018405b8182))) (q (q (w 0x13a4208837680db 0x16c04040838f86 0x13e412240818b3e 0x1b240ec80210dba) (w 0x17b412484bf06be 0xf4c1ef87cb0be2 0x1407080030baa 0x179c00d806d0062)) (q (w 0x8600185d504e2 0x4b400385730ba9 0x1e2f380310042 0xc82010c6d50241) (w 0x91c25682d9072a 0xf4010824f0572 0x202435985f1019e 0x2ac04f81b507d6)))) (q (q (q (w 0x142c30f86870136 0x15842848553031a 0x1b0c2f7855b0aba 0x1754009844b0efe) (w 0xbb42ef827902e6 0x17dc036800705fe 0x5c2f3801b0062 0x1b5c2f34007800a)) (q (w 0x175410785f70386 0x5e00380050402 0x4540b2804b028d 0x13541be86cb0cfa) (w 0x177c13c85f907f2 0x6c15481ad10be 0x17dc2f782590912 0x14100865d0186))) (q (q (w 0x8600385e7002e 0x1b2c2f681650ea9 0x177c2fc83f907be 0x19740618021018a) (w 0x96400d80050402 0x17bc00b85e7000e 0x179c2f780a50b6e 0x12e43aa85ec8043)) (q (w 0x16a4375850b02ca 0x177c2fc85ff09aa 0x80432e84b5018a 0x12242f3801b000a) (w 0x8406880070bee 0x141008163002e 0x14100820f0bce 0xc611482e08043))))) (q (q (q (q (w 0x1b3201ec1ef056d 0x17ba025c12b051e 0x5c02580a50352 0x5e01080050bce) (w 0x80410781230d0d 0x17dc2ea81c302e6 0x5c00380050036 0xed41dc80248043)) (q (w 0x73440480fc804b 0x11401285ef0196 0x6c0108005059a 0x5cc2fb825900a6) (w 0x58c00b80070036 0x17e2002c0050402 0x17dc24482590476 0x1400b801b000e))) (q (q (w 0x6c40c240058bce 0x64409d4007824e 0x12cc00240178626 0x9606c803c8043) (w 0xf62ea8687041d 0x12e198813f0d4d 0x14e00281270961 0x432036c2cf0b91)) (q (w 0x1a9a043c35f06b2 0x2861a38017802e 0x2ae41e88090c51 0x17c40228473010d) (w 0xed41ef83d30bda 0x116002831f0036 0x5c2f783c70155 0x5e00285ef0142)))) (q (q (q (w 0x155c28480a70d7d 0xa441e7818b0a82 0x5a043c2730386 0x13a200bc5c9008a) (w 0x19c04340a1909a 0x17dc24480050d4e 0x21e2ea820f00a6 0x177c053c2e30325)) (q (w 0x43a043c005010e 0x151c300860d0b4e 0x17540e185f9007a 0x1d5201ec0870bee) (w 0x136c0504087829e 0x17dc073803c8143 0x41c2ea80530bf2 0x29c0024053800a))) (q (q (w 0x177c1398050814f 0x62c29d804f014e 0x12242ea80530386 0x13fa01ec03d0bee) (w 0x6c1ff85f70926 0x14c2ea803d0bf2 0x1e92010c021007b 0x32c04385ed072e)) (q (w 0x177c26a80450bde 0x8400d830f0bf2 0xf400285c90592 0x17c201ec5f70912) (w 0x17bc2db83db0ae2 0x16dc1f285ed07c2 0xf600d803d008b 0xdb2010c0210bf1)))))))) (q (q (q (q (q (q (q (w 0x17dc01083790b16 0xbdc0414021807a 0xf600280210bf2 0x15411281690409) (w 0x177c03381f103e6 0x2bc18786a70d7e 0xcfc3b7827107f6 0x140c2be860d0032)) (q (w 0x15242a385090aa6 0x2bc0de867f0a82 0x17bc13a85dd07f6 0x6c2fb85d5002e) (w 0x5e0028021007a 0x5c2f785b30035 0x72400240178bf2 0x5e00b85f90042))) (q (q (w 0x6635f844f0aa9 0x2a201ec4730829 0x6c2b9804f913e 0x74402540518042) (w 0x5c02885f88097 0x14603685b6802f 0x144025c2f70095 0x442029c021000a)) (q (w 0x1a9c01f8211004a 0xf7c01e85ec804b 0x2bc242853f035a 0x8400285c904c2) (w 0x41c00b801b0bee 0x109201ec5b7000a 0x9843aa80250396 0x17b2012c5ef029e)))) (q (q (q (w 0x142410780250482 0x138c2d4850b0b42 0x6c1ff85f7090a 0x9cc00b80050042) (w 0x172400281070026 0x16dc01e800500a2 0x41a012c0530baa 0x17dc00b800501ce)) (q (w 0x51a012c5d5004a 0x16ac08a85050e7a 0x175c02c85ff06fa 0xc4c353832f0bbe) (w 0x5c24282f7061e 0x12c01080050bee 0x41a01ec021000a 0x28c1ff84850022))) (q (q (w 0x1400d85f7007a 0x2a42ea8025002e 0x3ec2f840058042 0x17c441e83c88023) (w 0x5e1f285ed07b6 0x1600d800507c2 0x68a00dc3a30871 0x12010c59f00b6)) (q (w 0x2f408c4025888e 0xf942f686e108de 0x36a01ec0050882 0x1407f803d0176) (w 0xeac004403d8baa 0x11040a54009880e 0x4c42d8404b800a 0x1ee2028c2cf01e6))))) (q (q (q (q (w 0x1442f2836103f2 0x110423886df0306 0xab2028c0050112 0x132a029c0050cde) (w 0x75420c85e5053a 0x16dc165852f03d2 0x142ea803d0882 0x14e43ca82a480ab)) (q (w 0x11c436f82cd03be 0x16e00280cb0882 0x19e2ea803d0151 0x1b600280cb0a89) (w 0x20e29480df0b25 0x3e41c388a503f5 0x140658039091a 0x179c2f685c90106))) (q (q (w 0x16dc02d806700da 0x17e401e85d500aa 0xf61d588968073 0x1202ac3130071) (w 0xd24002405b869a 0x1b60ef800480cf 0x12043c4610009 0xd5400240a388b6)) (q (w 0x2ae22b8004814f 0x1205ac3530009 0x10ec00240bb8932 0x34e0ea80048183) (w 0x1206bc1e10009 0x115400240d9839e 0x38622f800481bf 0x12072c6df0009)))) (q (q (q (w 0x141c00240e78d8a 0x3d61c7800481d3 0x1207dc38b0009 0x9442e40fd893a) (w 0x43e4528004821b 0x1200ec01d0009 0x10d400241118b2a 0x37606e8004822b)) (q (w 0x1208cc4630009 0x125c0024037806e 0x48e0b580048243 0x12092c76d0009) (w 0x1bcc002412b8762 0x4e63fc80048267 0x1209dc6e10009 0x1ee4002413d88de))) (q (q (w 0x51e0128344827f 0x120a4c7870009 0x1b64002414b8d32 0x11e023800482b7) (w 0x120afc4410009 0x11c4002416386d6 0x59e290800482cb 0x120b4c4a30009)) (q (w 0x6fc002416b879a 0x7e00f800482db 0x120bbc5390009 0x85400241798b9a) (w 0x62e2928004830b 0x120c8c4ab0009 0x2fc002419383da 0x6664078004817f)))))) (q (q (q (q (q (w 0x1205bc0b70009 0x17f4002419d908e 0x6a615a80048347 0x120d8c1d30009) (w 0x1294002409d813a 0x6d619a80048367 0x120dcc36f0009 0x79400241bd83b6)) (q (w 0x70e2148004837f 0x120e2c6b50009 0x2cc00241c783ce 0x24e04980048167) (w 0x12044c0890009 0x2f400241c987c6 0x60128000817b 0x120e5c85b0009))) (q (q (w 0xd4400241a5834a 0x73e2218004839b 0x1ba056c0ad0009 0x4d40024025804a) (w 0x4d62d2800480df 0x1ba002c8a70009 0x2f405b81d18bca 0xeb408a40bd827a)) (q (w 0x344062859b0ef6 0x30404341d382be 0x24043c10f06ee 0x1d4031808e8013) (w 0xa605380290092 0x48c01480fb0325 0x57c068858d017a 0xeb42f28115014e)))) (q (q (q (w 0x34409181d300de 0x12618b817c8053 0x1d6014827d054e 0x57c0df83e50011) (w 0x5bc2f1400984fa 0x24041802900ea 0x16dc2f6825d0066 0xaac03b85e7041e)) (q (w 0x57c2174009817a 0x724062822a8053 0x974246809901a2 0x21c2f3820f0b6e) (w 0x2406981fd0356 0xa413e82ab02be 0x174c06981d08013 0x17e400480cb02d2))) (q (q (w 0x2601c85d500aa 0x382014c0b508b1 0xa40704033821e 0xa60b2815f02c6) (w 0xe60c1858d01b9 0x57c090810f0145 0x151c285852880ab 0x5a03ac5c90e8a)) (q (w 0x179a00bc5b7076a 0x4ba03bc5b7001e 0x4ec06d4083812e 0x152043c0170b6e) (w 0x16da047c13d02f2 0x23e00b808f01b6 0xd84073850d0345 0x35c0b2813f0bca))))) (q (q (q (q (w 0x116204bc15f01b2 0x16c0c5813d03c6 0x824066802b0bda 0x7bc04b85c904aa) (w 0x3ac28485010566 0x9c407185410a8e 0x4c2ee85b70d0e 0x5c0478009035a)) (q (w 0xdda00bc4db010e 0x58404140878fb6 0xbd430840838dd2 0xeac0e6408f8bf2) (w 0x23c2f381a10322 0x5c2fc85b70baa 0x1b8c0488190811f 0x62c09d80f50756))) (q (q (w 0x3d40ad409180b6 0x59407283ab0bca 0x52c043409782be 0x49c050408782ca) (w 0x3d42c080828133 0x39404b80870322 0x24404c819702ca 0x23c14780770372)) (q (w 0xed40af85f90b6e 0x6140374017802e 0x179407e837680df 0x20ec26580838756) (w 0xc4c03b4087836a 0x1ba047c009002e 0x57c2ea842f01ea 0x179a037c017011e)))) (q (q (q (w 0x16dc037800f0626 0x4ac0ce400f802e 0x6b40d881c70bca 0x16c09e813b080a) (w 0x1a9a00bc009001e 0x7141308219007e 0xfe00782cf02ca 0xeac00580b90339)) (q (w 0x4ec02a81b1038e 0x1e62037c00f027a 0x101c219408f82be 0xcc228800a812f) (w 0x59407281c50a22 0x56400d409982be 0x101c08b83ef00c6 0x6cc01980390756))) (q (q (w 0x2240b281c50132 0x2a00dc00f02be 0xeac228830d003a 0x1bfc10186be803b) (w 0x16435340338026 0x4c4079837302a2 0xa340054059801e 0x167c23c81b500c7)) (q (w 0x179c12e81450fda 0x17242f68397061e 0x240af809900de 0xbdc02c40998bf2) (w 0xd9c1ec835c80b3 0x51c1bd84a68143 0x14ac2b580330142 0x141442284fb0ada))))))) (q (q (q (q (q (q (w 0x162c00a81af013e 0x5d42d5854f0ade 0xffc39283f7052e 0xdda00ac39704e2) (w 0x4c417b805900ba 0x17242f6801501e6 0x3c1da803f00de 0x69a00ac5df0bba)) (q (w 0x8040b280050002 0x1822000c3b502be 0x1574284818d0032 0x172436981bb0ab6) (w 0x179c0a1808b0002 0xed404c85df002a 0x17e4004800f01fe 0x10941e040018bba))) (q (q (w 0x12c02a81b10156 0x65404b8121036a 0xe2002c00f02be 0x172400285e7028a) (w 0x242fc80010036 0x4ac0d44001801e 0x4f409d8405035a 0x16007805b0316)) (q (w 0x39401480d900c5 0x17b200ac15f02ca 0x177400a8075000a 0x1600085f90012) (w 0x4fc10580950215 0x47c21285e506c2 0xa406c8199029e 0x3940078089023a)))) (q (q (q (w 0x243a285c902ca 0x1bc42f3401982be 0x16ac28280190037 0x177400285df009a) (w 0x1b5a002c0010bf2 0x179c2ee85c9036e 0x240008015061e 0xb3c0bd819e802b)) (q (w 0x3b200cc00f00a2 0x1d1426a86010b4e 0x17742e485df091a 0x40ca80190bf2) (w 0x54004828f001e 0x6c2ef4005800a 0x17e400280150002 0x6d2002c3130003))) (q (q (w 0xf426580830242 0x21a00ac15f050a 0x17b41cb871308f2 0x177c00b825d09aa) (w 0x179c0af85f90046 0x560008005002a 0x8a00bc039001d 0x5400b85f9028a)) (q (w 0x1400080090bce 0x5618b8000800b 0x8c2ef81b705b9 0x1400480150bf2) (w 0x160dc80018002 0x9740b983970bb1 0x2342e485e70bda 0x62c0de800f000a))))) (q (q (q (q (w 0x1600084a10386 0x17c1d0842b0d4d 0x59407280070296 0x14007815f0112) (w 0x24400040078002 0x11b40c3808e8013 0xf2c077812e802b 0x740c086370dd2)) (q (w 0x72a00bc3a9081a 0x57c00a40198192 0x2cc0e5800a802b 0xeac20687910322) (w 0x6e00780cb02be 0xeb408a80bb0095 0x43c06583c30ad2 0x16f200dc00f0036))) (q (q (w 0x25c00e815d022e 0x64005401d839a 0x103424a81910512 0x352014c00f0756) (w 0x4fc2f381ef00e2 0x4c2ee8005000e 0x57c00b83610baa 0x642c085df0012)) (q (w 0xeac0c8800f081a 0x5c414c40078002 0x11e406f86e30136 0x6dc12a87db0002) (w 0xd8400385c9002a 0x3c0af83ab002e 0x42ea8397000a 0x40e680090bda)))) (q (q (q (w 0x4404801a800b 0x1c002801c800f 0x16000800f02be 0x400280290399) (w 0xd7c0ff81488003 0x58a002c15f027a 0x15d4070400780da 0x30c41882a88013)) (q (w 0x3e0af80e10712 0x11c13f817d0471 0x2dc0b5800f03ba 0x7c0bb81f90016) (w 0x1b40038001059a 0x3c4018400f82ca 0x41a009c1c9017e 0x4d42f6401782ea))) (q (q (w 0xf842f883df0b6e 0x6600085ef07a6 0x18b409981ef005d 0xfe418785df0d1a) (w 0x19242fc80010bde 0x17742ea80010bde 0x76000804e8037 0x4e400280d30011)) (q (w 0x17bc316813d02be 0x6400d801d0002 0x2420085ec8013 0x642e4801b003a) (w 0x42f785f907f2 0x16dc09a862c8013 0x6600085ef014a 0x1774000820d0bdd)))))) (q (q (q (q (q (w 0x242e485e70bf2 0x175400485e70032 0x6600085ef0c92 0x132c06180c50025) (w 0x14316401382be 0x17e4009823b08f2 0x16dc00785c904a2 0x242f380a50152)) (q (w 0x2dc3cb80010bde 0x3e402040058032 0x427e85ee8037 0x6c2ef80050bda) (w 0x64054800f0b92 0x242f380a50b6e 0x1600085ef0bf2 0x4f41af83af0029))) (q (q (w 0x17c409a85b68013 0x42f783d307c2 0x19540048376801f 0x140008167001e) (w 0x1600085ef0c92 0x3e36b81c10109 0x64a009c27f0025 0x10cc03c81130336)) (q (w 0x561c185e1086e 0x66143812709d1 0x5fa00dc0d901d1 0x760b6805f0086) (w 0x2c1d987bb0321 0x1024274832d006e 0x1d0c00e801b06ee 0x52c03483150d4e)))) (q (q (q (w 0x6e4000815f02ca 0x2ec278401b8032 0x7e3c880f4803b 0xdda014c40902a5) (w 0x30c029402f82aa 0x402018c2cb0236 0xe741bb4033800a 0xde21c80050d4e)) (q (w 0x17bc2db80331141 0x50421940338002 0xe401780b08073 0xe60198005032a) (w 0x65401bc005006d 0x1a9a019c033000a 0x100c00b403d89ba 0xe400085ef015e))) (q (q (w 0x15e200bc5f90baa 0x5340a881890536 0x10e4353807300fe 0xe608d818f0282) (w 0x1401c818f006d 0x57c01c802f02be 0x8f2017c005002e 0x2b402b82f108ee)) (q (w 0x2cc232822d0016 0xf5c2f883af07a2 0xc3c18a86a701ee 0x57c1ba8791022a) (w 0x5c2db80010bde 0x1d341c681248073 0x401780390066 0x42f785b71142))))) (q (q (q (q (w 0xf408a8014805f 0x654165815f0f22 0x5c01780050006 0xc09480368007) (w 0x5c01781950062 0x177a001c001000a 0x17742ea80250d7a 0x50421c839f0bf2)) (q (w 0x179c05285b70b7a 0x1400085ef0006 0x1e4422c8118802b 0x5200bc3750152) (w 0x4f400b85d500fa 0x2942fc85dd02be 0x42f780030bce 0x5e0638080802b))) (q (q (w 0x18419580cf00d5 0xd2c2ae854f0b16 0x17c400b848d04b2 0x177c08183ef075e) (w 0x17742ea8271004a 0x179c05285b70bf2 0x17b400085ef0006 0x560028141002a)) (q (w 0x964006c0130019 0x17e400a80a9091a 0xc2f380a50b6e 0x1752009c0010bde) (w 0x16642e4401580fa 0x16ac0038563002f 0x54054873908b2 0x17741ba80130806)))) (q (q (q (w 0x179c00085ef014a 0x82003c5f90006 0xddc0aa800f018e 0x17742ea80250bbe) (w 0x16dc2de80070bf2 0x17bc00185e7014a 0x16da007c0050002 0x9642fc848d001a)) (q (w 0x17bc052800f0152 0x3600185e70002 0x442003c00706ed 0x57c0b2806d03ba) (w 0xac3c1400f8002 0xe6c2e4837101c2 0x57c09e809d00ce 0x1ce42d5851304b2))) (q (q (w 0x2942ee80150152 0x42f7800d0806 0x17e400280030bce 0x3c00b4007800e) (w 0x16ac2b185b704fe 0x177400a80a90e72 0x17bc0068403014a 0x17e400185e70002)) (q (w 0x540548519000e 0xc2f380a5001a 0x177400085ef0bf2 0x1e01480f48007) (w 0x6427285e7025a 0x140018001050e 0x14240048010801b 0x10c40cb854106ee))))))))) (q (q (q (q (q (w 0x16dc03b81b90036 0x742ee80010bde 0x175400680050006 0x1411880028013) (w 0x9540b886f6801f 0x6c18785c90bbe 0x13940e184790baa 0x242e584390726)) (q (w 0x4600280030812 0x179c12c81710861 0x172c21c83930022 0x102427284790386) (w 0x1400180010bde 0x242ee85d5001a 0x14001801d06ee 0x29400785b68013))) (q (q (w 0xc00481570bce 0xe00080050bde 0x8ac0d540058626 0xecc07a400983fa) (w 0xa240f581910292 0x38400f8114801b 0x119c1d2400f8146 0xb42d64011822a)) (q (w 0xc01180010bde 0x17e42ea80050bce 0xc0a7803a8027 0x5e0dc8012802b) (w 0x2c1dc833d0be1 0x57c0a481a50362 0x5c03b80130386 0x17bc32480010baa)))) (q (q (q (w 0xd4272400b8002 0x2e00981c30016 0x1141e983df0029 0x12b200ac0010bde) (w 0x109c1f382210732 0x14f4009847901ea 0x94408285470a16 0x1bdc300855f0ef2)) (q (w 0x542f385d50016 0x43200ac0030046 0x28c01383b903fa 0xc5c2ef80150292) (w 0x57c1b1813d001a 0x8c10080130002 0x17bc324800b0006 0x1c272400d8002))) (q (q (w 0x175400c828700ee 0x4da003c00d0026 0x1c002866d062e 0x3400580130006) (w 0x16dc19d862c800f 0x17bc00285e7014a 0x2e00180070002 0xdfc2d581ef040d)) (q (w 0x6b408a804d074a 0x16f406285d30bbe 0x2a412a85f90186 0x9f40e780230016) (w 0x179c05285b70586 0x1c00085ef000a 0xb0c0e780490006 0x179c05285b70152))))) (q (q (w 0x9f400085ef000a 0x1ea002c003000e 0x362e58065073e 0x442e980090211) (w 0x17c0068357001e 0xba40058269003a 0x5a42e081cf0636 0x2942db80a90586)) (w 0x9f400280930bce 0x8c1008007051e 0x40af80030bde 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h63 h64 h111 h117 h120 h122 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2806 119)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z970,Z2346,(R u1 Z15 1)⟩,⟨Z386,(R u121 Z1270 121),Z2760,Z386⟩,⟨(R u44 Z564 44),Z1545,Z3335,(R u44 Z564 44)⟩,⟨Z791,(R u101 Z1932 101),Z3763,Z791⟩⟩,⟨⟨(R u65 Z68 65),Z1032,Z2373,(R u65 Z68 65)⟩,⟨Z450,(R Z1336 u122 122),(R (R Z2800 u117 117) u120 120),Z450⟩,⟨(R Z621 u5 5),(R (R (R Z1627 u28 28) u30 30) u31 31),Z3469,(R Z621 u5 5)⟩,⟨(R u1 Z817 1),(R (R Z2058 u103 103) u120 120),Z3873,(R u1 Z817 1)⟩⟩,⟨⟨Z185,Z1126,(R u121 (R u115 Z2516 115) 121),Z185⟩,⟨Z477,Z1422,(R u57 Z2927 57),Z477⟩,⟨Z685,Z1732,Z3563,Z685⟩,⟨Z881,(R (R Z2167 u108 108) u122 122),Z3982,Z881⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1219,(R Z2592 u122 122),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z500,(R Z1498 u125 125),(R (R Z3183 u30 30) u58 58),Z500⟩,⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3617,(R u95 (R u71 Z745 71) 95)⟩,⟨Z906,(R u44 Z2236 44),Z4067,Z906⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z996 u28 28) u52 52),Z2358,(R u65 Z31 65)⟩,⟨(R u1 Z398 1),(R u121 Z1277 121),(R u56 Z2766 56),(R u1 Z398 1)⟩,⟨Z575,Z1550,Z3375,Z575⟩,⟨Z797,(R u101 Z1937 101),Z3783,Z797⟩⟩,⟨⟨Z87,(R (R (R Z1072 u69 69) u87 87) u117 117),Z2380,Z87⟩,⟨Z456,(R Z1340 u122 122),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z456⟩,⟨Z632,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3495,Z632⟩,⟨(R u65 Z851 65),(R u121 Z2093 121),Z3877,(R u65 Z851 65)⟩⟩,⟨⟨(R Z192 u67 67),Z1182,Z2548,(R Z192 u67 67)⟩,⟨Z481,Z1431,(R u121 Z2944 121),Z481⟩,⟨Z700,Z1750,Z3569,Z700⟩,⟨Z887,(R (R (R Z2217 u108 108) u111 111) u123 123),(R (R Z3996 u60 60) u124 124),Z887⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1230 u87 87) u120 120),(R u119 (R u115 Z2632 115) 119),(R u7 Z335 7)⟩,⟨Z522,Z1533,(R (R (R Z3207 u122 122) u125 125) u128 128),Z522⟩,⟨Z762,Z1845,Z3635,Z762⟩,⟨Z910,(R u37 Z2285 37),Z4077,Z910⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1017,Z2365,(R u1 Z39 1)⟩,⟨(R u65 Z421 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2770,(R u65 Z421 65)⟩,⟨(R Z597 u108 108),(R u95 Z1585 95),Z3395,(R Z597 u108 108)⟩,⟨Z801,Z1957,Z3830,Z801⟩⟩,⟨⟨Z159,(R Z1098 u30 30),(R (R Z2483 u108 108) u111 111),Z159⟩,⟨Z460,(R (R Z1364 u28 28) u31 31),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z460⟩,⟨(R Z647 u69 69),(R Z1658 u128 128),Z3510,(R Z647 u69 69)⟩,⟨Z868,(R u121 Z2106 121),Z3942,Z868⟩⟩,⟨⟨Z267,Z1193,(R Z2566 u58 58),Z267⟩,⟨Z485,(R Z1443 u124 124),(R u57 Z3110 57),Z485⟩,⟨Z704,Z1754,Z3575,Z704⟩,⟨Z895,(R (R Z2222 u111 111) u123 123),Z4022,Z895⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z1239 57),(R u115 Z2677 115),(R u71 Z363 71)⟩,⟨Z529,Z1537,Z3318,Z529⟩,⟨Z772,(R Z1870 u108 108),Z3661,Z772⟩,⟨Z919,Z2329,(R (R Z4144 u60 60) u124 124),Z919⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1022,Z2369,(R u1 Z45 1)⟩,⟨Z436,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2796,Z436⟩,⟨Z605,(R u127 (R u95 Z1595 95) 127),Z3434,Z605⟩,⟨Z805,(R u56 Z2031 56),Z3854,Z805⟩⟩,⟨⟨Z181,Z1117,(R (R Z2487 u108 108) u128 128),Z181⟩,⟨Z470,(R u95 Z1378 95),(R u57 Z2922 57),Z470⟩,⟨Z657,Z1726,Z3528,Z657⟩,⟨Z877,Z2152,Z3958,Z877⟩⟩,⟨⟨Z287,(R u56 Z1197 56),Z2586,Z287⟩,⟨Z493,(R (R Z1469 u30 30) u31 31),(R u57 Z3124 57),Z493⟩,⟨(R u71 Z733 71),(R Z1761 u97 97),Z3613,(R u71 Z733 71)⟩,⟨Z902,(R u44 Z2228 44),Z4035,Z902⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z1248 57),Z2753,(R u71 Z367 71)⟩,⟨(R Z541 u67 67),Z1541,Z3325,(R Z541 u67 67)⟩,⟨Z778,(R u37 Z1906 37),Z3670,Z778⟩,⟨(R u115 Z947 115),Z2341,(R (R Z4165 u60 60) u124 124),(R u115 Z947 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z973,Z2348,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z387,(R u121 Z1271 121),Z2762,Z387⟩,⟨(R Z567 u28 28),Z1546,Z3337,(R Z567 u28 28)⟩,⟨Z794,(R u101 Z1933 101),Z3776,Z794⟩⟩,⟨⟨(R u65 Z69 65),Z1038,Z2374,(R u65 Z69 65)⟩,⟨Z452,(R Z1337 u122 122),(R (R Z2802 u117 117) u120 120),Z452⟩,⟨(R Z625 u5 5),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3488,(R Z625 u5 5)⟩,⟨(R u1 Z823 1),(R (R Z2060 u103 103) u120 120),Z3874,(R u1 Z823 1)⟩⟩,⟨⟨Z186,Z1127,(R u121 Z2523 121),Z186⟩,⟨Z478,Z1423,(R (R u57 Z2929 57) u58 58),Z478⟩,⟨Z690,(R Z1734 u33 33),Z3564,Z690⟩,⟨Z882,(R Z2168 u122 122),Z3984,Z882⟩⟩,⟨⟨(R u71 Z320 71),Z1220,(R Z2593 u122 122),(R u71 Z320 71)⟩,⟨Z503,Z1530,(R (R (R Z3184 u30 30) u58 58) u64 64),Z503⟩,⟨(R u95 (R u71 Z748 71) 95),Z1818,Z3619,(R u95 (R u71 Z748 71) 95)⟩,⟨Z907,(R u44 Z2238 44),Z4070,Z907⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z999,Z2359,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z410,(R u121 Z1279 121),(R u56 Z2767 56),Z410⟩,⟨Z593,Z1551,Z3382,Z593⟩,⟨Z798,(R u101 Z1938 101),Z3827,Z798⟩⟩,⟨⟨Z141,(R (R (R Z1073 u69 69) u87 87) u117 117),Z2435,Z141⟩,⟨Z457,Z1341,(R u56 (R (R Z2882 u52 52) u55 55) 56),Z457⟩,⟨Z635,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3500,Z635⟩,⟨Z859,(R u121 Z2096 121),Z3879,Z859⟩⟩,⟨⟨Z247,Z1184,(R (R Z2562 u52 52) u58 58),Z247⟩,⟨Z482,Z1432,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z482⟩,⟨Z701,Z1751,Z3570,Z701⟩,⟨Z891,(R (R (R Z2219 u108 108) u111 111) u123 123),Z4002,Z891⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1232 u87 87) u120 120),(R u119 (R u115 Z2639 115) 119),(R u7 Z343 7)⟩,⟨Z523,Z1534,(R (R Z3208 u125 125) u128 128),Z523⟩,⟨Z764,(R Z1865 u108 108),Z3641,Z764⟩,⟨Z911,(R u101 Z2311 101),Z4108,Z911⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1018,Z2366,(R u1 Z42 1)⟩,⟨(R u65 Z422 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2771,(R u65 Z422 65)⟩,⟨(R Z598 u108 108),(R u127 (R u95 Z1586 95) 127),Z3408,(R Z598 u108 108)⟩,⟨Z802,Z2011,Z3832,Z802⟩⟩,⟨⟨Z161,(R Z1102 u30 30),(R (R (R Z2484 u108 108) u111 111) u128 128),Z161⟩,⟨Z462,(R Z1365 u28 28),(R u57 Z2919 57),Z462⟩,⟨(R Z649 u69 69),Z1712,Z3512,(R Z649 u69 69)⟩,⟨Z869,(R u121 Z2109 121),Z3945,Z869⟩⟩,⟨⟨(R Z269 u5 5),Z1194,(R (R Z2567 u52 52) u58 58),(R Z269 u5 5)⟩,⟨Z486,(R Z1445 u124 124),(R u57 Z3111 57),Z486⟩,⟨(R u7 Z707 7),Z1755,Z3589,(R u7 Z707 7)⟩,⟨Z897,(R u44 Z2224 44),Z4028,Z897⟩⟩,⟨⟨(R u71 Z364 71),(R u57 Z1242 57),(R u115 Z2683 115),(R u71 Z364 71)⟩,⟨Z535,Z1538,Z3319,Z535⟩,⟨Z774,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3663,Z774⟩,⟨Z922,Z2332,(R (R Z4150 u60 60) u124 124),Z922⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1023,Z2370,(R u65 Z63 65)⟩,⟨Z440,Z1317,Z2797,Z440⟩,⟨Z606,(R u127 (R u95 Z1598 95) 127),Z3449,Z606⟩,⟨Z809,Z2048,Z3861,Z809⟩⟩,⟨⟨Z182,Z1122,Z2488,Z182⟩,⟨Z472,(R u95 Z1379 95),(R u57 Z2923 57),Z472⟩,⟨(R Z675 u30 30),Z1727,Z3530,(R Z675 u30 30)⟩,⟨Z878,Z2161,(R (R Z3977 u60 60) u124 124),Z878⟩⟩,⟨⟨Z290,Z1199,(R Z2588 u122 122),Z290⟩,⟨Z496,(R (R Z1470 u30 30) u31 31),Z3158,Z496⟩,⟨(R u71 Z736 71),(R Z1763 u97 97),Z3614,(R u71 Z736 71)⟩,⟨Z903,(R u44 Z2230 44),Z4044,Z903⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z1251 57),(R u56 Z2754 56),(R u71 Z368 71)⟩,⟨(R Z544 u67 67),Z1542,Z3327,(R Z544 u67 67)⟩,⟨Z780,(R u37 Z1911 37),Z3710,Z780⟩,⟨(R u115 Z952 115),Z2342,(R u115 Z952 115),(R u115 Z952 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z992 u28 28) u52 52),Z2349,(R u65 Z21 65)⟩,⟨(R u1 Z389 1),(R u121 Z1274 121),(R u56 Z2764 56),(R u1 Z389 1)⟩,⟨Z573,Z1547,Z3339,Z573⟩,⟨Z795,(R u101 Z1934 101),Z3778,Z795⟩⟩,⟨⟨(R u65 Z70 65),(R Z1046 u5 5),Z2375,(R u65 Z70 65)⟩,⟨Z453,(R Z1338 u122 122),(R (R Z2803 u117 117) u120 120),Z453⟩,⟨Z629,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3489,Z629⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),Z3875,(R u65 Z840 65)⟩⟩,⟨⟨Z187,Z1128,(R u121 (R u115 Z2529 115) 121),Z187⟩,⟨Z479,Z1426,(R u121 Z2942 121),Z479⟩,⟨Z697,(R Z1737 u33 33),Z3566,Z697⟩,⟨Z884,(R (R Z2169 u108 108) u122 122),Z3990,Z884⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z1222,(R u119 (R u115 Z2626 115) 119),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨Z505,Z1531,(R (R (R Z3205 u122 122) u125 125) u128 128),Z505⟩,⟨Z758,(R u44 Z1833 44),Z3620,Z758⟩,⟨Z908,(R u44 Z2241 44),Z4073,Z908⟩⟩⟩,⟨⟨⟨Z35,Z1014,Z2361,Z35⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),(R u56 Z2768 56),(R u65 Z415 65)⟩,⟨(R Z595 u108 108),(R u95 Z1582 95),Z3384,(R Z595 u108 108)⟩,⟨Z799,(R u101 Z1939 101),Z3828,Z799⟩⟩,⟨⟨Z155,(R (R (R Z1075 u69 69) u87 87) u117 117),(R u44 Z2453 44),Z155⟩,⟨Z458,(R (R Z1362 u28 28) u31 31),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z458⟩,⟨Z641,(R u95 Z1633 95),Z3501,Z641⟩,⟨Z864,(R u121 Z2100 121),Z3881,Z864⟩⟩,⟨⟨Z259,Z1187,(R (R Z2563 u52 52) u58 58),Z259⟩,⟨Z483,Z1434,(R u57 Z3015 57),Z483⟩,⟨Z702,Z1752,Z3572,Z702⟩,⟨Z892,(R (R Z2220 u108 108) u123 123),Z4011,Z892⟩⟩,⟨⟨Z360,(R (R Z1233 u87 87) u120 120),(R (R u115 Z2644 115) u123 123),Z360⟩,⟨Z525,Z1535,(R (R Z3209 u122 122) u125 125),Z525⟩,⟨Z768,(R Z1868 u108 108),Z3644,Z768⟩,⟨Z915,(R u101 Z2320 101),(R (R Z4111 u60 60) u124 124),Z915⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1020,Z2367,(R u1 Z43 1)⟩,⟨(R u65 Z427 65),(R (R Z1312 u28 28) u58 58),Z2772,(R u65 Z427 65)⟩,⟨Z599,(R u127 (R u95 Z1589 95) 127),Z3412,Z599⟩,⟨Z803,(R u56 Z2025 56),Z3835,Z803⟩⟩,⟨⟨Z178,Z1111,(R (R Z2485 u111 111) u128 128),Z178⟩,⟨Z467,(R (R Z1366 u28 28) u31 31),(R u57 Z2920 57),Z467⟩,⟨(R Z651 u69 69),Z1723,Z3515,(R Z651 u69 69)⟩,⟨Z873,Z2117,Z3954,Z873⟩⟩,⟨⟨(R Z270 u5 5),(R u56 Z1195 56),Z2579,(R Z270 u5 5)⟩,⟨Z487,(R Z1446 u124 124),(R u57 Z3112 57),Z487⟩,⟨(R u7 Z710 7),Z1758,Z3591,(R u7 Z710 7)⟩,⟨Z899,(R u44 Z2225 44),(R (R Z4031 u60 60) u124 124),Z899⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1244 57),Z2689,(R u71 Z365 71)⟩,⟨Z538,Z1539,Z3321,Z538⟩,⟨Z775,(R u101 Z1891 101),Z3665,Z775⟩,⟨(R (R Z940 u3 3) u51 51),Z2335,Z4151,(R (R Z940 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1025,Z2371,(R u65 Z64 65)⟩,⟨Z443,Z1319,Z2798,Z443⟩,⟨Z609,(R u95 (R Z1600 u87 87) 95),Z3452,Z609⟩,⟨Z811,Z2052,Z3866,Z811⟩⟩,⟨⟨Z183,Z1123,(R u57 Z2493 57),Z183⟩,⟨Z473,(R Z1391 u123 123),(R u57 Z2925 57),Z473⟩,⟨(R Z678 u30 30),Z1728,Z3531,(R Z678 u30 30)⟩,⟨Z879,(R (R Z2164 u108 108) u122 122),Z3978,Z879⟩⟩,⟨⟨Z293,(R u56 Z1200 56),(R Z2589 u122 122),Z293⟩,⟨Z497,(R (R Z1471 u30 30) u31 31),(R (R (R Z3180 u30 30) u58 58) u64 64),Z497⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z3615,(R u95 (R u71 Z739 71) 95)⟩,⟨Z904,(R u44 Z2232 44),(R (R Z4047 u60 60) u124 124),Z904⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1265 121),(R u56 Z2755 56),(R u71 Z369 71)⟩,⟨(R Z545 u67 67),Z1543,Z3331,(R Z545 u67 67)⟩,⟨Z788,(R u37 Z1912 37),Z3713,Z788⟩,⟨(R u115 Z958 115),Z2343,(R u115 Z958 115),(R u115 Z958 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z993 u52 52),Z2356,(R u65 Z22 65)⟩,⟨(R u1 Z392 1),(R u121 Z1276 121),(R u56 Z2765 56),(R u1 Z392 1)⟩,⟨Z574,Z1548,Z3372,Z574⟩,⟨Z796,(R u101 Z1936 101),Z3780,Z796⟩⟩,⟨⟨(R u65 Z71 65),Z1054,Z2376,(R u65 Z71 65)⟩,⟨Z454,(R Z1339 u122 122),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z454⟩,⟨Z631,(R (R (R Z1630 u30 30) u31 31) u64 64),Z3491,Z631⟩,⟨(R u65 Z845 65),(R u57 Z2080 57),Z3876,(R u65 Z845 65)⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1141 7),Z2541,(R Z189 u67 67)⟩,⟨Z480,Z1428,(R u121 Z2943 121),Z480⟩,⟨Z699,Z1749,Z3568,Z699⟩,⟨Z885,Z2170,Z3993,Z885⟩⟩,⟨⟨Z334,Z1225,(R u119 (R u115 Z2627 115) 119),Z334⟩,⟨Z512,Z1532,(R (R (R Z3206 u122 122) u125 125) u128 128),Z512⟩,⟨Z761,(R Z1841 u52 52),Z3632,Z761⟩,⟨Z909,Z2276,(R (R Z4076 u60 60) u124 124),Z909⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1016,Z2362,(R u1 Z36 1)⟩,⟨(R u65 Z418 65),Z1288,(R u56 Z2769 56),(R u65 Z418 65)⟩,⟨(R Z596 u108 108),(R u127 (R u95 Z1583 95) 127),Z3385,(R Z596 u108 108)⟩,⟨Z800,(R u101 Z1941 101),Z3829,Z800⟩⟩,⟨⟨Z158,Z1076,(R (R (R Z2482 u108 108) u111 111) u128 128),Z158⟩,⟨Z459,(R (R Z1363 u28 28) u31 31),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z459⟩,⟨(R Z646 u69 69),(R u95 Z1638 95),Z3509,(R Z646 u69 69)⟩,⟨Z866,(R u121 Z2102 121),Z3940,Z866⟩⟩,⟨⟨Z261,(R u56 Z1191 56),(R (R Z2565 u52 52) u58 58),Z261⟩,⟨Z484,Z1437,(R (R (R Z3024 u51 51) u60 60) u63 63),Z484⟩,⟨Z703,Z1753,Z3574,Z703⟩,⟨Z894,(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z4014 u60 60) u124 124),Z894⟩⟩,⟨⟨(R u71 Z362 71),Z1235,(R u115 Z2676 115),(R u71 Z362 71)⟩,⟨Z526,Z1536,Z3317,Z526⟩,⟨Z770,(R Z1869 u108 108),Z3653,Z770⟩,⟨Z917,(R (R Z2325 u111 111) u125 125),(R (R Z4137 u60 60) u124 124),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1021,Z2368,(R u1 Z44 1)⟩,⟨(R u65 Z430 65),(R (R Z1313 u30 30) u58 58),Z2773,(R u65 Z430 65)⟩,⟨Z602,(R u127 (R u95 Z1592 95) 127),Z3415,Z602⟩,⟨Z804,(R u56 Z2028 56),Z3852,Z804⟩⟩,⟨⟨Z179,Z1115,(R (R (R Z2486 u108 108) u111 111) u128 128),Z179⟩,⟨Z469,(R Z1367 u31 31),(R u57 Z2921 57),Z469⟩,⟨Z652,Z1724,Z3524,Z652⟩,⟨Z875,(R Z2142 u58 58),(R (R Z3957 u60 60) u124 124),Z875⟩⟩,⟨⟨Z285,Z1196,Z2583,Z285⟩,⟨Z491,(R (R Z1468 u30 30) u31 31),(R u57 Z3123 57),Z491⟩,⟨(R u7 Z716 7),(R Z1760 u97 97),Z3593,(R u7 Z716 7)⟩,⟨Z901,(R u44 Z2227 44),Z4034,Z901⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z1245 57),(R u37 Z2710 37),(R u71 Z366 71)⟩,⟨(R Z540 u67 67),Z1540,Z3322,(R Z540 u67 67)⟩,⟨Z777,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3668,Z777⟩,⟨Z945,Z2339,(R (R Z4155 u60 60) u124 124),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1028,Z2372,(R u65 Z65 65)⟩,⟨Z446,Z1322,Z2799,Z446⟩,⟨Z615,Z1606,Z3456,Z615⟩,⟨(R u1 Z814 1),Z2055,Z3868,(R u1 Z814 1)⟩⟩,⟨⟨Z184,Z1124,(R u57 Z2497 57),Z184⟩,⟨Z476,Z1421,(R u57 Z2926 57),Z476⟩,⟨Z681,Z1729,Z3534,Z681⟩,⟨Z880,(R (R Z2166 u108 108) u122 122),Z3981,Z880⟩⟩,⟨⟨(R Z298 u69 69),(R u56 Z1202 56),(R Z2591 u122 122),(R Z298 u69 69)⟩,⟨Z499,(R u95 Z1476 95),(R (R (R Z3181 u30 30) u58 58) u64 64),Z499⟩,⟨(R u71 Z742 71),(R u115 Z1799 115),Z3616,(R u71 Z742 71)⟩,⟨Z905,(R u44 Z2234 44),(R (R Z4062 u60 60) u124 124),Z905⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1268 121),Z2758,(R u71 Z370 71)⟩,⟨Z546,Z1544,Z3333,Z546⟩,⟨Z790,(R u37 Z1913 37),Z3756,Z790⟩,⟨(R (R Z964 u67 67) u87 87),Z2345,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
