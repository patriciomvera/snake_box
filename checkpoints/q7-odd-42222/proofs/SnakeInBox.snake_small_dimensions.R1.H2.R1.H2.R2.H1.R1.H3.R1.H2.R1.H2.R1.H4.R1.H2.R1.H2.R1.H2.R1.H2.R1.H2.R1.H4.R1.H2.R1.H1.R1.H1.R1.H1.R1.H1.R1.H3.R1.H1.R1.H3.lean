import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94569274638376) (lf 155653) (lf 155653)) (lf 11068532859376786243596) (lf 8265082710607389065360) (lf 139105000063196)) (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 169328347856916) (lf 68725718605909) (lf 3195179)) (node (lf 32437539397651) (lf 139100905971885) (lf 1603340847750594596) (lf 3277149)) (node (lf 29139809902627) (lf 40136939708425) (lf 7449960551) (lf 11543085063))) (node (node (node (lf 1630343) (lf 100067101294636) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 1531274456545771588) (lf 3416479)) (node (node (lf 15944596496389) (lf 16107724912) (lf 15944596496389) (lf 15944596496389)) (lf 1107986675685277862) (lf 123709890928845) (lf 3506487)) (node (lf 8117414157133615939724) (lf 11732417493144888000542) (lf 135255904018598) (lf 3359079)) (node (lf 1368103) (lf 876611) (lf 132507124990128) (lf 14227767303))) (node (node (node (lf 900803498022609030) (lf 109963242962996) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446953) (lf 1540282755446358038) (lf 3326223)) (node (node (lf 17044108140563) (lf 15435874383) (lf 17044108140563) (lf 17044108140563)) (lf 12953526453) (lf 6376087639) (lf 3211591)) (node (lf 35736342749213) (lf 1614019) (lf 62129722662957) (lf 3457393)) (node (lf 1035923583082487942) (lf 14027432133) (lf 137455463973042) (lf 94568200896536))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 7084346957107568115856) (lf 14564368537) (lf 3391773)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 106115557187757) (lf 123709622460577) (lf 3244369)) (node (lf 106113677910173) (lf 125908377215173) (lf 139104396091597) (lf 3473789)) (node (lf 101166882300040) (lf 1958095) (lf 8389615675) (lf 94568469331996)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488486540) (lf 6107603027) (lf 139104060407996)) (node (node (lf 11879587985) (lf 1695939) (lf 11879587985) (lf 11879587985)) (lf 103366442524850) (lf 68725987057749) (lf 3522861)) (node (lf 102815008792731) (lf 532539) (lf 15839568068) (lf 3408225)) (node (lf 55528894275619) (lf 1477220814650114056) (lf 1076488969238724782) (lf 12214255623))) (node (node (node (lf 40134925950981) (lf 11543371820) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622125) (lf 1531274456545656852) (lf 3547567)) (node (node (lf 46730922074117) (lf 116561655005256) (lf 46730922074117) (lf 46730922074117)) (lf 1107986125593821334) (lf 139103053717709) (lf 3326271)) (node (lf 2080595991) (lf 106115557105825) (lf 7449976939) (lf 3506535)) (node (lf 56628003282983) (lf 1925325) (lf 1007699) (lf 15033171975))) (node (node (node (lf 42334217805837) (lf 123157382692916) (lf 42334217805837) (lf 42334217805837)) (lf 91882494582086001678942224) (lf 8191327264458147414166) (lf 3211543)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 106115288604825) (lf 1004422578034032798) (lf 3408201)) (node (lf 53330676293663) (lf 46734412161093) (lf 68726792429645) (lf 3391859)) (node (lf 22542605918217) (lf 14832738501) (lf 16577781975) (lf 105563317338136))) (node (node (node (lf 927837191354318982) (lf 131953610063926) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 8265118743802991411352) (lf 3359011)) (node (node (lf 1261025489527685140) (lf 131956831289446) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916399665309) (lf 1013431976714698912) (lf 3391829)) (node (lf 123705863938201) (lf 1026937276964839618) (lf 139104127590573) (lf 3383707)) (node (lf 58826892337187) (lf 62128917192781) (lf 8255135803) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 401455) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 68725987057693) (lf 3391797)) (node (lf 1286173) (lf 532511) (lf 15839568068) (lf 3514795)) (node (lf 29139809902597) (lf 7969930299079227113608) (lf 62129856716849) (lf 12886007872))) (node (node (node (lf 40134926082057) (lf 125355869110316) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 119311307415701) (lf 3293449)) (node (node (lf 46732801187861) (lf 126457259802696) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719529) (lf 8265136760400524181660) (lf 3440961)) (node (lf 10805829787) (lf 106115489988768) (lf 1941613) (lf 3195245)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 679987) (lf 15435874311))) (node (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 119311441764553) (lf 3375385)) (node (node (lf 84022336846697872777953286) (lf 138552693194836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084382990303170461848) (lf 53332555735073) (lf 3539273)) (node (lf 35736342732817) (lf 55530236715013) (lf 110016824881924623630434348) (lf 3252619)) (node (lf 1333088032240467976) (lf 15906480269) (lf 2015416) (lf 10201194520))) (node (node (node (lf 5435957261) (lf 13893058618) (lf 5435957261) (lf 5435957261)) (lf 3691405331) (lf 14967087323) (lf 3227943)) (node (lf 119307817394327) (lf 139100906021021) (lf 7181475939) (lf 3539285)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 8855504637150434525356) (lf 3506559)) (node (lf 102816082665643) (lf 62128917192721) (lf 16846250171) (lf 10469629980)))) (node (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 7449468967) (lf 1744981) (lf 3285391)) (node (node (lf 29138736029715) (lf 15302418532) (lf 29138736029715) (lf 29138736029715)) (lf 1396146124410372118) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 88521223397517) (lf 483375) (lf 1612349146651181094) (lf 3424613)) (node (lf 55528894341157) (lf 972891882211803272) (lf 13577312605488510795824) (lf 13422362631))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 990909030104334484) (lf 3211535)) (node (node (lf 117110136348821) (lf 14228774996) (lf 117110136348821) (lf 117110136348821)) (lf 12416639145) (lf 6510338139) (lf 3547567)) (node (lf 14966579355) (lf 565315) (lf 59930565189677) (lf 3309935)) (node (lf 127005338443943) (lf 6241755205) (lf 2023603) (lf 16912449543))) (node (node (node (lf 647199) (lf 13087719478) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 14564384921) (lf 3490073)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 1126003273486450858) (lf 1585320401457250336) (lf 3260747)) (node (lf 53328528744465) (lf 97926681079912863791333380) (lf 139104127639781) (lf 3375485)) (node (lf 101166882300070) (lf 909391) (lf 2056315) (lf 126454038577176))) (node (node (node (lf 3288604689) (lf 109964048269376) (lf 3288604689) (lf 3288604689)) (lf 12550856883) (lf 1810525) (lf 3424553)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 1876069) (lf 3473751)) (node (lf 2617548835) (lf 8486430125394151096454) (lf 7584211051) (lf 10469212167)) (node (lf 26941055131685) (lf 132505178579145) (lf 208915598884972) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390292621) (lf 8855378520966094717072) (lf 139105000063164)) (node (node (lf 10805715081) (lf 13422362691) (lf 10805715081) (lf 10805715081)) (lf 1387137825643986964) (lf 51133398294557) (lf 3309867)) (node (lf 50031738724379) (lf 139100905971869) (lf 1603336999258325028) (lf 3318163)) (node (lf 55528088969251) (lf 44535120437257) (lf 110620845065368920025317422) (lf 11543830572))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 1531274456545771540) (lf 3449251)) (node (node (lf 29139004497941) (lf 16912449603) (lf 29139004497941) (lf 29139004497941)) (lf 1107986675685277846) (lf 139103322218709) (lf 3522871)) (node (lf 8117414157133615890572) (lf 1581121) (lf 130857387475110) (lf 3408231)) (node (lf 30239321546787) (lf 12175328519692063703106) (lf 132507124760752) (lf 14228185172))) (node (node (node (lf 1155085) (lf 12080242740) (lf 1155085) (lf 1155085)) (lf 62125695639569) (lf 1540278906820018198) (lf 3457297)) (node (node (lf 30238247673875) (lf 16107044943) (lf 30238247673875) (lf 30238247673875)) (lf 101716973658265) (lf 6376054815) (lf 3227975)) (node (lf 53328528793629) (lf 1630403) (lf 68727060930637) (lf 3482023)) (node (lf 1035927981531652230) (lf 14832771277) (lf 2023655) (lf 98966247473176))) (node (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 15101272265) (lf 3490077)) (node (node (lf 13745439023113) (lf 126459138850916) (lf 13745439023113) (lf 13745439023113)) (lf 106115557187741) (lf 1013431976714764496) (lf 3342673)) (node (lf 106113677910169) (lf 125908377247941) (lf 139104396091565) (lf 3506557)) (node (lf 32438747504683) (lf 1712209) (lf 1007723) (lf 98966515908636)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 1062952877965025420) (lf 5704933395) (lf 909407)) (node (node (lf 14027071633) (lf 14227767363) (lf 14027071633) (lf 14027071633)) (lf 846777897163571348) (lf 53332555767837) (lf 3178801)) (node (lf 120409073885339) (lf 4362526767) (lf 1933541) (lf 3440993)) (node (lf 29140078370853) (lf 1477224663142154248) (lf 1974385) (lf 12214919222))) (node (node (node (lf 22541666230281) (lf 116559775957036) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688749) (lf 119311307530437) (lf 3178761)) (node (node (lf 46732801155093) (lf 117661166649416) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 139103053717661) (lf 3350935)) (node (lf 253975) (lf 869298094524989600) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 56628540153895) (lf 1794243) (lf 1007667) (lf 15033491552))) (node (node (node (lf 9887797112474236461060) (lf 125356405981236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783085) (lf 9076798002144061571222) (lf 3227927)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 12953526441) (lf 1843297) (lf 3424585)) (node (lf 18143888220177) (lf 55530505183301) (lf 68726792429613) (lf 3424627)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 16577781943) (lf 10201096216))) (node (node (node (lf 1140957193) (lf 138550679928886) (lf 1140957193) (lf 1140957193)) (lf 3557187603) (lf 6376104027) (lf 3522851)) (node (node (lf 1261021641035644936) (lf 138553901154406) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100906021045) (lf 1013431976446263456) (lf 3424597)) (node (lf 106113677893777) (lf 1630279) (lf 130307497500845) (lf 3408255)) (node (lf 58827831877675) (lf 62128917192777) (lf 16980599019) (lf 10469531676)))) (node (node (node (node (lf 73735) (lf 117659019165736) (lf 73735) (lf 73735)) (lf 7449485359) (lf 14430150867) (lf 3195139)) (node (node (lf 3422773267) (lf 15033172035) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 68725718556749) (lf 3424565)) (node (lf 10477894764999764770828) (lf 3959873583) (lf 15839568068) (lf 3539297)) (node (lf 55528894308389) (lf 936859236700815496) (lf 62129722499121) (lf 1597447))) (node (node (node (lf 79790579942186610048679940) (lf 126455380754476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416605737) (lf 990910679573217476) (lf 3178765)) (node (node (lf 46732801122309) (lf 131954818023496) (lf 46732801122309) (lf 46732801122309)) (lf 106115288719513) (lf 9298154428528259072156) (lf 3473729)) (node (lf 10805829783) (lf 106115221553312) (lf 62129722712165) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 1666398938913718322) (lf 15436144742))) (node (node (node (lf 112161729937549) (lf 102266795671606) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766697) (lf 14564384981) (lf 3408153)) (node (node (lf 84023517438318590189256710) (lf 123159664394326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 1585320401457348688) (lf 3162443)) (node (lf 53328528777233) (lf 55531042086981) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 1333091880732508168) (lf 663631) (lf 16510550200) (lf 116558433779736))) (node (node (node (lf 2214731785) (lf 117660227125306) (lf 2214731785) (lf 2214731785)) (lf 3959840803) (lf 16846151899) (lf 3309863)) (node (lf 119307817394325) (lf 106115557138605) (lf 6778806307) (lf 3359063)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 9298240007367613317292) (lf 3539327)) (node (lf 129205167038635) (lf 101553310987325458780586000) (lf 16846119099) (lf 116558702215196)))) (node (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 909359) (lf 51132995625029) (lf 3293443)) (node (node (lf 46730922074131) (lf 15435874371) (lf 46730922074131) (lf 46730922074131)) (lf 101717107957927) (lf 123709890978005) (lf 3359031)) (node (lf 103914654638229) (lf 483359) (lf 1612345298024710182) (lf 3457381)) (node (lf 55528357404677) (lf 647245) (lf 1657386792661942320) (lf 13422878792))) (node (node (node (lf 110512261177481) (lf 105565196386356) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 990910679573102740) (lf 3244303)) (node (node (lf 98966516727957) (lf 14362001487) (lf 98966516727957) (lf 98966516727957)) (lf 12416639129) (lf 6510338135) (lf 3178821)) (node (lf 14966579351) (lf 581699) (lf 68726792478765) (lf 3375473)) (node (lf 127005875314855) (lf 7315497029) (lf 2056403) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751733905) (lf 123709622493385) (lf 3522841)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 1126003273486450842) (lf 1585320401323032608) (lf 3293515)) (node (lf 53330676293657) (lf 97926681115943859833552900) (lf 139104396091621) (lf 3391869)) (node (lf 96768366002312) (lf 1712335) (lf 1024123) (lf 131951596797976))) (node (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 53332555817045) (lf 3457321)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 59930162520101) (lf 3490135)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 7584211047) (lf 10470088732)) (node (lf 26941055082509) (lf 132506252353741) (lf 208915598884956) (lf 126454307012636))))) (node (node (node (node (node (lf 1589382) (lf 100066832859176) (lf 1589382) (lf 1589382)) (lf 846773498580123788) (lf 1728595) (lf 139104999932092)) (node (node (lf 11879456905) (lf 13423370312) (lf 11879456905) (lf 11879456905)) (lf 1387137825643986964) (lf 68725718605853) (lf 3440941)) (node (lf 10404224882845128286226) (lf 139100905906333) (lf 13134568224772871192612) (lf 3342687)) (node (lf 29140078338083) (lf 1477224663142154308) (lf 132507192090855) (lf 12080021511))) (node (node (node (lf 22541666164741) (lf 13087637548) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 1531270608053633044) (lf 3482023)) (node (node (lf 46731190542357) (lf 16913031292) (lf 46731190542357) (lf 46731190542357)) (lf 9076626847213796245654) (lf 123709890928797) (lf 3359035)) (node (lf 2214846487) (lf 4362477601) (lf 135255433986214) (lf 3424615)) (node (lf 56627600613411) (lf 1679555) (lf 132506990543024) (lf 14362001415))) (node (node (node (lf 24740957921293) (lf 116560312827956) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 1540282755446259734) (lf 3358995)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 12416622761) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 35736342749209) (lf 1728707) (lf 68727060930605) (lf 3539313)) (node (lf 1384489) (lf 15906513101) (lf 2023639) (lf 100065759117336))) (node (node (node (lf 1433735) (lf 125356540198966) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 15101272217) (lf 3522845)) (node (node (lf 18143619751945) (lf 131956697071716) (lf 18143619751945) (lf 18143619751945)) (lf 139101174472891) (lf 8302034753247350751392) (lf 3227987)) (node (lf 123708011454623) (lf 954875284611965122) (lf 132507057627309) (lf 3539325)) (node (lf 58827026571307) (lf 53331750395977) (lf 1007707) (lf 100066027552796)))) (node (node (node (node (lf 4630618117) (lf 109962437656616) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 6107619411) (lf 210014909087838)) (node (node (lf 14027202705) (lf 14228676692) (lf 14027202705) (lf 14027202705)) (lf 101167217918100) (lf 68725987057741) (lf 3211569)) (node (lf 119857371906203) (lf 532535) (lf 15839568068) (lf 3473761)) (node (lf 24741763391493) (lf 1477224663142137864) (lf 62129856946257) (lf 12483354682))) (node (node (node (lf 40133852274697) (lf 117659287601196) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 121510599237829) (lf 3211529)) (node (node (lf 29139004465157) (lf 123158724870216) (lf 29139004465157) (lf 29139004465157)) (lf 101717107974313) (lf 139103053652125) (lf 3375425)) (node (lf 6375596055) (lf 106115490054320) (lf 16040960235) (lf 3359083)) (node (lf 56628540137507) (lf 1925315) (lf 811091) (lf 15301640199))) (node (node (node (lf 9887797121271134789636) (lf 126455917625396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 9076770979996205891734) (lf 3277079)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 12953526425) (lf 53332690051153) (lf 3457353)) (node (lf 35736342732825) (lf 55531042054213) (lf 59930162339885) (lf 3506547)) (node (lf 1333091880732508196) (lf 13758931085) (lf 16577650871) (lf 13087473688))) (node (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (lf 3959873587) (lf 6241869907) (lf 3178789)) (node (node (lf 1261025489527685128) (lf 138554572243056) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916399599773) (lf 1013430876934635680) (lf 3473749)) (node (lf 123708011454621) (lf 56630687899719) (lf 139104127393965) (lf 3441023)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 16980599003) (lf 13087506460)))) (node (node (node (node (lf 188423) (lf 123156577386536) (lf 188423) (lf 188423)) (lf 385067) (lf 14698586323) (lf 3227907)) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405335) (lf 68725718556701) (lf 3473717)) (node (lf 10478164982626875818004) (lf 3959873567) (lf 1892455) (lf 3375461)) (node (lf 55528088969221) (lf 972888033719779464) (lf 1657386792662171728) (lf 1105987))) (node (node (node (lf 79791760533807327459983364) (lf 131952938975276) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941055115281) (lf 990910679573217428) (lf 3244301)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 12953526455) (lf 1826911) (lf 3506497)) (node (lf 14966595743) (lf 869298094524989600) (lf 68727060930667) (lf 3211631)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 2056439) (lf 16107044871))) (node (node (node (lf 139271) (lf 105565330604086) (lf 139271) (lf 139271)) (lf 132503030833321) (lf 15101272279) (lf 3424537)) (node (node (lf 84023517546408279781031942) (lf 125358687682646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11585104749883086422042) (lf 1585320401457348640) (lf 3195211)) (node (lf 53330676293661) (lf 55531042021381) (lf 132507057873125) (lf 3187075)) (node (lf 1333091880732491784) (lf 647239) (lf 16510550200) (lf 117657945423896))) (node (node (node (lf 3288473609) (lf 125356808634426) (lf 3288473609) (lf 3288473609)) (lf 12282405043) (lf 14967070875) (lf 3375401)) (node (lf 101715631349897) (lf 106115557138589) (lf 7181492323) (lf 3408215)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 1957999) (lf 10200743943)) (node (lf 128654538801323) (lf 101553901283135817486237712) (lf 2072701) (lf 117658213859356)))) (node (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 46734814781461) (lf 3326211)) (node (node (lf 29139004465171) (lf 15436636262) (lf 29139004465171) (lf 29139004465171)) (lf 101717107859607) (lf 121510733455517) (lf 3408183)) (node (lf 8117288054694580748428) (lf 450607) (lf 1612349146650951718) (lf 3506533)) (node (lf 55528894275589) (lf 745551) (lf 1657386792527724592) (lf 1105999))) (node (node (node (lf 110512261243017) (lf 12080144436) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672337) (lf 1761367) (lf 3260687)) (node (node (lf 116560313417877) (lf 15033172047) (lf 116560313417877) (lf 116560313417877)) (lf 106115288703145) (lf 53332690001951) (lf 3195205)) (node (lf 1318945) (lf 680003) (lf 68727060930661) (lf 3408241)) (node (lf 127005875364007) (lf 5167947789) (lf 2056371) (lf 85772107743256))) (node (node (node (lf 1187975) (lf 12214460470) (lf 1187975) (lf 1187975)) (lf 132504104607913) (lf 15101272277) (lf 3195163)) (node (node (lf 819742003801809030) (lf 125359358771296) (lf 819742003801809030) (lf 819742003801809030)) (lf 1126003273486385306) (lf 123710025212065) (lf 3342667)) (node (lf 53330676293649) (lf 117111747322053) (lf 132507057823949) (lf 3416479)) (node (lf 101166412513416) (lf 1695943) (lf 8389615723) (lf 138548666662936))) (node (node (node (lf 5436219409) (lf 125357211287616) (lf 5436219409) (lf 5436219409)) (lf 29140480991253) (lf 68725987057755) (lf 3506473)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 59930162274341) (lf 3539287)) (node (lf 87650737709102135901454371) (lf 1646665) (lf 62129856897071) (lf 11274616839)) (node (lf 11068532859376786292772) (lf 132506252353737) (lf 1711436586065690716) (lf 131951865233436))))) (node (node (node (node (node (lf 872488965) (lf 105564391079976) (lf 872488965) (lf 872488965)) (lf 1062952877965025450) (lf 5839167571) (lf 1139548160517701820)) (node (node (lf 14026940553) (lf 1597519) (lf 14026940553) (lf 14026940553)) (lf 169328347742228) (lf 53332555767885) (lf 3457325)) (node (lf 10404369013426501148690) (lf 9298023808193998979228) (lf 1603340847750348836) (lf 3375457)) (node (lf 55528357404707) (lf 12101424440460528091144) (lf 1080995317913600174) (lf 12080701492))) (node (node (node (lf 40133852209157) (lf 109962706092076) (lf 40133852209157) (lf 40133852209157)) (lf 26941189365801) (lf 12544200348022960848916) (lf 3514795)) (node (node (lf 29138736029701) (lf 13422420040) (lf 29138736029701) (lf 29138736029701)) (lf 1107986675685179542) (lf 139103322218653) (lf 3277119)) (node (lf 270367) (lf 175926222913568) (lf 1108016365720617126) (lf 3457383)) (node (lf 30239724216359) (lf 1794253) (lf 1007715) (lf 14362402902))) (node (node (node (lf 24740957888517) (lf 117659824472116) (lf 24740957888517) (lf 24740957888517)) (lf 91880723694654925561987088) (lf 9076798002144061571270) (lf 3490067)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 12416622745) (lf 1008928926708908190) (lf 3375433)) (node (lf 53328528793625) (lf 1613893) (lf 62129722466349) (lf 3359091)) (node (lf 26940786663461) (lf 14027432077) (lf 2023607) (lf 102264782405656))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 14564270233) (lf 3178785)) (node (node (lf 10330320810210796666888) (lf 138553766936676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399665325) (lf 1013431976714764448) (lf 3375445)) (node (lf 106113677893785) (lf 1026932878649893058) (lf 139104127590605) (lf 3359103)) (node (lf 32438613270563) (lf 62127843418185) (lf 1007675) (lf 102265050841116)))) (node (node (node (node (lf 2483200005) (lf 11274936360) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 5839151123) (lf 3162371)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 103366241173652) (lf 53332555702301) (lf 3375413)) (node (lf 119859250970779) (lf 532527) (lf 1876164) (lf 3490145)) (node (lf 55528357437477) (lf 972891882211819716) (lf 62129856946225) (lf 12885426183))) (node (node (node (lf 40134926016521) (lf 123156845821996) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 121510599237781) (lf 3227913)) (node (node (lf 46731190509573) (lf 125357748158536) (lf 46731190509573) (lf 46731190509573)) (lf 12416639157) (lf 9298167940976811344076) (lf 3408193)) (node (lf 778271) (lf 106115490054304) (lf 15906726059) (lf 3457387)) (node (lf 56628540203047) (lf 1925339) (lf 811059) (lf 15301927012))) (node (node (node (lf 95118293082253) (lf 131953475846196) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 9076798002144061472918) (lf 3326231)) (node (node (lf 47832447049751) (lf 131955623329876) (lf 47832447049751) (lf 47832447049751)) (lf 12416524441) (lf 53332690051105) (lf 3490121)) (node (lf 53328528777241) (lf 46734143692805) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 2015448) (lf 109961363914776))) (node (node (node (lf 3288473613) (lf 13087752250) (lf 3288473613) (lf 3288473613)) (lf 3691405347) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 1261025489527668744) (lf 139100906021037) (lf 6913040483) (lf 3490133)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 9298240007368016167084) (lf 3473791)) (node (lf 10994736881380318601250) (lf 62127843385361) (lf 16980598971) (lf 109961632350236)))) (node (node (node (node (lf 319495) (lf 125355600674856) (lf 319495) (lf 319495)) (lf 385063) (lf 14698602707) (lf 3252619)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 3691307031) (lf 68725718491165) (lf 3506485)) (node (lf 10478164982626875768844) (lf 483383) (lf 1612349146651181126) (lf 3391845)) (node (lf 29140078338053) (lf 972891882211819656) (lf 1657386792662171696) (lf 1597575))) (node (node (node (lf 79791760605864921497911300) (lf 138550008840236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672361) (lf 972894631594852500) (lf 3162383)) (node (node (lf 117108525703317) (lf 14227767375) (lf 117108525703317) (lf 117108525703317)) (lf 101717107875993) (lf 53332690034775) (lf 3522881)) (node (lf 10671579287) (lf 1597507) (lf 68726792478821) (lf 3285391)) (node (lf 100617059377319) (lf 7315529805) (lf 2023635) (lf 16107233392))) (node (node (node (lf 385031) (lf 12214362166) (lf 385031) (lf 385031)) (lf 106114751766673) (lf 14564384969) (lf 3473689)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 846779546229620890) (lf 12986944728738600452128) (lf 3244363)) (node (lf 35736342700049) (lf 97926090784102505085681668) (lf 139104396091627) (lf 3219847)) (node (lf 828759099802173576) (lf 778319) (lf 1769656) (lf 125354526933016))) (node (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (lf 12550840499) (lf 9224371956933029675162) (lf 3408169)) (node (lf 119307817394313) (lf 139101174472885) (lf 6913024035) (lf 3424599)) (node (lf 8264866511433774596240) (lf 7896134315035445444742) (lf 62129856929895) (lf 10201653272)) (node (lf 1417261) (lf 123709085556937) (lf 1711436586065690716) (lf 123155772080156)))) (node (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 51132995510293) (lf 3350935)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 828762948696850582) (lf 139103053766813) (lf 3473719)) (node (lf 8117414157133615939732) (lf 450591) (lf 135255904018630) (lf 3539301)) (node (lf 88255274378863047984037892) (lf 876623) (lf 132507124990160) (lf 1695879))) (node (node (node (lf 756688309946753158) (lf 13087703092) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416572945) (lf 1540282755446358086) (lf 3293455)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 6510338079) (lf 3227973)) (node (lf 18144022470681) (lf 811075) (lf 62129722662989) (lf 3441009)) (node (lf 819750800968704134) (lf 7315628109) (lf 1728691) (lf 92369177608216))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 132504104607889) (lf 14564368585) (lf 3277083)) (node (node (lf 963857191877664902) (lf 126458870415456) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115557187765) (lf 123709890961569) (lf 3178833)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 132507057823917) (lf 3441021)) (node (lf 828759099802173576) (lf 1827023) (lf 8389615707) (lf 92369446043676))) (node (node (node (lf 82209907429036952849055752) (lf 131954281152576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 169328347856932) (lf 53332555816989) (lf 3522857)) (node (lf 32437673631771) (lf 103915996946589) (lf 1603340847750594628) (lf 3359067)) (node (lf 24741763391523) (lf 44535120453701) (lf 7584210991) (lf 11275395112)) (node (lf 11068532857727317475340) (lf 132505178546321) (lf 208915598770268) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ca477c5b90511 0x12dc26a48f186c2 0x123c26d48f388fe 0x15f428c48f587d2) (w 0xb142ea41af835e 0x23e6179828891ef 0x23ee31b87550d15 0x1a42124c05b0492)) (q (w 0x187c30e48fd8eba 0x17842fc461d8006 0x2406311869291ff 0x23ba481c5310a15) (w 0xbdc30148ef85ee 0x241e2518600920b 0xe8c30a87510dad 0x156c28549098006))) (q (q (w 0x24363ae86e89217 0xa0235bc6290d6d 0x1d0c38d490f84ca 0x1404489c6951223) (w 0xc30b8614922b 0x184c3ab86388c2b 0x174230bc00300b6 0x1d4c3584917855e)) (q (w 0x1e6c44280049233 0x246e3b4869a910b 0x1c5448ec7690e41 0x6ac2808519123f) (w 0x1742490c4ef031e 0x11842e94923858a 0x1d6a493c2bb124b 0x24ae35789298eba)))) (q (q (q (w 0x1bba496c2670501 0x24043af492f8c4e 0x99c2fe82811263 0x24d60c9827e9267) (w 0x174249bc55f0a15 0xb2c2e849398582 0x24f60d081d89277 0x9fa49fc19904fd)) (q (w 0x124426a49418316 0x16c30f86409287 0xa62320c6c50c3f 0x18aa4a2c5190b5e) (w 0x16c01b86370eaa 0x1d1e3a385b28c57 0x17ea4a3c2cd0ba1 0x24bc34b4949892a))) (q (q (w 0x25363ae86529297 0x2546075894f8d22 0x1a624a9c413088d 0x10542e046998c52) (w 0x255e3a986f692ab 0x6ec29249598eda 0x257625a860c92b7 0x13524afc14d064d)) (q (w 0x17bc2e049618976 0x259613a82a292c7 0x1d9a4b3c2750511 0x18a435149698ed2) (w 0x25ae2e285d48d47 0x1752392c7530e49 0xbac144496d8b8e 0x25c64b4873a92df))))) (q (q (q (q (w 0x147a4b9c9290e79 0x104c22649758a5a 0x25e6357832692ef 0x1d6c4bdc75d0e11) (w 0x1c3a4bec4d50eb7 0x1ad635a870f8e22 0x17424bfc92b064d 0x128c21a49818b86)) (q (w 0x261625586049307 0x10d24c1c45d1305 0x16dc2e74987894a 0x262e215850e9313) (w 0x173a4c6c5c30b9d 0xabc146498f88ba 0x16e42e8499184ea 0x1d5c36a4993851a))) (q (q (w 0x265602d83a30c72 0x1a6e34d87690ca1 0x174a4cbc7690e75 0x19d24ccc5c508a6) (w 0x175a4cdc2991236 0x25a4383499d8582 0x268616285d6933f 0x22124d1c2af12d9)) (q (w 0xb0c40349a588ce 0x1bac21442c3857e 0x1e3400249a78c46 0x1d4c38c486f90de) (w 0x26a61fe84ec8e33 0x22e63d188b900d1 0xa224d5c4670bad 0x1dfc00249ad84ee)))) (q (q (q (w 0x15a4285480b9016 0xd7e1af8510935f 0x1a02288c3610a1d 0x23f435746818eae) (w 0x94c15e81d69363 0x26d616685d69367 0x136c4bdc97b0dd1 0x1edc4508004936f)) (q (w 0x19763ab865c9143 0x21de3c888770009 0x10924dcc4950bf9 0x124408b49bb880e) (w 0x26fe311870a937b 0xe5c1ca83c106d1 0x105620a84349383 0xa224e1c5630c05))) (q (q (w 0xd0428749c585ee 0x188439e859c938f 0x1c5a4e4c5070e2e 0x272e39e87178eba) (w 0x20963c188250009 0x1a1a4e6c24d00d1 0x273e3b086878e86 0x1a52332c6290cc9)) (q (w 0x2f407c49d18c4a 0x275600f81dc93a7 0x1d8a4ebc5c30a41 0x16e415349d98e22) (w 0x1d0c37642a7853e 0x244c28149db8e36 0xd041a1839493bb 0x5c423280fc93bf)))))) (q (q (q (q (q (w 0x278e277850293c3 0xa0a4f2c2650505 0x124f3c71f0d32 0x1d823e6c7770f9a) (w 0x273c2fc49e98e86 0x1c2426c49cf8402 0x27b62da82da93d7 0x27be2e185c506f5)) (q (w 0x17ea4f8c5a90bf5 0x271c00249f38bc2 0x176c2a585f8938f 0x20fe41f800493eb) (w 0x27de1ba85c90899 0xa1c348862112f1 0xf2c1e4860092f3 0x27ee12a81e093f3))) (q (q (w 0x138c276813502e9 0x27f62b1860882eb 0xa12330c75d0cc1 0x93c0ef49ff9296) (w 0x1e8e3d18004849f 0x1c82500c94b0849 0x122426d4721932e 0x280e4b48758932f)) (q (w 0x18123bdc77b0009 0x1e1c41f4a05894e 0x1dee3f6877a907f 0x18123d1c88d0f45) (w 0xec23f6c4ab05fa 0x281e2f5888d8bda 0x1eae3d588950009 0x26aa44ac16701f1)))) (q (q (q (w 0xbc43024a09859e 0x283609882da9417 0x1242cc8590009 0x1a644f248899112) (w 0x99c1424a0f8de2 0x188437484249423 0x189e31386628c43 0x1422331c6d50745)) (q (w 0x15ec2ca4a138a62 0x285e08482da942b 0x1baa50cc5ab0bf5 0x286e3af86eb8ea6) (w 0x2876111821f03bd 0x140c50fc91304fd 0x1092510c5a70b56 0x288e05582810b62))) (q (q (w 0x28961c480770709 0x2232513c4070881 0x182430285570ac2 0x28a63a9875e911b) (w 0x1672515c5db0bf1 0x1d5c3094a2d87e2 0x28c62778500945f 0xe8a519c26704fd)) (q (w 0x1a2308c6110da6 0x78212fc25f04a2 0xdd428f41e1807a 0x1d9c3b4868e8da7) (w 0x28d606b80688ecf 0x1a251bc2f70c09 0x1cdc3534a398112 0xb7c4d64a3b8c7a))))) (q (q (q (q (w 0x28f613c82da935b 0xa1a379c7690de5 0x25fc2fc4a3f8156 0xf24503497f82b6) (w 0x742446c88d0c06 0x4dc0864a078356 0x43616c82d70be6 0x17e2520c1ab0399)) (q (w 0xcca521c5010b4e 0xfac1c54a4584ae 0x17f42d38500948f 0x18943af871b1493) (w 0x188e34986950c46 0x1432525c9190ca9 0x1c4432c450d8abe 0x146028820a949b))) (q (q (w 0x18661d186190db1 0x6340ea46d98e02 0x293e05584248e03 0x174a528c2fb0c11) (w 0x295615d8a5388ca 0x173a52bc03101dd 0x53c52b4a5988c6 0x297622c85d294b7)) (q (w 0x10a252fc2fd0c11 0xd344dd4a61869a 0x299622b85ce94c7 0x299e28185ad0849) (w 0x29a627785410a01 0x2c4535c48b14c1 0x29be0ad80e894db 0x141a538c2b90545)))) (q (q (q (w 0x133c0744a73869a 0x29de23385d494eb 0x13fa53cc0d90899 0x1c5c33b4a7b89de) (w 0x29fe4a686e894fb 0x2a0633d87430cad 0x1b5c1d14a8381de 0x2a161f584da8daf)) (q (w 0x19e2543c9190d95 0x29452d49199232 0x19e63a986789513 0x108a545c91903a9) (w 0xf0c3044a8d812e 0x16d42e84a8f878a 0x2a4e0dd82a09523 0x16c36f87550c6d))) (q (q (w 0x1896312867a952b 0xa2a087c139021d 0xb344924a978172 0x2a662778516924b) (w 0x253c0774a9b86da 0x18e631c805a953b 0x1952314c6290cb5 0x14f42fc46558ea6)) (q (w 0x19664ec86588cb7 0x17dc38dc9e90e35 0x2a7e218850e93d3 0x13fa550c14f09b5) (w 0x23ec02d4aa38e36 0x92c03448fb848e 0xdb428d4aa584ae 0x17e44b9859c954f))))))) (q (q (q (q (q (q (w 0x2aae0d081d29553 0x108a556c4550ba5 0x2ac62fe8aaf9436 0x28fc33dc9d10cf5) (w 0x2ace2d8842293a3 0x1a443748ab58506 0x284e1a38a128d23 0x1b2253dc34d14f5)) (q (w 0x1ba637483890eba 0x185a55bc19313c9 0x9fa55cc0c70186 0x16a42114abb84ca) (w 0x2afe23185d6957b 0x13fa560c4890845 0x101c1a6842513b6 0x2b1638d85009587))) (q (q (w 0x2b1e2d585af0bfa 0xa3a564c2f50521 0x286c2fd428f8b7e 0xfb41c54acb9582) (w 0x2b3e2db8432959b 0x175a568c2650531 0x253c1404ad38596 0x140256bc0ef15ab)) (q (w 0x2b662778a4114fa 0x2b6e0768a4b064d 0xaa24b2c2af12c9 0x25343484add8342) (w 0x1a46055848901de 0x2b5a4a6c19303a9 0x1b741d14adf8156 0x2b8624885fa8dbb)))) (q (q (q (w 0x108a571c5c30ba9 0x2b9e1408ae59296 0xcb2574c91d0ce9 0x171c2e84aeb84a6) (w 0x113c20b84c695db 0x15843004417889a 0x1bde4df86f695df 0x1d4431749bf89aa)) (q (w 0x1afe3a886be8c5f 0x183e3aa860f0005 0x10fa578c75f0bed 0x17ea25bc40d096e) (w 0x1a2349c6931452 0xd1c284478d8f1a 0x2bce34982809453 0x2392448c8910009))) (q (q (w 0x110a57ac54b0a8a 0x16a42104af7880e 0x27642ff4af98bf6 0xf6c2d145ff8dde) (w 0x96c4e646ef87c2 0x27363af85fa84b7 0x27661a08343071d 0x205a57dc2651281)) (q (w 0x1b4a57ec1990316 0x15d428f46d38b92 0xf241e1838e95ff 0xf3c29683b08787) (w 0x1a4a580c5a30b4a 0x6dc15046938bb6 0x227644e80049607 0x108a42cc78b10b1))))) (q (q (q (q (w 0xd1c2874b05880e 0x10742814b078852 0x19ec0e6441d8b5a 0xb2419a4b098506) (w 0x2c3617083309617 0xda21d5c3ab0009 0x276458043698682 0x96417c833093b3)) (q (w 0x2c3e0c988309603 0xb5e16e85bd05ad 0x16a16ec7370c79 0x176c2fd463d9476) (w 0x11242db844e8e6f 0x176c23c85fa8893 0x27362ed89cc889f 0x199a51dc0b115e5))) (q (q (w 0x10fa333c6370eaa 0x16a579c4d306fe 0x68429046678cce 0x107620e84209623) (w 0x2c4e26184c11329 0x14258ac19311c9 0x64c3eb405184b2 0x7cc16c4b178f7e)) (q (w 0x7ce13c82ed0be2 0xcba3c6c8710f19 0x2abc2fd48718566 0x7400d89d2955f) (w 0x2c66498828693a7 0xa8a559cab30501 0x1cd258dc5cd01b6 0xe8c2c186d50eae)))) (q (q (q (w 0x1cd62f882d88dab 0x14023a3c7690e8d 0x1da43524b1d8b5e 0x184e30980028d4b) (w 0xcaa439c0cb10e5 0x2ac4964b1f8562 0x18f631e83209643 0x18342cb812f0486)) (q (w 0x1852591c597045e 0x2c9613582690322 0x192251dc4951475 0x16a517c003145e) (w 0x32c22042dd85ba 0x2af42fd4b27880e 0x226644c80049653 0x15ec595c4ef0a31))) (q (q (w 0xde61a18378965b 0xdda2c4c3e10b11 0xd0c1bd43778686 0x13261ef84c886f7) (w 0xd9a1f0c3e10b0d 0xf7c26343678682 0x131e00f81c287bf 0x7020dfc01f037d)) (q (w 0x8840e141c1803e 0x37600e80dc8387 0x100206fc01d01bd 0xf6c201440187b6) (w 0x10600d804087b7 0xd9201fc01b007d 0xd0c4f743658682 0x161e2e389648807)))))) (q (q (q (q (q (w 0x34a4b2c2cb1521 0x5406a40d3802a 0xfce1e983f281ab 0xdc21b7c01906dd) (w 0x641b943718032 0xce009803286e7 0xda01ac0130069 0xce41ab40378026)) (q (w 0xd6e19c835a86af 0x160a262c3d70989 0xce41ac458387b2 0xfd61e983f486b3) (w 0x6ca208c33d0821 0x5406841b3802e 0x6c600b81b081a3 0x27820dac0170369))) (q (q (w 0x96458649e1859a 0x2c3616689aa93df 0x18aa597c2b915d9 0x277c4e0462b8026) (w 0x22361a0888c9383 0x2ae236ac3d90da9 0x1bbc4ec49df802a 0xe30d80028ddf)) (q (w 0x16a30dc63b00b5 0x18fc02d46378c6e 0x1fe321807e80b7 0x25231dc6470129) (w 0x19a40be40958c8a 0x5f6335817c8c7f 0x10421d1c6db0745 0x1bfc23744118dca)))) (q (q (q (w 0x190e397852a88df 0x16ca295c72d0a55 0x1d2c2d946458e92 0x19a63a785b28c8f) (w 0x2522d9c74d0b65 0x1da431f40958ed2 0x11be3b4846e8c7f 0x1b32295c7690a55)) (q (w 0x1d0c393466b8e86 0x1b6e3a187408d9b 0x190a03fc74300fd 0x1c4436746438e86) (w 0x1b9638886fa8d9f 0x191231dc7110c75 0x1d4c36546458eba 0x191e3a986468d97))) (q (q (w 0x19fa344c6b90d11 0x1ae40be467f8d72 0x18de3aa863682fb 0x1cc235cc7570d79) (w 0x1d5c30946bd8eae 0x198e3ab86628c27 0x192a361c7510d85 0x1d44338464b8ea2)) (q (w 0x10463a884108ce3 0xa318c7030c61 0x1c0c02d40038e06 0xe8e38183a280b7) (w 0x1aa2327c6ab0c9d 0xd0400246a98d56 0xe961d280048683 0x121a2c3450009))))) (q (q (q (q (w 0xcdc00243ad875a 0xd0e1a18004866f 0x12355c7930009 0x229400246fb910e) (w 0xec63cb83b0800b 0xdc21b7c33b06dd 0xcec1b943718676 0xdbe1ea836e86e7)) (q (w 0xdca1b8c3d506e1 0x1e7c444437387aa 0xde61ee83788dff 0xdea1bbc3dd06ed) (w 0x7c0e1437b87ba 0xf761ee84028387 0xd0a19bc795066d 0x4435543438042))) (q (q (w 0x1aae3ce86fa8807 0x22621d8c79f0761 0x1ecc44e46fb8f5e 0x1c463d388908e07) (w 0x256a002c7bb0009 0x15240cf47278b96 0x183c30a866d0dae 0x19b637f8068833f)) (q (w 0x1fe2396c3410871 0x10e2397c7df0326 0x42416b47318b7e 0x14f440d474180d2) (w 0x16e44f64743902e 0x92c12b87408e93 0xf2c21c425785c2 0x9ac30a4741879e)))) (q (q (q (w 0x17241bc474b84d2 0x11da225c4490896 0x23f434e44778be6 0xa8c2e581c08e9b) (w 0x2c2a14fc279053e 0x35c14f474f84a6 0x1d3c195824b154a 0x265214fc2e10566)) (q (w 0x4523a7c2310a6a 0xa2a3a8c49102aa 0x7523a9c2f70582 0x292c0774755831e) (w 0xd961e583648eaf 0xdca3aec50f0a16 0x7423b4c3d50c82 0x1cfa3c9c1a302fe))) (q (q (w 0x16723cbc59d0cf2 0xd3c214479f846e 0x22260c78a30910f 0x22460d381a313bd) (w 0x1eaa44cc031148d 0xfa44ca489d89d2 0x27663358388914b 0x29ca4f6c66b0cad)) (q (w 0x2ac1404ab98a82 0x2cc622a85ce9617 0x3ba599c0970521 0x102c2114b3593da) (w 0x2ce62e285d0966f 0x2cee11a80450401 0x25620580c30129 0x277a59ec02503a1)))))))) (q (q (q (q (q (q (q (w 0x2cfe07780e90056 0x3ba5a0c03103a9 0x26525a1c02b02b2 0xa0a5a2c4b9097e) (w 0xbec4fe474d8e9a 0x2cc62e28b3093fb 0x299a5a3cb3911b5 0x29d42114b49869a)) (q (w 0x69c3b44a75964e 0x295c0e88a47028e 0x1b3c3128b430062 0xa0c34b8695149a) (w 0x18940188a070156 0x291e05582830d2a 0x2d2e0d584ef0a35 0x29d25a6c6cb0e7d))) (q (q (w 0x1a5c3798a4d125e 0x29d606584070d1e 0x2d3e30d86c306e1 0x17025a8c4570ba9) (w 0x15e43314b53868a 0xfb41f28b4496ab 0x13a61f184e896af 0x2d6623d84870db9)) (q (w 0x8dc2a083eb1391 0x2d6e15a85d09393 0x2d763068959087d 0x27c5afc0b31211) (w 0x147c11181be96c3 0x2d8e1a38502837f 0x147c292822307c1 0x2d9615789668447)))) (q (q (q (w 0x2d9e46a818f1059 0x2da6052848b0845 0x36e06d83df088d 0x19425b5c9cb0b2d) (w 0x24345b44b6d8de6 0x29962e28a6496d3 0x2dbe0ad814d0fed 0x3aa48bc5c7122d)) (q (w 0xa9404b8b71817e 0x9d40e981a1051a 0x2dce0c78500854b 0x245c41f4b758a62) (w 0xa925bcc85916ef 0x2982152c67f0c52 0x140a5bdc653121a 0x1b225bec6ed1222))) (q (q (w 0xe242818b7f8e2e 0x122c5bd8a889703 0x184436f4a89814a 0x71c1934b7b87ea) (w 0x2a0e541894c9707 0x2e1618783110c35 0x62c4bc4b878e96 0x2e2e36686949713)) (q (w 0x10fc306836b15fd 0x36e06d844c95ff 0x29625c6c0c50c29 0x4c0754b8f8b8e) (w 0x26bc4124b91802a 0x2c3e0c58b0e935f 0x295a5c9c5631141 0x2d6a5caca3f129e))))) (q (q (q (q (w 0x21e442d8b978b8e 0x404060863a9733 0x1b7430a861f0816 0x79c0f181eb0dae) (w 0x2162060c0ab04ce 0x2fc15441eb972e 0xad4197463b8342 0x12402380c09737)) (q (w 0x1a5c59d820103fa 0x62c51f86950d0e 0xa0c2d88a4e8183 0x1c7c38e8699125e) (w 0x25c42cb46878a06 0x2c4658881cc973b 0x2e7e17b82ab0511 0x2e86204847b0845))) (q (q (w 0x14025d1c0bf01d1 0x18325d2c53309e2 0x19c40da4ba78af6 0x2eae23185d49753) (w 0xfa5d6c2fb065d 0xe545d7c38f010e 0x2ece2e28aac9763 0x2e9428383530cc5)) (q (w 0x165c1f48b54976b 0xcfc3a34b558b3a 0xf5c3064bb7867a 0xee41ac4bb987b2) (w 0x184c2058423084a 0x2eee31b86390d76 0x101c2058a2f01a9 0x2ef634c8b20945f)))) (q (q (q (w 0x102423d84b908dd 0x10242358422977f 0xcf419c84249783 0x120c5e0846e9787) (w 0x2e7a5e0c4090206 0xee42124b9f84ea 0xf5c26c43b98846 0x4ac0744bc587a6)) (q (w 0xed41d98428978f 0xf4c1ec859a9793 0x9d4155828a9797 0x5400980ec979b) (w 0x2f4627b851a979f 0x16745aa83f10c71 0x2f4e0a984da96ab 0x3ba4b3c2f712cd))) (q (q (w 0x2e125eac02b02ae 0x9a413581910c2a 0x2f660c1850097af 0x18e25edc74b0dad) (w 0xcc25eec31f063a 0x156c4504bdf844a 0xac0a580ee97c3 0x2f9611a81d497c7)) (q (w 0x18245f0cbe10df5 0x18062ad860097cf 0x1392588c5751621 0x2a541f944e587c6) (w 0x102c04d8424952b 0x14cc27e86dd0c3a 0x14fc3314be98a7e 0x74a5dacba5176a)))))) (q (q (q (q (q (w 0x6d40e9463b8c76 0x7540bc81d297d7 0x2fbe49b883697db 0xcba5f8c1570c35) (w 0x68c0e64bf38556 0x94380417f82fe 0x2fd62bb85168e03 0x26525fbc23b1001)) (q (w 0x2f625fccb911786 0xf642ca4bd989e6 0xce42104bfb87a6 0xf5c2694bfd867a) (w 0x150c2fb4bff87a6 0xc41c54c018926 0x126636c84989807 0x1b661958b1b1549))) (q (q (w 0x30160a380c701d9 0x20ba603c2ab1591 0xc9a604c7f705fe 0x2652605c23f02ae) (w 0x1cca606c7a91126 0x7b22a7c54f0746 0x65453341ed842a 0x1cce38b890d06aa)) (q (w 0x1b0c4ca84c306dd 0x198c5ee4a678dae 0x30463558bf8981f 0x304e36b84f30c29) (w 0x74260ac5ad0a35 0xf8c2764c17836a 0x49409684d49833 0x4b62788b72824b)))) (q (q (q (w 0x25fa60dc40b0849 0x22f46064c1d8466 0x1d7c3758420981b 0x269e4d3875e983f) (w 0x25fa5dfc103177d 0x1b2c3af4c218482 0x12241f585f7071a 0x308e29e8031069a)) (q (w 0x3fe07f813f0229 0x4fe1f88159132d 0x293a4afc24112bd 0xcf419c883d0dd2) (w 0x2d341c546e98676 0x265e1e983d51796 0x269e24489a70bed 0x1a82612c5c516a1))) (q (q (w 0x118c4d14c278dca 0x151411b8aa89853 0x120460f85fa9857 0x53452b4c1f8812) (w 0x118c2764c2d814a 0x16b42104c2f87fa 0x29fc0754c3189fe 0x170c0df852494ff)) (q (w 0x30ce2a58b72837f 0x27ca61ac5c508d1 0x30e65908c379262 0x2bfe379896915fd) (w 0x30ee2fc893104fd 0x165261ec53d0326 0x183261fc5f912e6 0x1d842fc4c418976))))) (q (q (q (q (w 0x30cc2a58c439222 0x1a543128a06988b 0x145a623c9410316 0x28a41c44c498aea) (w 0x19543854c4b86da 0x28ac4b98596989b 0x18344b8859492e7 0x13fc5bf838c989f)) (q (w 0x14f4611834d0b4e 0x1f9a611c3eb0062 0x26fc59347e785ea 0x9bc138861298a3) (w 0x8dc2a08ad898a7 0x31430b4c55831e 0x103c4844c578192 0x14e40964c59881a))) (q (q (w 0xa8c0de8a34825b 0x3ba51ac2b30542 0x10ca050c0250142 0x1b3434f4c5b86ce) (w 0x6a4320836e98bb 0x1a1a320c5190a2e 0x1b0c36b46878326 0x28041414c5f86de)) (q (w 0x64c34385af0b5a 0x318613c82a28d0f 0x288e47e890d1445 0x9dc631c2e70511) (w 0x145c2c6838498cb 0x1b9c376891d0cd6 0x13bc1b68ac31376 0xad42e94ac3869a)))) (q (q (q (w 0x309c5934c678b8e 0x31a60ce8282984f 0x1d5a0fac22103e9 0x29c4bc83270016) (w 0x31ae4ed85068eaf 0x254a636c34d14c2 0x1aca4a9c5c508a6 0x252c1404c6f8db6)) (q (w 0x2a2e545832698e3 0x112e05f84b50895 0x142a48cc91903a5 0x27e41b3497592ea) (w 0x10d41e4836698e7 0x31d61208b408793 0x3102386c66b0e19 0x128c3024b9d973a))) (q (q (w 0x31e61638a5298ef 0x1ca24c9c2c51325 0x22342844c7b8dca 0x53c074488d8ab6) (w 0x11045b680e898fb 0x166c30584d898ff 0x195c32a86db0e16 0x90401883eb01de)) (q (w 0x11742e94c8182b6 0x32163a3868e9907 0x1a1a643c1350991 0x19fc5a046878156) (w 0x19ec5a04c898e3e 0x32364ed84209917 0x1b9434b4c8f89fe 0x2ac53a8ab69923))))))) (q (q (q (q (q (q (w 0x325648686f49927 0x325e2038423087e 0x1a6c0754c998916 0x114c2e74c9b8532) (w 0x10fc2d48c40993b 0x1ca439286e50eda 0x72428d4c9f8a2e 0x19ac36685030712)) (q (w 0x328637a86f90e2e 0x108a390c7210a2d 0x117c2e74ca3921a 0x24d2653c5c3194b) (w 0x15042cb4ca984ca 0x32b61f5859a9957 0x166a657c2b90ba1 0xb3c2e847218e42))) (q (q (w 0x2ac53a8b0a9963 0x13bc6504cb384ca 0x11ec2438b609943 0x32d61b5844496c3) (w 0x296a65bc1931461 0x87c2c44cb98146 0xf0410fc5a50b3e 0x2ac5ca459f8a12)) (q (w 0x32ee2d68504972b 0x1832452c3f11149 0x16b428b4cbd8bca 0x1da41a58384997f) (w 0x2652660c4bb168a 0x104c2194cc38bca 0x331e48e86c6998b 0x330a664c407087d)))) (q (q (q (w 0x18cc0254cc38bc6 0x25ec26a46338c6e 0x1ad635a84d892f7 0x372665c18b03a9) (w 0x1adc19340dd8276 0x3742234ccd8e26 0xfac26c40dd889a 0x3346552832c999f)) (q (w 0x277a63dcc7b0889 0x281c64d81910302 0x334e01882650356 0x175266ac2c714ed) (w 0x33662e38cd78576 0xc9c2ce815707e5 0x2a6e2bd8a9a99b7 0x134a54cc57b1531))) (q (q (w 0xe2a3adc5f70eb6 0x23c0684cdd86da 0x33745a6859a81a3 0x28aa1f7c02f07de) (w 0x274463a4a039406 0x2d36651870893a3 0x28524a1c14f1285 0x1a6413f4c7587d6)) (q (w 0x25f64be85fa9947 0x2b2e20384891595 0x33761438b250501 0x337e2bf85791329) (w 0x17e2670c45f0ba9 0x1d3c4ca8ce38bba 0x14d4671474f8462 0xc3c188899499c7))))) (q (q (q (q (w 0x339e500828699cb 0x732674c26b0c25 0x28846214ceb8326 0x1a1a676c1930a0e) (w 0x16a45724cef869a 0x2ac50c85fb1616 0x1a643758ab295cb 0x2ac57287650ebe)) (q (w 0x33c615c898095cb 0x32da668c16119a1 0x2c7413f4cf38a7a 0x1d2c04c8280963b) (w 0x18e430d861319eb 0x33e6053874a99ef 0x249a67dc28704fe 0x2a7414349278b8e))) (q (q (w 0x33f6051814d153b 0x1bb267fc31119ed 0x24a437a4d018d9a 0x8fc0ae83269a07) (w 0x341e22c85d69a0b 0x146a684c15d1329 0x342e0d58a070702 0x17e41df847d0dad)) (q (w 0x177c2fd4d0d8bf6 0x12dc68185fa9a1f 0x2dfc1c24d038bbe 0x314c14c4b7f89fe) (w 0x2e414789869a23 0x261e2408994851f 0x344e04d80a90c25 0x170c2924d1581d6)))) (q (q (q (w 0x32c1b68af69a2f 0x114c2e280dc9a33 0x1bba68ec4131a37 0x21461784eb08e2) (w 0xff41cb803f0106 0x314c31c408388c6 0x56c24484d49a3f 0xa642d7851a9a43)) (q (w 0x1bf437c86a30d9a 0xa6462e851a9a47 0x348c22185b10b5a 0x372691c0cb06da) (w 0xb0447c4d258826 0xb0417a828891f3 0x2fc1b5844c9a4f 0x246c48e82990a36))) (q (q (w 0x2d462e18b509a53 0x1112695c1c901d5 0x68c30b4d2d8de6 0x16044ca4d2f834e) (w 0x2ac4a88b0a9a63 0x2b024a8c0cb04ca 0x24a4486848913e2 0x34ce38d8a2a93e3)) (q (w 0x17e269ac15b064d 0x10d269bc5dd0a76 0x10fa69cc41308a6 0x1cc26c4c15982a) (w 0x1dc2ce4d3b80ee 0x5840344d3d80ea 0x64c2834d3f82d6 0x350e0c486149a83)))))) (q (q (q (q (q (w 0x351613f85af0a05 0x184c6a3c09d0501 0x35260c4819d0e96 0x352e109820f0a31) (w 0x186a6a6c6710c35 0x136c26a807d025e 0x27741434d4f8422 0x10d42198097068e)) (q (w 0x183c35d835693bb 0x1aee2e58a348c1f 0x28d623f84b909a5 0x27d2687c4851a1d) (w 0x13c46094d51958a 0x354e1f584d29827 0x11fe23f84b909a9 0x13f45f484090849))) (q (q (w 0x10942d684fe97d3 0x177429b85f89aab 0x9ac04c82828bbb 0x2af42fb4d578326) (w 0x34ae69582989ab3 0x28e222dc45b1351 0x16b45ae41318262 0xdb425d8c9f0b4e)) (q (w 0x28e62d4860c9353 0x1db439486e5087e 0x25d411147258e4a 0xd0c4ad42238b86) (w 0x25d62ed8ae092b7 0x1f4a570c49112f9 0x77264fc0b10146 0x2c126adc1d9010a)))) (q (q (q (w 0x9c0774d5d892a 0x4dc06f4d5f814e 0x35860ad8a56826f 0x358e45285910a55) (w 0x15ec3ac891d1655 0x359e29685889acb 0x14f42ed8d650bed 0x17dc2c984d29acb)) (q (w 0x1dac3b889290e1e 0x16442c7875a9ad3 0x176c25d8d691882 0x2d365a684d48b23) (w 0x28c26b4c3b30a09 0xd042194d6b8a7a 0x14f46998d6a9adb 0x35be1748b649a67))) (q (q (w 0x21ba6b8c4790c09 0x35d61758d738612 0x29424a85ff0845 0x35de29e89728bff) (w 0x21ba6bcc46315a5 0x16346204d7b98ca 0x1c2c3b685f709a6 0x122425d85db0ebe)) (q (w 0x5542458b4c8b1b 0x2e762bd8b9c969b 0xa8a6bec5451455 0x310c6b54d7f826e) (w 0xf2421b4d818a7a 0x24344948af88793 0x360e0cc828495f3 0x1d7c37587191861))))) (q (q (q (q (w 0x31ec28b45fd8bfa 0x28c2618c36d0196 0x36162a0819913ce 0x2ac26c3c6e50e39) (w 0x36262038495014a 0x145a2d9c6e50b65 0x359c2d14d8b923e 0x176c3064d678b4a)) (q (w 0x77602081dc9b1b 0xd3468c8d870a05 0xd444844d8f89de 0x240c5154d918696) (w 0x36562ee8d0c9b27 0x1362553c4ef154d 0x57426d4d9787da 0x356c0ee4d9987da))) (q (q (w 0x356e13b886e83bb 0x122c4db80a514d5 0x10c41b249b7829e 0x26844c9850f0a16) (w 0x10c62bd89a886cb 0xcb4197824d1a7d 0x2bae17d8aea9327 0x21ba534c19914d1)) (q (w 0x35fc51e4d9b8bce 0x2c0a6bfc2e504f2 0x2c6c0344b0384f2 0xdde010837680d3) (w 0x35fa58dc4310e21 0x272c50a4d7f8bde 0x2fa26cec54114d2 0x5646604be98312)))) (q (q (q (w 0x165426d85790afe 0x12fc36586db0e1e 0x1d6c3af87610ec6 0xfac2ed853d0bee) (w 0x150411585968eb7 0x12ec25c8c5e9983 0x25664ac8c4098bf 0xa826cfc5cd026d)) (q (w 0x32fc2214da184f2 0x32fe1b686f3123a 0x2b926d1c53d19d9 0x164c6b14da58912) (w 0x22bc21888d48b27 0x2b5656a80e89ac7 0x369e1a8819d0a05 0x185e01780290c2d))) (q (q (w 0x31f2691c1ab1a45 0xf9c62c4da98196 0x1b3c2218577070a 0x1c5438e86f3197e) (w 0x25c07d43e786da 0xe2421280bf0046 0x1bcc367892f0886 0xd3428187150e3a)) (q (w 0x15de1b6840709de 0xd3428d8d010849 0x1096277840706da 0x14c423c8c8d14f5) (w 0xd342da86030c0a 0x340637984b6997f 0x994055874d0531 0xac0128d1e8e9b))))))))) (q (q (q (q (q (q (q (q (w 0x36ae12081cc9a3f 0x1b1436e836f17e9 0x2fd6204840b0c3a 0xdea1bcc02106f1) (w 0x841ee437b8042 0x36b605c87a287bb 0x1da26d7cb931049 0x170c5d547698032)) (q (w 0xd7e2ae835e9b63 0x78253cc5cd14f1 0x9c404a41e1859e 0x2efe2f48bbe812b) (w 0x36a60fc5df183d 0x5451740db8b9a 0x316619e8c58945f 0x317a307c3390c1d))) (q (q (w 0xf5c5a24c5f87ae 0x17a62f48bc0968b 0x315a589c3d71625 0x5c6974bc1802a) (w 0x22961e988a498af 0x334266fc3d919bd 0xf5c5ab4cd185f2 0x34be19c8d9096af)) (q (w 0x311a68fc0131a3d 0x2f146a74c4784ca 0x291e1328a469a9f 0x164a533c3d714cd) (w 0x2ee4607459387a6 0x2eee5e18bba981f 0x2c8a3a7c2450e9d 0xea42b94b239772)))) (q (q (q (w 0x15ec1fa456f8ade 0xdc41d986370dbe 0x134c03d861b0d86 0x4ac1ec801509aa) (w 0x1c3c579821b144e 0x1d7c37584210ec6 0x1bcc20384bb087e 0x17ec3ac89691882)) (q (w 0x2522b9c4890bb6 0xf742e740958136 0x28be19e8a2e95e7 0x27225e1c33b18bd) (w 0x15742cf49c9831e 0xfbe12183ee8b3f 0x2162533c33b14cd 0x42c23b4c5f84ea))) (q (q (w 0x2c42038ae688ef 0x2e2c28d4d918916 0x36ce27781ab156e 0x18943668d0b0a05) (w 0xa6434e869f0e2e 0x64c27782650356 0x57e333815e9a17 0x199e0c881810c29)) (q (w 0xa1c13f8cf91b29 0x26526dac8fd1252 0x28ac2fd854908fa 0x25526dbc5db0bba) (w 0x173420980db0be6 0xc34432495584f2 0xb7432680d49b73 0x36ee18688588c9b))))) (q (q (q (q (w 0x81239ac52f0e69 0x9744024dbd83e2 0x370612e83349b7f 0x35626e1c90d1569) (w 0x32726e2c90d1252 0xd342fe4c9d8b8a 0xb3404145fd8a96 0xb2c6e04dc7957e)) (q (w 0x56401580ec9b83 0x372e10d860c9b93 0x37362a5818f139d 0x316a6e7c4890851) (w 0xf142d04dd18826 0x122461c4dd38b46 0x375604b8d389873 0x2daa4e4c34d1391))) (q (q (w 0x19bc0da4dd78af6 0x90c1178b449bb3 0x377604d8b369bb7 0x108a399c0a90e65) (w 0x2fa41414ddf8156 0x23c25f4c0ab18d2 0x253c14348f188be 0x1d2a6f0c0a314b6)) (q (w 0x9dc1454de3815a 0x24a450c82809bcb 0x10c440d4a1991fa 0x37a60178acc9bcf) (w 0x37ae30183cf0c09 0x25e26f6c2c51301 0x36da6f7c0a3029a 0x1dd43e887d7061e)))) (q (q (q (w 0x5740ad875f0f96 0xa1c4bc89010292 0x37ce29e85069be3 0x37d6432830d10f9) (w 0x20344098de71031 0x34cc46b4de7902a 0x37de46d88d911aa 0x37e642782411005)) (q (w 0x20626fdc30d10d1 0x205c40e881b1a66 0x26162f789849bfb 0x2c5640d8b15109d) (w 0x36826ffcba91709 0x14026d0c5c7056a 0x1d7c700c5af0e32 0x38164a780e89c07))) (q (q (w 0x1d7c34c86eb1569 0x2ac24485f70eca 0x381e2318398956b 0x2404488875f1485) (w 0x2a040754a438d2a 0x28c2540c03103a6 0xfac2ca4dd79bae 0x382653987190e7e)) (q (w 0x382e231845506ed 0x38364cc8ce106ed 0x29a24c9c2e31325 0x287a5b5c54116d6) (w 0x2372707ca690332 0x2daa6b1c8e31ac6 0x287c65b4e118476 0x30c14c4e138326)))))) (q (q (q (q (q (w 0xb04144427184e2 0x385e091877a9c2b 0x76270cc92b1455 0xb3468341d98572) (w 0x387611c89949c37 0x131a70fc2bd1359 0x27a453d44c78a2a 0x742711c4891c43)) (q (w 0xb041964e258326 0x301e05c8c069c4f 0xa1a0d6c1ad0c25 0x62c1434e298146) (w 0x2c965928a3e9c57 0x2d9248cc1a11231 0x2fc2224e2d85ce 0x183423585fa9c5f))) (q (q (w 0x1cec39e89691252 0x35fc4374e318bb6 0x3ac4a78ab69c67 0x38d605a8ac8929f) (w 0x108450dca1b0bed 0x1dea71bc34d0a7a 0x2f640da4e399592 0x33346674e3b99d6)) (q (w 0x2e9a666c15b0482 0x35340da4e3d8b52 0x35366f18286836b 0x367e1508d9f054d) (w 0x11226f1c1ab1659 0xdb421f4e3f88b2 0x75e02081d69c83 0x390e11d854512e5)))) (q (q (q (w 0xc9a5e9c3f117a5 0x2e12722c15d048a 0xb943014e478ce2 0x392e38b8a689c93) (w 0x272e53d89cb0b29 0x293a4b6c2b912d9 0x154c2cb4e4d869a 0x393e255877a8aa7)) (q (w 0xed626a83b509b1 0x25524b1c27912c5 0x233a4aac8590686 0x115446d4e5199de) (w 0x29f42814e5391c2 0x284e5098a2a9cab 0x74a72bccef0f45 0x4f40744e599bfe))) (q (q (w 0x239472888b29cb7 0x231c67788d49ca3 0xa742924e5d9156 0x18940e8429d92ee) (w 0xa761ba829c9cbf 0x77a349c69304fd 0x2b02043c087011a 0x24c4585408d9436)) (q (w 0x398670685249437 0x10ca731c91109fd 0xbc44c24c7398e6 0x39960558a6e930b) (w 0x6fa733c3b116a5 0x1fba734c7030686 0x324c67787f514ca 0x6fc3814e6b8ff2))))) (q (q (q (q (w 0x245648a827e9cdb 0x105a12fc6ff04bd 0x1bfc14f44178dfe 0x95e37f8256853f) (w 0x1b62552c6ff1549 0x1bfc35d46d98dfe 0x223637f888c8d77 0x334269fc6ff1a7d)) (q (w 0x1bfc0344cd18dfe 0x4c637f813080d3 0x264a12dc6ff04b5 0x10b428946ff8dfe) (w 0x2bf458788008a27 0x39be2518c729327 0x27425d4cba90c69 0x8ec69a4e718316))) (q (q (w 0x39d6532875c9ce7 0x398273bc1a1054d 0x3b2730c7030376 0x129c3f94e798256) (w 0x33445cd4e7b9192 0x7400f82a699a3 0x239c67788d09cfb 0x299440e88b51cff)) (q (w 0x74010844c9d03 0x236244808c9d07 0x3a1631480bf01d9 0xd02743ca4304fd) (w 0xd8e1b18e898762 0x143a745c3f509a5 0x12545734e8d86c6 0x3a4617882da9d1f)))) (q (q (q (w 0x12749c9130a09 0x126c3774e959b4a 0x3a5e15d87cc8937 0x2b8a74cc19311a9) (w 0x2b740e54e9b88ca 0x3a76177860295bb 0x3a7e0b781630cd9 0x1262a380490401)) (q (w 0xacc74f81bd054d 0x6d600b81b4837b 0xca5a6c0b11699 0x21ba019c389144a) (w 0x2aba750c30905da 0x2c42ed8a3b0b62 0x2e261198b889d47 0x31142a585af1d0d))) (q (q (w 0x101c5a64ea58316 0x3a9e2ed8ae0969b 0x1dac34c87171a89 0x1b543064d458ee6) (w 0x15cc40846d59b96 0x12ec5a64ea99026 0x3aae0aa8ea6969b 0x339e0c9834d19cd)) (q (w 0x1352756c4bb1d55 0x10745304eaf8292 0x10761a68717121a 0x2d2427884f316c1) (w 0x24340c98503083a 0x36ba5b0c34d0e2e 0xf341b34eb18b16 0x35366a6827e879b))))))) (q (q (q (q (q (q (w 0x5400c8af70f49 0x2d3e1ea8b4e9d67 0xfd2664c4bb1991 0x9ac5af4eb58dc6) (w 0x250469b828704d2 0x199c6a649418316 0x5040a8861a96bf 0x3ade11f8b848283)) (q (w 0x2c120a9c1531b2d 0xc9a6cbc48b0162 0x5545704eb98466 0x88611081c082ab) (w 0x282a570c2a905b2 0x642224a0b8bde 0xdb46964ebb802a 0x34266848eb89a5b))) (q (q (w 0xcf444784bb087d 0x34ec0ea4ebd8676 0x2b8613c8ae09d7f 0x2aca760c2bb15d9) (w 0x3a72559c8fd121a 0x15cc45a4e9d8bde 0x26541f284d29d87 0x1d8c0a4815d0e1e)) (q (w 0x12ec39b897d1a06 0x11843d141498bb6 0x3b161a68ca082bb 0x3a8a763cc851465) (w 0xba44374ea3892a 0x32342814ec98612 0xa42646c4ef069a 0xd143964ecb85d2)))) (q (q (q (w 0x30561b68c148e5b 0x10fc2d68e770a35 0x1ffa73bc6f3123a 0x2c464c4ecd8ae6) (w 0x3b3e22c87109933 0x23e207808f0885 0x29e2663ccc70711 0x136253cc5bf0686)) (q (w 0x34242a74ed180fa 0x1cdc2fc848d08fa 0x3426188830f0bb6 0xa8a619c4ef1865) (w 0x3afa06cc0d914f2 0x23cc4ca4a79846a 0x3adc1934ebf876a 0x351a0a0c30f0282))) (q (q (w 0x2d7e0a08b5f04d6 0x351e45d87a5111e 0x2d7a75bc2e7106d 0x1d94769c6b70d32) (w 0x4ac2204ed592ea 0x10dc04b82869daf 0x10c441a4ed98d32 0x1fd276dc82d104e)) (q (w 0x351e34c86b71a8e 0x1fba76ec3ff072d 0x3b7e3fd87fd0862 0x31ea770c2ef103d) (w 0x1fe263dcaa706da 0x22fc3d688971daa 0x38bc73b4ee391ce 0x13bc6224e2f8de6))))) (q (q (q (q (w 0x235c46a882d1cef 0x236c2ed88db1026 0x2fc0d08c7a9dcb 0x9d42e385870542) (w 0x3ba6574851c9dcf 0x24562d585a71229 0x20ca763c2671d8d 0xadc06c4edb9db6)) (q (w 0xade00d80fa81b3 0x2142708c57b1c21 0x12755c7e31d56 0x38f42204eeb8ae6) (w 0x14642d38ba69c7b 0xa1a776c91d12d2 0xd344f14eef8332 0xc34184885293c7))) (q (q (w 0x3bce18688049de3 0x218277ac30d10b5 0xc344334ef7861a 0x3bee1aa85029df3) (w 0x3b42760cec11b75 0x15a474e407980f2 0x1bb42d38e628ad3 0x398e2f7886e8b4f)) (q (w 0x304a768cec110ed 0x25ba77ec3bf08d6 0xc344314eff84ee 0x3c0e03b84da9e03) (w 0x2caa77dc1951df5 0x102c5734b2b8356 0x2d41638eca9e0b 0x15045348e3a9d97)))) (q (q (q (w 0x3c1e1bb81be9c77 0x2cda784c9290e6d 0x102c0694b37813e 0x15ec77640d3880e) (w 0x3c2e1e585709ddb 0x354a786c9c310d1 0x24c44874d538976 0x1b943668c149e1f)) (q (w 0x17dc38d8d409e23 0x61413f4f138a7a 0x15ec5b54f158e96 0x306e04f8c1a9e2f) (w 0x3c1278cc0b318d1 0x252c2144f05813e 0x252e05983551e32 0x3c62757c4bf1d5d))) (q (q (w 0x2ce05983551402 0x1fd2500c1790365 0x28ea78cc7ef184a 0x15cc3884a3b84ca) (w 0x1bac65d84209e37 0x309445a4cbb8e32 0x32ec3af4f1d91b6 0x186c6a48d4c9977)) (q (w 0x10c442d4d498c72 0x1c426a6c86910c2 0xc3441c4f1f9dbe 0x3c8e17786049e43) (w 0x3c9649f893113e9 0x306a6d5c1ab1b55 0x1dd260dc09f18e2 0x31c600a87a11cca)))))) (q (q (q (q (q (w 0xce44458a4f0f95 0x3b443e64e65867a 0x3c161358f049e4f 0x12ec3258f2981aa) (w 0x302c5c24d4f9a9e 0x370e47e8dc29e57 0x3cb6256856d0c0d 0x10a20ecc1bb03b1)) (q (w 0x42c7334f2f86a6 0x171c13c81f31d22 0x2164085c5ef1e5a 0x29c43ef41f3904a) (w 0x171c5378b43017e 0x2d342458f2894e3 0x29bc6a784d4969b 0x194c384832718e2))) (q (q (w 0x3b446b88ab30d5e 0xc2443785ef0156 0xc441868f2702b6 0x33dc32a8a709a9f) (w 0x1f8473981970d62 0x9a43bc87f10fca 0x28fc732848b04c6 0x23f44868ab31616)) (q (w 0x192c5a642638156 0x29bc5e28b850fc2 0x1c247228e7318e2 0x2ac13186af0ca6) (w 0xc3c188830d02b6 0x18040cc87f884c7 0x11e424587fd0fc2 0x2ac47e8ab3147e)))) (q (q (q (w 0x2e2459787de94e3 0x192c5a687e50fc2 0x3bc5e28075170a 0x1c241938c7114de) (w 0x98c53886af0ca6 0xc446a782ef05e2 0xc2443785ef061a 0x3b4479380ab02b6)) (q (w 0x195a131c7a30f56 0x338c4c34a718d9a 0x55c3af87371802 0x2ac51f89791202) (w 0x12045ed4b4d8bb6 0x2f6e47e8a190502 0x265448084811399 0x2f6c3578c0b19ee))) (q (q (w 0x300605585430a6a 0x1adc34c8c0b19ed 0x6446008a2b0eca 0x3ba638cb4d0302) (w 0x3a547934d4f804a 0x153a131c7ab04c6 0x199a2a7c1930316 0x23f44948d0d19ea)) (q (w 0x34d44bf86af0a6a 0x1fa67ac2410322 0x14a4026860d099a 0x1cdc686848d1a6e) (w 0x1acc4bf89691252 0x8fc01586ad0d5e 0x18d45c280a71816 0x176c0ad8cfb050e))))) (q (q (q (q (w 0x1d2c2088746809b 0x104669d80ec80ff 0x2b8231acd371c39 0x98c3d14d3b803a) (w 0x85c28c426390ee 0x2d143718e8a9ae3 0x283c5d04e1d8c3e 0x1a42507c9950c7a)) (q (w 0x370c38481591e06 0x2eba348c0ab0912 0x25ba5d7c9c106d2 0x25be4378275055e) (w 0x18aa733c263107d 0x24dc4164e738012 0x3a5649b88249d17 0xcfc19c8505112d))) (q (q (w 0x398e73186049e07 0x2082003c0070c65 0x2d9442c4f0d9e1a 0x399c794c30d1e4f) (w 0x6ee0dd87029e5b 0x3cb24dbc3eb136d 0x17da796ce671aea 0x15cc3ea4cbb9976)) (q (w 0x353e0548d4e9e63 0x2092799ca651169 0x24ac69a4f3598ca 0xabc6dd4f378bf6) (w 0x122478487089e73 0xc2479a886e9e13 0x14ec0f481fe9e6b 0xdc1f28b57000e)))) (q (q (q (w 0x3b405280a91a26 0x18bc32580d514de 0x37741198b850c72 0x1bac69a8bcf17fa) (w 0x1d7c35b86290d12 0x176c79a85fb0eca 0x2f14188830f061a 0x12ec244815b09b6)) (q (w 0x1f479b40379a42 0x3ce478484db006e 0x176c131883f02b6 0x1f3419184190912) (w 0x193201bc3231da2 0xdc00240d5802a 0xde19184191e5a 0x41c32f830f05b9))) (q (q (w 0x2b043de840b0ea2 0xa34144809705d2 0x1f443ba82d304ee 0x1d7c37587650cca) (w 0x1cdc3b1870f1d5e 0x25c5d08d730912 0x366418687c51322 0x3094375870f0f9e)) (q (w 0x1cdc3ea875f0ec6 0x12241918ed10ae6 0x29bc03e80d483d3 0x1abc329840b1a6a) (w 0x25c25d89f1155e 0xa345e28d2109b6 0xc4443782771e12 0x176c184830d061e)))))))) (q (q (q (q (q (q (q (w 0x3ce40f4815b0912 0xc8c20c8263107e 0x45c0fd832683d3 0x194c32a86610d62) (w 0x161c24580bf14de 0x21ac41b8b6f0ffe 0xbac17382e90fba 0x9dc1468289012e)) (q (w 0x21ac1758f2683f7 0xc2443781fb055e 0x1c3c5e241fb861a 0xc8c76881fa83ff) (w 0x399a01bc03703d2 0x1eac01b83230832 0x3bc477f886a806f 0xbac75b41e9861a))) (q (q (w 0xb762e58a9283f7 0x18be0c785411bad 0x1392325c57b1aed 0x13962cd84b508f2) (w 0x145a326c4071c81 0x37ca32fc33b067e 0x19861a6853d1886 0x289406886210d91)) (q (w 0x101c3318b130c92 0x32aa068c4c30982 0xf744e044c38476 0x162201ec8f7007a) (w 0x155e2d185a50aae 0x2522310c9f906d1 0x19262ed8ed30eca 0x1f323a8ce470361)))) (q (q (q (w 0x23de2e3803714a6 0xc3c193831102bd 0x24ac4a449f18482 0x35bc3f0492b92be) (w 0x30024fcc27918c6 0x294e5a681910302 0x2a0445388830f32 0xa8c15080bf0342)) (q (w 0x2ac4b9830f0622 0x390c4fc8bab107e 0x171c01b85db1256 0x29be13c857b0482) (w 0x292e6168a4b12bd 0xc244378a6f0009 0x39dc4724a6f91ee 0x25246b787fc9503))) (q (q (w 0x22cc01882a50eca 0x38b441a82331852 0xa962ed8d730b8e 0xa041a78c0b170d) (w 0x195447e8a230d62 0x318405f80eb0ca6 0x230c3da889f0156 0x2eac4598d730062)) (q (w 0x29bc47682a5109e 0xa9647b85c7006e 0x25263fd8ec916c9 0x29be4948ce317b5) (w 0x19dc1878c0b1cb1 0x6042498a6f0d5e 0xc44e88ae50322 0x21340558bab1162))))) (q (q (q (q (w 0x176c120892b1292 0x230444d88eb11d2 0xa4c01b82a50f62 0x2002152c8f70b8e) (w 0xc244378c631c86 0x24ae40d857b04ea 0x8c43b2869919fd 0x28ac0ce8189048a)) (q (w 0x1d0c40b8dfd12e6 0x207440788090efa 0x200c40c881b0af6 0x55c0168ada8e87) (w 0x15ec4b9853519ca 0x1d3c32c80e89293 0x2fc4a48311064a 0xc2443782790546))) (q (q (w 0x203457284930902 0x24ac40180ab1756 0x203c40e881b1032 0x23dc152877d1012) (w 0x35ea152c0370b8e 0x15ec72188210612 0x19666fd8703061a 0x644333809f14dd)) (q (w 0x19fc36b81d50e9f 0x166c3a2873d1c62 0xc9c4f8807b00e6 0x14d432480370996) (w 0x23de12089730a86 0x1b6c5d384e50bf5 0x1abc35989691252 0x11940b488f70d5a)))) (q (q (q (w 0x9042ed80370f8a 0x215c32487e50af6 0x294c186885d0f12 0x20e44b9830f0622) (w 0x15ec3c4885d10ae 0x5a677c8241061a 0x202c15286591bf6 0x1966186886a89cb)) (q (w 0x2a2a152c2a509ca 0x1b5c03d80770e9e 0x17ec2cd848119ca 0x1abc35989290db6) (w 0x1dd43e587d111ee 0x150c29a85db0f86 0x1de120857b12e6 0x15ec4b98a53107d))) (q (q (w 0x1396188830f0482 0x4c00b8ee903a5 0x288c39145358032 0x139419c883d0cbe) (w 0x1396120857b0a6a 0x14d65dc89711795 0x90429a84e500ed 0xac54a40778bb6)) (q (w 0x1cf45a081d50b36 0xc454a44e58cee 0xaec03b474f8056 0x1de1528f3902d2) (w 0x904187831118e1 0x230444d884d0fb2 0x5a415d80770f62 0x2f6a03bc2a51e72)))))) (q (q (q (q (q (w 0xc9c4bc86af0322 0x4140498b0a82d3 0x1d643b2846f0d32 0x1204204865d0bf6) (w 0x5a40ab8ce50c72 0xc2405586490bb6 0x28fa049c311061e 0x1a646058b0b17ae)) (q (w 0x28643b286af020b 0x5a605585db0bf6 0x124c2c0860b0125 0x2f5467b409382d2) (w 0x6440c088fd0caa 0xc9c4bc86af0d62 0x1926188830f0156 0x9447bcb7115b9))) (q (q (w 0x131420386690e96 0x25a452686250c1a 0x1a3c34b86950d32 0x176c01b84cb050e) (w 0x102c64246698156 0x604333874b19ee 0x1c14334892b8322 0x2e14672861f09ea)) (q (w 0x176c049864902ae 0x12042498311061e 0x353c1ac409382d2 0x24bc30684c51376) (w 0x1a3c34b8969149a 0x2ac2ed8287172a 0x160427a87051256 0x2e14672861f0d7e)))) (q (q (q (w 0x1204049823f064a 0x21bc13c81690926 0x132c184830f0622 0x24e2e385db006e) (w 0x1de40580771141 0xd6614388fd09c9 0x1d1c36d84f50aa5 0x33dc205868f0d2a)) (q (w 0x18e435e86670e96 0x6440c9818b170a 0xc3c18883590302 0x132c120857b0156) (w 0x18ec0734359806e 0xac35886550cf2 0x2c2a262c1571816 0x330c1ac44e5964a))) (q (q (w 0x1b6c2cb859b076e 0x13145c284e50d2a 0x15ec120830f0622 0xc2443782790156) (w 0x23142e382bb0fba 0xabc42887b91146 0x2074475830d10d6 0x1de03b82a511da)) (q (w 0x1f0a152c03103a5 0x368c44b43598576 0x3a6c3e643b78672 0x216403b80371d2e) (w 0xc3442e44e5861a 0x3945e4874e8aa7 0x5c6ff40e58026 0x2f6455480e503a6))))) (q (q (q (q (w 0x19fc188830f061a 0x302c3af87190dd6 0x17e43b286b7064e 0x18ee29e82410bb6) (w 0x15d40728aab0a41 0x1d9433f89731552 0x176c2fc875f0dd6 0x1486705822281cb)) (q (w 0x1d9435b80e5064d 0xc3c12085c30bf2 0xdc2ed84cb0622 0x145431d86fb1206) (w 0x20fa072c0370996 0x39403b463b855e 0xcfc27f407789ca 0x1d946c940e58672))) (q (q (w 0x90429a807689cb 0x41203bc80b0bb6 0x1dc45041058d6e 0x2c442614077800a) (w 0x1ac433c8241031e 0x2faa29ac6b30db6 0x5145f8464997da 0x119416385d6828b)) (q (w 0x1742334c7c51072 0x19a42e3891706b2 0x3c1a1acc037061a 0x1c1652c86699662) (w 0x3be43a7cd2310b1 0x21923e1cef51dee 0x331c5a549039a46 0xdc59887c29257)))) (q (q (q (w 0x28aa3e1c35916ee 0x1b443b28c4b0a62 0x25c649b88209293 0x1c5c28d81c90a05) (w 0x13bc35686af123a 0x118c57980829433 0xdc03b87c30107 0x1c123e1c35901c2)) (q (w 0x20fc2e18037122e 0x294e16885d08e0b 0x1c1640587050f85 0x3ae23e1c5c714a9) (w 0x1d9431986b700da 0x14242988a2b139e 0x176c1a3834f0692 0x62c1198311061e))) (q (q (w 0x2be4249894080db 0xd2660f88fd1252 0xd3e01b87c30f99 0x3b1422180d1087d) (w 0x219c3c4885706da 0xd34203830d061e 0x35142a485371772 0x176c0c9834d19da)) (q (w 0x3ae4512815e81a3 0x1b41a486af0d92 0x25c4188830f1d46 0x21743c4885706da) (w 0x1b6265830d10ce 0xf541ec83d716b9 0x3440368df482bf 0x3bdc78380370646))))))) (q (q (q (q (q (q (w 0x1f0c77a406d869e 0x1b601b806d0f9e 0x16bc3af87190a05 0x3462ed86930bf6) (w 0x1dc01b8b3100d9 0x1eb4049406d8e0a 0x18a44a4434991c6 0x24c01887a51722)) (q (w 0x293a1a7ccef0156 0x41437887651426 0xd3c46b84070f62 0x57a1a4ccef0692) (w 0x1ba21a7c8bb080e 0xd3c1a446e98062 0x2cc413d86e90bb6 0x4144a44349806e))) (q (q (w 0x3bdc4a888670f12 0xd246fa85531662 0xc8c67780310dd2 0x2fe21a4c27b006e) (w 0xc3c188853717aa 0x1a5c5218a4d125e 0x124c0558193147e 0x216a374cae50902)) (q (w 0x1e64453830d0126 0x229c45886e91106 0x189447b40938692 0x1a5c34a8325149a) (w 0xc40558a3f172a 0xd2667786fa864b 0x1e0451581050ec9 0x62c28589370a62)))) (q (q (q (w 0x149414d85c3064a 0x170c1bb83491302 0xa6e01b8b310126 0x13a2192cb31069d) (w 0x295c1c384b5027a 0x194c364888f15fe 0x39945118b310dce 0x106419d833d0672)) (q (w 0xc42e180ab01c2 0xd2414d8a528693 0xc8c5728479064a 0x38413d85db006e) (w 0x261a049c0930b86 0x5a460585dd0926 0x1ac43af830f0622 0x5a60c98a3f1202))) (q (q (w 0x1bc43b28a131375 0x22bc59888ab020a 0x229c441879902d2 0xdc03680ab0126) (w 0x30ba036c70500ee 0xe5c07a83690786 0xff42318abf071e 0xc8c5c782d115e6)) (q (w 0x118c55f827b0832 0xbb43a44093806e 0x19c09c82611de2 0x11c425984c90dde) (w 0x3d401c8c2f09d6 0x2bcc2e3839706be 0xc8c52c8a650106 0xe61fe8463157e))))) (q (q (q (q (w 0x1dc20c806d0126 0x167a036c705006e 0x1b440540778752 0x129c505406d800a) (w 0x27c4017894c8127 0x90435b867f1da6 0x14c474e87c081eb 0x4161a68d411572)) (q (w 0x3b4c0b4c0930f79 0xc2443781050e3e 0x1f443e787d7162e 0x4163ed87750f96) (w 0x2ae42988e9d1041 0xc2438f886f1a82 0x21940c9834d01ea 0xc3442e878910ae))) (q (q (w 0x1f0c6fd87c30996 0x4143e18ef5020a 0x416290898c81eb 0xf8c661895d09d5) (w 0x166c09e81510a8e 0x1d143b989790b2e 0x90401b8ed30162 0x20840c58311061e)) (q (w 0x21bc04987e50ad2 0x215c433857b0612 0xc3401b885d0f12 0x1f3423287c31bf6) (w 0x1b41ac80f5020a 0xc0441040f5806e 0x101c2bb8cbf031e 0xb1c63c8bb310c2)))) (q (q (q (w 0x119441c885b10ca 0x3be401b830d0f86 0xdc232898d0f86 0x1b43e6890b00da) (w 0x5a4437410581ea 0x5461438a33193e 0x2cc3ea8efd15fd 0x263422a8c1b0842)) (q (w 0x16b427787d90b86 0x24446a085030b5e 0x1a3c34b8695125e 0x2c5c1a68a2102a2) (w 0xdc03684190fae 0x1f3c3e887cb0eea 0x1b407a81051216 0x21bc04987e482a3))) (q (q (w 0x1a641438a330162 0xd3427785030e3e 0x3be418688650326 0x11943e1898d1dea) (w 0x3d4082890b02a2 0x2de207ac03700da 0x36bc3044105861a 0xc141848e6282a3)) (q (w 0x292c4c9872f094e 0x5a620c8e5113a2 0x62c358895f1069 0xc46168cfd0caa) (w 0x1ff473887e084c3 0x35cc049856904c2 0x242c37d416982d2 0x414677816904c3)))))) (q (q (q (q (q (w 0x221407a803700da 0x5043388e3a80db 0x5c1868bcb061e 0x3d6119818b039a) (w 0x1b452c85c71b75 0x1d4201bc80b006e 0x2cb400b8179061a 0x91411883d3123a)) (q (w 0x34cc3258c3f0eb2 0x15ec29e85db1456 0x4161328b0a80db 0xa1a0b4c46312d9) (w 0x2cbc6dd41798d32 0xc5c4374037806e 0x3bc214dceff0463 0x16d4310432585d6))) (q (q (w 0x118c1fe8a59071e 0xd3e2b18e9c8693 0x1b20eec2c503b9 0xd662bd8d770482) (w 0x3b821afc5cb0541 0x16b4213436985d6 0x109e7058af28787 0x3832249c55b0009)) (q (w 0x17bc72443dd87ba 0x13a615f8e348967 0x20fa275c4a30f55 0x35e46e340b5816a) (w 0x151e2dc895a8a43 0x3b722b1c5ef1d21 0x9e450b403b8076 0x188600c8b4e8b3f)))) (q (q (q (w 0x42a374c19315b1 0xcfc609410b85e2 0x1e03580068ddf 0xf2035c2f103e5) (w 0x64533403d88ce 0x1b6673e86d883e7 0x340a06cc5cd01b1 0x114414e45cd88fa)) (q (w 0x1c162298954853b 0x3afa3a8cd3519b5 0x2ffc70e47c1978a 0x1e00980068f87) (w 0xa72317c2370c5d 0x8a431a429d8b96 0x172e2038bf48453 0x18d617882ef0fc1))) (q (q (w 0x25ba293c5270e05 0xab416e47d18612 0x257c5fb8326855b 0x24406a47d9829a) (w 0x5c28d40918252 0x1c6c2fd48f78032 0xa2a4a0c4ef0a06 0x12ac18184350b7e)) (q (w 0xe0c2ce43038172 0x19e436d850703aa 0x1abc35886b30e2e 0x34120eac541031e) (w 0x16046728de9150e 0x16fe1b689a90b9a 0x16fc2c0848d0291 0x526187836d1352))))) (q (q (q (q (w 0x14f42d78ac51455 0xd122dfc5db187a 0x19e617685bb1a76 0x3d607a867b16bd) (w 0x1f3233dc1930b7d 0x75407a49499d82 0x3b4c410871f0e8a 0x18143f2885b05de)) (q (w 0x128c2f78985194e 0x215c3c4886710d6 0x3d6186824110ba 0x128c52c85b711e1) (w 0x23c62f38ec683ab 0x21ba4aac60b0a2d 0xb9c6b9495b84ce 0x152c6a8495d96ca))) (q (q (w 0x25c62a58c1c92df 0x2112148cdad0521 0x15246764979806e 0x11b424c49878696) (w 0x16c474386930a6e 0x28ac38d8cb688db 0x1bcc260843e8e37 0x9a413587591a5e)) (q (w 0x64c06886930e6e 0x302c67d8b84939f 0x10fc37e86b70d32 0xdb44e7849908d6) (w 0x33f4236871b0a6e 0x273e0c989870062 0x1d9430a86b71e55 0x1cdc134826b06a2)))) (q (q (q (w 0x27460c9869301a2 0x27c667d874b1909 0x19fc339830f182d 0x9ac1a887650006) (w 0x1a4c068873704d2 0xdc3d140038326 0x11b62a4846c9427 0x50407681a51719)) (q (w 0x247435b8629154e 0x1cdc1a887590eca 0x53401885db1282 0x145c2c08ce4942f) (w 0x6945e04a21923a 0x19d405080ed03a2 0x121424b8a210ca2 0x2a2c116823f142e))) (q (q (w 0xdb401884ef029a 0x11ac206843e8143 0x145c2c0849888d7 0x285e379891d08d6) (w 0x1774687854919c9 0x1c5c4948a311443 0x2a2c076823f0ca6 0x34e2511c031029a)) (q (w 0x175205dc4790176 0x171c22e863b8c76 0x292e05f8586944b 0x288e0508a23108e) (w 0x288c47b8a71179d 0x22f2511c14d09de 0x294e1ec88bb1352 0xce444984911281)))))))))) (q (q (q (q (q (q (w 0x250652985db1446 0xabc511c2ff152d 0x211c77287f504ea 0x9d41578a9694ab) (w 0x299e42487f71812 0x29be00a801718f5 0xce4538cca11d79 0x29bc11f8ce5150f)) (q (w 0x2a2c4be8581091a 0x56c25d89a90b9a 0x250452a836d14ce 0x39dc28a81c514a6) (w 0x37424a0c0310bb6 0x254c06d83a708e2 0x1fba06dc4530826 0xabc25d81551446))) (q (q (w 0x209c45688ab04ea 0x289406d89411082 0x14541bc85db1cee 0x1adc5c18aa681b7) (w 0x11c63ac8765123a 0x328430a80c50885 0x13f42a486d718b2 0x11c42fc85dd1a1e)) (q (w 0xdb40c18195029a 0x4f460c838a9283 0xdb43af84710d96 0xe2450b86c692a7) (w 0x17e42fd84fd0a92 0x25043f184a512a6 0x20f4421884706da 0x11742ea82af0f0a)))) (q (q (q (w 0x13bc2ed84190996 0x3b9227ec0310b8e 0x1b1e0e2884712ba 0x25d43d488931281) (w 0x176c0a686c708e2 0x11c652989490a2a 0x12ec5378a870291 0x11c452a8a6706da)) (q (w 0x14540e284fd14a6 0x284c06d85db1cee 0x28842fc40db9292 0x3b411f86531252) (w 0x11c60a685db15b6 0x2ee3b280bb0bf5 0x171c06d84530c75 0x257441340db9426))) (q (q (w 0x176c73b80db1082 0x1e24050886081b7 0x286186885d10ae 0x3bdc69187891281) (w 0x2172050c0a10bb6 0xf641eb88bb1862 0xce4495885689fb 0xa3a2fcc0310676)) (q (w 0x52417f886308ba 0x20e43c488210fca 0x17e405087111a46 0x176c73b84ef09fa) (w 0x36c68e8ef51292 0x284c070851506f2 0x292c23840a19292 0x36e3d288bb0062))))) (q (q (q (q (w 0xa3e29e8e1912bd 0x263206dc0db108d 0x12ec75542ff88ba 0x13f642682ff1092) (w 0x3b400b8e5f0cad 0xc42c380bf08e2 0x257441245f9829a 0x320c60645fb831e)) (q (w 0xe6c1ce839f02aa 0x8b411f83d700b2 0xabc2fd8a8b0bf2 0xc42ed80db09fa) (w 0x25240a681110b8e 0x224c25d815480b3 0x20f444782af1906 0x1662e385db00b2))) (q (q (w 0x320a06dc0b91321 0x2a5a116c2af0b8e 0x2e43bd439b9d92 0x16441f8991073b) (w 0x268a02cc0a11426 0x112c238439f88a6 0x11c61cf8a128897 0x13f6184870510dd)) (q (w 0x164238884d05fe 0x1660508a130526 0x11c64478ead1125 0x17e677c81c5037d) (w 0x17e22fdc30d10ad 0x112c0aa45f986ee 0x217442b878910c6 0x112e18680310bb6)))) (q (q (q (w 0xc343f280b90791 0x109c57182d10896 0x171468e8e8306f2 0x1642fc84530826) (w 0x71450980e10646 0x1fba02cc0a11292 0x22b4756839b8736 0xabc13a88ab05fe)) (q (w 0x210477a8a13073e 0x16605080591162 0x2861168b2f1005 0x1d6448e89551c5d) (w 0x20ba1e4c4ef13ea 0x234c1b683c912ba 0x182c28c43c9855e 0x247415081a10897))) (q (q (w 0xf244ba81550eb2 0x171c2ed8275055e 0x3ab442443c989de 0x1fda1e4c3c9108e) (w 0x36c3fa451981b6 0x36c25d8ee681b7 0x34d206dc2af0a32 0x1ab43838ce500f2)) (q (w 0x25f47178581091a 0x26a40ad82b90b9a 0x2124401836d0976 0x36c3c2883d108e) (w 0x25240508a530792 0x33c440540a18bb6 0x16450980a10e06 0xe7c4b688028143)))))) (q (q (q (q (q (w 0x5541cd40db88a6 0x176c11688ad0976 0x9d440682b91156 0x284c06d80a11082) (w 0xb1479040a180b2 0x117477985d701b7 0x3bdc7568f0082ab 0xe6e1748a96845b)) (q (w 0xc3477887e504ee 0x3c84116c22d058a 0x16450981551de6 0x36c57141558142) (w 0x34741bc84531de6 0x38402c80a102aa 0x35b202cca131292 0x1f8c050c345094a))) (q (q (w 0x1364386838a82ab 0x12dc23e89be873f 0xf941f68ce50793 0xdb44d48581073e) (w 0xc425d815b096f 0x17e623c8d6c8a33 0x1bea31dc2c51331 0x8cc545405980b2)) (q (w 0x16602c80048d8f 0x1c36018819319f9 0x129433c84ef13b9 0x24ae41687f511ae) (w 0x1fc44a0c9cf0ff5 0x1c0a4a9c7790fd6 0x257625289dd09de 0x208c3c089cf1065)))) (q (q (q (w 0x2574202867902be 0x1064386892b12a6 0x3a942658193038a 0xc2443782ff0bb6) (w 0x1644a4845d0b8e 0x343c672470d9426 0x37bc769823f0eca 0x1fbc33c895c9067)) (q (w 0x2524184886f1066 0x220c4538193038a 0x176c75288270f32 0x22c438d85370a92) (w 0x1174386892b85fe 0x1c3602c85c71426 0x22f446989cf11bd 0x36da4a9c7a91126))) (q (q (w 0x1e944c8c04d1262 0xc440c988bb111e 0x29bc28c49bf861e 0x14dc52145198976) (w 0x1ec44ca89cf809a 0xc3c18889870a32 0xc40ad8a8b047e 0x29c444d45198326)) (q (w 0x23023d8c33b0672 0x11f43d8851914a6 0x8fc4df84bb12fa 0x176c4a9815b1516) (w 0x1466018819319fa 0x1ec60c989cf19c9 0xf4e1e983d5073d 0xf565e78b6d1d75))))) (q (w 0xe8439c858316b9 0x1ec402d833b067a 0x25f423e83d307aa 0x2a2c11f89bf0976) (w 0x146428a87ab02b6 0x176c20c8311061e 0x64c67e89870b7e 0x1d0c9490062)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1393935426897237298466369707979036657295884294),(2,2064508),(3,23576857594766550171230217),(25,812168457568843949980946464772),(26,9740205143287027277828),(27,696385),(28,623994626030085652193790459969),(29,8892303531561723437201),(30,8412670171245624762521),(31,92369178460297),(32,109961364504713),(36,90673605782061409068417053),(38,3434484917875648073297154276321765249322786822),(40,72846488418328237785325725),(44,1135032463845236788),(45,14942214005766452543494),(52,64986552030362043277246598),(53,1139513520598466604),(54,4612194981816908128296),(59,132506588061901),(60,1585320401456996369),(63,4605644272167958963723432663503527904781844484),(65,1085491218744672408),(67,941353488532947089),(70,37783433354953238615048212),(71,1540278906014310419),(72,25994783057009696403808272),(73,139103321940125),(74,15237393441090730926099),(80,1013428677709635718),(89,3726625153941189836805),(90,86321931657268),(93,1069645181564496552936288002170),(96,9866139701226494640779349021149481066978768789510),(104,4612140932571851038756),(105,10256772556582583205911),(106,212949262803023434589264822288),(108,972895729294319769),(109,833265997963599924),(110,74356907868128918665347224),(111,117658348617879),(114,195720318328899),(122,306289524717493634040185289886625092247593),(127,85837127659277656353087508),(130,1387155418165714969),(133,1139513522344272029),(134,6936818042713054347415),(135,122610177753243),(146,1585320401322631191),(150,1603340297994346537),(152,797232802361991302),(155,117658147291287),(159,106390084321065884673318929),(160,119695462409371970223448070),(162,119686534126683053747281926),(164,20771276762515151272136917958477029382),(168,1139531664621174828),(169,12986944728737324965905),(170,68010047306128419272949788),(174,14563876948),(175,67076048437327),(180,123708548505769),(186,557139516568430222437820596368),(188,238047824478228),(190,130869835760325128897200163),(191,10920720216006859235363),(207,11419197076555677939049360733958707010131013451780),(214,973052003153381909922811265028),(215,13208377720165357772847),(216,10846928735012546469922),(217,10847144907794660253730),(218,252563344060155608334577418256),(221,100616656707686),(222,69822587350204539489927302),(223,127006882054312),(224,126455515512999),(225,126456052408487),(234,1139536614907355337),(235,60453080175277038141374608),(236,127005875372201),(238,900819442619170968),(240,110512731136153),(244,828762399142019137),(245,1581110),(246,1342130966025822242),(249,262472003637472712148096761872),(250,128654404575399),(253,851283146057941036),(255,235851754364960),(271,1085497268273725648),(272,126455314186407),(273,131956899356870),(276,517249968732870609721648218416342255255558),(278,554661822990332475865249587265),(280,1523767),(292,2271823009066154195719340926566406),(295,8892159402078050238600),(299,58337570675921678262050950),(301,869292046204256390),(303,1085473624947933318),(304,16980516964),(305,123159530962997),(312,1396146123604959251),(327,37783101282017119312257049),(328,846777897163399252),(333,139100570427447),(334,8523364153085176258743),(335,58337570702943275355152518),(338,10920801280799883444249),(339,101167352037526),(342,1040432131384688809),(347,7969822186296669536391),(353,833265447134036008),(363,103366643761306),(366,1040432681274720425),(383,15503990997),(385,9335025395926883016861),(402,1139514621788856385),(411,67),(416,1613958),(417,199),(418,1728646),(420,76473450448213247631368390),(423,139104395681965),(427,11953868503918762827780),(428,563012082741321793),(429,11953940565911115702276),(431,1040432681274720422),(433,1053968221517553861),(434,125907504636073),(435,125358017413317),(436,1139514622123343916),(439,179226167279687),(440,179227241021511),(441,179227241136199),(443,14362935495),(444,15436677319),(445,15436792007),(461,7859155249697805189277),(462,117110136283164),(463,29319919473868721944264712),(464,4543789653934700353122970955587625),(465,14942340130748496445506),(466,1679494),(469,1794182),(470,1925254),(472,128657491853447),(474,1585320401457225760),(475,8412278309691880546345),(476,1531270608053706772),(481,12544231877068844466196),(484,37782510954695859953516576),(486,125357748953229),(490,423386195876323335),(493,1080978823225868432),(494,14295818424),(495,123160269373598),(496,131957436268718),(499,3980836842683139703456632249735431159801757700),(503,34156213151728085561057297),(505,12396644407632368042000),(506,12396716465226405969936),(512,1008921229187940496),(513,7),(520,871594416043372443829702672401),(522,990912329042010260),(523,74357203020540446424416406),(526,15385039471619370197028),(530,31133566489239492302782484),(531,1843399),(536,508963389251969097),(548,999917878962077846),(549,1612345298024914982),(551,25503178877),(557,8892344074404737130656),(565,1540282205959020614),(566,170159296240672881057321846659040267239452),(567,124826092304153396034289690),(568,8265105184066109972509),(571,8191345281055680061597),(575,1585320401255530525),(585,132507057823868),(588,2150173130585465956269840052797468),(589,596755109167340390603537588400),(601,139104060186811),(603,1393936787362131583812921101017857304777785350),(609,13577312605488040910893),(610,4989925902352286639247541191999505),(611,100067236438119),(612,122610177982622),(626,28992905341),(628,106115020071065),(629,139103053717600),(638,1008924528325697590),(646,132506520682669),(648,15369674953),(649,1062975420973654229),(652,313097000291890534750501088300631509508121),(656,1085491218744918209),(659,1108016363505762406),(661,124826092376219787239112746),(666,794831862682025160520887541801),(675,127005875396777),(679,18611402986106112290205841887171256357),(681,12214460481),(683,9335137995265026687150),(689,1139513522008596634),(692,139103590375597),(695,1135039063399366828),(697,68725987008597),(699,4381456082568430915963916080717860),(705,13503521126143666995246),(707,12282405014),(708,131407344877742),(710,15495828033998361911381),(712,4612194978517769445425),(713,37726371512884956802973384372658518878577282498566),(719,9224218816401340883101),(723,1535795100147032132),(729,1544801748974714930),(735,4612194980714175078436),(741,32702359267595289713600295000233718136685224574980),(742,563003285842878534),(750,208915598762085),(756,124834135071054884078067732),(764,972894631594344541),(765,12214362177),(766,37783433323425292444311597),(767,4612172453921891262489),(768,1139548160853319900),(775,207996898847158477818741964804),(776,14352044320389790793794),(777,14499438098204019703812),(778,14647012050793696116740),(779,12961453738225985678134984434667036678),(780,14794766178158820032578),(781,14610172612439680614406),(782,15089733908562725355524),(783,15089787958356128956422),(784,3763460089245669244944),(785,11400650846886330859556),(786,3481897),(787,3514653),(788,3547417),(789,193140408490553001469529890820),(791,508963389520060457),(792,3318025),(793,1582216129874555527191914881269764),(794,1139514622123278364),(795,14351918195407746891782),(796,14462598659850004201478),(797,118211795656873),(798,193137991081698689172025507846),(799,124825206662251983023669283),(800,487302628405056773691409991461559163027462),(801,128452869835063674763231274),(802,1878068121400131634),(803,1896082519909613618),(804,732949363068065809792615391240),(805,563012082741321776),(806,12618036868861838139465),(807,3350807),(810,3449113),(812,138550679928897),(813,1711436586065731685),(814,3219739),(815,196819964190787),(816,37783433377473435775082532),(817,14499618272979467206722),(818,3547421),(819,119988322805682997972582406),(820,1040455222403973288),(821,3481929),(822,95668115996806),(824,3252519),(828,609136020348403209280588939421),(829,563012082606710825),(831,3547433),(832,3219755),(835,3726625146244608368665),(836,3547437),(840,37782510914142569163333649),(841,563000534513369124),(844,3547445),(845,2547993),(849,3547447),(850,3383611),(852,3350847),(853,79),(858,1445708813008764960),(859,3547457),(860,3219781),(861,69822587350213885338714246),(862,3219821),(863,3252549),(865,3252551),(867,2398279414107877933064),(869,3449161),(870,3481959),(871,3514697),(873,130857387614409),(874,7748182559818357853107013773000770),(875,14610298737421724516418),(876,532372554500314458727791304864),(877,3481969),(878,15053020595190753755202),(882,3514711),(884,32644797613767974376046633),(885,3449173),(887,250093812170447533423001124868),(889,3383639),(891,2892119),(893,1867876),(895,7121285486748617646214),(896,10920688689159931633669),(897,1884262),(898,1008924528326697014),(902,41875306813752185166618945679461457961),(903,3514721),(904,1753174),(907,3416421),(908,3449189),(909,4612172463818771177513),(912,34156213151734133345009712),(914,1616852745674481734),(915,127006882062505),(918,120960574455942),(919,8412471988114417819676),(920,990909029164671124),(921,15385039467768126316549),(922,1067482316921069746),(923,25502392412),(928,1067470223769706644),(929,5111761500860725083245744270671897),(931,1860053722890649650),(932,135802304028826),(933,14647012061241271173124),(934,25691703047370651400871958),(935,6715078761425551040537),(936,61151303488048738396724093338677280793),(937,1139516820744978580),(938,10920927381589718278152),(939,2398315446752919101445),(941,170159960874965566448643777933987402686470),(942,15369666760),(947,3137845),(948,3763523139640452431888),(957,1277980),(966,837765198806908986),(969,10920720214357323309064),(971,1337631218984419376),(975,13577312604387119833129),(977,1736788),(981,1835104),(984,93545331599972094832048335726217259419469862800588806),(992,3925075450783760361635158911722570020099850246),(993,3925083619056008819027547011527865505421590534),(998,1245208),(1000,139100503318593),(1004,96720412005798554229776409),(1011,7121294495048188510236),(1014,1139548158973976733),(1029,1376296),(1042,1409068),(1049,1393940867593253009715030336416885694540226566),(1055,1474612),(1068,1490998),(1079,1523770),(1080,869298094457749657),(1081,7896044164967907401751),(1083,1572928),(1090,1638472),(1091,12544200348022356475909),(1092,13134568225872583958569),(1094,139104396026044),(1096,1582191373794258791633498526580740),(1098,58337459905374246998802568),(1100,99136086609449551411879961),(1102,999920077515260000),(1104,1966192),(1106,2292174757820739162940200003551238),(1116,954858789118541908),(1143,1139546508364284085),(1144,441397847418904612),(1145,12986944727088997072925),(1146,12987016787980898795549),(1147,196819494387719),(1148,106115020243117),(1149,1582186420220897410657437207363590),(1150,3416373),(1151,208915598770235),(1152,3449141),(1153,564555667839405557962009550873),(1154,1139548160517480629),(1155,1139548160517742805),(1156,2150158270771006118228631549427716),(1157,16980517093),(1158,3416405),(1159,169328482099220),(1160,3481957),(1161,2924853),(1162,554002134572900388),(1163,1499317),(1164,1445747292828409864),(1165,3383607),(1166,3383655),(1167,2941285),(1168,33249445000048514215288873),(1169,16510263465),(1170,135254225985689),(1171,14295687321),(1172,3416445),(1173,2743297949442972025695645441425929269645058089),(1174,169328750534676),(1175,3514709),(1176,3121461),(1177,37783433354950488090910740),(1178,1387164214124494889),(1179,16175112365),(1180,16510361781),(1181,16510361769),(1182,101166882299943),(1183,1387164214124494893),(1184,11550823563874324508923107988588599881804184143721374079459334),(1185,12987070831177568067609),(1186,108210298332287598609088534),(1187,16510361753),(1188,532504),(1189,3726656680787848871941),(1190,10920927384338698674184),(1191,250080512621206049824081870856),(1192,3210116305033915211784),(1194,1612345298024915014),(1195,3449175),(1196,1544801749780144215),(1197,12482682931),(1198,4665511347147416136639188293820452),(1199,11806425149668885504025),(1200,1585320401323089952),(1201,1139545959749345463),(1202,16845906089),(1203,1139516820946346165),(1204,3383679),(1205,14497276088),(1206,14497013929),(1207,563005485335552036),(1208,309521885785522502704942096409),(1209,563012083211141168),(1210,208915598680093),(1211,9076770979996407218326),(1212,116560312672308),(1213,1535780805556273184),(1214,4612235510914550038560),(1215,37783433354953237272592409),(1216,1892536),(1217,1139534415078768788),(1218,139102516633757),(1219,4612140924325849374761),(1220,1769683),(1221,125908645748947),(1222,1892568),(1223,16510623957),(1224,766323356466837580057567218112701873360960096924701163526),(1225,1026915284315185189),(1226,2150158270771006118235229424582662),(1227,508950193501503496),(1228,14430150840),(1229,1337599329254555670),(1230,14497095861),(1231,3137889),(1232,14496997545),(1233,14497013941),(1234,14563876936),(1235,37783433354953238614933524),(1236,495452590369857609),(1237,13490389145),(1238,106115422945461),(1239,16980418604),(1240,2629941),(1241,7121258459103539544200),(1242,14497095833),(1243,34155881083312061513179161),(1244,14020088513050138288157),(1245,1531271707766587412),(1246,85838345315523856779345932),(1247,291302477320521020365906299696344895528976),(1248,8412688191692790612104),(1249,1139548160852983981),(1250,1139516820946329778),(1251,1876102),(1252,34155881083312061513310249),(1253,279807698323495990643430916169),(1254,28186746972),(1256,170157966830090840541996383553879214858246),(1257,64079857652130375701569671),(1258,101166412267655),(1259,15973802150),(1260,1914069978505052168),(1261,2924885),(1262,544758907139085297784979890212),(1263,1582191373794443236556237485244420),(1264,1013416029299327112),(1265,13134545706773861965860),(1266,1387138925356941332),(1267,1607814207385141268),(1268,1607853794636169308),(1269,1873550777608962080),(1270,2695449),(1271,1085473625619144864),(1272,65965413987459128811088709012177338372),(1273,208915598639163),(1274,208915598712877),(1275,8523368657784919367830),(1276,6899911046516269482012),(1277,1085468676877262984),(1278,1139543211641413805),(1279,1535756613347213332),(1280,10847144907794660253733),(1281,25703719020),(1282,1139548159779242141),(1283,10920936392636995239944),(1284,13490266265),(1285,139102986395805),(1286,9224218816401005355167),(1287,649850701109550558746440227723208829197841214776212062214),(1288,1387141124380196884),(1289,1736769),(1290,1657386792527913040),(1292,97020097508255225272934409),(1293,1715918190829518873),(1294,1076461477756739720),(1295,196266382737444),(1298,123709353812020),(1299,1540282755446382614),(1300,15839567941),(1301,25502392428),(1302,13577312604388260708369),(1303,25692736069540179337207812),(1304,1603340847884836900),(1305,169328750534692),(1306,1585320401255923741),(1307,1139548159443738805),(1308,210014103650387),(1309,4612235504314862706717),(1310,1126003273486491802),(1311,1387155418031357977),(1312,10920936392637465042980),(1313,1391681011582804004),(1314,869295894763405457),(1315,153823748482210775376052040854374736666630),(1316,114861087508179586625798180),(1318,3514649),(1319,12544168821175362166809),(1320,1139540462862344365),(1323,10330505466592283009044),(1324,16510623945),(1325,84628386370159656615223316),(1326,135254360129689),(1327,1139540462862344349),(1328,12544240884268099248148),(1329,12544240881519320178708),(1330,1761481),(1332,13134590743870720876589),(1333,102762421346442267177754644),(1334,102762421346442267177951261),(1335,3800484194429417627655),(1337,13134568224771998818340),(1338,93393098625440303915671572),(1339,135253420605593),(1340,871599251746650909494300934161),(1341,13134568225872584286281),(1342,2924841),(1343,1535741218305245192),(1344,594280132240936084976028721193),(1345,250079907973828805620891025416),(1346,12987016787981905764384),(1348,30528955996465789566951449),(1350,1531305793096949842),(1351,139102248345788),(1352,2056376),(1355,7859159753297432559773),(1356,1612350795918647366),(1357,13208377720165559361609),(1358,1955517018993661739016),(1359,125908645748885),(1360,12986944727638283100185),(1361,1715930838434857028),(1362,869292046472691846),(1363,13208332683068834390054),(1364,4612235519711582486576),(1366,135255031472312),(1367,4612235508165166907412),(1368,37783433354950489835978772),(1369,1878051627853062164),(1370,309521886043776930732528926745),(1371,11363649243207575085076),(1372,107598567364772951415431204),(1373,169328482099236),(1374,1531291499445788692),(1375,15101141176),(1376,12544348973407935283220),(1377,34155954888303855178162196),(1379,4612172462718655553572),(1380,869295895300251796),(1381,4612235510914080219156),(1382,12101501001654192971784),(1383,1112510068736827588),(1384,1396146124611698710),(1385,14497095849),(1386,1955580069388444942356),(1387,1955580069388444925960),(1389,2398292919958219440136),(1391,3136185210800812793864),(1392,619044377066945490596765434006),(1393,15503917240),(1394,563000536660877337),(1395,3394583760614417907732),(1396,2941225),(1397,1139516820946264233),(1398,1507511),(1399,1139548160853246157),(1400,1891580571160510556),(1401,1769671),(1402,1080989263283986477),(1403,1540278907021344790),(1405,1387138925357015081),(1406,1026913077574344741),(1407,124830667713693317828632658),(1408,1085473624679514269),(1409,9076640358562769789097),(1410,1531274456680013844),(1411,1531349773562060820),(1412,16020112000496532172603412),(1414,13490462873),(1415,1026915276597567525),(1417,262472003526792244405626601478),(1418,8855464075062946955301),(1420,209460522156052),(1421,963832449577263177),(1422,13135468948546837192740),(1423,7121289989798959063200),(1424,1387155418434150425),(1425,520012603617733857646017087328695762624518),(1427,12617996332616766644249),(1428,14021056788618216644628),(1429,13208364209366676987945),(1430,1612350795918647334),(1431,1499305),(1432,1843415),(1433,103366442524693),(1434,1481701871268823048),(1435,1531274456545533971),(1436,1761464),(1437,90673421170501635002310673),(1438,10920657160113913798661),(1439,381129212263185203158231723975436505612292),(1440,10920801280799883427865),(1441,10330613552982870097937),(1442,262472608284849956899566780422),(1443,138550814146646),(1444,107606942186582415551791124),(1448,127008023060664),(1449,137455463710854),(1450,500914421643802304920502888642544729833478),(1452,123314344747336099095494722),(1453,16510361783),(1456,69288058043844768866875220448814374918),(1457,1603389776018030628),(1458,12617965749),(1459,8412679162495584509989),(1460,15385021453372368330777),(1461,34156213151735780800331821),(1462,2810137),(1463,1008892082800304153),(1465,13134568224772871004201),(1466,13135149189124801798185),(1469,2271892346101135253292025345753104),(1470,1535783004847767588),(1471,32644723813294625893433412),(1472,30528992835909094002163720),(1474,1783468337754406918),(1476,2398315445104255696916),(1477,2941237),(1480,153933305774087),(1481,139104127131760),(1483,1581239),(1484,109955995140150),(1485,106115490046112),(1486,36876406948852239302320176),(1487,139101174423733),(1488,1531277205727518740),(1489,1261090910939324436),(1490,1603343596932341796),(1491,1720442135448969310),(1492,9924807708507631837218),(1494,1139516820946264224),(1495,564565947730730927420475768984),(1496,7969898772232433631384),(1497,15101255864),(1498,7971868421698958719153862389284900),(1499,227057338966066),(1500,25636585551),(1501,3791262810821603970887542994623255882623926276),(1502,1950105371855462425),(1503,15237447504081428373533),(1504,1764762774112797123438590556241924),(1505,3911146645022183063623),(1507,1261025489930362900),(1510,869298094457921684),(1512,1612345296145399843),(1513,12987016787981905403921),(1516,1603340847750127651),(1518,1765453938573836294),(1519,106115489857585),(1520,139104126632036),(1521,10330361344806667583505),(1522,10920675176161690656776),(1523,1139531664621174884),(1524,3791545930403809003446374208012030985399115782),(1527,1135039612617457708),(1529,869298094457921696),(1533,202317723697231),(1534,186923151433795),(1537,12101424440460527869977),(1538,10330613560679854186504),(1539,959372835784401053),(1541,1441187617638129681),(1543,7748182558004378710765725481566214),(1544,462830544142487055252367311834356084015120),(1546,108211478892378172974243878),(1552,309521886228293917663400632345),(1553,309519165702428380786294333465),(1554,14430052536),(1555,11474298200046774444057),(1556,123708548505781),(1557,4612235519709703151657),(1560,272377942098623961824756162585),(1561,13134644787066249257001),(1562,9113700498040289820824),(1563,169882935853115),(1564,4612122914324446879769),(1565,4612235516959112183844),(1566,37783433377473433627410473),(1567,4612235519711716933712),(1568,1720442135247593559),(1570,4612235513113841344553),(1571,3800277006303751381000),(1572,1612420065151172678),(1574,2892057),(1575,4501514521223411515472),(1576,240188780772717486579109855257),(1577,14499438109751106387972),(1578,4169428086949006385193),(1579,1582191373794258791636246970105860),(1580,262469585527588075253608267780),(1581,68916889258320926755881160),(1582,2941239),(1583,12148170806),(1584,1107988325019869334),(1586,102816686710957),(1587,14497095863),(1588,11363649242107861958661),(1589,1535786853339791396),(1590,32644723786275776908001300),(1591,3023169),(1593,626473226154834541713504747720),(1594,13577312604388663763017),(1595,1139548159779446972),(1598,10330613546385800347668),(1599,28412966863725374375903252),(1600,34155733401262083516080148),(1601,135255031455928),(1603,122610177982625),(1604,13171304057792448725017),(1605,11400416626716331769881),(1606,31133566511757491043901476),(1607,32644723813301223768604740),(1608,2810165),(1609,250093207596888775321025060889),(1610,2810197),(1611,3468402264857574424596),(1612,29319919505400516405796893),(1613,16624574865259053319356424),(1614,1761493),(1615,954846687443263509),(1617,238047824592932),(1618,16510525641),(1619,15503892681),(1620,1387164214258737193),(1621,13577312605488040771629),(1622,13577312605487772540976),(1623,16510279849),(1624,16510165145),(1625,3579060210200169848857),(1626,1540340480276619286),(1627,13134568225872584024105),(1628,84628386370166254490329113),(1629,309521886043794948981476851748),(1630,210014103650395),(1631,626472317984203320457947660361),(1632,13577312605488040763437),(1633,304556826521888394964130463750),(1634,990910679707459780),(1636,1540284404713824326),(1637,10920711208807604494344),(1638,34155733495842075348115481),(1639,12987016787982039982112),(1640,58337607600940520832213126),(1641,3300650498679157389822939418695243754039836688),(1642,135253420581017),(1643,135254427230361),(1644,14497013913),(1646,119997251088368065889599494),(1647,279807999890746491212096733190),(1648,135254226051256),(1649,208915598811243),(1650,262470492037476332793661358086),(1651,30528513261097222461005844),(1652,118779396986073866154590212),(1653,10920927384338698674214),(1655,3726625148993387438105),(1656,15503646889),(1657,107599010140683813456879657),(1658,1393962651480534391648239238504754077455556614),(1659,419240837358325359305714266051415610802180),(1660,119988322805688494725439494),(1661,119997251088368065554096134),(1662,2398315440155648008200),(1664,1860039978525581382),(1666,1441205211434917905),(1667,14429913241),(1668,4237577169921936524613454145520820125287391238),(1669,31133566426172603503026198),(1670,980563363679120083354257047618),(1671,208915598630941),(1672,973114565064546966433114931204),(1673,118780098020886115820675078),(1674,7971680246349215079729945590693894),(1675,15503769766),(1676,103366957998189880329822233),(1677,7933059333877747073176),(1678,968391031162060952),(1679,1582191373794627758048966672064521),(1681,3800421132487614603289),(1682,74356907868130567932788888),(1683,106115020243101),(1684,68626385290013864731768331184743268390),(1685,6288240240178592523154040880807956),(1686,15237474527328594370582),(1687,2150185509078721673959301611405318),(1688,18445127752557667787647286349060505606),(1690,1441205211434975257),(1691,208915598762029),(1692,120960709206164),(1694,1657386792527208457),(1695,869290396399935622),(1696,13134568224770857803817),(1697,982954919004746136508650536964),(1699,130874115882355981082337321),(1700,51177326554227825285614408649511403526),(1701,1612345298024538159),(1702,72543445284161286115696694),(1705,12987016787981905879113),(1706,107606942218116409841975316),(1707,11363649242107258019859),(1708,114860497212369227316109332),(1709,12148170810),(1710,12544348967910376710164),(1711,10330505473189352775685),(1712,84628386370172851560062996),(1713,69521647352062766799003748),(1714,4612194981816908349478),(1715,1085493967993569454),(1716,107598382897339361682628644),(1717,13134644792563942072356),(1718,990910679573217414),(1720,1612349146651181103),(1721,1523777),(1722,139100905971777),(1726,208915598811181),(1727,626472016712384479885658611864),(1728,4612235519711247114276),(1729,11363649242107862163476),(1730,34155954888285161131450388),(1731,2924887),(1732,37783433354947741056475161),(1733,1607845547023810630),(1734,210015110414430),(1735,255046176679849920945535090713),(1736,3579060210200035606557),(1738,980563363679120080605477978178),(1739,12544222867120810532893),(1741,1523835),(1742,4169428086950684172333),(1743,6789226075724600008856),(1744,106115422937254),(1746,563003285439946777),(1747,13134536697924534312965),(1748,84628386433217747979804692),(1749,89464680079549716725309476),(1752,127008694149304),(1753,31133566412661804620914708),(1754,567611759686263561220191520715571594469382),(1755,63140865351077167686495637421714178054),(1756,125356540198977),(1757,1491009),(1758,6936818041613878403212),(1759,8892199938323523223592),(1760,1085473625686220960),(1761,15384998935372285378580),(1762,15385147566806989971476),(1764,10330613552982870114321),(1765,210014908956719),(1766,37783433323401100503883788),(1767,12544348973407935168532),(1769,132507124736176),(1770,120960709206037),(1771,4169450606049741897764),(1772,14462706750640181534754),(1773,2292174757820923607862939163631622),(1774,1531274456545304595),(1775,12544200348022960726041),(1776,29319144589002841736323097),(1777,13208377720165559099433),(1778,846779546632364180),(1779,72544035688075634574426152),(1780,12101501001654193168401),(1781,139104999809212),(1782,15503630505),(1783,2398315446753187569689),(1784,4624765761187034436334120048295956),(1787,76171182108830291574046756),(1788,8855247895676850700337),(1789,131953610063937),(1792,1896074823529291812),(1793,1715930838434471972),(1794,1391629878721429524),(1795,1013424278858137736),(1796,279807698323486981245152862244),(1799,4169428086948872208429),(1800,4169428086949677539373),(1801,3984960646211776692265),(1802,106115490029746),(1803,8117414157133011845148),(1805,14429986969),(1807,106115422920873),(1808,309521886043803961129003819081),(1809,309521886043803961129339363401),(1810,10920927384338228887560),(1811,106115490029744),(1812,1387137824704405529),(1813,1387137825308483604),(1817,626472016712384478236323807290),(1819,309521886228262389718572482633),(1820,869295895300177948),(1822,115465033855106892568387606),(1823,999917328065044630),(1824,12618036868861838114889),(1826,1441214009675620369),(1829,15385093520863286173741),(1830,102762421292397422382063641),(1831,139103053717532),(1833,1135026411431264342),(1834,1337624621243465764),(1835,7821874390950945824793),(1837,1261096408027676692),(1838,564565343267803042475728511001),(1840,9076757452153081372774),(1841,139102986403898),(1844,12215189606),(1845,4624775656244425215180149245575193),(1846,108863866339430),(1847,626473226154857059711641600200),(1849,193140408490553001469865492489),(1850,15369691348),(1852,1261025489930362888),(1853,9335047913369357680668),(1854,12349530247),(1855,623990696393527666154492207129),(1856,623990696504604499595525267481),(1857,1108004270019068039),(1858,1950141653927010312),(1859,4612172462716038299684),(1860,128657491853509),(1861,1085493418639671340),(1862,128658230165717),(1863,37782068178774002191540244),(1865,11400574281844173340708),(1866,16175112236),(1868,8412679115214369923109),(1870,139104060137645),(1871,869290396399902854),(1872,103915459944513),(1873,68725181423645),(1875,563003286043754525),(1876,7896161319036056772648),(1877,76168968166203047937581108),(1878,563003285574262813),(1880,139104396091436),(1881,188030850342919),(1882,15053047611840581402640),(1884,1441187617906696224),(1886,188030850441283),(1889,9298059786407241228360),(1890,103669189516143932406808617),(1893,102816485187737),(1894,9297861628023636926492),(1895,14563876950),(1896,1573017),(1897,1072079650509884784176798081030),(1898,2535541384400568912232850997354502),(1899,1540282755446358047),(1900,130874189926105633192845348),(1901,72544035643031939839696940),(1903,72544035579957350767452188),(1905,623990694327384256702910472233),(1909,138544975372373),(1910,1860048775423967270),(1911,1387164214124453908),(1912,12483739713),(1913,100066832949288),(1914,109963377180737),(1915,117659958689857),(1917,13134536697925339521029),(1919,139100771778741),(1920,123157516910657),(1921,1603406818917769252),(1922,50583239565331),(1925,8855504637150434468012),(1926,76473782309438943096389676),(1927,209460656513044),(1928,129672974350054076610846758),(1929,309521886228262389717431394345),(1930,983017480915911197967628943364),(1931,4169428086948872192045),(1932,828748099115089948),(1933,117656133574741),(1934,1135008269489324104),(1935,72544035643031938765955100),(1936,100067638255668),(1937,1139548159443689645),(1938,563005482315694125),(1940,12617949249),(1943,12544240884268099280916),(1944,7895891079417035399192),(1945,138552894521416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302c18783111321 0x22b46da8ed50d5e 0xe8445388830f32 0x252450981930e1a) (w 0x1fe21d0c0590bb6 0x1ebc67e83d38142 0x502386c45d0062 0x230632a874b0d62)) (q (w 0x53405180ef15ae 0x1c340c880a10ff2 0x1ebc45f88970f5a 0x22bc22e89490062) (w 0x1b542948a2a8e1b 0x25a43af89539882 0x12ec2ed868f1202 0x34141f686b49323))) (q (q (w 0x1340c8818119ee 0xc3c246847d1322 0x12ec666897d0622 0x23740ad8ed50292) (w 0x22fc45788d50e1a 0x284c1d087ad112e 0xe8602c85db1292 0x28417f8cfd1281)) (q (w 0x215c3c4878b10c2 0x64c2a98419061a 0x1ad6018845d0996 0x134001847d1321) (w 0x1e2443088630a2a 0x16fc2a9830d0a32 0x64c67e85fb130e 0x106477a86b50062)))) (q (q (q (w 0x284c4a483a11b72 0x25b4409400380b2 0x11b452143a188ba 0x2e146f78cfb13e2) (w 0x176c013802d0492 0x25bc036830f0622 0x2843ef446d89de 0x33f459785198efe)) (q (w 0x1174265841908da 0x28ac7018e868aa7 0x320a2fdc53d0b7f 0x171c3be86b58572) (w 0x160c589860c8e1b 0x1d7c51585dd0a92 0x1ce4347890112d2 0x176c5c2805b19f6))) (q (q (w 0x206a2c1c30f0622 0x2cbc40c473992da 0x1c9428b494185fe 0xdb42a983d907ae) (w 0xe84386894109de 0x171c35a880887af 0xf5e4a483d707b3 0x2f045c2874b15a9)) (q (w 0x255421f4553861e 0x19442d886f3123a 0x154a35ac0ef15ae 0x28c35a880f005a) (w 0x1dfc050872f029a 0xf64277836d165e 0x252422e870d1282 0xe2a392c189033a))))) (q (q (q (q (w 0x67a1c5c0190026 0x28ac2ee8d0f04d6 0x67e47e89290502 0x2cbc3bf80a10e5d) (w 0x1c941eb426b88ba 0x25b440643a18742 0x284c22e83a107af 0x9221d0c00300b2)) (q (w 0x3b4277802d12de 0x194c05f88d71a6a 0x36d415182dd0d5e 0x1e9446982b902b6) (w 0x17ec2e385db1026 0x16041f68ce48e4b 0x173438483b509b2 0x56c6da84bb1352))) (q (q (w 0x1eac4aac36d0bb6 0xc4418782790e4a 0x1ea425d8a6e9323 0xc3c13c87251322) (w 0xfb44f549918622 0x55c2ed8db50976 0x237c15c82dc82af 0x55c2c149cf902a)) (q (w 0x273c0ad84bb07aa 0xc442fd87251322 0x328a392c279061e 0x22ec0af87730b62) (w 0x2a9c44d415f9772 0xa8416e86cd0342 0x224c75e82b90df2 0x1c94447889b9012)))) (q (q (q (w 0x171c184886f04f2 0x57e4a485db02be 0x2474385844b00f1 0x2b6c32886550492) (w 0x23644fd802301da 0x68405f806d09de 0x56c15082a311ae 0x234c41682b905ba)) (q (w 0x171c40988bb0f4a 0x2b5a225c30f0622 0x1d2c30a802d0132 0xf54392c6d719ca) (w 0x26a44be8581091a 0x1eac0ad84bb0b9a 0x33da46bc5db06da 0x25fc34c870f00f2))) (q (q (w 0x177429b87650ec6 0x123423e87258e4a 0x56c25d83d512fa 0xc442ed88d7139e) (w 0x7fa46bc279061e 0x2ee445e877102b6 0x226c46b41ff8bb6 0xc2443782790896)) (q (w 0x6244a481ff0b8e 0x57e0af8199033a 0x3b407480791ce5 0x1abc32987091a6a) (w 0x3164322444b82b6 0x17740ce81890e96 0x112c4948db51b2a 0xa8c45880bf09de)))))) (q (q (q (q (q (w 0x1234437827905ba 0x25f41848311061e 0x22b415c815b0976 0x229c44187991156) (w 0x171c1d0815f101a 0xc02c85db1292 0x33f44ae87e482bf 0x219c2e7846d0b6e)) (q (w 0x217442b878905fe 0x11742658419061a 0x154c01686b48743 0x219a225c4ef06da) (w 0x534051844b05fe 0x1e2c43080a10fca 0xc3442e88570f12 0xe840ce818908ba))) (q (q (w 0x25542c143a19dea 0x1c920abc5fb02ae 0x11f40ab819d0312 0x56c25d897d091a) (w 0x215c3c4886110c6 0x176c1868311061e 0x57c1d08ef503fe 0xc02c8a131292)) (q (w 0x57e22e896c82af 0x8a403cc0790491 0x24a438382299a6a 0x1bf437a86f30d6e) (w 0x358c05f836d088a 0x9e416e82a311c6 0xc3c246847d10de 0x12ec4be83090622)))) (q (q (q (w 0xae40af88dd02b6 0x225c3d685db0b8e 0x252446a8817117e 0xc0ab8db9115e) (w 0x11e44ee40039426 0x1fec27789d102af 0x64c17f895d0ef2 0x39c00a883282bf)) (q (w 0x1a5c5218a4d0a6e 0x57c0a680a3050e 0x57e01889870326 0xce419f815701a1) (w 0x1a6471487f082af 0x57c5dc87730142 0x24ac0c985db02ae 0xc34382415f9292))) (q (q (w 0xc24437815f05bb 0x114c2e284131d06 0xd1c76c876482bf 0x277423c80d10e6e) (w 0x67a068c94109de 0x67e0c4819d0332 0xc9c073802d0491 0x2fc0cf86af0ca6)) (q (w 0x1b41bc870d12ee 0xc3c18885c50a2a 0x114c20980d10332 0x9ac4a080a3029a) (w 0x346229841301a2 0xf64068896d101d 0x34622983d708a6 0x1d9430d869919f5))))) (q (q (q (q (w 0xb72073c9f50472 0x2524184886f01a2 0x284c001805902be 0xc343828ef081a3) (w 0x3840688d1d084e 0x34650980031292 0x2843fc8ed30175 0x3a0c2ed827b01c2)) (q (w 0x225c3d685c50826 0x3444a48453117e 0x16602c8a130006 0x3b4605809901a9) (w 0x240452686b11ac2 0x2ee0ad80310d2e 0xc186805909f9 0x25b440b40599426))) (q (q (w 0xc34068886500b2 0xe509800308a6 0x1663ff87bb0141 0x2302001c0030009) (w 0x33f456b80ef0322 0x3372050c14d0146 0x34667d86670132 0x1adc34c8c0b170a)) (q (w 0x67e3ae800282bf 0x9265b282e90fed 0x2122135c2af13f1 0x28940cf42498492) (w 0xbfe186882085bb 0x25da16ec2dd1b75 0x171c2e7433f8b8a 0x175a1ebc45d0743)))) (q (q (q (w 0x38419183d705a2 0x9ec0cf845d1292 0x25b46dd42dd85ba 0xb760cf82dd08ba) (w 0x2dbc56d80311109 0x20bc225c23307b3 0xabc2c38c65017e 0x161a236c849102a)) (q (w 0x211c3b280311d0a 0x3ab44ba88131156 0x68425d8c1489fb 0x24744208847109a) (w 0x1ab42c382a90de6 0x171c1ec8327017e 0x13f423643d996de 0x8cc1ec44fd96de))) (q (q (w 0x9243f187df04d6 0x9ae13c845309fa 0xe6e13c82af0735 0x213401884bb096d) (w 0x20f44208803108e 0x9240ad839b0f0a 0x114c0ff826b0222 0x31044cf894284d7)) (q (w 0x112a1ecc5db0976 0x161c416844b817e 0x204c42382af18ca 0xf66088846d07b2) (w 0x31942c3844b0fc1 0x112e3f187df055e 0xf64225839b107d 0x9ac28f857508a6))))))) (q (q (q (q (q (q (w 0x9ae2e3845306ee 0x20541ecc0310141 0x1d92225c7a9115a 0x3ab44ba88131a8e) (w 0x7fc08884710896 0x14a427a85168897 0x1cdc1dd846b0932 0x1cac3b283891456)) (q (w 0xc41b686d10dfa 0x22b446988df02be 0x11ae0ff87a91126 0x33d4416893711b1) (w 0x1e9405d804d0316 0xa4c2ed88ab111e 0x254a236c30f0622 0x57c0a487650ee6))) (q (q (w 0x52625d8ccd0bb6 0xce475e89d90df1 0xf5401881490676 0x12ec4be847d091a) (w 0x1320a4c5db02b6 0x16042a78d091362 0x1dcc5158c41174e 0x220c458815f0eca)) (q (w 0x25f4246847d0292 0x56c23684bb07aa 0x7fc2ed84f908d6 0xd6c1c3433b8896) (w 0x1c2c31486cb1abe 0xb41f684d90e26 0xd6e36b89950d7e 0x1c3c69a8d3700f1)))) (q (q (q (w 0x1dac3b886b71252 0xd6c2c0860d0ee6 0xdb44be85cd091a 0x20640ad84bb0b16) (w 0x203440a88131bce 0x13e419d877d1012 0xc3c18881ff0bb6 0x10ac23b836280f3)) (q (w 0x14c423c84b50a12 0x1dcc51587370c1a 0x224c3fb815f0eca 0xcee0ff85db0f52) (w 0x2ec026818b1d15 0xa4c455888f0f4a 0x3af205dc30f0622 0x1dcc3b8815f0dca))) (q (q (w 0x2ec25d83d51882 0x7fc2ed833b02b6 0x88c28f85850aea 0x2ee2e3845306ee) (w 0x1adc494870f0451 0x1dac3b8848d08fa 0x12ec620897d0ee6 0x202440a881302b6)) (q (w 0x15d42c580bb0efa 0xc3c03c851f0446 0xddc20c85db0622 0x114c22581ff0b8e) (w 0xfb469840bb84d6 0xf241cf89a907ca 0xd8a114c4bb06da 0x143c29685c10be6))))) (q (q (q (q (w 0x170c28f850b1316 0xc40ad822910ce 0x1e24430886304ee 0x201441c885b10ae) (w 0xddc1868311061e 0x237a135c45303fe 0x22b446988631a46 0x9ae05d826a8677)) (q (w 0xcec186814910b5 0x6fc1358ef31dee 0x114c1bb80bb03fe 0x67c00189491ae6) (w 0xe6c27e40bb85ba 0x13f20a4c8490492 0xe6c3fa42498222 0xc4114426b908e))) (q (q (w 0x268c41e8841109a 0x92413584bb07aa 0xc440a4815b03fe 0x52620c8079061e) (w 0x5244d180791005 0x3a3203cc419131a 0x5262e085f10be6 0x171c13c80790826)) (q (w 0xc40ad822880f3 0x1e24430886310ce 0xc3c402885b10ae 0x26340ff830d0622) (w 0x9dc0a4422980f2 0x34741bc8ae305a2 0x1e411484130b8a 0x2ec6b980e10646)))) (q (q (q (w 0xb740cf80031292 0x1c0c696888480f3 0x28ac38887590976 0x17cc1b185090a62) (w 0xa8c05f8b530be2 0x1c9c3d58e7d04f2 0x171c15c899907ba 0x52654f828c8177)) (q (w 0x347205dc0bb1b75 0x2ec6b942298686 0xc0cf82dd00f2 0x124c2844003800a) (w 0x2ee0c786c680f3 0x512068c8fd01a1 0x1adc34c832719f6 0x27d40cc876501ce))) (q (q (w 0x25ba073c30f0622 0x102455741458332 0xefc24c419f8902 0x92651587371a6e) (w 0x9ae18687d110b1 0x8cc6f789850fe9 0x231c409884716ce 0x24c3f9428d83ee)) (q (w 0x222c01880a104c6 0x204442287a1116e 0xf5c16ec0370646 0x7d4154433b84d6) (w 0x181c16c81370e6a 0x17bc25582f10ac6 0x2dbc05d41f584f2 0xcec46e88150062)))))) (q (q (q (q (q (w 0x171c13582dd03ea 0x2ea19dc0e103ee 0xd6e401884b0062 0x14121b1c0310d8d) (w 0x31437783830a72 0xed426c847f0f82 0x2934387891101d2 0x8e401386970d2a)) (q (w 0x28c6f78cfd050e 0x205c40788090fbe 0xf541ad8afd06c6 0xc4419d815b0976) (w 0xa3416e81f5061e 0x7dc2e3826b006e 0x37bc3f7423981c2 0x22a41198b0f03ea))) (q (q (w 0x171c11c880d1082 0x7dc135803701c2 0x218c1788a048467 0x2ec67e815b0fca) (w 0x216c41c81990062 0xc341198865100a 0xaa2119c26b0bde 0x37e409b895f1232)) (q (w 0x270c16d87e3109e 0x171c13c80310216 0x20e4401881f06d2 0x28211cc5ef01c2) (w 0x64c3d68897117e 0xa3601880a199fa 0x42e2e3810b03e9 0x7d6405828d0ef5)))) (q (q (q (w 0x1adc34c8e451a91 0x7d2146cccf0e26 0x37ba035c23900d6 0x270c3f788b30482) (w 0x209c0c9810b05de 0x210445488af10b6 0xdc119806b101a 0x17bc18680e104d6)) (q (w 0x25e4598826280d7 0x1ac1358c9d0646 0xb143e881e880d7 0x2cbc42f41f58bea) (w 0x8e601b830d0467 0x235216ecb2f1071 0xb444b88bf1782 0x3bc0748199030a))) (q (q (w 0x3b7a0c2c0a31bde 0x1fd43f287f719e2 0x1ac432a81848677 0x61611d83270eae) (w 0xb6c1778edb105d 0x9e467882a3026e 0x12ec14641378572 0x215c3c4886110c6)) (q (w 0x39ba146c86510ba 0xb6e2f7845d1312 0x61414685c7026d 0x17bc070858b0676) (w 0xe0c281413796de 0x11fc26c80c50dde 0x1c3c48880e9076a 0x9c34b8695149a))))) (q (q (q (q (w 0x12ec0518a9d050e 0x218443181990fca 0x9e432885d0f12 0x9c41082ef1e19) (w 0xb6c5b78137165e 0xb742f7830f0622 0xc3403581f50472 0x9c0858858804f)) (q (w 0xc34035823901c2 0x9c597885a804f 0x20e2013c06b061a 0xae442f40c5995e) (w 0x3141318037155a 0x3492062c5c50646 0x114c4cc82b90686 0x7d401385c5018a))) (q (q (w 0x9e18680e100d6 0x534035c0a31711 0x24c2b487f31056 0xc8c408884504c6) (w 0x6042a94093806e 0x37bc2bd83ef0eae 0x224c3fb88df0146 0x9045b788d30f52)) (q (w 0x3c7c0518c80818b 0x9040188997018a 0x2f0432a80e8818b 0x1d5c26281810d62) (w 0x1fbc0518def12be 0x31445388831156 0x379c5b7830f0482 0x1ff446183d8818b)))) (q (q (q (w 0x314459889f0f6a 0x171c1bb82231bce 0x144c30040c584f2 0x263c06285cf0ab6) (w 0x17bc07085c70216 0x9c1358093107e 0xc184886f1b76 0x144c2eb40c59292)) (q (w 0x258a085c55b0c02 0x347209bc4130b8a 0xb44571818586f2 0x9ac0498453026e) (w 0x9c0708323018a 0x2524001830910de 0xc59788588007 0xdc4674003861a))) (q (q (w 0x1f9469187fa804f 0x64c51940938fea 0x4de1318844818b 0x217a0fac36b1a39) (w 0xdc42f4223861a 0xdc3f942398b8e 0x88a135c97905d2 0xc1c614828d806e)) (q (w 0x7dc00183230222 0xb9c3f0426b84d6 0xbb440f42db85d2 0x20aa16ec2db0fc6) (w 0x9ac4bc82e7006e 0x9ac175897884d7 0x2afc162808284d7 0xc1e494865a85d7)))))))) (q (q (q (q (q (q (q (w 0x381a135c26b1ae5 0x141c01183e3068e 0x15040c780bb0b3a 0x1c5c6be88e7103a) (w 0x1acc36d86af1252 0xcee001823b064e 0x5a40f489f51b71 0x1abc494833b058a)) (q (w 0x7a6001823b064e 0x36c440d8a8111d1 0xc3443482af02d2 0xbac0f488ed0bb6) (w 0x7a64a480e10006 0xc3440081691041 0x7ec4188835051e 0xc175814d03d2))) (q (q (w 0x7a6173894901c2 0x7a418689a30fc9 0x35cc001846305d2 0x5520f4c0030a22) (w 0x1e1c4a4880312be 0x212c32d87650d6e 0x5a479041558bb6 0xc231815503f7)) (q (w 0x7ec041415590a2 0x25240708155109e 0x144400141558006 0x9ac0f481550477) (w 0x118c4d1832483d3 0x1f62147c00303d2 0xda43f184c318de 0xc2443782ef05e2)))) (q (q (q (w 0x212c2bd81fb1292 0x329c147884d03aa 0x7ee135800303d2 0x16dc0ba811b1305) (w 0x109c52c845b0076 0x7ec42783fd0106 0x9ac0f484a3051e 0x118c4a480e10646)) (q (w 0x33c4111411b8006 0x57c408806d119a 0x22dc3d0865b0eca 0x7a62ed80371116) (w 0x343c35780d10dad 0x1fca068cce312be 0x150c41580d11d42 0x57c3b28a2b1afa))) (q (q (w 0x222c45b87a11292 0x20440b4822283f7 0x46c01b800303f6 0x9ae2a4883283f7) (w 0xbb451585dd0fe6 0x39c0af882b0eca 0x64c44588b70f42 0xc01c88111196)) (q (w 0x23440fd88cf1292 0xe66b9811b006e 0x2afc01c82b90445 0x1fe201cc0370006) (w 0x150c41880d105da 0x57c3b28a2b1afa 0xedc33d87ad117e 0xc441228d4883f7))))) (q (q (q (q (w 0x1adc0a68327061e 0x176c32d87650d32 0xbb40738800829b 0x202440b814d0fbe) (w 0x35cc0fd880f0efa 0x9a430941fb9292 0x19fc6ab827f0e02 0x1d42122c1930d32)) (q (w 0x1d146a0859d0766 0x187c37182450e3e 0x302c18783110c72 0x3d447585c70a6a) (w 0xbb441b85410c5e 0xc246f7886f0ffe 0x239c40e81930482 0x7ec46288a30f72))) (q (q (w 0x252401c811b06fa 0x38404188a10006 0xe428880031292 0xbb441040f58006) (w 0x215c0a680e70fca 0xc346dc885d0f12 0x22fc183876a848b 0x3bc2134c5db1772)) (q (w 0x252408d8245848a 0xa3e00180f502d2 0x954176849b02e9 0xff421382ff0076) (w 0x21743c4885701ce 0xc8c1868db910d2 0x46c231894901c2 0xc01c80f502d2)))) (q (q (q (w 0x3d40b48ef1051e 0xe428880050006 0x38443fd40398006 0x9046f786350ff2) (w 0xbbc178880b1326 0x26344a4811b1ae6 0x3d600184630072 0xc07a81691b75)) (q (w 0x8e6186823881eb 0x3d40ea825594b2 0x5e207ac0030072 0x32dc3fe871f0146) (w 0x241c437853105e2 0x277420285bb11e2 0x239447484a309de 0x20c58a881b119e))) (q (q (w 0xdc4a4827b01c2 0x118c01c898d0236 0x233a08dc0f50006 0x2634598837b0692) (w 0xec0ba417988c6 0x3841918dfb07fa 0x3bc201dc0031292 0x5e4251803b05e2)) (q (w 0x46c0b48b3106f6 0x118c01c898d006e 0x233a01dc0f50006 0x3d401d81d51216) (w 0xe600180370072 0x20442ed853d1841 0xdc46888cb1192 0x212c1ac884c8077)))))) (q (q (q (q (q (w 0xd6443340f590a2 0x46e1868db910d6 0x46a0bac5db0cb5 0x329c22f80f51346) (w 0xe400189490076 0x21bc17687fe81eb 0x18bc1848def106e 0x207447582410326)) (q (w 0x329c07a81fb11ce 0xe400189490076 0x37b403688cc8077 0xdc42288d11196) (w 0x25b406d406d838a 0xec036845f0bae 0x91432c406d8006 0x1b4131845f12da))) (q (q (w 0xc8c00189490076 0x245c111403b8072 0xec2888037108a 0x171c168406d8006) (w 0x98c22f85d70b9e 0x2524070806d04f6 0x1b600180390646 0x2684491845f0471)) (q (w 0x4da036c00300da 0xdc01d806d0a22 0xee01c80030646 0xc2475682db10dd) (w 0x232440888c712e2 0x25242ed80371196 0xdc468406d8072 0xdc036884481b7)))) (q (q (q (w 0x1b6001845701b6 0x25e403689a30519 0x1b601c832304c6 0xb9c2ed897105fd) (w 0x3bcc7808db91de2 0x1b422f89a31292 0xb7207ac0030072 0x46e184886f1d5a)) (q (w 0xfd40e385491ad1 0x1b8c1b784d70a36 0x190430f86c30c16 0x1c3c69a8c0b0282) (w 0x1d8c48e86b70e32 0x12443ac87650ebe 0xc3c43782dd12ea 0xc1be83090622))) (q (q (w 0x176c4b8811b02b6 0xa7442684ef1292 0x210c00185c719c2 0x25c408d88470f0a) (w 0xe442489490bb6 0x4dc1688c24826f 0x21244b8811b108e 0x176c07a884b1006)) (q (w 0xc036803b01c2 0x3d601c83231292 0x3d442889a30cb1 0x3d6001806d08be) (w 0x28ac2ee826b0fed 0x21bc417876505da 0x252418480e702be 0x64c45e88930f52))))) (q (q (q (q (w 0x1fd208dc81511ba 0x1e944168ed505da 0x341209bc8bb111e 0x36d43d881418d5e) (w 0x64c2ed87eb02f3 0xbb44118178838f 0x64c2ed8971038e 0x1fac176882282f3)) (q (w 0x123423e817883ab 0x7fc75683d512fa 0xc2443781370976 0x25240ad85db12e2) (w 0x1344d88eb8826f 0x21bc17689931062 0x22fc7718ed50612 0x56c09b87ad112e))) (q (q (w 0x1f7a026c9490236 0x21bc756880105da 0x205c409830901ce 0x134407877d1012) (w 0x2c62026c9490236 0x113a09bc9750146 0x13bc0af89dd0eca 0x5e60c987fb0ef2)) (q (w 0x1abc3b28c0b1b6d 0xbb43c08db502be 0x64c09b81d502f2 0xc3c18885db12e2) (w 0x20a417687f082f3 0xc24437813702f2 0x25242ed89710326 0x11e46ea8b8882f3)))) (q (q (q (w 0x1d9417687371062 0x2524184815f10de 0x3b8c45f88970f5a 0x104c001845f02f2) (w 0x26f20bcc94902b6 0x199467b8d3500de 0x6740c486b70d32 0x25d405181370eca)) (q (w 0x21bc40082ed0fbe 0xc24188830f01ce 0x1df4407894902b6 0x46c0bc88171012) (w 0xe403680f5009a 0x309414e82d080df 0x384191804d00de 0x2524001803900da))) (q (q (w 0xe52026c0f504f6 0x46e38b806f96c6 0x2ec35781798046 0x1ba0eac1931d72) (w 0x28476980230e3e 0x75441b82ed0ffe 0x25241bd88eb09de 0x1ee445188c50006)) (q (w 0x239c0c9830910de 0x16ac2d88afe80df 0x1ab435788fd04fe 0x3ad20fdc4bb1d72) (w 0x1c4c30f84d9076a 0x1ffc0508ed30056 0x1bc0fd883705da 0x236c25d8311061e))))))) (q (q (q (q (q (q (w 0x228c462800306fa 0x64c184886f0f72 0x1be473894902b6 0xdac21b83471431) (w 0x3ae40ea80bb012e 0x1542050c4ef1712 0x190435e83bb0b02 0x8fc31c8cb70a06)) (q (w 0xc44187871f0e56 0xbb43ff8ed31bde 0x23ac27780a1106e 0x1bc21e8413053a) (w 0x21ac43785c719c2 0x56c0c9830d0612 0x1ee447088e7103a 0x3d402688c51146))) (q (q (w 0xdf44a4806d08be 0x8ec01d80390006 0x224c0af403b9426 0x2ee43b288150f52) (w 0x1362ed875912d2 0x8b2036c0391e01 0x284c22f896d0072 0x3bc2037c0030076)) (q (w 0x39c3f2882105da 0x7fc1ea8ea710ae 0x36e477b84bb061a 0x1bc7908f0102b6) (w 0x117c4b689490072 0x1444001803b1426 0xc53280031426 0x117c4b6865880df)))) (q (q (q (w 0xc01d806f01b6 0xc8c13189788077 0xec01c8d7500df 0x2ee22f83a08143) (w 0xea050c0030142 0x1ac3f240f5864a 0xbbc178830d1042 0x3bcc4a48d7302b6)) (q (w 0x28407a8f2100da 0x35d401d406b8076 0x23cc083811280db 0x1c3c00080470cba) (w 0x1a5c31586390c4e 0x33f46f7828700ea 0x664188830f0146 0xbbc17888210fca))) (q (q (w 0x21bc1ea886510ba 0x3bdc18484bb061a 0x3c842888f0102b6 0x714050806d00de) (w 0xc1be894900d6 0xc532803b0072 0x19c06f85868003 0xee1b08bb08073)) (q (w 0x35b2035c0011e51 0x1394465406d868a 0x20c01381e902be 0x1e84408800301c2) (w 0xdc4a488b71116 0x9e035897901b6 0x126203ace991bed 0x1cdc2a184c101a2))))) (q (q (q (q (w 0x1dcc4b9860d19c6 0x238c0af857b0eca 0x19ec13482410f5a 0x1d445085db076e) (w 0x1ac01b81550e86 0x38401380830996 0xf4a03ac0031292 0x1d94515854301a2)) (q (w 0x9a43d687af02be 0x22844a483b70cf6 0x1ce40a685188143 0x203c3be8809102e) (w 0x118c03581550142 0x252407080270106 0xc01385110006 0x64c6f780588143))) (q (q (w 0x90400184631292 0x16428888e680b3 0x20c476806b10a2 0xc4a480e1004e) (w 0xea02cc0a1103a 0xdec32c807508c6 0x9c02c82d11b62 0x1ac00180e10646)) (q (w 0x19e46b640279292 0x21bc755897d08f2 0x25c418484bb103e 0x1e1c424884b02b6) (w 0x1662ed8949108e 0x3b546da8141137d 0x22ec44787a511a6 0x1fda03ac1930bb6)))) (q (q (q (w 0x11e441989dd0cf2 0x177439b882f0a92 0x134073871b09de 0x1ea444988bd11be) (w 0x167c06f404d8326 0x1ec2041c5bb15c2 0x25c6f8823f02ae 0x11f40e38083086a)) (q (w 0xf544be8479091a 0x56c25d813703fe 0xc244378075009a 0x64c2ed894901c2) (w 0x1d604185f8809b 0xc2425d886f12fa 0x23543d7815b1dc6 0x38402c804d11ba))) (q (q (w 0x1bc22f89490002 0x1ac2ed8003004e 0x1d43ef404d8b8e 0x12ec4378ea712fa) (w 0x2054409815b0612 0x4070804d0efe 0x9c037845f1292 0x171c03585db0006)) (q (w 0x1ac0378003194e 0x1bc2888dbb004e 0x14001806b004e 0xa013c00314ca) (w 0xd74744404d84aa 0x17ac2f680598866 0x118c2518c770b76 0x9c0008003009a)))))) (q (q (q (q (q (w 0x1bc5b2828c804f 0xea013c0270002 0x2ec013403b88be 0x1ba013cdbb0006) (w 0x3384000816916ca 0xc01385c70572 0x171c13a82a08003 0x9e27586048007)) (q (w 0x6186800110b1 0x1852026c5af0a09 0x1bbc281406b9e2a 0x1d60bd829880df) (w 0x20e44787a51329 0x1c42050c4571381 0xab438140bb9596 0x397440940d184ea))) (q (q (w 0x37e0658e0481b7 0x1912041c8bb0105 0x1d66898c5300ea 0x39e34c8105107d) (w 0x3d65318c950c99 0x2e42083c127178d 0x44e21e8eb316da 0x7320a0c48b0229)) (q (w 0x1024211414d831e 0x55e132885882ab 0x7020adc26715cd 0x2fbc73f40398072) (w 0x2214532871082bf 0x994133885282d3 0x7062438f2e82f7 0x35720e3c19914e5)))) (q (q (q (w 0xf8c2ca41d5814a 0x7ee23984c883d3 0x121c23d841f00dd 0x7fe0ce8d4280df) (w 0x28c206fc0df121d 0x26403542238332 0x612035c74b0502 0x24b20c2c453131a)) (q (w 0x8e64f9822d9262 0x3a7211dc45d0f55 0x65c67d423f9726 0x49c73c406b80d6) (w 0x9d415582a0832f 0x177469b8830848b 0x98e00d89d484ab 0x3432134c01d056d))) (q (q (w 0x844661426b9a6e 0x6ac4a2428d8c1a 0xa3e48e891b0af6 0x18820a6c2370299) (w 0x33e220843f019e 0x331214ec9db14c5 0x17bc30242ad88a6 0xe9c1d78570856f)) (q (w 0xb4670082848573 0x290216dc91f1535 0xea16ecb2b0b1e 0x36a2175c45f15e6) (w 0xe415042ef814a 0xe615782750b8e 0xbb469f81f105ad 0xbc6133893e855f))))) (q (q (q (q (w 0x48e17a80b90245 0xd7a17fcb970cd1 0x17bc791430784f2 0xc3e25d8444861b) (w 0xc4648689291651 0x2652192c5c319a9 0x17da193c243045e 0x53c753433b9546)) (q (w 0xba617487e88693 0x243456080a900e9 0x1bf437a86390d46 0x2c9c18f831d02b2) (w 0x12ec20380cb18a2 0x297203ac4890bb6 0x2bc21acc5c70576 0x34621adc9010b52))) (q (q (w 0xe04281435d9922 0x64c2778db3140e 0x2adc34a89110c4a 0x174461a85d686bf) (w 0xd8e5be8a6286c3 0x359a1b4c70b12c1 0x216042806107fe 0xe062778d8b196d)) (q (w 0xc7406684f70c2d 0xa6428d8a07063e 0x1a5448d891d0c4a 0x6ac132827f0d1e) (w 0xfe410f438386da 0xbbc5b486528737 0x2a4443439f880e 0x2d2404d806e8153)))) (q (q (q (w 0x1ccc38b890d083a 0x26e0188a070cee 0xe865538ae903a1 0x3b21dac0a31b51) (w 0x281a1dbc02d02b2 0xeee277834d1caa 0x25ca1dfc18b0399 0x90c0e943c98af6)) (q (w 0x14721eac02f07a7 0x38f21ebc57d0352 0x28021ecc6f312d2 0x1d041b341c98392) (w 0x141a1eec5bb0872 0xef62a68201077a 0x270a036c3b100d9 0x11844da43ed85f6))) (q (q (w 0x1a7c78886a087df 0x152c4f443f98976 0x19cc0e443ff9866 0x1cc315805b06da) (w 0x41c10b8d2b0016 0x2bdc14180eb01d2 0x1bcc34c86290532 0x99437386f11236)) (q (w 0x43a005c0cb0156 0x24a4524405b88ea 0xabc09040738e2e 0x1bac1b4410f85da) (w 0xbb62458aa08393 0x2ae2128c2510659 0x40404a429d853a 0x256189861b0c2a))))))))) (q (q (q (q (q (q (q (q (w 0x1c021b4c05b0241 0x15143cf441d846e 0x177c23e85f6883f 0x12ac2ad8a5e884f) (w 0x1ae035826a8857 0x822135c26705a9 0x34fc15781f10232 0xb56172832c8413)) (q (w 0xcb221accf9050d 0xb24196443984ba 0xcbc1288d3e8897 0xb94302425185c6) (w 0xb2c612444f8bde 0x67e2ef819e88b7 0x165a235c2b519a1 0x2e92236ccdf051a))) (q (q (w 0xa342cd447183fe 0x13640a9814319be 0x28d46a984bb091e 0x11c44ca414387d6) (w 0x59c08641538c36 0x9e414f82e10442 0x4361668da118c2 0x2922110c92f1579)) (q (w 0x1672238c7630e3a 0xb62239c3f10486 0xb9419742d984f2 0x171c3c544778592) (w 0x743c682790552 0x194031805d003e 0xad415342a98f16 0x11ee28587ae854f)))) (q (q (q (w 0xa9c154830910ed 0xa9e3c5801d003e 0x1dea154c1670ef5 0xbe4412430985fa) (w 0x121e0538c688903 0x76a208c1590821 0x76e00f801b04ba 0x3e2249c031140d)) (q (w 0x743c380b5057e 0xf6a05ac1670036 0xbe402942bf878e 0x127c25683b080a7) (w 0x347469187a68763 0xa9c14980210f9a 0xbd40288824878f 0x26c3bd8787031e))) (q (q (w 0x1e740088a8919de 0x62c5844051854e 0x99411282590f06 0x1dc3d7409b854e) (w 0xdb46648ec500ef 0x9a43d584590f4e 0x145400d801d13c2 0x43c881db0efe)) (q (w 0x1f340528e3884d3 0x43c882c104d2 0xea41cd43db812e 0x14541d4821e8737) (w 0x1e9c71f8776843f 0x8400e842500a2 0x76c3bf82a70356 0xfec3d583df00ee))))) (q (q (q (q (w 0xe9c03183db043e 0x14541cd879b0f22 0x26c2d040518002 0x76c3bf82a70356) (w 0x1ddc166826880ef 0x1e1c03b80970156 0x16241cd879b00a2 0x1e441d480650a2a)) (q (w 0x345c3d940518002 0x146010801f00a2 0x1de010801f1a2d 0x76c3bf83c70e05) (w 0x1e441f780010f22 0x1dc1cd879b0002 0x18c02e80511172 0x443b405180ca))) (q (q (w 0x38520edc1db0137 0x1eec67987871ab6 0x20943c684b305c2 0x18c02e814d062e) (w 0x1c5c395867f00ca 0xa9c0d58b2d0e46 0x10c471f87a6843f 0x744f087ab07be)) (q (w 0x9a603180210036 0x148c381821f08f5 0xea41f08021003e 0x14602887b700ca) (w 0xa941ea822f19a5 0x1e1c0558eed0cea 0x1e8c25a8bb30582 0x744bb8449082e)))) (q (q (q (w 0x18c01087950f3a 0x348c3d385c50356 0xb342e9439b854e 0xf1e47c88248753) (w 0x26a1eac1670179 0x2b4c3c8405180a2 0xf9c53d43db8002 0xd342a0819b030e)) (q (w 0x1c0c3d787831b1e 0x446f683651366 0x7c00d87950f3a 0x1e4415380cb0f36) (w 0xb2c131419b8002 0x1441f3c77f07c3 0x98e167826280a3 0x1c0a028c0510135))) (q (q (w 0x2494768441784d2 0xf2c1e78461159e 0x119c1c8442580a2 0xf141e580210036) (w 0x170c1d4444980a2 0x9a63cd82690f66 0x1ebc38185db1c45 0x15842ae898d0f76)) (q (w 0x14c41d382690f6e 0x11243cd809b00a2 0x1ddc3d584250f46 0x63c635842084d3) (w 0x1ebc3c18489069a 0x15842ae85650f76 0x1082233c0510a62 0xd342448e370b4e)))))) (q (q (q (q (q (w 0x1edc0df84168843 0x11643d3840708ce 0x11243cd809b04d2 0x98c3bf84250f46) (w 0xa9c14980210eee 0x1eca131c7ab074e 0x840e28d23037e 0xa92134c2a70526)) (q (w 0x1c0c3a281ab0cfe 0x1dfc0df8237083e 0x1224572878703ba 0x159c2b587bb0f06) (w 0xa9c1498021003e 0x98c1be80e100a2 0x1e1a0dfc7ab07d6 0x16a44d989a70156))) (q (q (w 0x308c210856f0efe 0x14c400f801b0bea 0xd342c580010f22 0x15ec4e541dd8f5e) (w 0xb2c4c08703082f 0xfac29889c90efe 0x1e0c00087910f5e 0x6fc0ee87bb0ada)) (q (w 0x6fe02887ab04c6 0x1dec16080971591 0x1224544878718da 0x1ebc3c1818f19de) (w 0x15742b2877f0f76 0x6fc3db81db0ac2 0x14429880010f22 0xf9a0dfc2630f56)))) (q (q (q (w 0xa9c03b87031a46 0xf3c1e582ad0f4e 0x18c0df88b900a2 0x26c131805d00ca) (w 0x6fc1c9879a837f 0xf141e580210036 0x118c1c841bf80a2 0xf141e580210036)) (q (w 0x2b5a0eec1bf00a2 0xb04052878704ca 0x17144bb85d30f46 0xa9c01080310992) (w 0x1f3427181dd0f36 0x4f400e801b13c2 0xf3c276816d0ef6 0xe9c0df8051078a))) (q (q (w 0xf6c3bf426380c6 0x1dfa156c09b04c6 0x1e44165839184d2 0x9a43cd43938002) (w 0x1f3422a87a703ba 0xf22134c1bf08ca 0x1eec38181df044a 0x298c3d7856700ee)) (q (w 0x66c3c380ab0016 0x1e9c1c982690efe 0x117422a87cd0f46 0x443db82ad08ca) (w 0xa9c00f801b0f3a 0x1e6c0df80510a62 0x98c04d401f83ba 0x7c0ed877f04d2))))) (q (q (q (q (w 0x1464c08702803f 0x16220dfc51506f1 0x14541bd41dd8a2a 0x9a628f870284c7) (w 0x1c0a156c5250e05 0x14540e143798a46 0xdee2e187028387 0x1c0a1c9c5c90e05)) (q (w 0x6e4381437586ea 0xf164c687028373 0x1c0a1e4c9f70e05 0x2bfc38143cb8d76) (w 0xf9e4eb870287b7 0x1c0a20fcae30e05 0x329c381442599e2 0x119e5a887028893))) (q (q (w 0x1c0a23dc6d30e05 0x6f438144999bda 0x126e2a38702837b 0x155a0ecc1d90e05) (w 0x1454049449f8a2a 0xe628a80388127 0x1c0a17fc2ff0e05 0xc1c3814325864a)) (q (w 0x21628a8084860f 0x1c0a086c5150219 0x76c3db407780ee 0x128e13b8e1483b7) (w 0x21bc412883f05ce 0x1c5c18b814d196e 0x14c439587230cfe 0xa9c0d5821f1bc6)))) (q (q (q (w 0x20fc0058a4e843f 0xe541608407068e 0xec55f87111172 0x843ce801114ca) (w 0x1f34032806300ba 0x7400d809b13c2 0x11245d742e7854e 0x8417386fb043e)) (q (w 0x6c4f0880b003e 0xbfa10fc09b003a 0x202c10f88850736 0x6c04d89e10f9a) (w 0x348c388421f803a 0xa9c59882ff05cf 0x6c4f087cd1016 0x842908885003a))) (q (q (w 0x2b4c04d821f1142 0x1d7437d421f8136 0x66c41f800b1c9a 0xa9c3ce801103b6) (w 0x221422a8711080e 0x18c22e88b908c6 0x11943e6805d00ca 0x22143e68391043e)) (q (w 0x115423184650e22 0xbdc70a419b843e 0x17442dc8075000a 0x4437d8c93107e) (w 0x66c3d587950f3a 0x443b82a71016 0x17403280631172 0x18142ac83b083b7))))))) (q (q (q (q (q (q (w 0x1dec00282fd0c06 0x17442da839f00ea 0x1e543ce801103b6 0x443b819b0f56) (w 0x17403280631172 0x62c4d741db854e 0x29d45608283000a 0x99405586fb0016)) (q (w 0x76c160883f1926 0x202c3ce8011080e 0x21dc0cd87ab054e 0x19403188b90002) (w 0x39d4388401180ba 0x28444241db8022 0x20fc0ed86fb19de 0x202c010801b0582))) (q (q (w 0x18c45c800110ee 0x44388805d00ca 0x66c53283608143 0x4438880a101c2) (w 0x122417e80048023 0x1eac13d8ae713a6 0x101c07c80970336 0x7407e84590e22)) (q (w 0x19403188b90036 0xbdc77540a180ba 0x116438880a1107e 0x22e400d801d01fa) (w 0x1eac02e806500c6 0x15540ee40a18336 0x1bec03285a50b46 0xfac61541db80ee)))) (q (q (q (w 0x17f40ed88a103bb 0x21bc00288250bc2 0x1eac16f82f705e6 0x17400f837d0802) (w 0x3b3c07d401f8336 0x7c41f80bd1b22 0x59c194877b0916 0x1eac00d801d0142)) (q (w 0x19403188b90336 0xb7c437401f80ba 0xa9c132826d107e 0x1f3400f880a8143) (w 0x325a00fc0a10022 0x16e414584bb012e 0xdb40cd87ab0ba2 0x9ec05a877b0916))) (q (q (w 0x3ea050c19b0f56 0x6c00e80fd07aa 0x2f6079832e816b 0x3e40b38d910ef5) (w 0x20fc13280b5017a 0x1dc68387110142 0xa9c00d801d003e 0x443e689ab110a)) (q (w 0x17403280631172 0x7e04d819b0f56 0x26a02ec50d1049 0x443e6801f059a) (w 0x74229833e8023 0xe44388401d8042 0x1f3200fc011003a 0x443b801f07de))))) (q (q (q (q (w 0x1a64654401f8022 0x64c08d869c80c7 0x32c37d829909de 0x8400d87cd0076) (w 0x221422f801d0e22 0x202c0d58011003e 0x441f782a704ca 0x20fa00dc00110ee)) (q (w 0x221422f801b133a 0x443b8011003e 0x4400f88850892 0x441f0809a8023) (w 0x16a42d6833a8023 0x12241a6853d0842 0x16ac2d88ab08037 0x24bc3af8d58803b))) (q (q (w 0x7414286971202 0x1aa00fc4950162 0x28c48740218bb6 0x1960518c7c8077) (w 0x1352035c451088d 0x2f9a03bc4bf024e 0x2f42050c2fd0956 0x4433640b586de)) (q (w 0x3ce008825e817b 0xa7a07cc0110755 0x441d240fb8022 0x46e008825681fb) (w 0xeb20cdc0110689 0x441a041db8022 0x95e0088aa4843f 0x34fa12fc0110795)))) (q (q (q (w 0x44034426d8022 0x4c6008813080d3 0x1bfa12dc01104b5 0x440de429f8022) (w 0xa9e0088e9e837b 0x271a179c0110e59 0x4415742ff8022 0x43e008810e855f)) (q (w 0x942104c0110411 0x4423542518022 0x46008810c8653 0x95a086c4bb0691) (w 0xcee197832d02c6 0x352c712802b0c3d 0xdbc48e86250d8a 0x32c063868f0d2a))) (q (q (w 0x1d344f28db31612 0x6ac27782650156 0x4cc04480bc867f 0x2b32044c32f043a) (w 0x361c53d421d805a 0x1c8a1a0c36d15ee 0xb2c02843459c96 0xd8611b83be8693)) (q (w 0x112a156c1a10559 0x2f84259439185ca 0xe6e27582b6872b 0x93409843a585ca) (w 0xb9416a8a3d065e 0xf22098c2b10bde 0x58c07942d588a2 0x32245394163865a)))))) (q (q (q (q (q (w 0xeb60c78ab88757 0x17f2162c2c5083d 0xb7c25143b1892a 0x188c14243bf90de) (w 0x80c084810e8793 0x3a3a087c11b04ae 0x59c199411b8162 0x6642df41678592)) (q (w 0x13bc0a243cb8a96 0x5be0b7825e87ab 0x356212fc2f5152d 0xf86494890d092a) (w 0x36f21e4cac70791 0xb840b0826d04ae 0xcee170833a8843 0x2caa14fc29f10dd))) (q (q (w 0x1eaa223cca91716 0xdd468e444b88c6 0x5b60b687aa88a3 0x1eaa22ac4550f55) (w 0x129c3d5445d88ca 0x119625287aa88c7 0x1eaa1fbc3f70f55 0xfec3d5446b8942)) (q (w 0x128626e87aa87f7 0x1eaa1fec3fd0f55 0x5c43d544a589c2 0x129e26f87aa82e3) (w 0x1eaa0b2c1650f55 0x13b43d5417382e6 0x12de27187aa895b 0xf7a260c4e70f55)))) (q (q (q (w 0x132c20043df8996 0x11a626584688803 0x12c2257c4cb095d 0x132c0bb44b18996) (w 0x130e2758e7a82ef 0x71a262c2b1065d 0xacc0b141c78a82 0x135e3558b608997)) (q (w 0x11c226cc5e11879 0xb1c2e844718a7a 0x11b65fd846c89bb 0xcba26fc23b0789) (w 0x4d419744a18942 0x4d6250860503f6 0x28da0fdc45d0bad 0x11542e944a188f2))) (q (q (w 0x138e2e282c109c3 0x12da035c37500d5 0x175a235c3fb08d6 0x132c43844b78896) (w 0x62c6458e2a8997 0x17b474644e5846e 0x21cc3e344e78bd6 0x2152276c3170532)) (q (w 0x13de66b85d3059a 0x277a27ec6ab0c55 0x1aac59f45058d56 0x1446355861a8a1b) (w 0x2242289c6ab0dad 0x1aac31b45158d56 0x147635586388a33 0x1b7228fc6ab0c3d))))) (q (q (q (q (w 0x1aac33145218d56 0x149635586188a47 0xe8a294c6ab0c21 0x1aac5da43a38d56) (w 0x150e35589948a6b 0x2f72060c6ab0181 0x1aac5dd45478d56 0x15463558b548a9f)) (q (w 0x2f022a9c6ab0c81 0x1aac62c45558d56 0x156635586328aaf 0x1d6a2adc6ab18ad) (w 0x1aac5ac455d8d56 0x158e3558d2e8ac3 0x347a2b2c6ab11f5 0x1aac5f445678d56))) (q (q (w 0x15ae35585ca8ad3 0x1bba2b6c6ab0c79 0x1aac003456f8d56 0x35635580d4800f) (w 0x2422c1c6ab141d 0x1aac12440918d56 0x161635589088493 0x2dea037c6ab00dd)) (q (w 0x1aac14645898d56 0xc9e3558326851b 0x6d2005c6ab0015 0x1aac03a41b58d56) (w 0xe0e355838280eb 0x2520a9c6ab02a5 0x1aac01040958d56 0x50e35581428043)))) (q (q (q (w 0x1aa19fc6ab067d 0x1392035c3930826 0x5b45f943938146 0x130c30244e585ea) (w 0x112c22a83768987 0x10040458a448b37 0x94c16585a31ba6 0x167e170832c8117)) (q (w 0x3ca2d0c5e11265 0xb7c197832d141a 0xca22d3c5b50b72 0x129419942f985f2) (w 0x9944cd8e248653 0x39b22e0c2ad094b 0x11542e745c38b36 0xe5c042803e8b93))) (q (q (w 0x2f2042c3fd007f 0x12c20b9c16502e6 0x16121cbc571075e 0x130a080c1010206) (w 0x182c23741038bde 0x337c2ac8101090a 0x1c418c800d0636 0xef428389730b5a)) (q (w 0x31146e6812d17b2 0x15040c782371856 0x6e4127400d8bb6 0x93e01583d28373) (w 0x29da0cac1951679 0x88455a43af859a 0x2ac0c9853d08e2 0x27fc55e42218912)))))))) (q (q (q (q (q (q (w 0x12240558ab50b56 0xabc08c842087a7 0x1086602855a855f 0x2bc1aa83c31df5) (w 0x141436180b4815f 0x2d606580c70a22 0xf0e0c880a713c9 0xc1e15881bb060d)) (q (w 0x63c6198a7d0925 0x12166268cce88df 0x13140b2825b0659 0x1ec269425b8562) (w 0x16c414a844080f7 0xa5c65a8378852b 0x1ec26a43798342 0x7c60f8882480f7))) (q (q (w 0xb0c3e482bd0f7d 0xa9a15ec86f1dfe 0x1f9c43642c3849a 0x130c16f82e88987) (w 0x103c066844085d3 0xa76058829c819b 0xc42207ca6d0ffd 0x15cc4734311892a)) (q (w 0xd2c2a68b7e8987 0x13161338d848697 0x362269cecd0fe9 0x5f206cc71108b2) (w 0x23c290861d03ce 0x369c142854d0a72 0x13bc0cc82670446 0x1c5c395869906da)))) (q (q (q (w 0x2a9c39486e50e46 0x365c05889fe811f 0x24bc4888d5482fb 0x1d22111c6970d2a) (w 0x1c64006454d9b3e 0x1d643b2875f0d12 0x112c1e2400d82ea 0x15ce1bd89468ab3)) (q (w 0xf6e20384bb07b5 0x26d22d5c4eb18e5 0xf3c1cb45cb88ba 0x173a1cbc44f0966) (w 0x17142e445cd8476 0x173e1e084ac8b93 0x2b422eec00b1c99 0x109c2b145df8356))) (q (q (w 0x355c5ec8d41174a 0x14f447e87171252 0x176c2c88b9c884f 0x183c2d784868b23) (w 0x109c280850717b2 0x2cb2213cd570e2e 0x17c60d58cf3123e 0x6c22f9c45f083d)) (q (w 0x145e28b851b0432 0xa82213c53d084d 0x1f42b242a18936 0x165c2ca821100fb) (w 0x226044832c8937 0xcd228dca291b9d 0x1f42ca45f982da 0x3c2c219407d8b2e))))) (q (q (q (q (w 0x9c30485bb0bd6 0x17f633885108bf7 0x1812300c02d0a09 0x124455046078bd6) (w 0xb0e16184768c17 0x2a3c1e883691139 0x1b21b4c4ab0c12 0x17ac2f683690476)) (q (w 0x4440b680270206 0xbca013c8770956 0x40e05c806d8956 0x2f640a3820f0369) (w 0x295c5a181d10eaa 0x189448888890062 0x1a544058317149a 0x66449f893b0d2e))) (q (q (w 0x2dc04b87cd0df6 0x16d42988267104a 0x21bc17f86090fda 0x21dc01384ab089e) (w 0x18241ee87ec804f 0x1b205bc4ab05fe 0x2e405b4027804e 0x1e5c5a0406d907e)) (q (w 0x40c41f40b78a82 0xbf443b4027804e 0x1b2013c7a3004e 0x1b622f887905fa) (w 0x174c41d85b50fd9 0x20fa036c06d0606 0x9c03688770582 0x1124442406d8f46)))) (q (q (q (w 0x203470988ae8207 0x6d422f8058836b 0x17ac2f685310206 0xbfc304817b0b76) (w 0x113c16582b50fda 0x166255887705fa 0x174c22f89650369 0x21bc2da853104ce)) (q (w 0x40c3f682ff0c12 0x21dc25582fd089e 0x1b43d1802700b2 0x2e43988a96804f) (w 0x1b6603885880b3 0x214205cc23d1459 0x2012081c81d058a 0x18c433941b596b6))) (q (q (w 0x35c2019c5170066 0x10242c2420f8436 0x12e465e421b8816 0xc0e2d58004858b) (w 0x111420680c90a85 0xca064c36d1c82 0x1fe2019c66b0d9a 0x21f446588e70142)) (q (w 0xda611d85d28143 0x13bc1a683530ad5 0x11de2e284e087bb 0x6c2255c2fb1049) (w 0x5c419741b18bfa 0xa9c126832c89c3 0x1442126c2c9065e 0x159c68a42c98d86)))))) (q (q (q (q (q (w 0x9bc18e831f0a8e 0x151a137c1ab0532 0x19fc6e4819518a6 0xa6414a86fd0c52) (w 0xa5625d80cb0356 0x18a43518dc904dd 0x150474e882484df 0x65428242998a62)) (q (w 0x209228bc297049e 0x12a4577456785c2 0x16ae01883ba8953 0x344212cc2591049) (w 0x17b618f85470ab6 0x2092308c4890bed 0x158c2814617975a 0x1e4c2d6840d025a))) (q (q (w 0x1c5c31280cd0882 0x194432986570de6 0x1ec28e4563831e 0x1aa419046199b96) (w 0x83c09585e70a42 0x13bc1ec8ba7058a 0x12ec4b4891d0af6 0x12f625e8ed68c37)) (q (w 0x12ba30ec4630ef5 0x175a07ec0fd01f2 0x171479844af8476 0x15d4045461f9276) (w 0x22e79289a9104a 0x10040438061098d 0x10062d18dd3010f 0x14f42c845a38aea)))) (q (q (q (w 0xb8c5ef81ca8b23 0x2d0c05487ff0a2a 0x19dc4978cb901d6 0xa0c6e186970ca6) (w 0x20fc13280ab0316 0x17445cb82c110d6 0x444088a30062 0x194c4868b0681d7)) (q (w 0x72e0558cb90916 0x2ac59b80c314fd 0xcc411281d28a2b 0x30145a180a90ab6) (w 0x1a54526892f0c4a 0x228c28a81050d2e 0x2ac01880011102 0x11e408783308153))) (q (q (w 0xb840e587ff0152 0x22045cb886b104a 0x1f7473f88d10002 0xd1c03c40a9907e) (w 0x1344736836b070e 0x1b3c3128a570926 0x23b434b8695149a 0x3ac0c58a4713ca)) (q (w 0x7143dc843d0152 0x39fc5cb886b0062 0x1744160883f0156 0x1f7400088810b8a) (w 0x1e622988d108b2 0x295c32988fd0209 0x20fc0558079027a 0x17445cb82c110d6))))) (q (q (q (w 0x1f7400088810b8a 0x1e622988d108b2 0x56436d876d08d9 0x255c1dc85691742) (w 0x29d418f8c7f0df2 0x32c59382650016 0x2a605584bb080e 0xa82075c2671b21)) (q (w 0x25ec6cb410f8376 0xc5c14f87fe8377 0x289c37e862905de 0x117c06588d10976) (w 0x21ac50485d70fba 0x175a0e9c2cb15da 0xb2c21e80e108d2 0x2a9a14fc41903a6))) (q (w 0x59c3ff42a1927a 0x239c1b2883f1932 0x193437c86cd0542 0x22d425d82cb06da) (w 0x97414f87dd03a6 0x2cf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,65),(1,101167352160422),(2,2064508),(3,2804112281281264459785),(5,103064136238452171058913286),(6,309519165702288754902315638790),(8,609124836899110038526261141607),(13,4612194980717128228937),(14,4612172457770383466516),(15,4612172453919945162781),(16,7708078258234345383923470196482054),(19,1139505274261504064),(25,578497139563898020241910679883280415916036),(26,9740205143287027277828),(27,696385),(28,7896030721796574740583),(29,1387138925356883993),(30,8412670171245624762521),(31,596752388604563349528013635687),(32,109961364504713),(36,90673605782061409068417053),(38,13134568224770857787428),(40,1507430),(41,7527140880715965661325),(44,66498779274588898284970141),(45,14966800539),(46,132506520682540),(49,1950114167680049193),(50,10330613559580208341014),(52,7932928714643804110992),(53,999917329072070758),(54,959372835649986614),(55,59152694575987203445710679976886452228),(57,15385147566807594008612),(58,309514329482587034563631063046),(59,193520556802079),(60,623987371958487945183542976553),(61,1585320401457348625),(62,61146779990770794793636717487437627398),(63,4605644272167958963723432663503527904781844484),(65,529870376669163829950157144080),(66,596752388346295405203449241696),(67,517520599017615692877901127777),(68,869298094524915863),(69,2687512054387530274376080705525410703639748658),(70,37783433354953238615048212),(71,140213118500505719470623187075339798233094),(72,3173083200348500451344),(73,529893348694783285178199670809),(74,4605219590468654561380556068473651730940215300),(77,192),(80,68913347015022282411606044),(84,18777394204018570417663245259976679430),(87,881516070392514679995069865989),(89,3726625153941189836805),(90,3991973598836543706267232717907113371662073860),(91,2292162373281784237846437984239641),(92,13577312604388260683793),(93,7895769480577828954132),(94,11678236816),(96,1204362756497131427831292435307499367887478790),(98,1387164214527172649),(100,3813571725788028242769190535863531244187942918),(102,1540282755446136851),(103,6936836652629852366313405983080464),(104,100617462030438),(105,10256772556582583205911),(106,25993897577256564964868112),(108,100616656592982),(109,564565343267803087557919940633),(110,74356907868128918665347224),(111,3209981195944173182996),(114,195720318328899),(115,1950157600402628633),(117,3579060210200438284317),(121,132504104607902),(122,31133566520765790011596820),(124,219),(125,7121285486199130292377),(126,138553297895521),(127,85837127659277656353087508),(128,2150123604822501335320604474130436),(129,9298131858845692493864),(130,1387155418165714969),(131,153933708468244),(133,9335178533710396563640),(134,563003285573967897),(135,1107986675685204070),(137,391859898503299079),(141,4612068869479248314397),(145,66498779261074249501352076),(146,1585320401322631191),(150,1603340297994346537),(152,1139516821147672745),(154,76472786302358605507526752),(155,4612122896730717134873),(159,106390084321065884673318929),(160,85837312243812533516058644),(161,63478101597007820136244830123866693638),(162,563005485335617581),(164,8449586183988451909810),(166,10920981453922304860198),(168,1139531664621174828),(169,3969686469751628235214570046566183951954739206),(170,1531274456948449300),(171,12214247475),(173,3394583760614820585492),(174,14563876948),(175,5111763971296800061024747739488281),(177,8892199941622528745625),(178,106113677910112),(179,5111763965556062854532965363015765),(180,704584),(182,106113677893728),(183,7121267469051036377190),(184,106113677860960),(185,106114550341728),(186,208915598811237),(187,5940563246247708852321),(188,1032507282174749225130677010441),(189,102266795630643),(190,29319661241958691688972317),(191,10920720216006859235363),(194,968391031296278680),(202,10920927377740957687813),(203,153933708468232),(205,211),(207,68725584338964),(214,973052003153381909922811265028),(215,13208377720165357772847),(216,133711428365661822900557185030),(217,10847144907794660253730),(218,1107991622479953960),(220,8892159402078049992806),(221,240188780772717486578975637533),(222,7121267459704650645606),(223,13423403111),(224,12544240887016878350356),(225,100067035111527),(227,107598567364772951415496749),(228,1535780805422014496),(229,567005857580105105104517177369),(233,76169743096126914383585367),(234,12544348967910376710169),(235,60453080175277038141374608),(236,100617126486118),(237,235),(238,37783433377471235946291241),(240,110512731136153),(244,1657439569421647980),(245,1581110),(246,1342130966025822242),(248,102816082649132),(249,262472003637472712148096761872),(250,968391030088073287),(253,12349284448),(255,119989614136321549866778630),(260,584366036150313937223810293917),(263,196819494387759),(269,262468981064669255242208034820),(270,12101501001654193037329),(271,197),(272,309519165702428380784952156185),(273,11400574281843300925460),(276,118211795665048),(278,209460924948500),(280,1523767),(281,116559574630454),(284,563000534916046868),(285,14564368480),(287,139100771688560),(290,1107991623487627430),(292,940872212330932198387659153436),(294,106115489931417),(295,10920981420936486133777),(296,1085473625619234973),(298,1711493214270103659),(299,106114751766686),(300,132504104607788),(301,869298094457823328),(303,7859182271295569412253),(304,16980516964),(305,14362927207),(308,135255903748198),(309,11585104749883287748634),(310,106114550341789),(311,71946554600233807473220746155781177350),(312,1396146123604959251),(326,7748152843816141848915832710758406),(327,15237519568270522654742),(328,846777897163399252),(330,51509674174947873793879397080045395974),(332,1139513517646127205),(333,139100570427447),(334,2292162375397847256624197068423197),(335,623980116706186061006613684249),(338,10920801280799883444249),(339,106114550341785),(340,106113677860892),(342,135253218607143),(343,869297544030855325),(347,139102986404027),(348,1080994217999425708),(350,9334867688017851908120),(351,1080978822956974221),(353,9334921798841332474009),(354,210014103674971),(356,1472702368930988038),(360,127250806195233414371901460),(362,7933059333877948137574),(363,103366643761306),(364,1126003273486491818),(365,13171484232018140258377),(366,7261835532766731215143489757323300),(371,7895670374445172989977),(372,851279839670779932),(373,1031441426146459800),(374,12986944723789992402969),(376,1387164214527172653),(377,14765695124),(380,106115154419869),(383,229),(385,619038936384360993337820282976),(387,869297544702009446),(388,139101174472732),(390,139102986395821),(391,1540284404713701398),(392,1878069769794723860),(402,110513066549350),(403,2292174755704602402217194485432326),(404,8006828286427287388256),(411,67),(413,869297544769151129),(415,17115859179572330054997606062190960646),(416,32644797613785568709779478),(417,199),(418,13245271208312978186285),(420,12953395302),(421,30528992867438140020277293),(423,139104395681965),(427,11953868503918762827780),(428,14429905049),(429,1391681011582730323),(430,93393319986369189638496281),(431,31133566426172603503026196),(432,10920981427534025793574),(433,250093509828343688874929979412),(434,125907504636073),(435,125358017413317),(436,135254225911904),(439,179226167279687),(440,179227241021511),(441,179227241136199),(442,118210990497894),(443,14362935495),(444,103371938686648725061165095),(445,2023526),(448,33249445000048515221987369),(449,2089303612808289135746230744547334),(453,180325276262407),(456,9334921798841265365145),(457,34154847867463557793947673),(458,1139516821147091044),(459,5132043909859323606609265926832225),(461,1139527816331092064),(462,117110136283164),(463,3579060210200169652249),(464,255046176679795860156679749640),(465,1824016129241743426),(466,1139527816666636384),(468,135254427312281),(469,267425576998862690459324809241),(470,107598567364772951415431209),(471,135253420679321),(472,37783433323421443348078621),(474,84628386433217749590450201),(475,10330613570575056158737),(477,255046176606008891558624264200),(478,107605466447052119063502884),(479,12953493562),(481,11363442076524398977029),(482,1769574),(483,106115020242988),(484,37782916814591226429079572),(485,68726255165485),(486,125357748953229),(489,37782916796572979628900377),(490,563006585048571949),(491,13208377720163478659113),(492,15237519568273140277270),(493,124830667222789963530297429),(494,487303126865562620373051041710881246330884),(495,122610177523809),(496,15385147566806519750676),(499,15973269606),(502,1139548160853024941),(503,14295769241),(505,12396644407632368042000),(506,12396716465226405969936),(507,114912724066400),(508,11474338737941113282598),(509,132505178579040),(510,132505178546272),(511,37783433332437439970910249),(512,4888650034391832615484623940280417),(513,7),(519,6896643234174049988218326761414709),(520,106395802739669487302393873),(522,990912329042010260),(523,34156139364759488109871177),(526,10920981423135710715909),(527,14497022054),(528,381132369179675190822198768482529533034500),(530,12282306662),(531,38093820907857191876320581848360616349807214272518),(533,9335137994715606556829),(536,508963389251969097),(538,983017480915911201266231091206),(540,1085473625686343849),(547,4058747622506749141033),(548,14295834726),(549,14564270176),(551,139102986444987),(552,7933059328928870760550),(554,14564384864),(557,118210990448809),(558,14563876960),(561,139103053258848),(562,121510330343520),(563,118210990375014),(564,8006850814871858249825),(565,8892330561406831796320),(567,309516143387771241327747211289),(568,15790975939177983213604),(569,13577312604388260651025),(571,14429913184),(573,130856313757798),(575,1585320401255530525),(576,106115556941868),(578,10367579129515283652640),(579,11363649242107861999621),(585,89464311009554755215458329),(588,12148088934),(589,7464206541842138036331507335020550),(591,9335137983168251281511),(592,1139548157631701085),(593,106115490078901),(594,30527406325830817501331464),(595,121510598811744),(596,1139548160853188813),(597,139101174472748),(598,990910679237263456),(599,14295695456),(600,8154442781860312612961),(601,139104060186811),(603,13490389088),(606,1540284404713799711),(608,999920078052130912),(609,9298185888846746148949),(610,34155954888288459867660308),(611,100067236438119),(612,122610177982622),(613,1085473625686335641),(617,9298122869238288523292),(619,8458014897930269614547881758629894),(620,37783101282013821582852137),(622,16510263449),(623,14295023712),(624,869298094524801120),(625,118210453479520),(626,869295345544437856),(627,139105067114709),(628,106115020071065),(629,139103053717600),(630,93699647064350405993840678),(635,1108004265857122358),(638,21762362033678585266511876),(642,163424709612943488351884935172),(646,46524318627693205042984780128187482116),(648,1783450743219552262),(649,1783483732595408962),(650,27808430045356119883407368),(651,49183728006410937177218260413953810455),(652,1751925545827958790),(653,102767402561839311413223444),(654,1765436344710070278),(655,1841997538375368710),(656,1837526928123854914),(657,1769972933713297474),(658,1806001730732261442),(659,1108016363505762406),(660,1751958535203815490),(661,124826092376219787239112746),(666,973128469445673671771711619108),(673,262470491963644309505084358662),(675,215507970162694),(678,611599205820410789887447711896),(679,462800636086606715338551283774792874901508),(680,61146779985815711049812022182480691206),(681,59485184131476656944725157582402093062),(682,215421515808933400127878594564),(683,32039744327097051387052036),(684,13489717344),(685,163424709428498568361369796612),(686,20771479598994820123125458424333279238),(688,15053020599040051159106),(689,382494163829343543870746697835932763095046),(690,158471136067117589551607054342),(691,106115557187628),(692,462835196582496216241012422513626070589446),(693,3991987215282628138867223436965723551951798276),(694,19344953179366287762128902),(695,30529029805961730265759748),(697,12953264230),(699,4381456082568430915963916080717860),(705,79327478162784209520216624945891526816935514743111686),(706,262470491963644302907209203716),(707,12282405014),(708,277330608654923735874344075280),(710,15495828033998361911381),(712,37783101291044113534910551),(713,37726371512884956802973384372658518878577282498566),(717,14564253792),(719,869297544769175725),(720,4612172457768638652436),(721,4888555946113069834123470122573921),(723,9113777046038137733301),(725,255046176606008891558624264217),(729,1544801748974714930),(735,563009333827641380),(736,4989963017585202825082936469143560),(737,977381185972650080),(740,1761376),(741,12953264224),(742,16510525536),(743,8117540282664878342240),(750,2048738797228353630618476081258502),(751,11437445226701668032534),(756,124834135071054884078067732),(758,6287710401841446253424218399096836),(760,37783101291044110716018729),(761,117111478747238),(764,7121289990348714778720),(765,5132043909859618858111531434213472),(766,1328587180855132166),(767,4612172453921891262489),(768,1480779325776184884436501228756996),(771,139103993299132),(773,12987070831176628543513),(775,207996898847158477818741964804),(776,14020088513050138386517),(777,14499438098204019703812),(778,14647012050793696116740),(779,1139516820946157612),(780,7951650457211442405259545015468038),(781,562165247649021267742325476501685168242742),(782,139103052759068),(783,58336906480518640855326744),(784,3763460089245669244944),(786,3481897),(787,3514653),(788,3547417),(791,508963389520060457),(797,118211795656873),(799,124825206662251983023669283),(801,128452869835063674763231274),(802,1878068121400131634),(803,1896082519909613618),(804,732949363068065809792615391240),(805,563012082741321776),(806,12618036868861838139465),(807,3350807),(810,3449113),(813,1711436586065731685),(815,196819964190787),(816,37783433377473435775082532),(818,3547421),(829,563012082606710825),(831,3547433),(832,3219755),(835,3726625146244608368665),(836,3547437),(840,37782510914142569163333649),(841,563000534513369124),(844,3547445),(845,2547993),(849,3547447),(850,3383611),(860,3219781),(865,3252551),(869,3449161),(870,3481959),(871,3514697),(874,7748182559818357853107013773000770),(876,532372554500314458727791304864),(877,3481969),(884,32644797613767974376046633),(885,3449173),(889,3383639),(891,2892119),(893,1867876),(903,3514721),(904,1753174),(907,3416421),(908,3449189),(912,34156213151734133345009712),(919,8412471988114417819676),(923,25502392412),(931,1860053722890649650),(933,14647012061241271173124),(935,6715078761425551040537),(937,1139516820744978580),(947,3137845),(948,3763523139640452431888),(957,1277980),(969,10920720214357323309064),(975,13577312604387119833129),(977,1736788),(993,3925083619056008819027547011527865505421590534),(998,1245208),(1014,1139548158973976733),(1029,1376296),(1042,1409068),(1055,1474612),(1068,1490998),(1079,1523770),(1080,869298094457749657),(1083,1572928),(1090,1638472),(1092,13134568225872583958569),(1094,139104396026044),(1098,58337459905374246998802568),(1100,99136086609449551411879961),(1102,999920077515260000),(1104,1966192),(1106,2292174757820739162940200003551238),(1143,1139546508364284085),(1146,12987016787980898795549),(1147,196819494387719),(1150,3416373),(1151,208915598770235),(1152,3449141),(1153,564555667839405557962009550873),(1154,1139548160517480629),(1157,16980517093),(1158,3416405),(1159,169328482099220),(1160,3481957),(1161,2924853),(1162,554002134572900388),(1163,1499317),(1165,3383607),(1166,3383655),(1168,33249445000048514215288873),(1170,135254225985689),(1171,14295687321),(1172,3416445),(1175,3514709),(1178,1387164214124494889),(1180,16510361781),(1181,16510361769),(1182,101166882299943),(1189,3726656680787848871941),(1190,10920927384338698674184),(1191,250080512621206049824081870856),(1192,3210116305033915211784),(1196,1544801749780144215),(1197,12482682931),(1200,1585320401323089952),(1202,16845906089),(1203,1139516820946346165),(1204,3383679),(1205,14497276088),(1210,208915598680093),(1214,4612235510914550038560),(1228,14430150840),(1230,14497095861),(1233,14497013941),(1234,14563876936),(1235,37783433354953238614933524),(1236,495452590369857609),(1238,106115422945461),(1242,14497095833),(1243,34155881083312061513179161),(1244,14020088513050138288157),(1245,1531271707766587412),(1250,1139516820946329778),(1252,34155881083312061513310249),(1253,279807698323495990643430916169),(1254,28186746972),(1261,2924885),(1262,544758907139085297784979890212),(1265,13134545706773861965860),(1266,1387138925356941332),(1267,1607814207385141268),(1270,2695449),(1271,1085473625619144864),(1274,208915598712877),(1278,1139543211641413805),(1279,1535756613347213332),(1281,25703719020),(1284,13490266265),(1285,139102986395805),(1288,1387141124380196884),(1290,1657386792527913040),(1293,1715918190829518873),(1294,1076461477756739720),(1295,196266382737444),(1299,1540282755446382614),(1301,25502392428),(1303,25692736069540179337207812),(1304,1603340847884836900),(1305,169328750534692),(1307,1139548159443738805),(1308,210014103650387),(1309,4612235504314862706717),(1311,1387155418031357977),(1312,10920936392637465042980),(1318,3514649),(1320,1139540462862344365),(1323,10330505466592283009044),(1325,84628386370159656615223316),(1328,12544240884268099248148),(1329,12544240881519320178708),(1330,1761481),(1332,13134590743870720876589),(1333,102762421346442267177754644),(1334,102762421346442267177951261),(1338,93393098625440303915671572),(1340,871599251746650909494300934161),(1341,13134568225872584286281),(1345,250079907973828805620891025416),(1346,12987016787981905764384),(1350,1531305793096949842),(1351,139102248345788),(1352,2056376),(1356,1612350795918647366),(1357,13208377720165559361609),(1358,1955517018993661739016),(1364,4612235519711582486576),(1367,4612235508165166907412),(1368,37783433354950489835978772),(1369,1878051627853062164),(1370,309521886043776930732528926745),(1371,11363649243207575085076),(1373,169328482099236),(1377,34155954888303855178162196),(1383,1112510068736827588),(1384,1396146124611698710),(1385,14497095849),(1391,3136185210800812793864),(1395,3394583760614417907732),(1397,1139516820946264233),(1398,1507511),(1401,1769671),(1402,1080989263283986477),(1405,1387138925357015081),(1406,1026913077574344741),(1408,1085473624679514269),(1409,9076640358562769789097),(1410,1531274456680013844),(1412,16020112000496532172603412),(1414,13490462873),(1417,262472003526792244405626601478),(1420,209460522156052),(1421,963832449577263177),(1422,13135468948546837192740),(1423,7121289989798959063200),(1424,1387155418434150425),(1425,520012603617733857646017087328695762624518),(1429,13208364209366676987945),(1430,1612350795918647334),(1431,1499305),(1433,103366442524693),(1434,1481701871268823048),(1435,1531274456545533971),(1436,1761464),(1437,90673421170501635002310673),(1440,10920801280799883427865),(1441,10330613552982870097937),(1442,262472608284849956899566780422),(1443,138550814146646),(1458,12617965749),(1461,34156213151735780800331821),(1465,13134568224772871004201),(1466,13135149189124801798185),(1472,30528992835909094002163720),(1480,153933305774087),(1483,1581239),(1484,109955995140150),(1485,106115490046112),(1487,139101174423733),(1488,1531277205727518740),(1489,1261090910939324436),(1490,1603343596932341796),(1491,1720442135448969310),(1492,9924807708507631837218),(1499,227057338966066),(1502,1950105371855462425),(1503,15237447504081428373533),(1505,3911146645022183063623),(1510,869298094457921684),(1513,12987016787981905403921),(1516,1603340847750127651),(1520,139104126632036),(1521,10330361344806667583505),(1522,10920675176161690656776),(1534,186923151433795),(1537,12101424440460527869977),(1543,7748182558004378710765725481566214),(1544,462830544142487055252367311834356084015120),(1554,14430052536),(1555,11474298200046774444057),(1557,4612235519709703151657),(1560,272377942098623961824756162585),(1561,13134644787066249257001),(1563,169882935853115),(1564,4612122914324446879769),(1565,4612235516959112183844),(1567,4612235519711716933712),(1568,1720442135247593559),(1570,4612235513113841344553),(1571,3800277006303751381000),(1572,1612420065151172678),(1574,2892057),(1575,4501514521223411515472),(1578,4169428086949006385193),(1581,68916889258320926755881160),(1582,2941239),(1583,12148170806),(1584,1107988325019869334),(1587,14497095863),(1590,32644723786275776908001300),(1594,13577312604388663763017),(1603,122610177982625),(1606,31133566511757491043901476),(1607,32644723813301223768604740),(1609,250093207596888775321025060889),(1610,2810197),(1612,29319919505400516405796893),(1613,16624574865259053319356424),(1614,1761493),(1615,954846687443263509),(1618,16510525641),(1620,1387164214258737193),(1621,13577312605488040771629),(1622,13577312605487772540976),(1624,16510165145),(1625,3579060210200169848857),(1627,13134568225872584024105),(1628,84628386370166254490329113),(1629,309521886043794948981476851748),(1631,626472317984203320457947660361),(1632,13577312605488040763437),(1636,1540284404713824326),(1637,10920711208807604494344),(1639,12987016787982039982112),(1644,14497013913),(1647,279807999890746491212096733190),(1648,135254226051256),(1651,30528513261097222461005844),(1652,118779396986073866154590212),(1653,10920927384338698674214),(1655,3726625148993387438105),(1657,107599010140683813456879657),(1664,1860039978525581382),(1667,14429913241),(1669,31133566426172603503026198),(1676,103366957998189880329822233),(1677,7933059333877747073176),(1678,968391031162060952),(1681,3800421132487614603289),(1683,106115020243101),(1684,68626385290013864731768331184743268390),(1685,6288240240178592523154040880807956),(1691,208915598762029),(1692,120960709206164),(1694,1657386792527208457),(1696,13134568224770857803817),(1701,1612345298024538159),(1702,72543445284161286115696694),(1705,12987016787981905879113),(1706,107606942218116409841975316),(1707,11363649242107258019859),(1711,10330505473189352775685),(1714,4612194981816908349478),(1717,13134644792563942072356),(1727,626472016712384479885658611864),(1728,4612235519711247114276),(1729,11363649242107862163476),(1732,37783433354947741056475161),(1734,210015110414430),(1735,255046176679849920945535090713),(1736,3579060210200035606557),(1739,12544222867120810532893),(1741,1523835),(1742,4169428086950684172333),(1746,563003285439946777),(1747,13134536697924534312965),(1749,89464680079549716725309476),(1753,31133566412661804620914708),(1759,8892199938323523223592),(1760,1085473625686220960),(1761,15384998935372285378580),(1762,15385147566806989971476),(1764,10330613552982870114321),(1765,210014908956719),(1771,4169450606049741897764),(1772,14462706750640181534754),(1773,2292174757820923607862939163631622),(1774,1531274456545304595),(1775,12544200348022960726041),(1776,29319144589002841736323097),(1777,13208377720165559099433),(1778,846779546632364180),(1780,12101501001654193168401),(1781,139104999809212),(1796,279807698323486981245152862244),(1799,4169428086948872208429),(1801,3984960646211776692265),(1803,8117414157133011845148),(1805,14429986969),(1807,106115422920873),(1808,309521886043803961129003819081),(1810,10920927384338228887560),(1811,106115490029744),(1813,1387137825308483604),(1817,626472016712384478236323807290),(1830,102762421292397422382063641),(1831,139103053717532),(1833,1135026411431264342),(1835,7821874390950945824793),(1837,1261096408027676692),(1840,9076757452153081372774),(1841,139102986403898),(1844,12215189606),(1845,4624775656244425215180149245575193),(1846,108863866339430),(1855,623990696393527666154492207129),(1856,623990696504604499595525267481),(1865,11400574281844173340708),(1866,16175112236),(1873,68725181423645),(1876,7896161319036056772648),(1880,139104396091436),(1881,188030850342919),(1886,188030850441283),(1889,9298059786407241228360),(1890,103669189516143932406808617),(1893,102816485187737),(1896,1573017),(1909,138544975372373),(1911,1387164214124453908),(1919,139100771778741),(1921,1603406818917769252),(1922,50583239565331),(1927,209460656513044),(1929,309521886228262389717431394345),(1931,4169428086948872192045),(1932,828748099115089948),(1933,117656133574741),(1934,1135008269489324104),(1938,563005482315694125),(1944,7895891079417035399192),(1945,138552894521416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e408f80530239 0x10541e084c900be 0x119426084ad0876 0x1082029c23b02da) (w 0x129405380991b92 0x21ac065894f0ac6 0x1ee416082b5107e 0x2da02fc0311146)) (q (w 0x14205bc23707d6 0x63c05b411d9a46 0xa3c33a814c816f 0x5e434e41398356) (w 0x20fc14a8179894a 0x175c01f82c107fa 0x63c277813911da 0x112447382630356))) (q (q (w 0x228c3dc80cb05d6 0x117c46d80e1103a 0x319c435403f916a 0x22d422f803f0273) (w 0x45cb8880807f 0x12ec02f811c851f 0x22041be818511b6 0x239c43580e10002)) (q (w 0x22d4532803e80bf 0x2074000888100be 0x2474596411d851e 0x15f42cb428f8356) (w 0x14f45ec8505045e 0xa860d58195049e 0x21bc251830b10f5 0x33ac42383010626)))) (q (q (q (w 0x6ac0a68825045e 0x1c5439d82a111b6 0x32c447828f0cea 0x55423c8a5085c3) (w 0x14fc281808306ae 0x60c5ec85310a66 0x2adc71388468107 0x89443d80e305f6)) (q (w 0x60c5208dab03a2 0xa8446d82e10a0a 0x93c0a68195104a 0x19d434787150e76) (w 0x32c44781ab051e 0x24bc488808282ab 0x20fc55b86970d2a 0xdec27985d10582))) (q (q (w 0x2adc49c88468107 0x14f4280871f0d32 0x13cc1bd808311b6 0xc4071887b0306) (w 0x60c0e681d10482 0x147441285050d72 0x54127814d032a 0x20e065888f018e)) (q (w 0x30ea063cc371465 0xdec15641838a8a 0x9062e183c4839b 0x93e43782e91bc9) (w 0x239a147c2ff0df5 0x2f0c1eb42a1872a 0x12fc2a984f5168a 0xfac1f883e90976))))) (q (q (q (q (w 0x84c2ca42ad8af6 0x157c41242138b3a 0x184033817685c3 0x19e2a0879e80c3) (w 0x23a0bbc2371955 0x23e2068557034a 0xd2a174c5b3087d 0x37ac25842ef87ca)) (q (w 0xa8443a4301946e 0xc2e15383328543 0x1482189c2ff11c9 0x34e20480d30c9e) (w 0xd2e3de80cb0fe9 0xd5e46d8c3311a9 0x36642a80d9100d 0xe42102c2051049))) (q (q (w 0x12ec0dd42c38586 0xb0c43d41bb8916 0xd1459642c38002 0xdae0188c46868b) (w 0x1d1c29b85490435 0x6742f082671372 0x1bac3af86e70312 0x29b41d788b28437)) (q (w 0x2bd400f43878b8e 0xcec412839711da 0x1bc434c8a1110de 0x2c420c8111070e) (w 0x64c27c85cb059a 0xc4c43f8b2f1036 0x86c27d89b88627 0x23b443785e10437)))) (q (q (q (w 0x66441282fb0676 0x2adc40d824d050a 0x227c3da86f10d32 0x239413282cd0162) (w 0x26942eb424d85fe 0x23942e582cd14da 0x1d7c12642fb85fe 0x28ea126c2fb0dd6)) (q (w 0x93443442fb8bb6 0x2842126c87f0626 0x1bac34c875f0436 0x178424a84290de2) (w 0x1a3c48d8ad08437 0x18540cb85108627 0x1e4c0c68235044e 0x6ac0188493054a))) (q (q (w 0x65e0158be4831b 0x2092105c20b1049 0x94c4124207840e 0x8d61828824844f) (w 0x2092129c1f70ae1 0x80c412424b8496 0x13e02788248407 0x209207dc0fb1049)) (q (w 0x95c41242a593fa 0xc1636c882484af 0x20921c3cb011049 0x8fc412439195d6) (w 0xe561f68824847f 0x209212ac1f704a9 0x82441240118022 0xc3618688248413)))))) (q (q (q (q (q (w 0x209219dc33b1049 0xbe4412434f869e 0xebe2cf882485f3 0xe5a013c1f7004d) (w 0x7dc15c439783ee 0x7de0fb85fa8573 0x20921dcc9ef1049 0xd341b142af855e)) (q (w 0x236c69188b486c7 0x1fbc04987bc8783 0x21ac1e087dc8127 0xf1c18b8c5e8783) (w 0x21da1ebc86f0136 0x41eb8277078e 0x2a146268a5684ef 0x7260e48b04878f))) (q (q (w 0x7221ebc0f90961 0x89419643e5829e 0x2ff21f6cdd7044b 0x20321fecbb70dce) (w 0x10563e78799067e 0x2792185c2cd0615 0xcfa210c9e31226 0x2ac6d980190326)) (q (w 0x10ee20385dc867f 0x77a21fc93b1015 0x22543fa41df898e 0x3232236c0b10046) (w 0x193422e8385099a 0xd341b68577080e 0x1c7436787150de6 0xb2c40544a393c6)))) (q (q (q (w 0x13260c784a2898f 0x134646a89030fad 0x22ba27ac1930945 0xc4c65444fb89a2) (w 0x22bc45580cb0356 0x9dc41f451190b6 0x1a644f288048a43 0x2e0438f80290012)) (q (w 0x26a004c3511b4e 0x5f43f74029961a 0x22ac2658ec305fa 0xdc0c9835910ee) (w 0x99c01488af10b6 0x219417e84ca82fb 0x21dc64c8ec50ff2 0xdb401b84bb1992))) (q (q (w 0x154c76284c28aa7 0x1e8a261c36d1992 0x155e04d8553924a 0xdc43b8e1b0e21) (w 0x20fc2ab817d0986 0x171c42c403789ba 0x169c26e4037806e 0x21dc166803710de)) (q (w 0x58c197417d8002 0xb940a2886a82c7 0x171c43284ef02c6 0xdc43782cd0676) (w 0x5f441f800110ee 0xccc0788c66806f 0xb3463080d701e6 0xb3401b85d081af))))) (q (q (q (q (w 0xcb201bc00110ee 0x35a0bec4cb1b7e 0xf5443540d78b8e 0xb9441f80d710ca) (w 0xb3419d817d05be 0x20fa06bc09b006e 0x128c17b84ab15fa 0x20344098ea9103a)) (q (w 0x249c1ac8553102e 0x2c342e38b2f0996 0x9cc019417d859a 0x3d4174800f0df2) (w 0x12ec1b684a30c9a 0x1e8c430834d080e 0x13bc569846108b2 0x219442d88050bce))) (q (q (w 0x26c58682cd02fa 0x38401b80d710de 0x3b42007c09b0ae6 0xde22e8033936a) (w 0x1324388400f801e 0x9dc70d82cd00a2 0x3d206bc7a3110a 0x204c40684bb1666)) (q (w 0x1e8c70d82f701ae 0x11b206bc2cd00a2 0xd7c1dd80bf012e 0x64c16684f51a16) (w 0x9446c887ee81eb 0x3d4455831710de 0x35c41f82651016 0xb340288037001e)))) (q (q (q (w 0x35e04d87a31c36 0x35c18b85f50541 0xfbc007809b0b16 0xfbc04d40d78136) (w 0x3c9420788b481eb 0x9946548697125e 0x1f7c2a5801e82fb 0x1a4a00fc17d103a)) (q (w 0x2bf400f88e70912 0x58c16f883f04ca 0x94419d80f50f46 0x26c1668037001e) (w 0xc5c007401f81ae 0xcb200fc01f10de 0xa400f40d784b2 0x6e450e8400803f))) (q (q (w 0x3c149833301ee 0x117412e8b0d059e 0x974185801f15a6 0x3e00f800110ee) (w 0xfbc70d8f1b0f45 0x1416685d708ba 0x3e04d800f1216 0x384c1748539011d)) (q (w 0xdb427782670bce 0x7c2e38e32803f 0xdb41778b8106a2 0x1de43f587f50976) (w 0x4740138de10126 0xc41be81c509f2 0x13bc4cc8cef0326 0x23e18b8858803f))))))) (q (q (q (q (q (q (w 0x3d612882f910de 0x1dea07bc00110ee 0x14400f80f71bc2 0x3c0c98cef0f46) (w 0x216200fc00110ee 0xe207bc05105ce 0x3c07b8039838a 0x2ce400f8051107e)) (q (w 0x1fbc22f85d6803f 0x420c811d004e 0x309a07bc277038a 0x1fac3fa82950976) (w 0x944118411d8ef2 0x3dc3d181eb023a 0x21dc028801f09f2 0x24445ba40f78002))) (q (q (w 0x2c1454886ed0c06 0x9dc435886105ee 0x443b805109de 0xe7c14d88da823b) (w 0x2942458b97023a 0x3dc00088770f46 0x1d4c2178a3681ef 0x16e42da845f116a)) (q (w 0x21dc07b85d10bae 0x221207bc01f0002 0xcfc42c411d803e 0x175c5cb845f0f46) (w 0x443b8051023a 0x3de07b883f003e 0x7c07b8c251109 0x3de00787cc803f)))) (q (q (q (w 0x7e007801f0f99 0x13f412e820d03bd 0x4a402380451026 0x1940a081171b2e) (w 0x8c3298627125e 0x3bbc54e8ab30d2e 0x664055814f0916 0x3c6417e8438808b)) (q (w 0x21dc612837d1026 0x32cc3f2411d8002 0x10e4405412985fa 0x2e5c022811d0252) (w 0x443b837d184a 0x363c20a404580a2 0x2b4c63388051026 0x2ce420c800f08d2))) (q (q (w 0x443b8199008a 0x2594405404580a2 0x443b8045072a 0x10e400f880a808b) (w 0x21dc022883f05ee 0x11607b801f0002 0x11440e829f168d 0x3dc00f800110ee)) (q (w 0x22d42d18c30808b 0x2cbc0e984bb10d6 0x7c40e88db04ba 0x144277899901ee) (w 0x443b80450f46 0xccc030849e823b 0x117c3f684a9010e 0x2b4c12e8965165e))))) (q (q (q (q (w 0x443b8051001e 0x4743d1880b00c3 0x42a00fc01f008a 0x13ea022c81709ce) (w 0x3782043c5c70a12 0x21c2e8410b8316 0x144007842d17c2 0x184022858b1332)) (q (w 0x22ba043c45f003e 0x1f3441f80a10216 0x21dc30482f705fe 0x117c04382a517c2) (w 0x443b8419001e 0x7c03080450b16 0x2640d640458bae 0x3a456885471abe))) (q (q (w 0x18a4351813d076e 0x97437e883f0666 0xdb440e830f06ca 0x117c06588b50782) (w 0x236c5cb85d710d6 0x1f7447387b91146 0x1440078999008a 0x1160008877003e)) (q (w 0x289c40e826f0df9 0x236c06584bb02ce 0x228c5cb8b3910d6 0x14400787dd0f72) (w 0x443b80450f46 0xcca00fc01f04c2 0x1bf431480e9027a 0x1e8c0658d19014a)))) (q (q (q (w 0x8ec43288af11aa 0x97459784b70b92 0x3c3eb881715a6 0x116000887700a2) (w 0x34641b280e70df9 0xf0443588db103a 0x1e8c48587dd116a 0x2e5c59c85d70476)) (q (w 0x21dc00780510df6 0x18600f84b70002 0x20fc043c2f51b81 0x1ffc40e843b02da) (w 0x1f743dc886b11b6 0x8ec3d18455001e 0x1f943bc843a8143 0x32fc17b82fd107e))) (q (q (w 0xbf42fc40e7880e 0x9742e880e70fea 0x8ec3d1845500c2 0x7c3e6800110ee) (w 0x184050880b001e 0x2bb40008877003e 0x139441f40a180a2 0x3c3ee87ff19de)) (q (w 0x33bc5cf883e81cf 0x39e00780e70f9a 0x216413b818f0b55 0x1f340288cef107e) (w 0x7c03080e7001e 0x1e8c050800110ee 0x2182050c01f0476 0x9dc0c785ab06c6)))))) (q (q (q (q (q (w 0x33bc05284ef107e 0x115400787cd00a2 0x28400f823b0f46 0x443b8b9700c2) (w 0x1bcc68c849881cf 0x298c21d86e7107e 0x236c40e886b014a 0x20fa08ec7dd0f72)) (q (w 0x20fa094c199138a 0x24bc77784290942 0x278c38f871d0d32 0x17441ca85b90252) (w 0xd34000887712ca 0x325468c414180a2 0x504409880514c6 0x4743e68051014a))) (q (q (w 0x1e8c05080e715da 0x7c007823b08aa 0x21da030c5d700c2 0x28da050c001172e) (w 0x18444240e7894e 0x20fa00fc01f096e 0x9dc12c83af12b6 0x1692030c00110ee)) (q (w 0x12042fc411d8652 0x506000887704b2 0x14ec29582150a31 0xfd42c486df0b02) (w 0x45c21483b300e2 0x1c2433286eb0c16 0x1d943af84bf0b5a 0x67c3d2888f0eb2)))) (q (q (q (w 0x25d44be8aaf0622 0x12240a780a50392 0x1fac03a40718bb6 0x2ea03ac7f50ef2) (w 0x309417a828b012e 0x176c2eb845f0f46 0x17442dc84b7003e 0x216205dc00110ee)) (q (w 0x2ec798807100ea 0x20fc13b891700a2 0x12dc612801f001e 0x22142eb845f0f46) (w 0x3c79840718b16 0x1e8c25b8c25003e 0x134a03ac5d708be 0x30e44378ea304a2))) (q (q (w 0x30942fa807100ea 0x175c22f87a3096e 0x7c0008877110a 0x1e940c6886080e3) (w 0xff420586530cee 0x7455883e11b12 0x3c268850b0a62 0x245c02880710bb6)) (q (w 0x362203ac01f092a 0xd9428588130a62 0x176c1be8075008a 0x175c22a8071003e) (w 0xd9469387de808b 0x205c0b6808680eb 0x443b80750ff2 0x24a03ac07106fa))))) (q (q (q (q (w 0xdf400780751a4e 0x245c2eb845500e2 0x20fc2e885b900a2 0x11203ac00110ee) (w 0x11641f8075014a 0x14c44dc801d1435 0x125405585db0a16 0x38ac40b401d803e)) (q (w 0x14c434c811d04ba 0x23540ea8d890de2 0x115400f85db003a 0x2ac00088770bae) (w 0x34641b58812803b 0x2164082868f0de6 0x94449e84ec80eb 0x246c3798d190fea))) (q (q (w 0x3c08282650d1e 0x9742eb845500e2 0x1d442c800110ee 0x11400e8b9700a2) (w 0x21dc2eb845500e2 0x101c08d401d8002 0x115400f88d50ff2 0x20fc0a080610bae)) (q (w 0x7474a801d04ee 0x223c10d87f4803b 0x2ef437840458f4a 0x2ac437804514c6) (w 0x9640a0883f075e 0x175c22a801f04ee 0x741a6800110ee 0x1346c1404580e2)))) (q (q (q (w 0x1bc437686991222 0x360a026c1990a96 0x39342d885ad1d26 0xd340558199009a) (w 0xbd42fc404d8a96 0x346440987f504ba 0x1c5442c86f308de 0x245c0288a7b0762)) (q (w 0x1142a5804d107e 0x21dc2eb8455003a 0x7c2ed80710002 0x11ac64384ac803b) (w 0x2b3c1b383a707f6 0x176c1ff880a808b 0x7425787a2809b 0x1a4c128817a803b))) (q (q (w 0xdf4085818b0126 0x1840a4883e80c3 0x11a42e885b9003e 0x3c00088770bae) (w 0x3a5400e807106fa 0x1d66f480c880c3 0x1bcc36783190b02 0x1a5c25d836d1352)) (q (w 0x1e2443088570d1e 0x99c0c58c4704fe 0x94412f886f107e 0x18424684910126) (w 0x175c2dc84691d2a 0x21dc00784d10ba2 0x7c00e837d0002 0x18659c80710062)))))))) (q (q (q (q (q (q (q (w 0x9b40b580411439 0x3c12e84010666 0x443b807106fa 0x21e18b88048083) (w 0x74128886f0082 0x2562020c00110ee 0x974200830f0aea 0x1f943ef836d0196)) (q (w 0x218205dc37d0fea 0x4344ba80a31e1e 0x21dc41f80410176 0x742ed80710002) (w 0x1060308b39003e 0x32c4b086f7061d 0x326402881306da 0x3241b2810d11a9))) (q (q (w 0x97c05d814f0922 0x11a42e885b90082 0x3c03085d71672 0x176c1be800110ee) (w 0x28400f801d00e2 0x1bac4e6404180a2 0x18624480ab14c2 0x20fc13b854b1c41)) (q (w 0x176c038848900c2 0x14400f8041003a 0x2cbc624840080c3 0x136c409837f04ba) (w 0x1c400e837d12c2 0x2664020805109de 0x443b80610f46 0x1f7c18b806c8143)))) (q (q (q (w 0x4f40a7833304ba 0x13fc4d6886f0142 0x247438c870f1866 0x17dc3ac875f0ec6) (w 0x144277801d0bb6 0x443b80610f46 0x7c02082770a96 0x48c1e6805880db)) (q (w 0x9743ef405985ea 0xdf402c8c450666 0x13bc03884f90bb6 0x1843d1804100a2) (w 0x11e413b800110ee 0x7c00e806d0922 0x1f7c2c3809280b3 0x3c079825d0266))) (q (q (w 0x2664028807106fa 0x443b80610f46 0x7c00e806d0922 0xe4049405980b2) (w 0x2cbc200403986fa 0x15d402c80390fbe 0xdf400787f51352 0x1e8c4cc807100a2)) (q (w 0x74036849100c2 0xbd41484039803e 0x443b80610072 0x20fc0a280f48073) (w 0x7c02084ef0072 0x166000887700a2 0xe441f814501ad 0x14400f804109de))))) (q (q (q (q (w 0x1d2036c00110ee 0xdb437986cf0632 0x1fac34786970976 0x14dc2a487f50ef2) (w 0x64c70981371466 0x22c3ef407584ce 0x1d4133837d0fea 0x13bc0a2856710de)) (q (w 0xe441f805900da 0x21dc03087a31332 0x7402080510002 0x8e202cc01f00e2) (w 0x21bc02c84910146 0x20fc0a2806d0ace 0x10402884ef0072 0x7c0008877003a))) (q (q (w 0x112c042401d81ee 0xc462381ea803f 0x3c00f403981ee 0x2bec0d58312803f) (w 0xe4455885b0196 0x7c07b801d056a 0xe62e48263038a 0x2c4a020c35d0209)) (q (w 0x125c05180df0296 0x10341248d370e6e 0x1d7c2218445063a 0x32c34789010de6) (w 0x28c02987de80b3 0x1e8c02c890f012e 0x2034409836d0082 0x2014404877d003e)))) (q (q (q (w 0x172407b82630072 0x443b82cb056a 0xf0440e4039803a 0x10401c883e8083) (w 0x98c00f890b0582 0x21dc15a82cb0482 0x7400785c90002 0x144461984d08073)) (q (w 0x20344f1881680a7 0x28fc34a891100a6 0x13440b405395fa 0x14441ff84d0809b) (w 0x1142ed8479009a 0x14c3d185cd0476 0x3dc01c8263003e 0x26a022c5c9001e))) (q (q (w 0x11600e8045056a 0x13600e82cb0135 0x20fc029c2c10135 0x116026801d008a) (w 0x2542029c0530039 0x205c43288d50062 0x15642e489f5115e 0x28fc480875f056a)) (q (w 0x137c00088770f46 0x74026803915fa 0x114029883f01ee 0x22d421d88e6808b) (w 0x339c42d405390d6 0x21bc18b81b510ca 0x2c1423c8053089e 0xad402284070226)))))) (q (q (q (q (q (w 0x24bc2ac80ab06f6 0xe457e8a3f0d2e 0xb0441f80f7009a 0x36c26f87a3003a) (w 0x156407b8039009a 0x74160883f09be 0x3da029c3c508aa 0x144400e82b50e9e)) (q (w 0xe4160883f01ee 0x7415a8053087a 0x186227823080b3 0x20346c787a309d6) (w 0x10402c8817100a 0x11407b800f087a 0xb0441f8afd056a 0x14c0268039003a))) (q (q (w 0x1e8c05584208083 0x20144068813030a 0xad407b800f102e 0x74160883f15fa) (w 0x104029804d0072 0x1e8c0558282808b 0xad407b800f1a3a 0xb0441f8265037e)) (q (w 0xe942764059803a 0x1c5c02c835701b6 0x19d433b891b11fa 0x3c13281ab0926) (w 0xb0441f8afd01ee 0x14c0268039003a 0x395a02cc0450082 0x1644328861030a)))) (q (q (q (w 0xad401c80f7001e 0x10400e82c1107e 0x34743d14059808a 0x22bc42d88ab067e) (w 0x6fc020804500b2 0xad401c80f7001e 0x14c00e82c1107e 0x7c53282628073)) (q (w 0x26c02680530072 0x1060b683868073 0x242218be30aa9 0x1bcc52681a9034a) (w 0x1a3c34b83a106da 0xd7c143885710c2 0x101402080930146 0xad4026800f13ba))) (q (q (w 0xc411d801d0136 0x64c26f84ef01ee 0x2601c8277107e 0x24c051835f10b1) (w 0x3dc268800908ca 0xe40c28277107e 0x7404d82b509be 0x20fc07b8511001e)) (q (w 0x137c01c818504ee 0x3c00e809b056a 0x326a004c04d1016 0x348c0658031039a) (w 0xddc43288af04ca 0x1e8c055804d01b6 0x7404d82b50012 0x3dc01c8277107e))))) (q (q (q (q (w 0x1146778884808b 0x9dc41f80090f46 0x2032022c0f70072 0x11440b88050876) (w 0xad402680db0226 0x243d180ab003a 0xe413b883f0136 0xcfc1e2404581ee)) (q (w 0x7415a8cef10b6 0x20fc04d80090f46 0x115407b803904ee 0x1043fc4053808a) (w 0x16ec1ca8e810236 0x326c05f844d080a 0xc41e281bf0356 0x14c43288af04ca))) (q (q (w 0x2ac00e82b5009a 0x20fc04d80090f46 0x171407b803904ee 0x1d1a020c04508aa) (w 0xe543738e810bb6 0x3dc20285bb1c9a 0xe413b883f009a 0x13bc06e809b0f46)) (q (w 0x2400783c5037e 0x205c02284550b8a 0x1044028265101a 0x13400e809b056a) (w 0x2601c8277107e 0x2600480391d29 0x112c0268af3003d 0x1564004401f8012)))) (q (q (q (w 0x131c00e4009803e 0x12041578330803f 0xd3c437403990de 0xe612c80388083) (w 0x11619e8095145d 0x18fc0d182170121 0x82a026cafd03ce 0x13412c84ab1d62)) (q (w 0x45407f8043008a 0x194c31380e9022e 0x16b400980250056 0x2b7c559868f0d2e) (w 0x21bc0bd8b2102b6 0xb0441f82cb056a 0x53c245801f003a 0xf3c1eb40258012))) (q (q (w 0x44417282b70966 0x3ac01240458012 0x2417f804510de 0x20fc0078c9f0f46) (w 0x3c3e6801d0582 0x1f1417d87dc804b 0x29940e588b4808b 0x11400f82cb1d02)) (q (w 0xad4160883f004a 0x1e8c007801d0012 0x236c0058d96809b 0x9402287b9009a) (w 0x7415a82c1107e 0x36943d18009001e 0x20fc3d18025008a 0x3c00e82b50582))))))) (q (q (q (q (q (q (w 0x3694435404d8012 0x940078045009a 0xad4160883f0f46 0x23a012c01d0012) (w 0x116437801d056a 0x96417182090771 0x2d0c18e854e809b 0x194c3d6831f0dd6)) (q (w 0x64c0c081910ebe 0x176c55a85f71b8a 0xad400f88591d2a 0x74160883f0156) (w 0x243d1848901ee 0x2bec1ad8ae680a7 0x184c5a1854680b3 0x1eb40c081910ca6))) (q (q (w 0x2ad41fe8dc50a2a 0x14c2ed803119de 0x55c24480591d2a 0x2ac15a801f10b2) (w 0x3dc00e82c1107e 0x57a029c7a30012 0x20fc07b8045069e 0x16600f801d0582)) (q (w 0x11a403c888d0df5 0x1a543128493078a 0x33bc02c818b13ca 0xad400f885906fa) (w 0x114171800f0012 0xb0441f80f70156 0x5a402cc7a3003a 0x236a036c53100a6)))) (q (q (q (w 0x3ccc46d40719d02 0x113c02e88e680eb 0xa0c1a384790316 0x2c53a89bb1bbe) (w 0x1b408984071926 0x21640ab853100a6 0x2ac02282b5003e 0x3dc00e82c1107e)) (q (w 0xcc2005c7a30012 0xb8c0c582590412 0x12cc165807080a7 0x2c02989e514ea) (w 0x216407b80ab008a 0xb0441f801f0f46 0x3694004801d056a 0x20fc3d1800901ee))) (q (q (w 0x146a02ec01d0582 0x16403a406d8156 0x29d4497805d00da 0x12cc02989e50d2e) (w 0x216407b80ab0016 0xb0441f801f0f46 0x114004801d056a 0x166172888c8017)) (q (w 0x1e8c02c8da50ffd 0x2400e82c1107e 0x2c00787bd008a 0x2c3de8e6b004a) (w 0x3c3d1802510b2 0xb0441f82b50012 0x5e2005c01f003a 0x13bc0d585df04c6))))) (q (q (q (q (w 0x2c00f845f0892 0x9600e82c1107e 0xddc1bd80310b81 0xd2c01280930fde) (w 0x1ef43f287f90e5e 0x7c160883f0596 0x3c00e82b50452 0xc44a740458016)) (q (w 0x22aa02cc0a30196 0x1a5c52683b514b6 0x3c3e680a3156e 0xb0441f801f0012) (w 0x104473405d803a 0x22bc086810b062e 0x2402e87d711aa 0x8a400f82c1107e))) (q (q (w 0x2c007801d056a 0x10600e82b510b2 0x32c1da869b0bbd 0x6540cb80b480bb) (w 0x247431283951a96 0x2c24347869511b6 0x13bc55b8137004a 0x1e9444788d50326)) (q (w 0x8a400480a300ba 0x16d41be800f056a 0xb0441f8265194a 0x11240f581ab003a) (w 0x1f3400f800b0082 0x9617f800f008a 0x24a401082e10099 0x220c3cc869d11fa)))) (q (q (q (w 0x21bc7368d230bbe 0x20fc15a8009062e 0xddc012801f0582 0x74165800f05d6) (w 0x86065800b193a 0xad401083c11cd9 0xddc012842b003e 0x74165800f05d6)) (q (w 0x14a010c00b193a 0x2aea020c18b05c2 0x104249867711fa 0x844558e6d0462) (w 0x7c160883f056a 0x3c1758377004a 0x2c64e801d0596 0x13b402083828043))) (q (q (w 0x1f3c73681ab07f2 0x843ba87cb0faa 0x20fc0ab801f0012 0xddc01282b50582) (w 0x74165800f05d6 0xad442c800b193a 0x17c01f4021803a 0x7c16580090fba)) (q (w 0x7415a80210452 0x10641918027001e 0x1b52013c0250016 0x25a43af85df04aa) (w 0x12ec246847d1236 0x1a4c34789010196 0x9fc3eb889711aa 0x62c01385db1e4a)))))) (q (q (q (q (q (w 0x21641148157003e 0xb0441f800b0042 0x3c00e8009056a 0xc5c01c40098b16) (w 0x2400e82b510b2 0x1ca004c09b004a 0x109a005c18f0a96 0x9e40b7400f8326)) (q (w 0xdec1d4401d81f6 0x8611383ae803f 0xcb2012c911038d 0x12ac30b82a70496) (w 0xe63e680278566 0x3b201fc41305a9 0x8442cb404189fa 0x136062886e808b))) (q (q (w 0x122029c16d0ef5 0xf22024c2370316 0x60a02ec4950162 0x12da02fc2670bc2) (w 0xad41b4406d856a 0x1d6232877a80e3 0x3ba03cc2b11cc1 0x82042c1591a7a)) (q (w 0x12043bd40218596 0x24600488a08117 0xca03ec12f00f9 0x10c446d403382ba) (w 0x18bc40e4093916a 0x9dc27c803d064a 0x272420b8102807b 0x116401e88b507d6)))) (q (q (q (w 0x150413d841911b6 0x22aa01eceeb04ee 0x6c4d282c712d6 0x164a04ac03d1dd6) (w 0x165c050c1f9097e 0x23dc32f820f058a 0x15ec5188a15174e 0x1b6c04a832509de)) (q (w 0x1d8448e89690e32 0x176c30887590ebe 0x7ec13b8541007a 0xc7c193403d858e) (w 0x32b416285330a7e 0x1dac39e81931c12 0x49c667409589ae 0x15846a940b5825e))) (q (q (w 0x15e405a851f0ed2 0xe1438480950afe 0xd341f5838d005e 0x3b42017c4d70d92) (w 0xcc00d89a5003e 0x7e01b828f000a 0x25610783f10ac9 0x2e9c50a8597097e)) (q (w 0x15ec5348cf311ee 0x1c6436d801f09de 0x1d7c3b0891d12d2 0x176c29e86110eb2) (w 0xf441f8037000a 0x7e14780330002 0xdbc3a38ce90d81 0x13bc48e8a9907ba))))) (q (q (q (q (w 0xdc39d849a806f 0x39427f819d0312 0x13bc53d8a691462 0xfc416440378af6) (w 0x83c63a8a1506de 0x1c6448e873f1532 0xda01ec4ef0e2a 0x12fc620803d196e)) (q (w 0x204a01bc57b0c1a 0xb3470d803d8722 0x229439040bb81b2 0x278c19c8bc3064e) (w 0x12fc2bd84ef0a06 0xc9c6568bc2818b 0x24745db873f1532 0x64c06287150e32))) (q (q (w 0x99c18b83190176 0x14fc14c854110de 0x310400080370a66 0x15ec30684bf058a) (w 0x1e3c70d87a4806f 0x42bd8c41006e 0xb3c5958806806f 0x116470d8d0709ee)) (q (w 0x2cac01e40bb8b8a 0x21ec166802710c2 0x9f4211403d8176 0x398c14c84791462) (w 0x1dec133823510de 0xf42038d970c8e 0x243438b86cd14d2 0xdc3b5876f0eda)))) (q (q (q (w 0xde2bd84ef0002 0x13a42de80f90601 0xbdc2a083ed0252 0x20fc163827710ee) (w 0xde20c8001006e 0x9dc43b8ecb072d 0x289c1b7403d8012 0x148c45286c10256)) (q (w 0x247454c865f03e6 0x8ac11e83e90de6 0x36747048715002e 0x664534834516d6) (w 0x1dc45240c58af6 0x23dc32f8d4b142a 0x1c6448e870f0e7e 0x28c46eb87150e3a))) (q (q (w 0x186a064c57b09de 0x2cdc37386f3019a 0x12ec64783530b0a 0x23dc0648189033a) (w 0x3362bd865f09de 0x2ec06682c31025 0x3240c985a90af6 0xa64062830d08f2)) (q (w 0xf441f85e30bca 0x7c01b85e710de 0x4019841909f2 0x2cdc2c240bb851e) (w 0x148c346824700ae 0x28542cb835307e2 0x1c5c39d80e509fe 0x2ec391891d121a))))))))) (q (q (q (q (q (q (q (q (w 0x3240c9819d0312 0xa64062830d08f2 0x1794437803d107e 0x401b85e30bce) (w 0x7c01984f90832 0xf62bd828f09de 0x21dc05dc2cd0675 0x2dcc15e883e818b)) (q (w 0x3262778a310332 0xb1c43b82f709c1 0x3bba06bc001019b 0x118c06cc77b0162) (w 0xa3c06b883f0066 0x37450580d881bb 0x1c7c34c80d7107e 0xb4c14c80c50192))) (q (q (w 0xcc147800101c2 0x383a062c01f007a 0x4d426040c984ce 0xb340b88e1b0956) (w 0x282440340d788ba 0x2b0c42a8879088e 0x341c2e9887b0b8e 0x201a06cc57b0002)) (q (w 0xaec1678855088e 0x35c43b40d981b2 0x31443780c90002 0x316147801f007a) (w 0x172c2bd800101b1 0x314231877b0162 0xf422e828f0066 0x33441f4033803e)))) (q (q (q (w 0x7c000803d0066 0x244508ed10ae6 0xce4d2841e803f 0x203201ec6e91039) (w 0x207440b88110036 0x34a433a40c59142 0xf601e886a819b 0x35e4288ccb1039)) (q (w 0x1f6a06cc2cd065d 0x2942f440dd8012 0x231c065885e81bf 0x21840ea87c481cb) (w 0x12743bd40eb90be 0x151458c8a2a81db 0x3d60518e2a81e7 0x3de009801703a1))) (q (q (w 0x5400b8ad10f11 0x2940a7811681f3 0x91404482a281f7 0x227a044c2ab04ea) (w 0x243da40ff8012 0x41600488b28207 0xafa085c2cf03f5 0xcf406940818102)) (q (w 0x44e677833e81a7 0x136207dc48b01f5 0x2cbc008411584ce 0x46e17f81f68023) (w 0x15aa007c221001d 0x1dc30c411d8b5a 0x46608c877a8247 0x1dea084c1090ef5))))) (q (q (q (q (w 0xb8c3bd412785ea 0x4ae0b5877a8253 0x1dea027c04f0ef5 0x47c3bd413582c2) (w 0x486090877a823f 0xd02088c1110961 0x38c1c441378a82 0xd341b68ac3026e)) (q (w 0x150453d871d0d9e 0x66411189e4826f 0x4ec1ef41418a82 0x5161ec86508277) (w 0x1c2c5d28ddb199d 0x194c32a848f0e2e 0x53c65c8a83078e 0x52601881930146))) (q (q (w 0x32c25d837915a1 0x28e20a5c6f31236 0x12ec0a584410aea 0x52e4b486f30196) (w 0x1b6c0d7807d174d 0x1d643b0891d12d2 0x287c6a0407d8af6 0x80c16b41578326)) (q (w 0x113c43b415b8242 0x57e184860882bb 0x66405889ff14d5 0xfc09d806a82c3) (w 0x240438c8b1c807f 0x58e72d832a8277 0x9e40db854d1605 0x13ac11d811a82cf)))) (q (q (q (w 0x16c090411b8012 0x39c2e9405b913a 0xcbc14485b90b7a 0x442073c2f70582) (w 0x28dc3018deb0572 0x2a4417b82770012 0x92c0b941118582 0x2f20b4c32d065e)) (q (w 0x95c196416b8256 0x57a0b6c32f026a 0x3c40de415f8c3a 0x56e084815a81e3) (w 0x3620b7c227163d 0x46410240d98552 0x95c05e81f105ae 0x48205ec12b026a))) (q (q (w 0x42416b820301fa 0xaa4045832b04ae 0x22c15a816c81fb 0x46616584b68213) (w 0x385a090c2c703f5 0x66414e416d812e 0x5ce09d873e82e3 0x1760c9853d00b9)) (q (w 0x5e602e824d01b9 0xcc20becb0d0f7d 0x16fa0c0c0530116 0x60e37d818f0a96) (w 0x94a0c2c3cb107d 0x94a0c5c4b31bd6 0x6363018deb0a5a 0x94a02dc61d00b5)))))) (q (q (q (q (q (w 0x24434419183b6 0x67600488d8832b 0x81c02781c303ad 0x78442d404f8416) (w 0x6964cc87d4833f 0xcba0d4c5a90979 0x131443741ad8612 0x24140048190836f)) (q (w 0x21620c8c2f71bd6 0x387c43741b998aa 0x31658680c4837b 0x1c02583151751) (w 0x53420e819703c6 0x8040fe83bd01ae 0x1a14312891117b2 0x1f74178813b0d2a))) (q (q (w 0x8dc2a081c50332 0x12e1198810800f 0x23b206bc13502d5 0x44c3d141358012) (w 0x65e08488590f9a 0x29b40dfcb0d1169 0x70e5088697125e 0x2444595858f0a01)) (q (w 0x2c243478695123a 0x13bc1328193156e 0xb7428041cb8356 0x1a7c38b86250d9a) (w 0x3320e6c4ef0d3a 0x554712841308a6 0x72c0e685df01c6 0x9940c984ef0356)))) (q (q (q (w 0x236c0fa8898819b 0x253c34b80cb0d9e 0x22d401886fb156e 0x15bc28040e38fba) (w 0x1c7c0578ddd0382 0x2e92057c0a50de2 0x2e8460885051a56 0x1efa0d5cb430382)) (q (w 0x3a0e5c2cd0596 0x1a6403980f9091a 0x1cec3a2873d1236 0x20120e8c53d0326) (w 0x11d408f41d38596 0xad467040ed81da 0x3b4035411f86f6 0x181c129403f807e))) (q (q (w 0xedc2fe40ed87ee 0x30e13880c30366 0x2e9a06bc16701ad 0x148c28f85e3097e) (w 0xa320b3c6c10d8a 0xdbc25d8c410352 0x23dc32f82c502ce 0x1bcc48e89691532)) (q (w 0xfc41f487150456 0x13bc5188f170353 0x2442a08d9d0af6 0x6ce37d883f0332) (w 0x1c3c3128a79019d 0x1a5c34a81a70de6 0x66455b8b090d1e 0x1bc03d41d584ca))))) (q (q (q (q (w 0xc7438b870f019e 0x19d433b867d0de6 0x1be20384bb0df6 0xd466486f714f1) (w 0x184c360862d06e2 0x27c037894d02fe 0x66413280b303aa 0x12ec04882370df6)) (q (w 0xa43e64035880e 0x1be22b83c48053 0x151a03dc93b1021 0x27e5d080850a6a) (w 0x24440d581470a19 0x68c48d8a4d125e 0x1a3c34b8695034e 0xd541328ab71612))) (q (q (w 0x8646ec40b38d0e 0xd845ec81770a6a 0x189448886db1742 0x150434b8695125e) (w 0x3e404f40cf8332 0x293449789110db6 0x1a5c34a83391236 0xa4c4f281410d1e)) (q (w 0x1bec0cc80910a82 0xad40e9409f8156 0xdec1a481b48283 0xdf400088770366) (w 0x6ae41f8029013e 0x2e445d08cdf02ed 0x24bc39f81071686 0x1c7c38e87190c52)))) (q (q (q (w 0x33c14185af0a02 0x18bc343833906a6 0x1504055809f0356 0xa437d883f0332) (w 0x1f32014c7a30122 0x2a440c841ab803e 0x1400088770582 0x29a2014c0290323)) (q (w 0x15ec2778f170352 0xdf437d84491b3a 0x644014883f0122 0x16e1e8805a8323) (w 0x18740af80ed0959 0x14c048858b0612 0x319c01e40ed8896 0x8dc00088770a82))) (q (q (w 0x156404886fb103a 0x112c00088770232 0x268c0dc8558807b 0x3b440e803d107e) (w 0x24437d81190896 0xf600088770322 0x165c2ca82c50141 0x13bc6b58ba7035e)) (q (w 0x176c37d85410af6 0x1d644b4891d0122 0x1d8436d875f0e32 0x217c05587c48143) (w 0x2aec079886f060e 0x443b8b0d00be 0x20446d2817c80bf 0x36043b2869900be))))))) (q (q (q (q (q (q (w 0x21dc41f81990cb6 0x2442ed86fb0002 0x223c050886080bf 0x35942c88b65002e) (w 0x176c2a084890c22 0x3102050c6fb0122 0x284076c8c71406 0x176c37d85410af6)) (q (w 0xc5c1df40a18122 0x284068885901e7 0x49c160880b184a 0xf4000887700be) (w 0x93c3758a8c8143 0x34244858d080e 0x1dd43e587d30faa 0x5f637d80010122))) (q (q (w 0x4fc18f855b0299 0x24bc38786771bba 0x2c42c833906aa 0x12245b28cbb08e2) (w 0x1bec0c785db0a82 0x443b81270122 0x1e8400683be8017 0x119c0be800b1116)) (q (w 0x2c340c1883f0582 0x21dc37d80a10c5e 0x2e048803d0002 0xb2c55d867b1009) (w 0x1d942f98699056a 0x2860cc865b1b02 0xb045e6808f049d 0x28441f8127073a)))) (q (q (q (w 0x1bec00088770016 0x2e048803d0bb6 0x2442a087591455 0x18bc2ac403d8df6) (w 0x1bec00581191016 0x2e00088770122 0x2441328e0f0df5 0xc6c18c85508143)) (q (w 0x1a3c34a8bbf0db6 0xb42093c0b11422 0x1a042a3413f9202 0x2444096831703de) (w 0x2c2434a81a70346 0x7f459d8afb04ca 0x63c11b813f0d0a 0x4fe37d80910a82))) (q (q (w 0x1894024817f0c1d 0x1a54056809d0d0a 0x99409f813b02ae 0x8dc0c7854115f6) (w 0x21da04ec6fb0122 0x28441f800101e6 0xdbc48a8c40815b 0x2a6432f82c502ce)) (q (w 0x8ac48e896911ee 0x3c5c38a83f107d2 0x15040cc8a691b3a 0x244277857b06fa) (w 0x2941f240f38df6 0x23443ee88db0916 0x20fc00f8c250222 0x21dc056814101e6))))) (q (q (q (q (w 0x204a056c00b0002 0x24bc6cb834900de 0x327c142869700f6 0x1bec41f819904ca) (w 0x2b4586837b0016 0x236a037c00110ee 0x44461288d1073e 0x2c03782c10356)) (q (w 0x1742037c00110ee 0x2b41bd806f0282 0x202a037c00110ee 0x21dc03780ad8232) (w 0x1d2c370406f8002 0x80414283f3008e 0x8dc05880491676 0x174c477886a8093))) (q (q (w 0x21dc41f82c11346 0x3ce014844b0002 0x1243e68cd910bd 0x197c2cc80f301ea) (w 0x1a64344873f11ee 0x1c5438f8719123a 0x15ec27788891242 0x63c005837d0a82)) (q (w 0x24437d806f046e 0xa42ac80290896 0x202c5a281188053 0x8f40fc83b30c86) (w 0x30fc32f8cc109fe 0x36043258ba711ee 0x15042bd84ef1866 0x25a448e800110ee)))) (q (q (q (w 0x1b6c3af87190eb2 0x24437d865b0ec2 0x79429540498bb6 0x11c66f8c0f09fa) (w 0x16b420488f501de 0x3acc0a780a501f6 0x25a42ed861f0bfe 0x1bcc75e849117a6)) (q (w 0x1f4c08688c6808f 0x3094075831f008e 0x17c160880b01a2 0x18a43ac837d0a82) (w 0x1d7c37587650cca 0x2c32d87630e1e 0x2c342ed80910df6 0x443b80290092))) (q (q (w 0x11e0008877015a 0x1a042488b450245 0x341cc81ef0b36 0x6840e780130046) (w 0x15fc1a383e704d2 0xef428383e30aea 0x4b40bb81fd1e06 0x8dc6158b3b17b2)) (q (w 0x1241bd8047031e 0x19fc38c86db0e1e 0x1d843b189690d12 0x196c3ac87650ebe) (w 0x2442a080290bb6 0x202a005c00b0df6 0x21dc005845f15a6 0x324437400d8002)))))) (q (q (q (q (q (w 0x24431786fa8047 0xa4224800a8053 0x30c309400b801a 0x14042a3835109e6) (w 0x2e410980b50a0e 0x1cfc48d8a4d1222 0x1a3c34b86950e16 0x6642a0827f0276)) (q (w 0x2441f58d9d04ca 0x2a3c02d400d8df6 0x203405083488053 0x11e005800110ee) (w 0x203416581b300a1 0x12600088770016 0x162c2f781db0315 0x443b81290122))) (q (q (w 0x1ea02dc0050462 0x2841bd804702c2 0x1bec000887700b6 0x279a02dc83f04ca) (w 0xd243e68a310156 0x99440688a90216 0x17ac014825280bf 0xc240af844f0c0a)) (q (w 0x2442c580530c3a 0x2042014c00110ee 0xdec49d8695004a 0x17c1328e0f04fe) (w 0x443b800b0332 0x9637d80910a82 0x2a6c729896b11b5 0x21dc16586fb0122)))) (q (q (q (w 0x16c012405f8002 0x8942ce4025907e 0x20440e387190e7e 0xc241f58d9d0692) (w 0x20fc37d85410092 0x21dc04880250282 0x4c40db40498002 0x22a442d83490162)) (q (w 0x276c536405b901a 0x36741a48811038e 0x1bec024805b07d6 0x2c00088770122) (w 0x1260028025107e 0x2a6c29782d910c1 0x17bc25982e50316 0x131438a886f123a))) (q (q (w 0x2442a0858b1462 0x1bec0cc800110ee 0x20440b880da80df 0x1f3464f806f0692) (w 0xa423b81fb00b6 0x50400580910df6 0x17a02dc00110ee 0x71c2128715123a)) (q (w 0x234440e88b510d6 0x1bec012804900b6 0x96048800b107e 0x20243be800d0f7d) (w 0x11c1f58d9d0692 0xfbc048883f0df6 0x360008877004a 0x216c1a481310045))))) (q (q (q (q (w 0x2c04886fb101a 0x8e0008877107e 0x333c0a1813d0359 0x4ec385873f0eda) (w 0x20243be88130976 0x8c1f58d9d0692 0x1bec0cc85411332 0x5040488025107e)) (q (w 0x8e0008877001a 0xfac2e38d9d1cc1 0x8c40e88b510d6 0x24437d800d0282) (w 0x20fc005800110ee 0xb94118400d804a 0x8e00088770236 0x266451882db11b5))) (q (q (w 0x207445a82cb078a 0x443b80910a82 0x11e37d81990016 0x13141a480231009) (w 0xa417280a310de 0x1f3463380470236 0x941f7800d0476 0x443b80910df6)) (q (w 0x3637d8185107e 0x443b83170379 0x105a011c00d1016 0x126437d80910a82) (w 0x244006880b07d6 0x940118b98804b 0x8e000800b0f46 0x1264012cb1b1109)))) (q (q (q (w 0x2c04880230c76 0x22d2011c00d1016 0x8c005804781ce 0x126006800110ee) (w 0x96c77f823110c1 0x12409b88db05ee 0x1f3427182c10f46 0x21dc01184990242)) (q (w 0x244006880b0002 0x16d418140498df6 0x12411d83690b6e 0x21dc160800b0046) (w 0x6c2011c00d0002 0x192c18b8187047a 0x4bc70f886f1b02 0x23dc5968ba7041e))) (q (q (w 0x13bc01e891d12d2 0x202c01185db0932 0x21dc04886fb001a 0xd4455400d8002) (w 0x22a404f87cf1c36 0x443b87991106 0x8dc37d8f170016 0x19a011c00d0122)) (q (w 0x8c01ac3eb02e6 0x24437d818f0a82 0x393c0304023801a 0x22d43cc809d007b) (w 0x34005800110ee 0xd401180498832 0x1bec006818f0a82 0xa6c45a40238122)))))))) (q (q (q (q (q (w 0x1bec00587a31392 0x20fc1608091001a 0x8e00088770046 0x1bea01ac00b1109) (w 0xd43e68091016e 0x443b802307de 0x49c0d64023801a 0x3c415a818f0a82)) (q (w 0x3411b86fb1e2e 0x443b8c670122 0x21bc172887080b7 0x1bec78b80f100b6) (w 0x1e64048800d046e 0x21dc633800b1106 0x33c51f405b8002 0x216c02d87cf0156))) (q (q (w 0x2c45a88831152 0x20fc78b8023031e 0x24400682370df6 0x16c4e487a280b7) (w 0x16e048800d0df6 0x337c3108d010d1d 0x372c18d82f107d2 0x310443780670172)) (q (w 0x35fc39f876d0976 0x266409d89151156 0x1e64441885b056a 0x63c0058541116a) (w 0x20fc78b837b0046 0x24400682370df6 0x443b805b07de 0x63c2a0813a80b7)))) (q (q (q (w 0x19c39f80910df6 0x1bec41f805b07d6 0x216a02dc091001a 0x272402fc8b5173e) (w 0x3437d800b0f46 0x443b80230122 0x2c02f406180b6 0x443b805b0046)) (q (w 0x1be5b28d4c80bf 0x17640448c4110c1 0x6842938575031a 0xdec3e68031039e) (w 0xbdc4cc837700de 0x8dc0c7800b0b16 0x443b83ef0582 0x1d1433f873b12d2))) (q (q (w 0x3404883eb00ce 0x684122406f8df6 0x21ac01885c7039e 0x1d1433f806f0fba) (w 0xfbc02f83eb00ce 0x21dc011805b00c2 0x3411b818f0002 0x4fa011c0910df6)) (q (w 0x1e6445480290162 0x8c006800b116a 0x17e2e587cc80b7 0x21dc04880290726) (w 0x186011800d0002 0x23441d680630e3d 0x24437d805b00c2 0x126024805b801a))))) (q (w 0x204094816d156d 0x19dc256886f11fa 0x2d040298075000e 0x1f3402480610726) (w 0x315402d83ef0476 0x63c005858b107e 0x24400682370df6 0x1e00088770046)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65),(1,101167352160422),(2,2064508),(3,1026919679408922669),(4,241),(5,15302467629),(6,15301189672),(7,567642165837544081752308896625941587107846),(8,74356059191785892032077868),(13,4612194980717128228937),(14,7121285486197787639852),(15,153),(16,106115422822444),(17,125352647860269),(18,963880279004209249),(19,1139516820878991404),(20,1139536056493121564),(23,153824579553973999191632111404627706322950),(25,101165338247240),(26,15301410861),(27,626443905792517196039540449365),(28,1139516820878098456),(29,1387138925356883993),(30,1139527816665554972),(31,4361245487997303845209907959439388),(32,46524440299866092525081645345975435268),(34,1657386792662171695),(35,7379566923726027751496),(37,116553870131240),(38,1387210946589925417),(39,321259788886809154839838091806822352912412),(40,1507430),(41,106113677393948),(44,250090184765695795595082702873),(46,37783101282028115233939485),(47,12952797208),(48,9335079390186693894189),(50,10330613559580208341014),(52,7932928714643804110992),(53,999917329072070758),(54,110513872101472),(56,1108002619275010144),(57,15385147566807594008612),(58,121510329843740),(59,193520556802079),(60,9076757457100883697766),(62,518610600206625649679824790004865631059974),(63,4605644272167958963723432663503527904781844484),(65,402929881575443242748294981825814988005399),(66,911208497890863509114091372561),(67,100066832900136),(69,106115556016156),(70,37783433354953238615048212),(71,1491003),(72,112),(73,76170222742973288473747553),(74,3991987215282628168577179474079590180259610630),(77,192),(84,18777394204018570417663245259976679430),(87,4817107981648595512312219627746603274944585734),(89,1260129593911829883769132507951695557271166996),(93,106115422691372),(94,7121289991996974661660),(96,1204362756497131427831292435307499367887478790),(98,5111761500255671936174872039530536),(99,563000534916046884),(102,4990000159111001384574391687651353),(105,32039670540120756280557591),(106,25993897577256564964868112),(107,3914970575483614987859871948537884),(108,106115489800220),(110,10201464856),(111,124834135071054884078067737),(113,23021193362868164461055284072198882036701968277524),(114,7896161326729886113815),(118,529902414494817851065399779412),(122,11363433064927097757721),(123,162730472669191),(124,170436516552711),(126,5111692165034448655507140190240796),(127,917571),(128,2150123604822501335320604474130436),(129,917511),(130,13422690376),(131,153933708468244),(132,106115153362972),(133,11342651488),(134,563003285573967897),(135,1107986675685204070),(137,31133566480215799031472153),(138,4612194980714577829929),(140,110513871986784),(142,487303126865523005687072758828536835391492),(143,959377234502017126),(144,12147957856),(146,1585320401322631191),(149,106113677795356),(154,16912449648),(156,1135025866306191414),(160,106115287662632),(162,10367579132813818650646),(164,18777394204014338476259764763554422790),(165,124825354447898495339110425),(168,1139531664621174828),(169,3969686469751628235214570046566183951954739206),(170,529872492769031043916864102423),(171,3984951620870580092969),(173,544750443698968717199843622940),(174,139102986395712),(177,693304759607413890606117863444),(178,106113677910112),(180,869298094524334124),(181,869290396399943708),(183,7121289989798489227308),(186,208915598811237),(188,4868087820414735426837498336354328),(189,102266795630643),(192,869291491548561436),(202,12214730806),(203,4300348726772299916190723516735516),(205,211),(206,14362214486),(207,6715407569283694788662),(210,959367885900922904),(221,3579060210200035459101),(223,1135013219238117448),(224,12544240887016878350356),(225,2810156618426122168597870626953214697056477204),(228,3579082729299831422996),(229,106115287547928),(230,93998151903124367339757604),(232,7484659791704867546891311309463577),(236,100617126486118),(238,37783433377471235946291241),(240,110512731136153),(244,1657439569421647980),(246,1342130966025822242),(255,119989614136321549866778630),(261,1062952877964754988),(265,1657386792527724591),(270,12101501001654193037329),(271,197),(272,309519165702428380784952156185),(275,106114751733804),(276,118211795665048),(278,209460924948500),(280,1523767),(285,14564368480),(287,139100771188780),(299,106114751643692),(301,869298094457823328),(309,11585104749883287748634),(315,1482796),(332,1139513517646127205),(342,7261382443689595459028743314808838),(354,210014103674971),(360,127250806195233414371901460),(374,12986944723789992402969),(377,14765695124),(386,532372554500314458727791198252),(387,869297544702009446),(411,67),(417,199),(420,12953395302),(436,135254225911904),(441,179227241136199),(442,118210990497894),(445,2023526),(448,33249445000048515221987369),(453,180325276262407),(456,1139516820946231340),(461,1139527816331092064),(465,1824016129241743426),(469,267425576998862690459324809241),(470,107598567364772951415431209),(474,84628386433217749590450201),(481,11363442076524398977029),(483,279803768724151291762180300820),(489,37782916796572979628900377),(493,124830667222789963530297429),(503,14295769241),(510,549489737778880562),(513,7),(520,106395802739669487302393873),(538,983017480915911201266231091206),(543,16510361640),(548,14295834726),(549,14564270176),(552,7933059328928870760550),(557,118210990448809),(568,15790975939177983213604),(569,13577312604388260651025),(571,14429913184),(573,130856313757798),(575,1585320401255530525),(578,10367579129515283652640),(579,11363649242107861999621),(594,30527406325830817501331464),(597,139101174472748),(611,12953526312),(619,8458014897930269614547881758629894),(625,118210453479520),(629,139103053717600),(649,1783483732595408962),(651,49183728006410937177218260413953810455),(654,1765436344710070278),(656,426028),(657,1769972933713297474),(658,1806001730732261442),(660,1751958535203815490),(673,262470491963644309505084358662),(675,215507970162694),(684,13489717344),(686,20771479598994820123125458424333279238),(690,158471136067117589551607054342),(691,106115557187628),(692,462835196582496216241012422513626070589446),(694,19344953179366287762128902),(695,30529029805961730265759748),(705,79327478162784209520216624945891526816935514743111686),(708,277330608654923735874344075280),(720,4612172457768638652436),(735,563009333827641380),(741,12953264224),(743,8117540282664878342240),(751,11437445226701668032534),(758,6287710401841446253424218399096836),(760,37783101291044110716018729),(761,117111478747238),(768,1480779325776184884436501228756996),(776,14020088513050138386517),(777,14499438098204019703812),(783,58336906480518640855326744),(787,3514653),(788,3547417),(791,508963389520060457),(802,1878068121400131634),(804,732949363068065809792615391240),(813,1711436586065731685),(816,37783433377473435775082532),(829,563012082606710825),(831,3547433),(835,3726625146244608368665),(840,37782510914142569163333649),(844,3547445),(850,3383611),(865,3252551),(869,3449161),(870,3481959),(871,3514697),(874,7748182559818357853107013773000770),(877,3481969),(893,1867876),(903,3514721),(904,1753174),(907,3416421),(908,3449189),(947,3137845),(977,1736788),(993,3925083619056008819027547011527865505421590534),(998,1245208),(1029,1376296),(1055,1474612),(1068,1490998),(1079,1523770),(1083,1572928),(1090,1638472),(1104,1966192),(1147,196819494387719),(1151,208915598770235),(1158,3416405),(1160,3481957),(1165,3383607),(1166,3383655),(1172,3416445),(1175,3514709),(1178,1387164214124494889),(1181,16510361769),(1189,3726656680787848871941),(1203,1139516820946346165),(1204,3383679),(1210,208915598680093),(1228,14430150840),(1230,14497095861),(1235,37783433354953238614933524),(1243,34155881083312061513179161),(1253,279807698323495990643430916169),(1266,1387138925356941332),(1270,2695449),(1284,13490266265),(1288,1387141124380196884),(1290,1657386792527913040),(1301,25502392428),(1318,3514649),(1329,12544240881519320178708),(1330,1761481),(1364,4612235519711582486576),(1371,11363649243207575085076),(1409,9076640358562769789097),(1414,13490462873),(1424,1387155418434150425),(1425,520012603617733857646017087328695762624518),(1431,1499305),(1434,1481701871268823048),(1441,10330613552982870097937),(1480,153933305774087),(1485,106115490046112),(1489,1261090910939324436),(1490,1603343596932341796),(1491,1720442135448969310),(1499,227057338966066),(1503,15237447504081428373533),(1513,12987016787981905403921),(1516,1603340847750127651),(1537,12101424440460527869977),(1554,14430052536),(1564,4612122914324446879769),(1567,4612235519711716933712),(1568,1720442135247593559),(1575,4501514521223411515472),(1581,68916889258320926755881160),(1582,2941239),(1584,1107988325019869334),(1587,14497095863),(1590,32644723786275776908001300),(1620,1387164214258737193),(1624,16510165145),(1647,279807999890746491212096733190),(1648,135254226051256),(1655,3726625148993387438105),(1657,107599010140683813456879657),(1677,7933059333877747073176),(1692,120960709206164),(1705,12987016787981905879113),(1706,107606942218116409841975316),(1707,11363649242107258019859),(1714,4612194981816908349478),(1727,626472016712384479885658611864),(1734,210015110414430),(1739,12544222867120810532893),(1741,1523835),(1761,15384998935372285378580),(1765,210014908956719),(1775,12544200348022960726041),(1777,13208377720165559099433),(1833,1135026411431264342),(1841,139102986403898),(1844,12215189606),(1855,623990696393527666154492207129),(1922,50583239565331),(1929,309521886228262389717431394345),(1934,1135008269489324104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8ec3d183ab008d 0x1c090899d0f9a 0x1bec0c7800b0a82 0x8c048800d046e) (w 0x302003c00110ee 0x35fc497886f01be 0x3d423b868f0d2e 0xad42e3801f0f9a)) (q (w 0x220c454885b0052 0x2c2a088b50f32 0x8c048800d046e 0x1bec003800110ee) (w 0x18473f805e803f 0x21dc011800d003e 0x184435401f8002 0x7c11d8c6710b6))) (q (q (w 0x443b80230016 0x259c42d401f800e 0x20fc1608007116a 0x2c0008877003e) (w 0x298c13a88608017 0xa417b80a50512 0x1f3427182c1000e 0xeb438e892f0242)) (q (w 0x1e8c04886fb0016 0x21dc006899d0476 0x7c41f80230002 0xa4001886a8053) (w 0x1c7c33f81cf0342 0x1e8c0058031075a 0x4844ce87cd0476 0x1c00f883f0582)))) (q (q (q (w 0x63c00088770046 0x24437d800d046e 0x340ee80348007 0x1e00185db0122) (w 0x24437d867b0005 0x198401a400b801a 0x20fc16083690f46 0x18bc1bd80070016)) (q (w 0x340c780030bb6 0x1bec048800110ee 0xc11381e08007 0x366a003c00110ee) (w 0x1c45a80370176 0x443b80910df6 0x282445440078006 0x2c00380508017))) (q (q (w 0x1e0008877059a 0x21dc0038b0d1019 0x176430140078002 0xc37d84ab006e) (w 0x15ec4e58531000a 0x443b809107d6 0x1e3d180070df6 0x1e003837b1961)) (q (w 0x2ec013808710dd 0x443b8007103a 0x1f40cf40078006 0x6c3088d65002e) (w 0xc11385db0912 0x13bc29e8877165e 0x1f4515400b8df6 0x13bc00587a10096))))) (q (q (q (q (w 0x14f400080030bb6 0x2e00386fb0122 0x1e8c37d801b0065 0x21dc16680910016) (w 0x312005c0070002 0x17d400580910b16 0x1e0008877000e 0x3552005c2c50a85)) (q (w 0x1a6448687170ad2 0x3605587730ed6 0x7e07789ed0719 0x21dc16580030721) (w 0x309446d40238002 0xb2c37d80a9004f 0x9dc41f88a30f72 0x9a014c8b50006))) (q (q (w 0x9e2f382cb1882 0x252c6e181890239 0x191436683530836 0x9c3b5876f001a) (w 0x1bec27785e704ce 0x2ac45187b90af6 0x4cc0b54027916a 0x21bc5818c6102de)) (q (w 0xa443585c7004e 0x22c13b883f0596 0xa4c02740278006 0x272c298837d0006) (w 0xa61f586fb0af6 0x7e0168159003d 0x3418d83190015 0x1a2005c6fb04ce)))) (q (q (q (w 0x2c0c13c816f0256 0x21ac00f800b10de 0x14fc29985c50052 0xd341f589cb0126) (w 0x89c045802706fa 0x15ec37d88770596 0x1f7405588a30f72 0x2e0018277107e)) (q (w 0x53c0dd89b71e39 0x8c46887dd0016 0x21dc16580070df6 0x9dc41f80910002) (w 0x443b83490006 0x41c3e1400b9016 0x1a446e186530e12 0x1140a9400d8912))) (q (q (w 0x2e44083808519be 0xce41a984090816 0x23431487190db6 0x1d943af8761134e) (w 0x176c30f86110156 0x196a00fc6fb0a7a 0x4277802380fa 0x1e8437d853d0bb6)) (q (w 0x58a013c0910006 0x4340a5808b0ca2 0xa4c00180e5118e 0x104409e80408053) (w 0xc7432887070656 0x52c053808b063e 0x231c014810d0976 0x22a40138c2501ca)))))) (q (q (q (q (q (w 0x7c3e982cb044e 0x443b800b107e 0x2440018277000e 0x15ec61f40278526) (w 0xfac37d853d0bb6 0xc740c486008063 0x121c4f280e901de 0x133c3a286990c52)) (q (w 0x14f42ed8c4f0b2a 0xce1f586fb04ca 0xb40ac8b350439 0x1b041b98547005b) (w 0x10f401985790a46 0x1574246847d0052 0xa63d086fb1116 0x1fa019c53d187d))) (q (q (w 0x7fc28087150296 0x15bc01985790a26 0x123401480a70132 0xfac018855d08fa) (w 0xb2c11385db004e 0x222c3d086fb0a7a 0x2c41f801f0fa6 0x9dc003800110ee)) (q (w 0x3b2013c0910006 0x14f42ed857b08b6 0x43c00f88a90df6 0x762014c5c70596) (w 0x9c42f80290062 0x9dc048883f003e 0x443b8003044e 0x1e405800b000e)))) (q (q (q (w 0x60200fc5c700e1 0xa0418b87c50146 0x20fc001817b10de 0x5d43b286990042) (w 0xc11380910df6 0xc43b8277003e 0x13ac0478e62804f 0xc00284ab04b6)) (q (w 0x42c000802710ee 0x13ac0a840279016 0x10cc2e78c5a8053 0x16411488da8063) (w 0x21642b3839b116a 0x1bec3e680270006 0xa2019c8590462 0xc2014c8ed0956))) (q (q (w 0xcc03a80530336 0x552018c01f0476 0x7342ef80cd0b8a 0x1bec0c980310ab2) (w 0x7c42c87cd004e 0x148400180090052 0x1bec013867b0006 0x1cfc00c8b22803f)) (q (w 0x1c5438c838112d2 0x7c04840198af6 0x9e0018276803f 0xfbc001801f0a41) (w 0x5040b4401f8136 0x21dc00184ab062e 0x298c72940298002 0xb2c08c85d7116a))))) (q (q (q (q (w 0x24bc01480a5103a 0x1f342908b210d2e 0x1bec00088770006 0x168429e80908053) (w 0x1254013883f0162 0x4e2014c6fb0052 0x21dc45a83170896 0x10c10540318002)) (q (w 0x4f40b2811704ae 0xce00088770006 0xcc2558b9b10b1 0x12ac3048479062e) (w 0x33bc05285310062 0x443b85210df6 0x7b413540318006 0xe8c5c886830202))) (q (q (w 0x13c46ef80a50906 0x2f641a983550b5a 0x244401881570a02 0x2edc5268627125e) (w 0x1a3c34b86950d4a 0x14840c9804d04ce 0x179c37d80030f9a 0x652018c86f0052)) (q (w 0x33bc18b810500da 0x9c41f805d01ba 0x21dc43780290062 0x202a014c6fb0002) (w 0x443b80030042 0x44c2ac88848043 0xa4010803199de 0x1bec3e680030a42)))) (q (q (q (w 0x216415a81688043 0xc01485670042 0xcd2010c00110ee 0x202a014c2270596) (w 0x22c37d80290062 0x21dc290802100a6 0xa63e680030002 0x84014810910b1)) (q (w 0x86001800110ee 0xa6045815b04ad 0x1d943af869905a1 0x176c37d853d0bee) (w 0x21dc2e580208063 0x7e00f87a30002 0x20fa010c419000e 0xd4c4d34033804e))) (q (q (w 0x7c2ed86fb0a92 0x31c07e886e806b 0x64c00f84890bea 0x840018277107e) (w 0x443b82cd0df6 0x7a41c740378832 0x115c23d83750aea 0x33cc1bd83db0faa)) (q (w 0x1d643af873d0e32 0x1f3c3088073068e 0x37400d853d1e26 0x176c0008179006e) (w 0x64c004801f0912 0x840018277107e 0x9e4182401b8df6 0x4f42a38195056a))))))) (q (q (q (q (q (q (w 0x2364291858909b6 0x346e584bb0972 0x14dc2b387090ed6 0x370c07f8103006a) (w 0x33bc34883d310de 0x6c61c82210156 0x21dc13b883f0326 0x176c24480210012)) (q (w 0x400f80030df6 0xbc3918de2801b 0x6e00f86fb09ae 0xc5c5d281070b05) (w 0x1a5c34a8a4d1222 0x1f7400d81be8043 0x21dc3dc88a310d6 0x1064006800b0002))) (q (q (w 0xc13b883f003e 0x21bc05d87cc8037 0xc0008877062e 0x22c06c87c4805f) (w 0xbc001800110ee 0x8bc1218020805f 0x1ee443580b3156e 0xce405581930002)) (q (w 0x9dc41f868706a6 0x1064006800b0006 0x39a2010c6fb003e 0x20fc0e286fb032e) (w 0x443b800304ee 0x34005802f01c2 0x21dc084801f0832 0x365a017c0030002)))) (q (q (q (w 0x299434b87d5125e 0x1f146368ab70f9e 0x2c0c980bb0532 0x7c24586fb001a) (w 0x9dc41f802f0162 0x443b801b0006 0x12943c4401b8832 0x150c0698013002e)) (q (w 0xff40e0842317a6 0x24bc5df85e70916 0x5ec18d86970e1e 0x24445d2868f0632) (w 0x6c4378a110d2a 0x20fc0c9802f0162 0x34005800304ee 0x6e37d801f0832))) (q (q (w 0x462e380110039 0x1f7400881c310dd 0x2c0c9800110ee 0x1bec00f8419001a) (w 0x9dc41f802f0162 0x6c01c801b0006 0x4600088770006 0x1a641178ab70ad9)) (q (w 0x21bc14c80af0b2e 0x1940928cdf0e7a 0xce43298b431722 0x2c46e1870908fe) (w 0xbc0a781930916 0x9dc41f868706a6 0x44006800b0006 0x106400086fb003e))))) (q (q (q (q (w 0xc5c78280d48037 0xad4630401d8632 0x74437801b0042 0x2fc09282ad06f6) (w 0x1945c882ed09aa 0x1c8c32987091686 0x53c6e183390392 0x122c05880110d0e)) (q (w 0x64c0008877005e 0x2c0018277107e 0x1bec00f8419001a 0x1922005c0091142) (w 0x19bc28e802b0486 0x217c1f787c4801b 0x2c1f787a28023 0x11e41a38f128037))) (q (q (w 0x114c2098d39086e 0x8600587a2803b 0x145a00dc01b0f99 0x19dc38c85ed17b2) (w 0x264053875f0d3a 0x14f401885f700e6 0x176c18e86fb0326 0x151c5d285228057)) (q (w 0xbe37d86951222 0xac039867701ed 0xae37d853d0326 0x1a3c017891b01f1) (w 0x17b414b8082805f 0xc74007869d0cee 0xf0c00f802b091a 0x1292007c6fb1aae)))) (q (q (q (w 0x3c00a8013002e 0xbc55b8097003a 0x176c015847d091a 0x14f40e884730326) (w 0x6c42c801f0df6 0x3e01980210122 0x216437d85f10121 0x14001800f0a42)) (q (w 0x2664165880c801f 0xc045801f007e 0x22ac1658ce08027 0x15740a580131026) (w 0x17dc3ac891b01f2 0x7c2ed82f308f2 0xdec37d853d0036 0x10bc26385d48027))) (q (q (w 0x131c195401586f6 0x54001808b0052 0xc04580bd0026 0x3c13b883f0462) (w 0x4e04880030042 0x13bc2ed80030045 0x23da00ac6fb0a7a 0x13bc00a80f918ba)) (q (w 0xc8c00980910df6 0xc0078277107e 0x5ba007c00510b2 0x21bc158808b01ae) (w 0x14f42df883e8027 0xc13b80910df6 0x18a45d18c60802b 0x84c18c874510de)))))) (q (q (q (q (q (w 0xb44cc88aa802f 0x133c1b980170a86 0x171c25d84bf099a 0x1c15a85f30122) (w 0x5e28986c3003e 0x51c08384851019 0xc8c4378321060e 0x23fa00ec0910526)) (q (w 0x5c6e5801d045a 0x1bec29e883f0bb6 0x17cc00182770122 0x149435382b5000e) (w 0x5e00f848d08fa 0x5c04c81ff0029 0x1bec0018277107e 0x7c23e848d0a26))) (q (q (w 0x91c1f58aa8802b 0xc02a80570f32 0x14f400f85db0646 0x5d200bc6fb0122) (w 0x5400ec76b1252 0x5a00ac0910df6 0x11f429480150d16 0xad400385f3091a)) (q (w 0x5600f801b001e 0x14f42ed84cd187d 0x5e00f80910df6 0x24a440688ff0025) (w 0x3634627876b07d6 0x17cc00a8579002e 0xad42ed801b01c2 0x14f4001801f000e)))) (q (q (q (w 0x4e37d800f0122 0x176c00b801d174d 0x4c048857b0df6 0x15941c587988027) (w 0x136c109859d02b2 0x76200ac01f0006 0x541f5880d044e 0xc19185f300ee)) (q (w 0x1b6c3af86cb0036 0x17dc3b1870f0ec2 0x24429e801f0bb6 0x1dc04a40158df6) (w 0x15ec50a88f70b2e 0x1b6c387801509de 0x1d643b08763123a 0x24429e80130bee))) (q (q (w 0xc8c0018007056a 0x7c2ed86fb001e 0x12ec035819c800f 0x2c3d1801f096a) (w 0x64c21a89348027 0x144c36a8767002b 0x11f42ed86fb0a6e 0x300a00bc01f091a)) (q (w 0x1a5c08283730d9e 0x12ec26680130d86 0x14dc00b8513002a 0x7c246847d0df6) (w 0x64c00d85bf0206 0x1c0018277107e 0x20fc003867b0df6 0x4e37d800304ee))))) (q (q (q (q (w 0x15fc30980770019 0x1c6407b8b2317b2 0x1d7c33b873d0ed6 0x1cc3878099014e) (w 0x14f423880310bee 0x20fc0c980c70122 0x6c191800304ee 0x176c37d800f0526)) (q (w 0x360098007003e 0x14f467981150031 0xc13b883f0122 0x176c00782930646) (w 0x1437d8007001a 0x1e2e38078800b 0x2164002803d0041 0x26c19b80030212))) (q (q (w 0x1f3c6a981a4800b 0x7c1f780910be6 0x32a401d809b0396 0x1d943b186990e1e) (w 0x1400f849112ea 0x10fc04d400d8df6 0x114446d400f86f6 0x38c55b868f0296)) (q (w 0x1bec09a87dd0146 0x26c1f78005003e 0x53c05183c68027 0x1f3411f8479110a) (w 0x4002801f02ba 0x8c4001809b07de 0x3400780130892 0x2012000c027107e)))) (q (q (q (w 0x361bd809b1276 0x340a4844910b5 0x43c48011032a 0x14005801f0df6) (w 0x6013883f0136 0x12ec1da80cb0289 0x1c42006c01f000a 0xd0c006819b1a36)) (q (w 0x26c1f780910f9a 0x21640008027107e 0x202a000c00b0f46 0x92003c09b000e) (w 0x7c2e9899908be 0x2442e38007001b 0x522003c09b056a 0x1f3444288a10806))) (q (w 0x1bec00483ef023e 0x9dc41f8005003e 0x400380030136 0x171c00688a08007) (w 0x26c0018009056a 0xcdc00587a30002 0x21f0a1e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h31 h44 h52 h58 h59 h63 h64 h66 h73 h81 h82 h113 h116 h122 h124 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1102 u30 30),Z2059,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2335,Z3519⟩,⟨Z605,Z1544,(R (R Z2563 u52 52) u58 58),Z3746⟩,⟨Z866,Z1822,(R u63 Z2817 63),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨⟨Z451,Z4096,Z451,Z451⟩,(R Z1389 u95 95),Z2366,Z3578⟩,⟨Z702,(R u31 Z1574 31),(R (R Z2642 u113 113) u116 116),Z3784⟩,⟨Z917,(R u37 Z1883 37),(R (R Z2907 u116 116) u128 128),Z3921⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4022,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1200,(R (R Z2193 u44 44) u59 59),Z3390⟩,⟨⟨Z494,Z4122,Z494,Z494⟩,(R u124 Z1433 124),(R u63 Z2394 63),Z3644⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),Z2766,Z3829⟩,⟨(R Z966 u81 81),(R u101 Z1932 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3941⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1229,(R u124 Z2265 124),Z3452⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1528,Z2479,Z3691⟩,⟨Z787,Z1752,Z2793,Z3877⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1126,(R u57 Z2070 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4084,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1336 u82 82) u122 122),Z2341,Z3534⟩,⟨Z628,(R u63 (R u31 Z1557 31) 63),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3759⟩,⟨Z873,(R (R Z1842 u44 44) u52 52),(R Z2858 u127 127),Z3905⟩⟩,⟨⟨⟨Z157,Z4006,Z157,Z157⟩,Z1184,(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,(R Z1393 u95 95),Z2372,Z3612⟩,⟨(R u7 Z716 7),Z1646,(R u37 Z2703 37),Z3791⟩,⟨Z924,(R u101 Z1892 101),(R u57 Z2924 57),Z3925⟩⟩,⟨⟨⟨Z267,Z4027,Z267,Z267⟩,Z1205,Z2218,Z3424⟩,⟨⟨Z500,Z4133,Z500,Z500⟩,Z1437,(R Z2434 u127 127),Z3653⟩,⟨Z768,Z1723,Z2770,Z3835⟩,⟨Z973,(R u101 Z1936 101),(R u121 Z3039 121),Z3945⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1244 57),Z2271,Z3477⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4158,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1532,(R Z2485 u128 128),Z3708⟩,⟨Z797,(R Z1763 u66 66),Z2797,Z3881⟩,⟨Z1030,Z2025,(R u57 Z3124 57),Z3965⟩⟩⟩,⟨⟨⟨⟨Z88,Z3990,Z88,Z88⟩,(R u31 (R u7 Z1137 7) 31),Z2086,Z3318⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1340 u82 82) u122 122),Z2345,Z3564⟩,⟨Z652,(R u63 (R u31 Z1563 31) 63),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3763⟩,⟨Z878,Z1866,Z2869,Z3910⟩⟩,⟨⟨⟨Z161,Z4011,Z161,Z161⟩,Z1191,Z2158,Z3357⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1425,Z2377,Z3616⟩,⟨(R u71 Z733 71),(R (R Z1656 u95 95) u128 128),Z2753,Z3811⟩,⟨Z938,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3929⟩⟩,⟨⟨⟨Z293,Z4032,Z293,Z293⟩,Z1217,Z2251,Z3432⟩,⟨⟨Z514,Z4138,Z514,Z514⟩,Z1441,Z2450,Z3660⟩,⟨Z772,Z1728,Z2777,Z3854⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z1941 101),(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128),Z3949⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4055,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1251 57),(R u101 Z2304 101),Z3501⟩,⟨Z579,Z1536,(R u57 Z2493 57),Z3715⟩,⟨Z803,Z1788,Z2802,Z3885⟩,⟨Z1051,Z2031,(R u121 Z3149 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),Z2117,Z3324⟩,⟨⟨Z443,Z4092,Z443,Z443⟩,(R (R Z1365 u28 28) u59 59),Z2351,Z3570⟩,⟨Z680,(R u63 (R u31 Z1568 31) 63),(R (R Z2616 u52 52) u59 59),Z3778⟩,⟨Z882,(R Z1870 u116 116),(R Z2882 u52 52),Z3915⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z1196,(R Z2168 u122 122),Z3384⟩,⟨⟨Z485,Z4115,Z485,Z485⟩,(R u124 Z1429 124),(R u63 Z2385 63),Z3620⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),Z2760,Z3824⟩,⟨Z950,(R u37 Z1910 37),(R u121 Z2938 121),Z3935⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4037,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1223,(R u124 Z2259 124),Z3437⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,(R Z1495 u95 95),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨Z776,Z1735,Z2784,Z3873⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 (R u7 Z1974 7) 37),Z3105,Z3955⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4067,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1274 121),Z2329,Z3510⟩,⟨Z593,Z1540,Z2541,Z3721⟩,⟨(R u1 Z814 1),Z1814,(R u63 Z2808 63),Z3897⟩,⟨Z1077,Z2049,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,Z2060,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4079,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3524⟩,⟨Z609,Z1545,(R (R Z2565 u52 52) u58 58),Z3756⟩,⟨Z868,Z1831,Z2829,Z3902⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,(R u71 Z1174 71),(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨⟨Z452,Z4099,Z452,Z452⟩,(R Z1390 u95 95),Z2367,Z3579⟩,⟨Z704,Z1606,(R (R Z2643 u113 113) u116 116),Z3786⟩,⟨Z919,(R u37 (R Z1888 u5 5) 37),(R (R Z2910 u116 116) u128 128),Z3922⟩⟩,⟨⟨⟨Z247,Z4023,Z247,Z247⟩,Z1201,(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,Z1434,(R u63 Z2401 63),Z3645⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),Z2767,Z3830⟩,⟨(R Z969 u81 81),(R u101 Z1933 101),(R u124 (R u121 Z3027 121) 124),Z3942⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4043,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,(R u124 Z2266 124),Z3456⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,Z1529,(R Z2482 u128 128),Z3696⟩,⟨Z790,Z1755,Z2794,Z3878⟩,⟨Z1025,Z2011,(R u63 (R u57 Z3116 57) 63),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1128 u82 82),(R u57 Z2074 57),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u71 Z369 71),Z4085,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1337 u122 122),Z2342,Z3545⟩,⟨Z635,(R u31 Z1558 31),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3760⟩,⟨Z875,(R (R Z1843 u44 44) u52 52),Z2859,Z3906⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,Z1186,Z2145,Z3351⟩,⟨⟨Z456,Z4106,Z456,Z456⟩,Z1421,Z2374,Z3613⟩,⟨(R u31 (R u7 Z722 7) 31),(R Z1653 u95 95),Z2722,Z3792⟩,⟨Z926,(R u101 Z1898 101),(R u57 Z2925 57),Z3926⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4028,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1210,Z2219,Z3425⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u124 Z1438 124),Z2435,Z3654⟩,⟨Z769,Z1724,Z2771,Z3837⟩,⟨(R Z991 u28 28),(R u101 Z1937 101),(R u121 Z3040 121),Z3946⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4048,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3486⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4160,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1533,(R Z2486 u128 128),Z3710⟩,⟨Z798,Z1765,Z2798,Z3882⟩,⟨Z1032,Z2028,(R u121 Z3136 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3991,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),(R u121 Z2093 121),Z3319⟩,⟨⟨(R u1 Z404 1),Z4089,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1341,Z2346,Z3566⟩,⟨(R Z673 u30 30),(R u31 Z1564 31),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3764⟩,⟨Z879,(R Z1867 u116 116),Z2875,Z3912⟩⟩,⟨⟨⟨Z162,Z4012,Z162,Z162⟩,Z1193,(R Z2164 u122 122),Z3372⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1426,Z2380,Z3617⟩,⟨(R u71 Z736 71),(R (R Z1657 u95 95) u128 128),Z2754,Z3816⟩,⟨Z940,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4034,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1219,(R u124 Z2252 124),Z3433⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,Z1447,(R (R Z2456 u44 44) u64 64),Z3661⟩,⟨Z773,Z1729,Z2778,Z3861⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z3951⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4057,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1253 57),(R u101 Z2316 101),Z3505⟩,⟨Z585,Z1537,(R u57 Z2497 57),Z3716⟩,⟨Z804,Z1791,Z2805,Z3886⟩,⟨Z1058,Z2033,(R u121 Z3150 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2122,Z3325⟩,⟨⟨Z444,Z4093,Z444,Z444⟩,Z1369,Z2356,Z3572⟩,⟨Z690,(R u63 (R u31 Z1569 31) 63),(R (R Z2618 u52 52) u59 59),Z3780⟩,⟨Z883,(R u37 Z1873 37),(R (R Z2884 u52 52) u64 64),Z3916⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,Z1197,(R Z2169 u122 122),Z3385⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4116,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u124 Z1430 124),(R u63 Z2388 63),Z3632⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2762,Z3826⟩,⟨Z952,(R u37 Z1911 37),(R u121 Z2940 121),Z3936⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4038,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1225,Z2260,Z3439⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,(R Z1496 u95 95),(R (R Z2461 u44 44) u64 64),Z3668⟩,⟨Z777,Z1737,Z2790,Z3874⟩,⟨(R (R Z1019 u82 82) u116 116),(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3106 57) 63),Z3956⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4071,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1288,Z2330,Z3512⟩,⟨Z596,Z1541,Z2548,Z3722⟩,⟨(R u1 Z827 1),Z1817,(R u63 Z2811 63),Z3898⟩,⟨Z1088,Z2051,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3982,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R Z1123 u82 82),Z2064,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4080,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1313 u30 30) u58 58),Z2339,Z3530⟩,⟨(R Z620 u5 5),Z1546,(R Z2566 u58 58),Z3757⟩,⟨Z869,(R (R Z1839 u44 44) u52 52),Z2833,Z3903⟩⟩,⟨⟨⟨Z155,Z4004,Z155,Z155⟩,Z1182,(R (R Z2141 u44 44) u58 58),Z3335⟩,⟨⟨Z453,Z4100,Z453,Z453⟩,Z1391,Z2368,Z3589⟩,⟨(R u7 Z710 7),(R u31 Z1614 31),(R (R Z2644 u113 113) u116 116),Z3787⟩,⟨Z921,(R u101 Z1890 101),(R (R Z2911 u116 116) u128 128),Z3923⟩⟩,⟨⟨⟨Z261,Z4025,Z261,Z261⟩,Z1202,(R (R Z2195 u44 44) u59 59),Z3401⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u124 Z1435 124),Z2404,Z3651⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),Z2768,Z3832⟩,⟨Z970,(R u101 Z1934 101),(R u124 (R u121 Z3028 121) 124),Z3943⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4044,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1239 57),(R u124 Z2268 124),Z3458⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1530,Z2483,Z3701⟩,⟨Z794,(R Z1760 u66 66),Z2795,Z3879⟩,⟨Z1027,Z2022,(R u63 (R u57 Z3117 57) 63),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3987,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u57 Z2076 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4086,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1338 u82 82) u122 122),Z2343,Z3546⟩,⟨(R (R Z647 u69 69) u73 73),(R u63 (R u31 Z1560 31) 63),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3761⟩,⟨Z876,(R (R Z1844 u44 44) u52 52),Z2862,Z3908⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1187,Z2154,Z3352⟩,⟨⟨Z457,Z4107,Z457,Z457⟩,Z1422,Z2375,Z3614⟩,⟨(R u7 Z723 7),(R (R Z1654 u95 95) u128 128),(R u101 Z2729 101),Z3801⟩,⟨Z932,(R u101 Z1899 101),(R u57 Z2926 57),Z3927⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4029,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,Z2220,Z3427⟩,⟨⟨Z509,Z4135,Z509,Z509⟩,(R u124 Z1439 124),Z2437,Z3656⟩,⟨Z770,Z1726,Z2772,Z3840⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1938 101),(R u121 Z3041 121),Z3947⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4050,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1248 57),(R u37 Z2281 37),Z3488⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4163,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1534,(R Z2487 u128 128),Z3712⟩,⟨Z800,Z1773,Z2799,Z3883⟩,⟨(R Z1046 u5 5),Z2029,(R u121 Z3137 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u31 (R u7 Z1143 7) 31),(R u121 Z2096 121),Z3321⟩,⟨⟨Z410,Z4090,Z410,Z410⟩,(R u31 Z1353 31),Z2348,Z3568⟩,⟨(R Z675 u30 30),(R u31 Z1565 31),Z2594,Z3775⟩,⟨Z880,(R Z1868 u116 116),(R (R Z2880 u52 52) u64 64),Z3913⟩⟩,⟨⟨⟨Z163,Z4013,Z163,Z163⟩,Z1194,(R Z2166 u122 122),Z3375⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,(R u124 Z1427 124),Z2382,Z3618⟩,⟨(R u71 Z740 71),(R Z1658 u128 128),Z2755,Z3820⟩,⟨Z943,(R u37 Z1907 37),(R u121 Z2935 121),Z3931⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4035,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1221,(R u124 Z2255 124),Z3434⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R Z1472 u30 30),(R (R Z2458 u44 44) u64 64),Z3663⟩,⟨Z774,Z1732,Z2780,Z3866⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z3952⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4059,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3508⟩,⟨Z589,Z1538,(R u57 Z2499 57),Z3718⟩,⟨Z805,Z1799,Z2806,Z3895⟩,⟨(R (R Z1072 u69 69) u81 81),Z2034,Z3158,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3997,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1161 71),Z2126,Z3327⟩,⟨⟨Z446,Z4094,Z446,Z446⟩,Z1375,Z2362,Z3574⟩,⟨Z700,(R u63 (R u31 Z1571 31) 63),(R (R Z2619 u52 52) u59 59),Z3782⟩,⟨Z884,(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64),Z3919⟩⟩,⟨⟨⟨Z187,Z4020,Z187,Z187⟩,Z1198,Z2170,Z3386⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4118,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1431,Z2389,Z3633⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),Z2764,Z3827⟩,⟨Z961,(R u37 Z1912 37),(R u121 Z2941 121),Z3939⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4039,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1226,(R u124 Z2261 124),Z3443⟩,⟨⟨(R Z540 u73 73),Z4147,(R Z540 u73 73),(R Z540 u73 73)⟩,(R Z1497 u95 95),Z2465,Z3670⟩,⟨Z778,Z1749,Z2791,Z3875⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z3958⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4073,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1296,Z2332,Z3514⟩,⟨Z597,Z1542,Z2560,Z3724⟩,⟨Z833,Z1818,Z2813,Z3899⟩,⟨(R Z1098 u30 30),Z2054,(R (R Z3183 u30 30) u58 58),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1124 u82 82),(R u57 Z2067 57),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2340,Z3531⟩,⟨(R Z625 u5 5),Z1552,(R (R Z2567 u52 52) u58 58),Z3758⟩,⟨Z871,(R Z1840 u44 44),(R Z2856 u127 127),Z3904⟩⟩,⟨⟨⟨Z156,Z4005,Z156,Z156⟩,Z1183,(R Z2142 u58 58),Z3337⟩,⟨⟨Z454,Z4103,Z454,Z454⟩,(R Z1392 u95 95),Z2371,Z3610⟩,⟨(R u31 (R u7 Z713 7) 31),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2646 u113 113),Z3789⟩,⟨Z922,(R u101 Z1891 101),(R u57 Z2923 57),Z3924⟩⟩,⟨⟨⟨Z264,Z4026,Z264,Z264⟩,Z1203,Z2217,Z3408⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,(R u124 Z1436 124),(R Z2432 u127 127),Z3652⟩,⟨Z765,Z1712,Z2769,Z3833⟩,⟨Z971,(R u101 Z1935 101),(R u124 (R u121 Z3029 121) 124),Z3944⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4045,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1242 57),(R u124 Z2269 124),Z3469⟩,⟨⟨(R Z567 u28 28),Z4156,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1531,(R Z2484 u128 128),Z3707⟩,⟨Z796,(R Z1761 u66 66),Z2796,Z3880⟩,⟨Z1028,Z2023,(R u63 (R u57 Z3118 57) 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),(R u57 Z2080 57),Z3317⟩,⟨⟨(R u1 Z389 1),Z4087,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1339 u82 82) u122 122),Z2344,Z3563⟩,⟨(R (R Z651 u69 69) u73 73),(R u63 (R u31 Z1562 31) 63),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3762⟩,⟨Z877,(R Z1865 u116 116),Z2863,Z3909⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,Z1189,Z2156,Z3353⟩,⟨⟨Z458,Z4108,Z458,Z458⟩,(R u124 Z1424 124),Z2376,Z3615⟩,⟨(R u31 (R u7 Z725 7) 31),(R (R Z1655 u95 95) u128 128),(R u101 Z2736 101),Z3806⟩,⟨Z935,(R u101 Z1901 101),(R u57 Z2927 57),Z3928⟩⟩,⟨⟨⟨Z287,Z4030,Z287,Z287⟩,Z1215,Z2221,Z3430⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u124 Z1440 124),Z2439,Z3658⟩,⟨Z771,Z1727,Z2776,Z3841⟩,⟨(R Z993 u52 52),(R u101 Z1939 101),(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128),Z3948⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4052,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1250 57),Z2299,Z3500⟩,⟨(R (R Z572 u28 28) u44 44),Z1535,(R u57 Z2490 57),Z3713⟩,⟨Z801,Z1787,Z2801,Z3884⟩,⟨(R Z1049 u5 5),Z2030,(R u121 Z3138 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3993,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u31 (R u7 Z1146 7) 31),(R u121 Z2102 121),Z3322⟩,⟨⟨Z440,Z4091,Z440,Z440⟩,(R u31 Z1358 31),Z2349,Z3569⟩,⟨(R Z678 u30 30),(R u63 (R u31 Z1566 31) 63),(R (R Z2615 u52 52) u59 59),Z3776⟩,⟨Z881,(R Z1869 u116 116),(R (R Z2881 u52 52) u64 64),Z3914⟩⟩,⟨⟨⟨Z164,Z4015,Z164,Z164⟩,Z1195,(R Z2167 u122 122),Z3382⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,Z1428,Z2383,Z3619⟩,⟨(R u71 Z742 71),Z1659,Z2758,Z3823⟩,⟨Z948,(R u37 Z1908 37),(R u121 Z2937 121),Z3932⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4036,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1222,(R u124 Z2257 124),Z3436⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R Z1494 u95 95),(R Z2459 u64 64),Z3665⟩,⟨Z775,Z1734,Z2781,Z3868⟩,⟨(R Z1017 u82 82),(R u37 (R u7 Z1973 7) 37),(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128),Z3954⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4066,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1268 121),Z2325,Z3509⟩,⟨Z590,Z1539,(R u57 Z2503 57),Z3719⟩,⟨Z806,Z1813,Z2807,Z3896⟩,⟨Z1076,Z2048,(R (R Z3179 u58 58) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3999,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),Z2135,Z3328⟩,⟨⟨Z450,Z4095,Z450,Z450⟩,(R Z1388 u95 95),Z2365,Z3577⟩,⟨Z701,(R u63 (R u31 Z1572 31) 63),(R (R Z2641 u113 113) u116 116),Z3783⟩,⟨Z887,(R u37 Z1880 37),(R (R Z2906 u116 116) u128 128),Z3920⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4021,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1199,(R (R Z2191 u44 44) u59 59),Z3388⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,Z1432,(R u63 Z2392 63),Z3635⟩,⟨Z759,(R u37 (R u1 Z1678 1) 37),Z2765,Z3828⟩,⟨(R Z964 u81 81),(R u37 Z1913 37),(R u121 Z2944 121),Z3940⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1228,(R u124 Z2263 124),Z3446⟩,⟨⟨(R Z541 u73 73),Z4148,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1527,Z2474,Z3689⟩,⟨Z780,Z1750,Z2792,Z3876⟩,⟨(R Z1021 u116 116),(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z3960⟩⟩,⟨⟨⟨Z360,Z4075,Z360,Z360⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2333,Z3515⟩,⟨Z602,Z1543,(R (R Z2562 u52 52) u58 58),Z3733⟩,⟨Z865,Z1819,(R u63 Z2815 63),Z3900⟩,⟨(R Z1101 u30 30),Z2056,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
