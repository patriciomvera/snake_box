import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2446302 : Store4 := (node (node (node (node (node (lf 286725) (lf 129204361715875) (lf 6510321749) (lf 3211559)) (node (lf 5435957257) (lf 104465887019158) (lf 1876069) (lf 3457381)) (node (lf 10330320810210796666888) (lf 4765294601) (lf 69826572574823) (lf 15033491552)) (node (lf 15235063971) (lf 14430134419) (lf 139654822969562) (lf 15033172035))) (node (node (lf 10000343173) (lf 7449468967) (lf 69825364418591) (lf 3440955)) (node (lf 10403094675) (lf 34638576148511) (lf 1892455) (lf 3375473)) (node (lf 3959676955) (lf 1925327) (lf 1974385) (lf 116558433779736)) (node (lf 125905424130181) (lf 990910679573217476) (lf 140203773386943) (lf 15301640271))) (node (node (lf 1122313) (lf 16174686377) (lf 12987084341976450695248) (lf 3195211)) (node (lf 10268876933) (lf 1564849) (lf 128108541542568) (lf 3506553)) (node (lf 2214846487) (lf 15906480325) (lf 1085498367919587504) (lf 125355600674856)) (node (lf 127005338443943) (lf 999917878962176198) (lf 3187075) (lf 126458199326806))) (node (node (lf 106501) (lf 1466517) (lf 1013431976446263456) (lf 3408215)) (node (lf 87421443301523) (lf 5167947781) (lf 7315742821) (lf 10201653272)) (node (lf 2214797329) (lf 132506252353741) (lf 1728691) (lf 548922)) (node (lf 97318121824421) (lf 6376087579) (lf 3244303) (lf 97318121824421)))) (node (node (node (lf 1335429) (lf 7315267621) (lf 6241820749) (lf 3522857)) (node (lf 14026940553) (lf 31339772715033) (lf 13134568224772871192612) (lf 3408231)) (node (lf 10330428900450345582600) (lf 180324605132808) (lf 110621361578709332567638062) (lf 15436144742)) (node (lf 2751766563) (lf 1531274456545771588) (lf 208915800211564) (lf 15435874371))) (node (node (lf 11074183301) (lf 16040468655) (lf 140202833862875) (lf 3326271)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 1612345298024710182) (lf 3482023)) (node (lf 14631002258) (lf 1053962173398220994) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 30239321546787) (lf 990910679573102740) (lf 140203706269886) (lf 16107044943))) (node (node (lf 22541666230281) (lf 1466419) (lf 123710025212113) (lf 3342667)) (node (lf 954846693886673028) (lf 1597507) (lf 7449976939) (lf 3375485)) (node (lf 6375596059) (lf 663631) (lf 1007715) (lf 12214288438)) (node (lf 127005875364007) (lf 999917328870719638) (lf 3260675) (lf 126458870415456))) (node (node (lf 647185) (lf 34638441930791) (lf 7181475939) (lf 3539287)) (node (lf 118208171548823) (lf 55530505150469) (lf 7584194661) (lf 12214919222)) (node (lf 15100813471) (lf 1080978823360118928) (lf 25233981496) (lf 14227767354)) (node (lf 128104984289447) (lf 14832853203) (lf 3358995) (lf 128104984289447)))) (node (node (node (lf 1335443) (lf 1351139265060618276) (lf 123709890928845) (lf 3359031)) (node (lf 7674638256168252833928) (lf 11584834533905444192282) (lf 130307766132901) (lf 3539303)) (node (lf 119307280507017) (lf 745551) (lf 132507192058031) (lf 17046757502)) (node (lf 6778331173) (lf 121510599237843) (lf 2089087) (lf 17046683715))) (node (node (lf 73735) (lf 1450033) (lf 140202833862815) (lf 3227973)) (node (lf 5704425491) (lf 12819292335) (lf 1071984270166999206) (lf 3506547)) (node (lf 6241345549) (lf 6241755205) (lf 132507192074449) (lf 11274764328)) (node (lf 56628540153895) (lf 1540282755446358038) (lf 8658083953) (lf 117661971955796))) (node (node (lf 84122371432581) (lf 3959840803) (lf 123710025113761) (lf 3342673)) (node (lf 30238650343447) (lf 811075) (lf 16040960235) (lf 3473789)) (node (lf 12819112095) (lf 1712335) (lf 811059) (lf 13893025846)) (node (lf 1384489) (lf 123709622493337) (lf 3391749) (lf 131956697071716))) (node (node (lf 1187975) (lf 11437260579666835947558) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 118209782210711) (lf 125907840311429) (lf 893029) (lf 1597575)) (node (lf 15100813457) (lf 5704933395) (lf 1040507) (lf 15435874362)) (node (lf 1044931881915957412) (lf 16846151899) (lf 3326231) (lf 1044931881915957412)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 123160135106764) (lf 3506487)) (node (lf 1812127763) (lf 11585104749883086422042) (lf 1062977070778040484) (lf 3260783)) (node (lf 972865490711134356) (lf 1679555) (lf 140203773452463) (lf 10201096216)) (node (lf 125905424130211) (lf 117112149942421) (lf 14093889002893577273406) (lf 14362001487))) (node (node (lf 1122439) (lf 11879702697) (lf 8265145767599913156766) (lf 3457353)) (node (lf 5704425477) (lf 17114325151) (lf 132506789404901) (lf 3408249)) (node (lf 1279072873855795212) (lf 14027432133) (lf 132507057856689) (lf 13892911144)) (node (lf 96218610196643) (lf 122610110882003) (lf 1056865) (lf 131955623329876))) (node (node (lf 684626317392527492) (lf 1466515) (lf 123709622460577) (lf 3424597)) (node (lf 47832447049751) (lf 1859779) (lf 16040943843) (lf 3383707)) (node (lf 14966841503) (lf 1712209) (lf 2056403) (lf 125356540198966)) (node (lf 10920688686960707141640) (lf 1794139) (lf 3522821) (lf 139654083887216))) (node (node (lf 1433735) (lf 11437260579116744491030) (lf 15772475619) (lf 3309923)) (node (lf 7896026205551422750854) (lf 1630279) (lf 131957302051020) (lf 14228185172)) (node (lf 6644129827) (lf 14430150867) (lf 8523833403) (lf 14227767363)) (node (lf 1400875) (lf 1810525) (lf 3522845) (lf 1400875))))) (node (node (node (node (lf 9518817198302440767492) (lf 15704899755) (lf 6510321749) (lf 3326247)) (node (lf 5436088337) (lf 100617260679318) (lf 1603340847750594628) (lf 3506533)) (node (lf 10330428900450345598996) (lf 5436399625) (lf 69826438324327) (lf 15301640199)) (node (lf 15235080355) (lf 14698569875) (lf 8658051165) (lf 15033983072))) (node (node (lf 11074084997) (lf 7449600047) (lf 105784551419033653416149022) (lf 3522875)) (node (lf 14161191059) (lf 69823216705591) (lf 56631493189671) (lf 3408241)) (node (lf 3959644179) (lf 1794243) (lf 13577380161132323242064) (lf 117657945423896)) (node (lf 15369281669) (lf 990910679573217428) (lf 140204511707358) (lf 15302516836))) (node (node (lf 22541666164741) (lf 132503030800529) (lf 12987084341976450695200) (lf 3244363)) (node (lf 117108257235077) (lf 1564833) (lf 131957033582760) (lf 3539321)) (node (lf 4228128799) (lf 15906611405) (lf 1085498367919390896) (lf 126455112319016)) (node (lf 127005875314855) (lf 999917878962176150) (lf 3195139) (lf 131955757547606))) (node (node (lf 630797) (lf 1351829) (lf 1013430876934635680) (lf 3424599)) (node (lf 100615582834835) (lf 6778691653) (lf 7315742821) (lf 11274616839)) (node (lf 6509830169) (lf 132505178579089) (lf 137454121795762) (lf 1597498)) (node (lf 92919941079177) (lf 6107586587) (lf 3260687) (lf 92919941079177)))) (node (node (node (lf 1597573) (lf 7315267597) (lf 761941) (lf 3457325)) (node (lf 11879587985) (lf 3825655849) (lf 1603340847750348836) (lf 3424615)) (node (lf 88520954929301) (lf 180325276237832) (lf 132507192090855) (lf 16107044871)) (node (lf 55528088969251) (lf 1531274456545771540) (lf 208915800211548) (lf 15436636262))) (node (node (lf 13221666949) (lf 12819226791) (lf 123710025195679) (lf 3350935)) (node (lf 1220629) (lf 69823216672799) (lf 1612349146650951718) (lf 3359091)) (node (lf 2214813717) (lf 1679437) (lf 132507192107241) (lf 131951596797976)) (node (lf 56627600613411) (lf 1761367) (lf 1056895) (lf 16107823216))) (node (node (lf 1677860873) (lf 3959873587) (lf 123710025212065) (lf 3457357)) (node (lf 1237015) (lf 565315) (lf 7449960491) (lf 3391869)) (node (lf 4228112407) (lf 647239) (lf 1007699) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 123709622509781) (lf 3285391) (lf 131956428636256))) (node (node (lf 647199) (lf 31339772698647) (lf 6778806307) (lf 3359067)) (node (lf 118209782161559) (lf 55531042021381) (lf 7584194637) (lf 475143)) (node (lf 10805780625) (lf 1728595) (lf 3080248) (lf 14362001466)) (node (lf 128104447402121) (lf 16846135515) (lf 3522835) (lf 128104447402121)))) (node (node (node (lf 1597587) (lf 1351139264657915916) (lf 123160135155924) (lf 3408183)) (node (lf 1204243) (lf 11585104751532957909034) (lf 128108474179749) (lf 3441003)) (node (lf 88520954912905) (lf 876623) (lf 140203907735727) (lf 92369177608216)) (node (lf 55528088969221) (lf 119311307530437) (lf 69826438225983) (lf 17047249022))) (node (node (lf 188423) (lf 3288719401) (lf 140202699612375) (lf 3375433)) (node (lf 1677893637) (lf 12819292319) (lf 1044962122311188646) (lf 3539315)) (node (lf 2214764557) (lf 7315497029) (lf 132507192074417) (lf 11274838056)) (node (lf 56628540137507) (lf 1540278906820018198) (lf 8658083937) (lf 123159530176596))) (node (node (lf 92918464454789) (lf 3959840787) (lf 123709890961617) (lf 3342675)) (node (lf 47830836387863) (lf 1614019) (lf 15906726115) (lf 3506557)) (node (lf 14966595743) (lf 1695943) (lf 679987) (lf 116560447045686)) (node (lf 31338833174565) (lf 123159866687700) (lf 3416479) (lf 139653278580836))) (node (node (lf 1302673) (lf 11437260579666835947542) (lf 15504023779) (lf 3408225)) (node (lf 6715326495144419672198) (lf 125908377182341) (lf 893005) (lf 1105999)) (node (lf 1008894837821472912) (lf 6107619411) (lf 1007723) (lf 16107044922)) (node (lf 1044928033423917192) (lf 14967070875) (lf 3408153) (lf 1044928033423917192)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 1826911) (lf 3522871)) (node (lf 5570224147) (lf 94905178124557991190806554) (lf 1044961022799544484) (lf 3285391)) (node (lf 972861642219094152) (lf 1794253) (lf 8855513644349823500462) (lf 13087473688)) (node (lf 15369281699) (lf 121510599237781) (lf 140204578824415) (lf 14362992726))) (node (node (lf 1237127) (lf 132503030849705) (lf 9371954918371161129118) (lf 3490121)) (node (lf 10268876947) (lf 140200551833775) (lf 128108608659625) (lf 3424633)) (node (lf 1279072873453092876) (lf 14832771277) (lf 132507057660081) (lf 116559507521576)) (node (lf 100616656707747) (lf 122610110881991) (lf 8657969249) (lf 139652204838996))) (node (node (lf 756683911430455428) (lf 12282388643) (lf 1013431976714764496) (lf 3473749)) (node (lf 84022336846697872777953286) (lf 1613893) (lf 16846282987) (lf 3408255)) (node (lf 8191210140627843104918) (lf 5436448785) (lf 2056371) (lf 126456051843126)) (node (lf 10920724715757726105608) (lf 6376104027) (lf 3547567) (lf 10920724715757726105608))) (node (node (lf 1433759) (lf 105015642742935) (lf 15504007331) (lf 3375461)) (node (lf 1253401) (lf 6912925767) (lf 130307833233612) (lf 14362001415)) (node (lf 87650737709102135901454371) (lf 14698586323) (lf 8255135803) (lf 14228676692)) (node (lf 3959808043) (lf 6241869909) (lf 3178785) (lf 3959808043))))) (node (node (node (node (lf 1106053) (lf 7315267627) (lf 794717) (lf 3408169)) (node (lf 10805715081) (lf 104465886920854) (lf 1603340847750594596) (lf 3539301)) (node (lf 10330428896601853558792) (lf 5436383241) (lf 69826438291503) (lf 15301927012)) (node (lf 8338730055520019054755) (lf 1744981) (lf 8657936477) (lf 15301640259))) (node (node (lf 13221568645) (lf 91277957943850287122169894) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 12013723795) (lf 69823216705583) (lf 1612349146651181126) (lf 3441009)) (node (lf 6107389979) (lf 1925315) (lf 13577380161132323242032) (lf 123155503644696)) (node (lf 1026913085091496068) (lf 972894631594852500) (lf 140204511707326) (lf 15435874383))) (node (node (lf 1677795333) (lf 16174686353) (lf 12987084341976316379168) (lf 3260747)) (node (lf 14295441557) (lf 1450145) (lf 131957033566376) (lf 3187075)) (node (lf 6375612447) (lf 14832738445) (lf 1085498367650955440) (lf 131952670539816)) (node (lf 100617059360931) (lf 972895731106496662) (lf 3227907) (lf 139652339056726))) (node (node (lf 13691363460) (lf 11946721428) (lf 1859683) (lf 3473751)) (node (lf 118207768879251) (lf 5704818693) (lf 893035) (lf 11275395112)) (node (lf 10625756950164884619280) (lf 132506252353681) (lf 3080320) (lf 647226)) (node (lf 128104447402149) (lf 104576584825608357357961242) (lf 3293455) (lf 128104447402149)))) (node (node (node (lf 1204359) (lf 7315169293) (lf 761933) (lf 3522861)) (node (lf 14027071633) (lf 3825655833) (lf 128108474425509) (lf 3457383)) (node (lf 119307280507029) (lf 180325276221448) (lf 140203907735787) (lf 16107233392)) (node (lf 6778298403) (lf 1531270608053633044) (lf 208915397443676) (lf 16107044931))) (node (node (lf 13221798021) (lf 16040452263) (lf 140202833862871) (lf 3547567)) (node (lf 1677893651) (lf 11732696719070832476190) (lf 131407277777063) (lf 3391859)) (node (lf 6241394715) (lf 5436448837) (lf 132507192107217) (lf 139648178307096)) (node (lf 30239724216359) (lf 52232641372183) (lf 8658083953) (lf 17046683727))) (node (node (lf 2751602697) (lf 3691405347) (lf 123710025179345) (lf 3178833)) (node (lf 30238247673875) (lf 581699) (lf 7181459499) (lf 3416479)) (node (lf 6375596055) (lf 778319) (lf 1007667) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 119311441764505) (lf 3326211) (lf 139653010145376))) (node (node (lf 647215) (lf 30239992635415) (lf 7181492323) (lf 3211615)) (node (lf 100615985488019) (lf 97926681115943859833552900) (lf 925805) (lf 1105978)) (node (lf 123705863905425) (lf 5839167571) (lf 25233981496) (lf 15033172026)) (node (lf 97318121808009) (lf 14832853147) (lf 3211543) (lf 97318121808009)))) (node (node (node (lf 1597603) (lf 1351139265060569100) (lf 123160135155916) (lf 3424567)) (node (lf 1543675923) (lf 11585104751532957909018) (lf 130307497435301) (lf 3211631)) (node (lf 119307280490633) (lf 12175328519692063703106) (lf 140203773485287) (lf 100065759117336)) (node (lf 6778298373) (lf 119311307530389) (lf 14093889002893577404510) (lf 14227767375))) (node (node (lf 319495) (lf 3288670225) (lf 140202699612319) (lf 3408201)) (node (lf 5704458261) (lf 17114325175) (lf 1071984270166769830) (lf 3252619)) (node (lf 6241394709) (lf 7315628109) (lf 132507191877809) (lf 13087604776)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 70927023743073) (lf 125358553464916))) (node (node (lf 92919001325701) (lf 1499315) (lf 123709890961569) (lf 3375445)) (node (lf 47832447000599) (lf 1630403) (lf 16846266603) (lf 3539325)) (node (lf 12819095703) (lf 1827023) (lf 1666398938913718322) (lf 117659958689846)) (node (lf 31339370061863) (lf 119311374647448) (lf 3482023) (lf 131956831289446))) (node (node (lf 1433745) (lf 11437233557518980268054) (lf 15772459235) (lf 3490145)) (node (lf 7895918115861830975622) (lf 954875284410613892) (lf 132507057873125) (lf 1695879)) (node (lf 1335331) (lf 5839151123) (lf 1007707) (lf 17046683706)) (node (lf 1044931881915957384) (lf 16846119067) (lf 3490073) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 7449468971) (lf 69825498701911) (lf 3359035)) (node (lf 82814444134824463330082835) (lf 1564735) (lf 1062975421309026468) (lf 3309935)) (node (lf 972865490711134344) (lf 1925325) (lf 9372026984762365821102) (lf 10201194520)) (node (lf 11342749829) (lf 119311307415701) (lf 140204578824383) (lf 15033172047))) (node (node (lf 1368199) (lf 16174686383) (lf 9371950412022486253726) (lf 3539273)) (node (lf 117108257235091) (lf 140200551833759) (lf 132506789404841) (lf 3449251)) (node (lf 1279072873855746060) (lf 15906513101) (lf 132506789224625) (lf 117659019165736)) (node (lf 127004935774371) (lf 122610110881943) (lf 8657969249) (lf 123159664394326))) (node (node (lf 756688309476966532) (lf 12282388627) (lf 1013431976714764448) (lf 3490133)) (node (lf 84023517438318590189256710) (lf 5704884293) (lf 16846250155) (lf 3441023)) (node (lf 1318945) (lf 7584096337) (lf 1859795) (lf 131953610063926)) (node (lf 10920724719606218145800) (lf 6241869907) (lf 3162383) (lf 10920724719606218145800))) (node (node (lf 927837191354318982) (lf 855784546461073558) (lf 15772442787) (lf 3391845)) (node (lf 31337759301641) (lf 963883583311200390) (lf 1957999) (lf 14362402902)) (node (lf 11208532131) (lf 14295916691) (lf 17114816747) (lf 14362001475)) (node (lf 3959775267) (lf 6241869909) (lf 3359011) (lf 3959775267))))) (node (node (node (node (lf 1204357) (lf 7315218469) (lf 6241820749) (lf 3457321)) (node (lf 11879456905) (lf 855784546461073558) (lf 1603336999258325028) (lf 3359079)) (node (lf 10330428900450345598984) (lf 180325276237892) (lf 110620845065368920025317422) (lf 15435874311)) (node (lf 1351717) (lf 46734814781461) (lf 1711438235333132380) (lf 15302418532))) (node (node (lf 10000375941) (lf 11879702695) (lf 123710025195735) (lf 3309887)) (node (lf 14161207443) (lf 69823216705567) (lf 1612349146651181094) (lf 3457393)) (node (lf 14631026843) (lf 1925339) (lf 13577380161132323012656) (lf 125354526933016)) (node (lf 1368103) (lf 990909030104334484) (lf 140204511576254) (lf 15436734566))) (node (node (lf 2751537157) (lf 1080961229026295952) (lf 123710025212121) (lf 3293515)) (node (lf 14295408773) (lf 12752126112) (lf 1925227) (lf 3219847)) (node (lf 2080595991) (lf 15906480269) (lf 1085497268139327664) (lf 139649252048936)) (node (lf 127005875298467) (lf 999917878962077846) (lf 3252619) (lf 125359358771296))) (node (node (lf 385041) (lf 1499191) (lf 6913040483) (lf 3490135)) (node (lf 100615985504407) (lf 6778560517) (lf 7584194661) (lf 12214255623)) (node (lf 10805829785) (lf 1008921229322190992) (lf 25233981496) (lf 1695802)) (node (lf 97318121824393) (lf 14967087323) (lf 3326223) (lf 97318121824393)))) (node (node (node (lf 1335431) (lf 1351106279309082636) (lf 123709890978005) (lf 3359023)) (node (lf 14027202705) (lf 3825541145) (lf 130307766132933) (lf 3506535)) (node (lf 88520954929289) (lf 647245) (lf 140203907735783) (lf 17046683655)) (node (lf 2751766533) (lf 1531274456545656852) (lf 208915800096860) (lf 16107724912))) (node (node (lf 1105927) (lf 16040583343) (lf 123710025162911) (lf 3178821)) (node (lf 46730922074131) (lf 11732696719070564040734) (lf 1071984270166999238) (lf 3424627)) (node (lf 6241345557) (lf 7315529805) (lf 132507192107185) (lf 100066832859176)) (node (lf 56628003282983) (lf 1540282755446358086) (lf 8658083937) (lf 17047347326))) (node (node (lf 2751668233) (lf 3691405331) (lf 123710025179297) (lf 3211601)) (node (lf 47830433718291) (lf 680003) (lf 109412288176133265261609002) (lf 3441021)) (node (lf 10805829783) (lf 909391) (lf 811091) (lf 12214460470)) (node (lf 8486322024707295297670) (lf 123709622509721) (lf 3350935) (lf 126459138850916))) (node (node (lf 9961593105864873607174) (lf 34638307581975) (lf 6913024035) (lf 3277151)) (node (lf 118209782145171) (lf 125908377247941) (lf 7315693645) (lf 1105987)) (node (lf 15100813465) (lf 6107603027) (lf 2056315) (lf 15301640250)) (node (lf 792726454291169416) (lf 14967070931) (lf 3277079) (lf 792726454291169416)))) (node (node (node (lf 873787397950718084) (lf 1433647) (lf 121510666338508) (lf 3473719)) (node (lf 5570207763) (lf 11585104751532957843482) (lf 1062977070778040516) (lf 3244399)) (node (lf 720660063086346376) (lf 1695949) (lf 140203773485231) (lf 10201022488)) (node (lf 11342749859) (lf 121510330785941) (lf 14093889002893577404478) (lf 14228774996))) (node (node (lf 581639) (lf 7583703081) (lf 140202699579551) (lf 3424585)) (node (lf 46730922074117) (lf 17114325167) (lf 1071983720075411622) (lf 3375481)) (node (lf 1279072873855795220) (lf 100344827939109294114897932) (lf 132507057856721) (lf 11274936360)) (node (lf 88858040197222780681601030) (lf 12617996332616565440534) (lf 1056881) (lf 126458065109076))) (node (node (lf 92919001391241) (lf 1466531) (lf 123709890896033) (lf 3391829)) (node (lf 47832446984211) (lf 1728707) (lf 15906726059) (lf 3359103)) (node (lf 14966579351) (lf 1958095) (lf 2056419) (lf 123157516910646)) (node (lf 10920724719606218145828) (lf 123159866687640) (lf 3514795) (lf 139653412798566))) (node (node (lf 1302663) (lf 11437260579666835849238) (lf 15369789603) (lf 3514795)) (node (lf 7896026205551489900678) (lf 1026932878448541828) (lf 132507057823949) (lf 14227767303)) (node (lf 2617548835) (lf 102157552558725185994768402) (lf 1007675) (lf 1597519)) (node (lf 1044931881915941000) (lf 9224371956933029675162) (lf 3522841) (lf 1044931881915941000)))) (node (node (node (lf 78582687194285503361908741) (lf 4228243495) (lf 69825364451415) (lf 3391803)) (node (lf 10134659219) (lf 34638576148527) (lf 1062977070777794724) (lf 3342703)) (node (lf 972865490711117960) (lf 1794255) (lf 9372022478413690945710) (lf 13892780056)) (node (lf 15369314469) (lf 121510330671253) (lf 140204578693311) (lf 15034081376))) (node (node (lf 1630343) (lf 11879653521) (lf 1843297) (lf 3162443)) (node (lf 14295408787) (lf 1144019320927797406) (lf 132506789388457) (lf 3473785)) (node (lf 1302559) (lf 14832738501) (lf 1085498367919587536) (lf 123156577386536)) (node (lf 100617059377319) (lf 122609976533143) (lf 3162371) (lf 125358687682646))) (node (node (lf 139277) (lf 1466533) (lf 1013431976714698912) (lf 3359063)) (node (lf 84023517546408279781031942) (lf 6778626117) (lf 1941613) (lf 10200743943)) (node (lf 2214846489) (lf 101553901350691461298487312) (lf 1859763) (lf 139650191573046)) (node (lf 10920724719606218129416) (lf 6241869851) (lf 3211535) (lf 10920724719606218129416))) (node (node (lf 1187857) (lf 104465887019174) (lf 8634112179769926238370) (lf 3424613)) (node (lf 18143619751945) (lf 1035941177349128326) (lf 62129856929895) (lf 15033171975)) (node (lf 12013838499) (lf 14698602707) (lf 17114816731) (lf 14362894422)) (node (lf 7181131819) (lf 761947) (lf 3391779) (lf 7181131819))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e1d8855304e5 0x1dbc3b482e30711 0x12f40e181f48fbb 0x15f42bf83288fbf) (w 0x1f8e36686b88fc3 0x1f9e2b387e58d96 0x15dc2c447e98b12 0x7dc0be81ce8fd7)) (q (w 0xc9c20b47ed83ea 0x171435a86428fdf 0x195a3f8c003062a 0x32c13947f38d9a) (w 0x1aa434047f58792 0xc2e385c48fef 0x170c36385de8b8f 0x4843fcc00300de))) (q (q (w 0x4f409b80610246 0x1c00881a48ff7 0x7dc04485468ffb 0x18423ffc4bf0486) (w 0x1b6434346118db2 0x129c400c67b0d0f 0x119c0c881b1090a 0x201630886b69007)) (q (w 0x1ffa403c36508bd 0x1b343654809833e 0x175e2eb865c9017 0x1fb2406c2310a8d) (w 0xae4120807d00ae 0x5a40b8807c8fdb 0x20462028442901f 0x204e0b3816b00f9)))) (q (q (q (w 0x173e03785cf0bcd 0x179e253855104e9 0x20560ae8041020d 0x205e1208167058d) (w 0x14bc0eb81870931 0xb1a40cc2310a66 0x1aac2aa48139026 0x1fb615a87ec8d57)) (q (w 0xe8a40dc40b0b15 0x207e05e881d86fa 0xf02410c6d90d91 0x6c4253482386f2) (w 0x198e35e8662904b 0x1af430a48278dba 0x20a634386b68c2b 0x1af435d482b894e))) (q (q (w 0x20be12a8280905b 0x1b5a418c6bd0db9 0x176c30d46d78db2 0x1a2e35e868a8c37) (w 0x1a8a419c6d70d41 0xde41e248359016 0x1b2c3668672906f 0x19d2221c4431073)) (q (w 0xe4c24d46758cee 0x55407a43938aba 0x105241dc27f0506 0xe9c1a184f9064e) (w 0x20fe3638640907b 0x210603783150bbe 0x126a421c2a30b31 0xcfc24b484588ee))))) (q (q (q (q (w 0x21261208544908f 0x5a425c16f0e7d 0x19fa426c7630dda 0xdf4054467f8d7a) (w 0x1be43cb807c909f 0x1dee3bd801690a3 0xe34429c7f30d71 0x213e05f884e90ab)) (q (w 0x19f242bc403071d 0x8e403e48598d9a 0x19f63f1867c90b7 0x182e36886a90c15) (w 0x7d22fcc5db0bf1 0x1f23f1c239037e 0x19dc369415182a2 0x6fc158828490bb))) (q (q (w 0x1a04354865a90bf 0x218615a85a48cb7 0x7ba431c467090d 0x96c14148658372) (w 0x1aa436848678376 0x854305858890d3 0x21ae2bb858a8c17 0x15c4436c4f10b11)) (q (w 0x21c635c856490df 0x175435f45d38ba6 0x21d6289807c90e7 0x125a43bc2bd0501) (w 0x6fc03e487988e6 0x7d40be81f690f7 0xadc15c807c90fb 0x220636b86c890ff)))) (q (q (q (w 0x992441c42d0b4d 0x190418a4885833e 0x222623b8498910f 0x162a445c24103ed) (w 0xa8c139488d8a9a 0x196635e8658911f 0x8ec2a248918d9e 0x15342cc48938a26)) (q (w 0x225e2bc8292912b 0x2061848081060d 0x162244cc36d0761 0x1b1c2e1489b8ae2) (w 0x227e2338484913b 0x17062e0863f0629 0x1f231fc5b10acd 0x1692450c245047a))) (q (q (w 0x30c1d248a38aae 0x13d423a8496914b 0x22a611d807c914f 0x1872455c6110d91) (w 0x39c03e48219042 0x142c23c84ae915b 0x5a40b88874915f 0x22c621885a890eb)) (q (w 0x143c2a288a10572 0x168c21682fc9167 0x22d628787e1095e 0x22de0d082f30935) (w 0x162245cc2ef0741 0x139c45dc5650fca 0x178c34d8624917b 0x5ac11f82c68c4b)))))) (q (q (q (q (q (w 0x197e36c865e917f 0x1622460c1b103b5 0x162a461c4850a92 0x9c2462c5991102) (w 0x3ac14148c78362 0x232e2dc856c9193 0x126c1a0802505e9 0x22dc0d081f30932)) (q (w 0x16342a48484919b 0x17d633b85f4919f 0x15b408188d18d82 0x15b4468810491a7) (w 0x172c32248d5809e 0x63c0ef45cb862a 0x235e0dd827e8c8b 0x126246cc10f03dd))) (q (q (w 0x13c08448db8976 0x237e075828091bb 0x2386243854f0719 0x120a471c0eb0789) (w 0x190c18a48e588ce 0x239e07782828c87 0xe2a474c4b90931 0x214e1b6856b10a6)) (q (w 0x15aa475c1c304fd 0x39405448ed900a 0x17562ea860691df 0xe82303c8730c0d) (w 0x15641e884630672 0x23c616d830890e7 0x1ba439c16f10e5 0x176c2fb45df8bbe)))) (q (q (q (w 0x17de27385888bb7 0x1112434c8690d01 0xbec25448f382c6 0x23de06a827291eb) (w 0x14a247cc1bb1075 0x23f62c488fb906a 0x163447fc8910715 0x240e2a9838a9203)) (q (w 0x241616d84df0939 0x1fe2472c2e311c9 0xa483c0d1019a 0x171635a85c5015a) (w 0x1fc2484c54b0715 0x1212485c46d08de 0x15442c6890d90d2 0x15841d2490f8a9a))) (q (q (w 0x78c132491184ca 0x1b442c6427d84fa 0x1a0634083f90d52 0x542489c4e70fd1) (w 0x54614182810456 0x162a324c6490629 0x245e2bb8915880a 0xe9c1d4837907ad)) (q (w 0x8408980589233 0x11ec2b14113810a 0x247628784ae9237 0x1a9248fc0cb0765) (w 0x412490c6bb0d7a 0x1ad4318492381aa 0x1b142df80028c63 0x1ad62dc85648b7f))))) (q (q (q (q (w 0x249623984750a3d 0x1f23b1c7630fc1 0x11cc48e49278dda 0x1f8428785a29253) (w 0xf0401d82d505fe 0xd441b084530786 0x24ae3f3858a8fc3 0x104a496c5710b56)) (q (w 0x159a209c4190636 0x13b43e844198b6e 0xdb41d9492f89e2 0x162c2a583889263) (w 0x1b3436786571267 0x195e35d86b90d7a 0x197632e885d0b1d 0x21761ab83510a89))) (q (q (w 0x2423f7c31d0fdd 0x1f9c2c7493580ae 0x24e632f86b6926f 0x24ee15d82bd00f9) (w 0x136c13f81c30a35 0x16a42d383570ab6 0x216e11f885a927b 0x150a458c87f1161)) (q (w 0x24fe22484311142 0xd4c45983611169 0x12c448e803d05aa 0x22d628784b908e6) (w 0x1e9c2d4829d118d 0xd5c1aa87510e72 0xacc158807c9283 0xa7427e85969287)))) (q (q (q (w 0x251e0658116928b 0x21ea4a4c0e3022d 0x21ee140827f01ce 0x126a2e9c5d30d95) (w 0xdb41c546cb804a 0x25360ff82929297 0x9d24a7c0e50785 0x144c2d449518196)) (q (w 0x112c0b8880f10fe 0x25562b8859892a7 0x255e28788a31239 0x178a1d6c3ad0951) (w 0x189403745e38d36 0x32c08c4625855a 0x256e2b8858a92b3 0x16924aec7e50b15))) (q (q (w 0x1cc15f495f8a2a 0x1b142fd496180ea 0x15022fdc06f0bba 0x107c42049638a1e) (w 0xd942a149658842 0xd0c2a14967848a 0x1f942c349698676 0x249e3b3892692d7)) (q (w 0x162a4b6c0eb078d 0x144c2a1496f91fe 0x16dc2d587d892e3 0x25d62ad827e92e7) (w 0x25de49e85a7037e 0x25e613f81bf101d 0x21dc4bdc55b0b4d 0x284094497d8862))))))) (q (q (q (q (q (q (w 0x25fe07882808253 0x47c1a2802700c9 0x1ada4c0c057126a 0x1b1c34a49838dae) (w 0x190618a85070c82 0x16a2355c6d90d55 0x261e22f89858a6a 0x6124c4c0ef0501)) (q (w 0x1b6430e498b88ee 0x188e31686228c3b 0x263635f87f70915 0x263e13a80cb0789) (w 0x1aee35d88310b2d 0xa418c05303dd 0x20fc33645c38b86 0x7e444b483f862a))) (q (q (w 0x264e06a82749323 0x2276001889d0bd9 0xec22f1c5e300dd 0xb1a4cac36d01aa) (w 0x24242c54997856a 0x266e23384a69333 0x172089c0390225 0xb5417f405d8072)) (q (w 0x147e1ab851e85ff 0x10e217ec2d505f9 0xd5421e443986aa 0x11fe16c847e887b) (w 0xbda28ec3570a39 0xd5421d42f785a6 0x73e01e81ce8877 0x146a0e5c03d0395)))) (q (q (q (w 0xf40e6451b86ae 0x3de01d80f6839b 0x3e2079c03b01e5 0xec07a40f98076) (w 0xd9e1a8836681eb 0x1621b4c35106d1 0xe402d40598072 0xbd616982f480b7)) (q (w 0x372492c3571249 0xcc06f40dd8066 0xd7e1a4835e81bf 0x1092176c2cb05d9) (w 0xd342114425869a 0x141e1a785068847 0x11c2284c34f0a11 0xb3c1bb447185a2))) (q (q (w 0x36e01980da86ef 0x223a0dbc035036d 0x1044439488f8496 0x25f615e897c90e7) (w 0x244a46ac28f11a9 0xb4448549138b6e 0x19061a786409217 0x23323f0c4490fc1)) (q (w 0xcc48348cd8016 0x24fe1aa893e920f 0xa2e6c5cd0005 0x174400f40038b92) (w 0x7e2ec801e8b93 0x1ba2e8c5e100dd 0x179403745d98bba 0x17762f4809c80df))))) (q (q (q (q (w 0x5ea04ec5eb0139 0x17f40bd45e18bfe 0x896307822482f7 0xcda18ac6470629) (w 0x194c1bb43378c96 0xf9633583e486ef 0x133a238c67908e1 0x1ab42aa44cf8d26)) (q (w 0x17a635785548bcb 0x15522f5c6b30aa9 0x1b642ee45558d62 0x5ee36c817a8bbb) (w 0xf92112c6d90449 0x1aa431c43e58db2 0x17fe354868c8bfb 0xcda307c6a90d4d))) (q (q (w 0x19dc31d43378d52 0x18ee33b86668c73 0x172230fc6cd0c3d 0x1b342f045c98d9a) (w 0x179636685e48bc3 0x17a231bc6bd0c6d 0x18b430645e98d7a 0x182631686088c1b)) (q (w 0x27200fc62d003d 0x1b142ec409d8c5a 0x170e36385c28bb3 0x1a62316c6c7110d) (w 0x1a6c00146478d36 0x1be338806e8007 0x17c218ac6710629 0x18ac30145f18c56)))) (q (q (q (w 0x18a631586288c07 0x5a2e6c62b0b99 0xb4c00b42d985b2 0xc6618c801685a7) (w 0x5a16bc2d7002d 0xb2400b4325864a 0xb5616a80168593 0x5a191c323002d)) (q (w 0x1cd400b462b8eee 0x194e3c980168c97 0x5a333c787002d 0x1dfc00b466b8f16) (w 0x19de3a680168ce3 0x5a33cc71b002d 0x1e3c00b468d8f06 0x4e0098328802f))) (q (q (w 0xca2005c00b0651 0x1bc41944015802a 0xbfe1a982fe8653 0xb2217ec35305f9) (w 0xfc16a42c98dde 0x18ae379862a85ab 0x192a194c6f50651 0x1c44329464b8dca)) (q (w 0x199e38286668ca7 0x19c2335c7090cd5 0x1be43bd46718dfa 0x19de37486768d27) (w 0x1a3233cc6e10cf1 0x1c3400b468d8e02 0x1a662db88bc802f 0xe9a34dc2b70fd9)))))) (q (q (q (q (q (w 0x4c34946a785a6 0x1ab62ac83a48d53 0x1abe1a18341074d 0x158a358c0bd11dd) (w 0xd942a346b388ea 0x1b161b284628d7b 0x12ba363c5590745 0x6b413846cd8a2a)) (q (w 0x6440ef46d98496 0x1bd603982468de3 0x126c24c834105e9 0x6a40c481da8e37) (w 0x6b411981dc8e6b 0x8dc294474d920e 0x1dee172838e8eef 0x1fe23bfc1a9120d))) (q (q (w 0xa7c36c478383f6 0x1b663378422853f 0x17223bfc1ad0efd 0x1841728047031e) (w 0x5435445c98172 0x54009884c8d53 0x1e2e1b8838a8f0f 0x1e3e11a805f0429)) (q (w 0x17761b880cd0bb9 0x1e4e0fe846f02f5 0x4240818049120d 0x13c0ef47ed8512) (w 0x1e1e0058786910f 0x23820c0c1810ac5 0x14042cb48bd85c6 0x2676114851a91df)))) (q (q (q (w 0x209e2ca8827075d 0x3224cfc57911dd 0x268e00889a18012 0x158a4d2c22b0399) (w 0x4c33b49a7814e 0x26a63a880150016 0x4124d5c09f01e9 0xa0c4d6c0ab0196)) (q (w 0x7740c381a704ca 0x12124d7c25503be 0x176c4d749b18322 0x1a1424349af8c12) (w 0x121c42c86349367 0x173432846358612 0xc408249b586be 0x12dc3d340318066))) (q (q (w 0x69c0658286936f 0x26ee20d83b09373 0x1662354c00b0d51 0x4c32549bd854e) (w 0x26fe39c800b002a 0x270616782d10d55 0x270e1a7834d0b29 0x5160a181450b31)) (q (w 0x26f62bc814d1379 0xdb41b8889d01bd 0xdbc1ed838a913b 0x5144de8102938b) (w 0x19b421149c78af2 0x272e11881d69393 0x273616782cb0719 0x4941fe89c507c9))))) (q (q (q (q (w 0xcc41c643e586de 0x8dc0ee49c58716 0x27164e2862c939f 0xe3a4e8c04f03b9) (w 0xb642b149d38666 0x92c3a549d585ae 0x13c0ed49c19382 0x27660c5848493af)) (q (w 0xaa615582a90bbd 0xaae1d880cb0501 0x5a4edc1a7094d 0x1eac00a800b0026) (w 0x1240b0810893bb 0x278611a81de93bf 0x1aa24f1c2db0939 0x106c2cc46a98f2e))) (q (q (w 0x279e12985c693cb 0x9544f4c2b50501 0x9fa4f6c0cb13d7 0x9ca4f7c255056a) (w 0x1b5c4e349f18542 0x27ce36185db0d6e 0x9ca4fac4770939 0x75a4fbc2710efe)) (q (w 0x19124fcc1890352 0x9444f346458086 0x27ee1bf856293cf 0x1e843c287031081) (w 0xc44e6884093fb 0x273623589d88063 0x51e0a581470535 0x110214dc2590ced)))) (q (q (q (w 0x16224ecc349069a 0x1ae440589ff89da 0x280e2bb8a018ada 0x27cc2e74a05851e) (w 0x1b0c2ed828f13be 0x1bfc3c0884093e7 0x1c3c3c88840940f 0x282e1b783889413)) (q (w 0x15b435c880b0fd5 0x283e1518596941b 0x284612881fd0531 0x284e35c880b1035) (w 0x231a50ac5770ada 0x10044964a178496 0xbac0c988e09433 0x284a0c9c8590fe6))) (q (q (w 0x1c84470c5650aee 0x11ec0e384b09427 0x190c23585c69437 0x11cc25287a4943b) (w 0x287e1a7834b08ca 0x2886286857d0b45 0x27c2511c54f0951 0x120a4f8c24b01a2)) (q (w 0x86c3204a2588d2 0x5060a08104944f 0x75a40dc5771035 0x206a514c2210436) (w 0xa3c50a4a2b9016 0x28b61478a0c942b 0x108c28386470cdd 0x1bdc1ff88408c8f)))))))) (q (q (q (q (q (q (q (w 0xa7c4f887950ef2 0x171c0c4820e945f 0xa6432281230262 0x265a107c1fb0466) (w 0x173c3dd813f1142 0x1be43cb86f713e6 0x1b0c2ed89df0f2a 0x19144f346f9851e)) (q (w 0x1d4c37c8233041e 0x139451786490c86 0x162c19a89df07fe 0x1e543bc86f70aee) (w 0x183435b861d0c22 0x202c36185db0c12 0xa3c3dc856d0d72 0x28442e6420f945a))) (q (q (w 0xffc09784e50c92 0x162c19a80b3015a 0x1bdc2bb8a2d041e 0x1adc30e87950ef2) (w 0xa3c2b686b91016 0x1592107ca15140a 0x83c50946f9905a 0x279e23489b0841f)) (q (w 0x1fcc05a840b1331 0x1da42b686b91016 0x83e1078717051e 0x16a24f9c79d140d) (w 0xe22502c41b053a 0xe3a503c6cf0cb2 0x162a508c6cf0cb2 0x9642b14a139016)))) (q (q (q (w 0x1e1a516c383142b 0x4da517c4f709ea 0x99209bc12102be 0x18ec30c4a3184aa) (w 0x120c2a783889467 0x28de11681ca946b 0x241a51cc4f11361 0x9d40ee818f046a)) (q (w 0x13c0d888c10e6a 0x102c508881a9477 0x10742ca4a3d816a 0x1fdc3688588947f) (w 0x290651c84f10fef 0x14fc23284fd0949 0xc2c16d8359092e 0x1492521c2fb0612))) (q (q (w 0x291644d8835906a 0x148a28bc5170b49 0x28ea419c5951066 0x10b44114a3b8512) (w 0x10b44078460948f 0x93c2e14a498a26 0x7f40a3424d849a 0xdcc1ba87f0828f)) (q (w 0x293612a82829497 0x22b2271c4e313cd 0x250c13f82810392 0x279e2a68596915b) (w 0x10e02180b30211 0x1ab6356833f0d8d 0xbda052c0a501f1 0xe84527c3a30056))))) (q (q (q (q (w 0x294e2ff861694a3 0xb1a52ac25504fd 0x90c454497992f2 0x23dc51989949153) (w 0x102c47f881a932b 0x17bc06e48ff816a 0x9d413880030296 0x28ce2f486ce8007)) (q (w 0xb4a52bc5770e91 0x106c1e14a5985e6 0x11cc2594a5b8196 0x96412b8a5894bb) (w 0x1a3a52cc2651222 0x95c47c4a5f8c76 0x29861bc856291f3 0x298e05f80c71099))) (q (q (w 0x196e241865b0711 0xe2c1d787f30cc1 0x152c51f4a6586da 0x1a2c31d86dd075e) (w 0x149251fc4a50d1e 0xbec2524a6789d2 0x29ae01682f494d3 0x151c29f82290a3d)) (q (w 0x119c34384a48453 0x153c2444a6d8cf6 0x29be23c85628913 0xf1a538c54f0949) (w 0x10418543c78196 0x29d61bc83a094e7 0x1a1c3194a7787f2 0x29ee18384a514f3)))) (q (q (q (w 0x125a53ec36d075d 0x3141d14a7f85b6 0x29ac24b4a8186f2 0x143c45184b694d7) (w 0x2a0e4bd82809147 0x1592542c2db0905 0x2a1e2a4896b92d6 0x204247ec4e711f9)) (q (w 0x2a2633a881182c6 0x2a2e012802d03e5 0x2a36010802903e5 0xe9a221c4430b15) (w 0x13f44ed4a8f85b6 0x23ee47d858e93b7 0x2a0e0a781531505 0x16a42ad815710ed))) (q (q (w 0xad4450853310c2 0x2a4e20887629523 0x240247dc23711f5 0x2a561b680b50816) (w 0x73a54bc5750b15 0x170a54cc47308ee 0x24c254dc0af016e 0x1fc254ec0d505f6)) (q (w 0xeca0c5c4e10316 0x154c1db44e18aa6 0x12a21dbc0d511ee 0x186c2ff82750aa2) (w 0x12a254fc6690cca 0x154c2a7827514a6 0x35417d8a9f0766 0x2a7e0b1810694a7)))))) (q (q (q (q (q (w 0x1fe2547c3f9151d 0x203a0d6c1ad0352 0x19b421247f9856e 0x2a8e17d83b49543) (w 0x1dba552c40b1295 0x5741634aa789e2 0x13b43b94aa9853a 0x2ab618284829557)) (q (w 0x2abe2b984e50b11 0x16b427685011489 0xad412a8978948b 0x1ae42b5828d0e92) (w 0x1dbc3b888e510b2 0x1bb425f8241097a 0x57408449798ece 0xad405a8a91058e))) (q (q (w 0x16a2558c7670dda 0x163243ac2c710ea 0x203c2a6880707f2 0xa7415b887f118e) (w 0x774216823110ea 0x1d2454e81b10ed6 0x176c304880b1562 0x1b0c35c86110cbe)) (q (w 0x1bb43b8856b0d6e 0x1cc4147804f0ece 0x1dcc2d5877512f2 0x2a762dc876d0b6e) (w 0x1fcc42c80b51179 0xa3c2b586b90322 0x1cc454e88b50ede 0x1dcc2d5877512f2)))) (q (q (q (w 0x22d62dc876d0b6e 0xe2445ec54b0b19 0x231a4bcc80b0fe6 0x12fc3b887310516) (w 0xb8c2a6876f0972 0x25e640589790b1a 0x175c36788bd0fb9 0x1dc447286830cfe)) (q (w 0xe1425f84bd0ede 0x1ae430889788baf 0x1cc4145856b0d6e 0xa743a4840b0bae) (w 0x16ac3ba82c7132e 0x1dcc45a871702de 0x175e2dc876d0b6e 0x91445085331161))) (q (q (w 0x1d9c37685d70fbb 0x16dc3b985b90eda 0xf522ebc5ab0eea 0x9ca409c8131106) (w 0x1ae430887f31206 0xf242b580cb0d6e 0x1c5c1ea80b5051a 0x20a425548b1870a)) (q (w 0x22f617d856b116b 0x1cc43b5828b0362 0x1d24458869b079e 0xfa4409829d056a) (w 0xfe41a187630f0e 0x144c407845f08c2 0x1dc417f84fd0a1a 0x1bb445985450a8e))))) (q (q (q (q (w 0x1dcc2dc876d0ece 0xe142d587750b6e 0xd9443f88749027 0x1db43b386ed1026) (w 0x1dd42db87730b72 0x1692409c5d70b56 0x1f43b188b18a26 0x1bb41b2836110fe)) (q (w 0x1adc2b549038ece 0x168440782c692f3 0x1bb448185450a26 0x1db440984310ece) (w 0x1dd42db87730b72 0x16322ebc5d70b56 0x1a1c40584a50a92 0x25f2409c6b70d72))) (q (q (w 0x15ac145874901ce 0xeac17d83d51026 0xfe423084fd070a 0x904398850f0ee2) (w 0x21fc2d4853508be 0x22840b48431048a 0x1dd42eb87670dda 0x1db42db87730b56)) (q (w 0x176c08249038b72 0x13c05a80cb0daa 0x1c5c1e4858d051e 0x220c1e785590ade) (w 0xfe417f89030ed6 0x143c29a845f08c2 0x1cc40b484310b52 0x91412088a110fe)))) (q (q (q (w 0x1db43b386ed0bae 0x1dd42db87730b72 0xbfc41145d78b56 0x15aa481c42d0796) (w 0x2a7644f897d8cfa 0x2164558c4671471 0x117a55ac6b91567 0x10a420785a90ff2)) (q (w 0x28be3b38a2e8ff3 0x28bc29f87dd0a85 0x1fe63b386ed0ff2 0xd8443f87630b49) (w 0x2ad43b787f906ca 0x16dc3b985ab0eea 0x1bb43b385b90eda 0xad44bd8286945f))) (q (q (w 0xecc3a4841b0196 0x153c0d381b1075e 0x28bc27e84a50956 0x1284481876b05f6) (w 0x16e43b685ab0eea 0x1adc343865f0dda 0x14b453f8306850f 0x106c25f845f06b2)) (q (w 0x119c1fc83af0ede 0x204c40784650a9e 0xbec27e8513094a 0x1dd425089030ed6) (w 0x1db42db87730b56 0x197c37687670b72 0x1b0431c86b70d0e 0x175c3b482870e62))))))) (q (q (q (q (q (q (w 0x1c5c2a688f69027 0x11841fc83d10b1a 0x1d244078365100e 0xa7415a82b710fe) (w 0x1db43b386ed0b52 0x1dd42db87730b72 0x25ee2eb87690b56 0x9bc1db80c50e2d)) (q (w 0x170c30081b7074e 0x227c16d82e702ee 0x1d843fc876f0906 0x1ae442c86110dd6) (w 0x8841ba836b076a 0xebc2a784a50952 0x1adc34382fb0cbe 0x1284481876b0ad6))) (q (q (w 0xb6c1d041778dda 0x5dc1ac844d060e 0xdac2a5858d07f2 0x204c4bd841b075e) (w 0x197c4058639050e 0x1adc35c86c10c22 0x240c3b582fb0ad6 0x1dd42eb87690942)) (q (w 0x1db42db87730b56 0x47a0bbc6ed0b72 0x1c5c1e88057018a 0x203c145828d0e62) (w 0xad415b887f0e92 0x2952137c7670dda 0x13043a48287837e 0x1c5c3fc8545051a)))) (q (q (q (w 0xb1c0b7880f08a2 0x1d9c37684311142 0xede13785a904de 0x118414783d10e2d) (w 0x228429a87310862 0x144c40782c70482 0x12840bb826f076e 0x16e43b687670dda)) (q (w 0x16ac3ba85b70ee6 0x76a0bbc5d70ed2 0x6440d3856b0c0e 0x1cc4451828f009e) (w 0x1fe425e876f05fa 0x21cc1b087171166 0x16a42d2842d0ec6 0xede28787670dda))) (q (q (w 0x154417381ad04e1 0x121424580d701b2 0x184432f88590fb6 0x1dac2b586b70d72) (w 0x1d843b2841b085a 0x2a4c2d148138dd6 0x1cc40c88813100e 0x22cc3fc84bd0ede)) (q (w 0x1d24407807f06ca 0xad415b887f04de 0x1dc428783b7053a 0x1bb42eb876902ee) (w 0x1dcc2dc876d0ece 0x5de2d587750b6e 0x1d9c208840f0f0d 0x6c42a884a684df))))) (q (q (q (q (w 0x12fc55343b7918e 0x1fe614585d78e62 0x184434383b70bad 0x1dc43fc856b0d6e) (w 0x1af42a184fd0a1e 0x21fc3a488a106ca 0x1bb414e82b50572 0x25c22ebc4df0ece)) (q (w 0x1fe643a880f08a2 0x6c445a4813858e 0x1d8c2d348738ad6 0x204a43ac76706c2) (w 0x175c26f86ed0ece 0x2ac02089469147 0xbec52183d50766 0x22ce1d5836d10a6))) (q (q (w 0x220c2ab88470ec5 0x1a1c31c88b30ed6 0x15ac35b86c10cbe 0x11843b8826f0ed2) (w 0x1dbc286850f08be 0x10c427885a910ea 0x228c45087dd02d2 0x161426f87670dda)) (q (w 0x16ac3ba81770bae 0x16e43b685b70ee6 0x1616073882e84df 0xa3c14587170e92) (w 0x204c12088a10e62 0x5dc26f85d704de 0x16ac3b687730eea 0x1d9c37685b90b6e)))) (q (q (q (w 0x168c0ac85a482ef 0x10b42d1426f8a1e 0x1bb625c89288baf 0x45a00dc01b05d9) (w 0x11e4258476381c2 0x9040f848478a16 0x47c0a7811a90eb 0x228e073811c9107)) (q (w 0x22ce28c82b70b49 0x15aa481c67d0909 0x24a60eb86078c0e 0x20da4a3c3ff152d) (w 0xa124b8c0eb079a 0x250c03e897b81ce 0x2872517c23f0472 0x69c0f74a1d88d2))) (q (q (w 0x29fe481856a9487 0x153c2414a938aa2 0x2841fb4a97871a 0x15fc4fd40a18706) (w 0x15242a788268707 0xfde17d841d147e 0x6840cc82d50965 0x974473482788e6)) (q (w 0x27ee2b8891491cf 0x7ca221c4050885 0xb5251fc1f1010e 0x106c4624ab584b6) (w 0x464010811c918b 0x2ae602d811c956f 0x2aee12d81c70505 0x2af6214857f0b4d)))))) (q (q (q (q (q (w 0x21ba55fc0ed0501 0x54c2d34ac19016 0x54e03e887f058e 0x2b0e1ab83550b45) (w 0x9744a18abf00f9 0x2b16273889e957f 0x2402458c2b71161 0xdb405a840b09e2)) (q (w 0xe8405f82d2958f 0x102c4b74ac98746 0x102c32e838a9597 0x674329465d816a) (w 0x6840fb4acd832e 0x2b460e18282959f 0xe9a511ca230765 0x235a569c37d013e))) (q (q (w 0x13642b148d784b6 0x7c401181f495ab 0x139c3fb8ac495af 0x12a452f83b2958b) (w 0x9fa52fc5490a96 0x163a56cc1bf0576 0x58c20284451072 0xec01e8282888b)) (q (w 0xe8c19f82f69073 0x202c4994adb874a 0x67416b49338fe6 0x15841324add832e) (w 0x10e256fc37d15ba 0x2b862d285a302b2 0x143c17e83bb0b45 0x19fc51a4ae3923a)))) (q (q (q (w 0x28d62c686cf0cb2 0x2b961ae85bb0889 0x133a07ec0fd0769 0x18ec2aa44cf83fe) (w 0x1a22573c3b30aab 0x7f40c684a90bc2 0x178612584670366 0x196e2a4854b0cb5)) (q (w 0xb1a51ac2e31469 0x55413f4ae98b42 0xb9c3f84aeb8506 0x9ac25442df85be) (w 0x2bbe23388f495db 0x1b6a47cc01111f1 0x6f42584ac19582 0x22044cf4af188f6))) (q (q (w 0x267e26884f89103 0xfde28085b507ed 0x14e11f805303ed 0x7ca2dac5610781) (w 0x1f2579ca3f00b2 0x1f8a57ac94312fe 0xbf257bc07500b2 0x20e441d42fd807e)) (q (w 0x2bdc01181f09077 0x2bde3f181bf0472 0x297257cc4df0a45 0xb8c1c64a5d8976) (w 0x20c611f8830871b 0xeca52ec1c314b9 0x29c632f868714e2 0x1ebc00a80130ca5))))) (q (q (q (q (w 0x103c208801495f7 0x15c07c811c95fb 0x6c45294aff80e6 0x13b45724b018512) (w 0x21a6434858c95cb 0x3e2581c0c704c9 0x6741324b059106 0x89c0e74b078182)) (q (w 0x27c08e4b0983ee 0x2c361f3843c9617 0x17ae47b861b0bd5 0x2bee3d7800b15f5) (w 0x1e1a17fc03f05fd 0x11e436647878ece 0x1ac61c086b08d9b 0x267a474c47311d1))) (q (q (w 0x93c2ee499f8a5e 0x1e4e12887928bbb 0x2a0a0a3c251028d 0x3c47c4a83857a) (w 0x209e25d882691f3 0x28220a8c83902a1 0xcc44e4a098f5a 0x292e1678a4a913b)) (q (w 0xf9255fc00d157d 0xd344b243e58af6 0x6b601a81ac8af7 0x54a16fc2cb05bd) (w 0xa244fb41539586 0x15f42bf878692cb 0x177605785dc93ef 0x292244ec2cf1139)))) (q (q (q (w 0x15c08b4a4986ae 0x225644a88c6961f 0x25f6233897d1361 0x11ec43088b30395) (w 0x2c4625a84af0aae 0x275419283230b01 0x102c1b6896e9627 0x178c2f780de962b)) (q (w 0x253e1c0894e8bdf 0xbd258bc4f50931 0x2c6e24e8b19867e 0x169a51ac4f11469) (w 0x1bc34e4b1d8aae 0x2c7e02481068d3b 0x2c862cc82230b29 0x16a214dc2570535))) (q (q (w 0x1ae42b44b238a1a 0x13c40c8860a964b 0x2a5e1718a968c17 0x2c9e27a850d0a85) (w 0x21ba594c40112d5 0xbfc1e44b2b8fca 0x151419e8540965b 0x2cc62ad88b0965f)) (q (w 0x1e2a599c82d0831 0x2dc0c940af815e 0x1e2e15182708327 0x9c259ac4e70915) (w 0x86c0ec4b378aa2 0x20142b341d98442 0x92c2d5878b1673 0x93c06682749677))))))))) (q (q (q (q (q (q (q (q (w 0x2cfe2e9889a967b 0x217625f824110b9 0x2d0625f819f10e9 0xc8418b885d09f5) (w 0x9d242ec7390f56 0xad42d44b43812a 0xd5c2d587af168b 0x15dc3c34b4786aa)) (q (w 0x2d2618f8321062e 0x2cfa5a5c7e50ad5 0x23b44a04b4d8b56 0xad43a8828b0496) (w 0x1ebc37685a90ece 0xd4c1aa8357169a 0x217426f87ab03a2 0xc8418b84fa90bb))) (q (q (w 0xd5c5a2485d90ba 0x92c3b34b4f86aa 0x15aa4a0c7511282 0x284a4c6c2e3131a) (w 0x159422f86b907f2 0x284e1a8835502de 0x159435c880b13f5 0x2d1c3d78a130f3e)) (q (w 0xa3c38f8b49169e 0x256a509c28b0ea2 0x159435c8b479016 0x2d4e202892c96a3) (w 0x284c5a787af0f3e 0x16cc5a787ae96ab 0x1ebc1fc892c96af 0x2d540b78b4f08be)))) (q (q (q (w 0x2d56509835106aa 0x24b41fc82c508bd 0x2d3c3d7835106aa 0x21741ab85431426) (w 0x2a7a5acc7ab06a2 0x13c46586c30bb6 0xd541bc83c90196 0x10044954a9f86a6)) (q (w 0x2a7c3cb8b490b72 0x2d5438f8b590f3e 0x2a2436047979426 0x1ebc20e8b570ad6) (w 0x1e7c3cb879b169e 0x284c5aa871f16b2 0x1e2e125878a8e3f 0xc8418b8b3b0f0d))) (q (q (w 0x23b44a0431f863e 0x1e9c0d8831f0f5e 0xc863a881d10972 0x1e1e2d587e71135) (w 0x1e8c2788ac30f5e 0x6c44db43218642 0x155c1a98357034e 0x92c476827086a7)) (q (w 0x1ebc2d489f7053a 0xd5c1908353063e 0x1c7c3a88355062e 0x159218bc7ab1426) (w 0x9042a1431f9656 0xd441ab83170e72 0x9da18bc85d0f56 0x61c49443218362))))) (q (q (q (q (w 0x1eac18b853e86a7 0xc5e1ab835110ba 0xed21a8c5590791 0xdf416b43558196) (w 0x1c7e0d6827486af 0x15dc39cc4ed1175 0xc5c2db87670ea3 0x13ac206858e862f)) (q (w 0x1ae4405891689d7 0x15dc4ff47678ad6 0x1e6e17d83ae8f2f 0x2d423cfc5b70ac9) (w 0x16dc47047a38816 0x1eae06582848f4f 0x158a3d7c28d11ed 0x23c0fa47e787e2))) (q (q (w 0x2334579485d8112 0xe8a413c473104e 0x209a4a0c3a10056 0xc5c03e48278976) (w 0x1a6e18b869a80fb 0x2282407c317101d 0xc5c0a848a1862e 0x21ee18b887a82a3)) (q (w 0x21fa4a9c31712a5 0xc5c49d487f862e 0x250e18b89429277 0x4a00ac3170029) (w 0xc5c0054013862e 0x22a618b88a88017 0x1f72456c3171159 0xc5c54847dd862e)))) (q (q (q (w 0x1fe618b87f8936f 0x2bd2409c3171025 0xc5c55f4a13862e 0x28be18b8a2e9513) (w 0x216a548c31715f9 0x13740c24317862e 0x2a7e2bf89be90b7 0x151a55fc50f0961)) (q (w 0x72a561c23106b2 0xa7414241cb82fa 0x52c0834af5834e 0x1f1c47287c895fb) (w 0x2d26289807c9657 0x2d3e01d803f0789 0x20ea4e5c1a71395 0x11dc2b1483b838e))) (q (q (w 0x2d5e28a886096ab 0x4c00a800b0cd5 0x2d6e287886096b3 0xca4009801505a5) (w 0x1a32194c2f305de 0x2d76009800b002a 0x2d5a5afc013002d 0x97455a4b578afa)) (q (w 0x2d86194849a956b 0x2ad25b1c57d0d65 0x157c0e184b315ae 0x145423c84b696cb) (w 0x12f428784b488f3 0x2da617e84b696cf 0x70c15a89750b4d 0x281e503895a96d7)))))) (q (q (q (q (q (w 0x16225b6c4c9144d 0x14408f4835906a 0x13f420d85a896df 0x1acc1944b71853a) (w 0x20e449d887a8d67 0x14fc047854096e7 0x2dde28c8b6896eb 0x2c00980150ccd)) (q (w 0x2dee009867896f3 0x2df62bf84330b45 0xe945bfc02515b5 0x2e0e1ac830c9703) (w 0x2e160b5816700f9 0x257a5c3c43700f9 0x70c517495f8afa 0x21de0738876945f))) (q (q (w 0x52452c2f31149 0x2dea5c4c57d0afe 0x2ad25bdc00b002a 0x3ac1e68971156e) (w 0x2e1e5c385a69717 0x2b6a41dc0111075 0x16525c6c265033a 0x16a590cb210c82)) (q (w 0x24c437d4b8f8046 0x293201bc033006e 0x66c34649a5934a 0x27941e44a4d8346) (w 0x1b725c8c36b0a96 0xb5c3534b938df2 0x2e560d382848d4f 0x153c2cc8af50951)))) (q (q (q (w 0x197c34383af0a96 0x2e5e060826495eb 0x19c25ccc6750d81 0x1a4a5cdc197033a) (w 0x2bd25cec197033a 0x6743464af58dae 0x1a542844b9f832e 0x2e8e2e9858a9743)) (q (w 0x2ad62b08ab511c5 0x46c08c808502a1 0x7e40c2415181d6 0x197c1aa8af4974b) (w 0xd5617d85650d6e 0x2bd605d80e30235 0x65c56e82d30749 0x46c1328b070076))) (q (q (w 0x17f435f4add818a 0x2b6a5d3c3090bfb 0x9940cb819f06ae 0xd5e02a8039018a) (w 0x9541ab8af515b9 0x2b6c01683a486af 0x218e171886295bb 0x192a57ac1a30ced)) (q (w 0x2252325c1a30336 0x12d244ac6110dae 0x6b25d4c4fd034e 0x2eae138827301ae) (w 0x22541908b370759 0xeb634386110362 0x12cc257817d146d 0x2bd60cd8af4946f))))) (q (q (q (q (w 0x2eb6019803504ed 0x2ebe0cd81a30cd5 0x266a5d8c1b10f15 0xbe41e3499b8362) (w 0xf1e0d884ab0bce 0x3725d9c0c1002d 0x16625dac36d06e2 0x67433b4a5b94b6)) (q (w 0x12241c44bb7832e 0x29d2244c67f0cb2 0x67c5c64a4f949e 0x17341bb4b8d84ca) (w 0x96405d826486ef 0x2b9c3448aec9773 0x179617d84670bca 0x6b2573c55f04c9))) (q (q (w 0x18e41854aed809a 0x2ec06086529777 0x2efe10f84a6977b 0x2f060cb819d0cf1) (w 0x2f0e3fd805f0279 0x2f160ce8197002d 0x2222019c0330bdd 0x15ec3de45ef8336)) (q (w 0x2f1e23389b09113 0x1592325c19f0c95 0xd5417d8593116a 0x2f261b6879a916b) (w 0x2f2e16682d10949 0x2f360cd81a3002d 0x2cd2477cb9311dd 0x1fde17184e70fee)))) (q (q (q (w 0x2a2a59ac057023d 0x2a345794a8b9612 0x11400f89b2951b 0x150200fc061032a) (w 0x134c23f49b38462 0x26e64dc81069613 0x9ca5e7c33b082d 0x3c403e424d849a)) (q (w 0x15c0f74bd18076 0xa6e12a829a97a7 0x20ea587c16b161d 0x16bc4fd483b84b6) (w 0x27ee1688a1c8b5f 0x2ca2477c5b111dd 0xb9c00f4a1d8b72 0xf1e14583c6803f))) (q (q (w 0x7a1d6c28b0759 0x279c47b401f8166 0x27024f3c6110dae 0x120a594c7610af2) (w 0x68c13244ef89de 0x2fc33c4bd58182 0x30c5b74bd7818e 0x2bb60238aec8187)) (q (w 0xb4a06dc12301b5 0x11d458b402d805a 0x279c5d48276962f 0xeba13bc0d50c22) (w 0x5a4f3c3db06e6 0x2b225b7c0c7017e 0x138447b49419282 0x15e452d888e89c3))))))) (q (q (q (q (q (q (w 0x138247bc6d70c22 0x138606a86110cbe 0x129252dc08906d1 0x2fc3464ba988da) (w 0x13dc24b4bd9818e 0x1764326835e97b7 0x13cc27286488bb3 0xcd41ed8b6c97bb)) (q (w 0x2f725b6c89b12b6 0x11ec4a04bdf8b9a 0x6cc4834be18aba 0x2f8e1388273036a) (w 0x2c825f2c25511bd 0x27264e1862d1392 0x2f9e00680050cf1 0x1262505c3fb1415))) (q (q (w 0x62c2414a6b94d6 0x62e50589fb090e 0x121e12881fd112d 0x2f724e1c5711385) (w 0x1bec4204be98b9e 0x10c45a44beb8efa 0x1e625a4c5a70b4a 0x2cb25f6c34b14fa)) (q (w 0x1fa25f7c42d0ab2 0x2d7a5f8c74109e2 0x15f42bf800b1712 0x2fae3cc8bea96bf) (w 0x1e4a5f6c34d17d9 0xe2a3c9c1890356 0x11fc2b14bf386de 0x15ac33e8a9688ff)))) (q (q (q (w 0x19b454d89c497eb 0x5242668179084a 0x11dc4f1417987c2 0x7dc0448544899b) (w 0x90e121819f097e 0xa4c14a803702f1 0xb4430f87f30c76 0x17ac3098619069a)) (q (w 0x3541258273132a 0xde2bb836d0756 0xda20bcc4350b4d 0x7ec112433d867a) (w 0x17ae49d8b48844b 0x2fbc2d4851317a1 0x2a9230cc42d1276 0x20a42b5466d816a))) (q (q (w 0x15ac40287ae9053 0x26561e58a469277 0x27160ff81fd05bd 0x201a4f1c1fb0525) (w 0x2cc2e24a478b42 0x6660cc81f08b8b 0x2f6a54dc1c316cd 0x106c1da4b498652)) (q (w 0x9744c44b678196 0x2f4631b830a9313 0xec25edc4f70a8d 0x2fde2a58575084a) (w 0x2f741b983db0761 0x19bc5fb858b0b12 0xed22f1c5e30b9e 0x178e2f1834b069a))))) (q (q (q (q (w 0x142204bc0970d55 0x2bba34ec34f0d3a 0x50c57e4bf79052 0x5f40bf827e8287) (w 0x17ac2ad8ad882ff 0x9044cb8171101e 0x67c25f81f68bd7 0x3141e8811e95fb)) (q (w 0xfc4193847e97f3 0x15f4537447f8872 0x53e0a780f494df 0x4620c0cb890301) (w 0x15dc5534bfb81c6 0x1f94553c58b0b1e 0x15dc5f84bfd8aca 0x66c16b4bf18e62))) (q (q (w 0x7045bb4bff8346 0x12dc28784c496ef 0x2c1408d4c018966 0x230e27888c28237) (w 0x2a2a582c4bd1239 0xfe44624a8b804a 0x16ac1b2846308c2 0x95441c85ea918b)) (q (w 0x9c07c8b0e9807 0x16e45d14c05800e 0xc9c27d4c07880a 0x8cc1084c098636) (w 0x18343c787fb03f6 0x15dc2c686d50bf2 0x302e0b1840509e2 0x2afa606c82d0acd)))) (q (q (q (w 0x8742cb4c0f897a 0x226a10ec2a50526 0x9544424c118b56 0x13fe27f8ba8910b) (w 0x1662490c9210ac9 0x2ea615382950292 0x9c414981a71749 0x186e12586230c36)) (q (w 0x2662101c2030309 0x163a4ccc7f31016 0x13b441a4ba589da 0x3056012811a9827) (w 0x1c6a519ca330b19 0x2dc41da4c1788ee 0x35432f84e114e2 0x2de05b877a89c3))) (q (q (w 0x1c7e12589f10e3d 0x1dee46585b912b9 0x1aaa1ddc3bb05f9 0x15e4507495d8aee) (w 0x23de15188f6941f 0x15841b5891f0505 0x11f426b8184923f 0x145e2be85169833)) (q (w 0x2b562be8ad50b49 0x306e12c80bf1719 0x3076004819b1635 0x259e43f8a4712cd) (w 0x9d4138814b01b9 0x16be40585ae81bb 0x20065778801113d 0xdcc52582df09dd)))))) (q (q (q (q (q (w 0x153c51c4a4786ea 0x1c60a4a4b8762 0x21a260acadb074a 0x2284163486989e2) (w 0x2ace5598688983f 0x1e0a55ccab71571 0xa5444b81210246 0x21a455847838af2)) (q (w 0x68c573849c90d3 0x38c1404ab185e6 0x16ec5d24ae7856a 0xad45f245bb880a) (w 0xe0407283c49843 0x12f45b288ea81cb 0x6860d080528703 0x6260c4818f0fe1))) (q (q (w 0x121246dc47311b5 0x2a3c2454a87950e 0x216440588ce951f 0xa3417d84e0919f) (w 0x21640c888c289c3 0x1cd43a648c39016 0x13d427b800a8e9b 0x15fc2be8b5896cb)) (q (w 0xa5441085889847 0x25545b685969043 0x28d43e74b6d8ae2 0x38c4d28280984b) (w 0x2c924d2c2550022 0x2ebc3e74c279186 0x103c1944c29984e 0x2d8e5b183a3074a)))) (q (q (q (w 0x2b2a4a4c0bb1291 0xbfc471836b0b56 0x15e412a81510156 0x2b2e61087d70ee2) (w 0x1f5c3b88579180d 0x2b2c1e787c91842 0xf3406281509597 0x2b2e12a8acb0f6e)) (q (w 0x1fa241bc2ff106d 0x1f5c1478c2b8b56 0x65c0c084f10e86 0x3bc5d7802d0f9e) (w 0xcfc3b88577106e 0x1c2413283a50746 0xde4565872904aa 0x61414e89908303))) (q (q (w 0x6ec46b84650aa2 0x187433f87430906 0x1fa436486cf051e 0x16ac2bb84f110de) (w 0x16040dd885a9323 0x208c46a83f10e86 0xde423b856305fe 0x95417b85ab0b22)) (q (w 0x19ac0558acb0e52 0x98c06580c7017e 0x60c2b14c2d8302 0x1f5c15a8c2314aa) (w 0x19ac1bc8255185a 0x30b60c080c7017e 0x1f240b185b90885 0x106c4c887d7132a))))) (q (q (q (q (w 0xbbc17f87cf1046 0x1ca412a82db185a 0x31c05f866b1596 0x1dc42bb818104c6) (w 0x1f3c0c88c0a8887 0xd0c208849d0f92 0x60c3a185631846 0x1c1c15a8a5511ae)) (q (w 0x1ca412a87a50f12 0x5d405583791596 0x264606380bf0cd6 0x1fa2605c577180d) (w 0x6140dd8743051e 0x2a4423e856309ba 0x15dc2788c0b0f92 0xfac26a8b5889bb))) (q (q (w 0x11dc4fa85630686 0x1f5c2d584dd0f9e 0x1dc42218a751322 0x2b2c394825504c6) (w 0x31c05f866b06f2 0x13c461544438302 0x20b431f87d489bb 0x166421d86dd118a)) (q (w 0x158c14785ab07e2 0x60c20d87430fae 0xacc15a89430586 0xf0c4338577053a) (w 0x110c3b882810506 0x60406380bf0cd6 0x2b2c39482550e12 0x15dc5d1418186f2)))) (q (q (q (w 0xf2c60587c887e3 0x268c0c0c7710302 0x102c5d144439596 0x15dc0c087b70c7f) (w 0x1f242f587d4918b 0x16ac2dc85b70fae 0x1f52462c709118a 0x16dc2d287c90c32)) (q (w 0x2c9230cc7090b72 0x1d411686191332 0x1f5c15a8a55039a 0x23143a1828f125a) (w 0x6043db84430816 0x1dc40558acb0e52 0x24b430c87d68887 0xa3c6148075045a))) (q (q (w 0x19ac0ce8743039a 0x1ca452a898902fe 0x102c12a82651596 0x18660c087b70886) (w 0x121c3e782eb0f05 0x1d0c2a9861d033e 0xa3c47f8a3d0d92 0x1fc49685ab12b6)) (q (w 0xa7415a89430fae 0x9943b8840b0c32 0x1e2438487070886 0x6043db82550f4a) (w 0xd7a0c0cacb0e52 0x13c443830d046a 0xe9c1e882db0e52 0x66c1be87431282)))))))) (q (q (q (q (q (q (q (w 0x1f3c3268baf033e 0x13b43db87c90b82 0x2abc1fc840d09e2 0x162440d8917128e) (w 0x182440586390b16 0x15a436186b90d82 0x15dc3d287890e12 0x1ff2175c263030e)) (q (w 0x2d640b7814f09ee 0x89c28b89971026 0x5fc52a8281039a 0x1f5415a85eb157a) (w 0x16e42db87d70f92 0x95438482eb0b56 0x27c13242eb8302 0x3d40b789968887))) (q (q (w 0x32230cc07b044e 0x994230845f0736 0x10c407385a90a6a 0x203c00482c71142) (w 0xa042218619039a 0x1f5415a85eb14aa 0x16e42db87d70f92 0x60412a87090b56)) (q (w 0x1f543ee85ee8887 0x309c26f84ed0f9e 0x71440782c70b12 0x202c38482b514aa) (w 0x117a2f5c5690d72 0x2c842f7841b0a7a 0x13b427287cf0faa 0x10341ff84df09e2)))) (q (q (q (w 0xb1c2c5858907f2 0x1c2452a81c5101e 0x201c3ea48c58f12 0x162c2c483f909da) (w 0x250c4aa81710836 0x1b5c38488c5053a 0x15a435c880b0d6e 0xbac22185eb0fae)) (q (w 0x2c0c3db45eb8aee 0x110c12a866b1036 0x23fe2218916918b 0x1edc4c4c0bf04c9) (w 0x110c12a88c51036 0x1f5425f85ee918b 0x13c427684df0f9e 0x1d0c4c8c4430b12))) (q (q (w 0x23fc3e488c50bd6 0x110c2b486b91016 0x1ca2175c57705d6 0x26440628743051e) (w 0x231440d87b704ca 0x1f3a2f5c57704aa 0xf4440f486d90da 0x206c48b87b70f92)) (q (w 0xfe427887cf175e 0xa3c394858b0b12 0x21b2462c5eb0aee 0x17ac4628743033e) (w 0x1abc27d45eb8aee 0xbac2e985ea90db 0x18644d287288bd7 0x5fc3a181cd051e))))) (q (q (q (q (w 0xad4601828114aa 0x110c3eb87c90faa 0x17ac2d585b90b6e 0x1dc40c0825505d6) (w 0xbae14685688303 0x5ea221c28d0fd1 0x5ee23581a903fa 0x24b20fec28b0ad5)) (q (w 0x271424145eb8816 0xffc09789fb0532 0x2164405858d081a 0x15ac35b86b90c3a) (w 0x2cc05684f10aee 0x92c3d28707025f 0x9043a14619851a 0xa740ae804f058e))) (q (q (w 0x176c3d78103020a 0x15ac35b86c30c22 0x92c3e080d50c32 0x6043ad828d0ee2) (w 0x26545fa87b68c33 0x137435c87d70fe6 0x231627882ff0ad6 0x231247fc57709b9)) (q (w 0x1e943838619025e 0xa343b885770496 0x2d8a097c1810eb6 0x296412f8baf06fa) (w 0xb0459346198e12 0x111c2298b591646 0x2d62462c411081e 0x201c27b84f50852)))) (q (q (q (w 0x1c24161887f12ce 0x113c2188c1e900f 0xb1c29a845e92cf 0x259c2d48513101e) (w 0x2316462880f900e 0x2ac05a87b70c32 0x264609787cf0e12 0x1fe2462c7091189)) (q (w 0x116c2d482c50a5a 0x13d45ac452d88ba 0x10c4450881309ee 0x1c24403852d0852) (w 0x2a4427a849c8a5b 0x19ac23b852d073e 0x186413180c7017e 0x1f845244619918a))) (q (q (w 0x308c3e0836b0bae 0x137c27b8a951202 0xb1a335c40b0e12 0x11841b2887f130a) (w 0x24fc4508ae88fc3 0x254c33587e10862 0x2c62296c7090a5a 0x19ae24c84970346)) (q (w 0xb1c29787dd163a 0x14b422a84470e12 0x1f3c4c886190f6e 0x11563b88577025e) (w 0x1ae430885c912c9 0x20243a1856b0d6e 0x1d6c14687a50f12 0x1fd23fcc07f0302)))))) (q (q (q (q (q (w 0x2404364836b0c22 0xbfc3fc84df0b1a 0xa7443f80370f82 0xa34125870908aa) (w 0x102c2c881810eb6 0x18643db852d088e 0x1f2409787cf1322 0x175a22ac7710aee)) (q (w 0xdc4b487c11846 0x11542d4829d0582 0x6043ad828d088e 0x18643db852d0b22) (w 0x1f2409787cf1322 0x14b440787710aee 0x1c244c886190f6e 0x4bc3e787710aee))) (q (q (w 0x2abc4e440378f92 0x1b5c40587af13e2 0xffc35b86b90c22 0x92c4968569081a) (w 0x16ac151828d0aee 0x1d6c3c480370fae 0xde29087710302 0xdc097c4050ef5)) (q (w 0x15dc0c0875b051a 0x302c3b840378ee2 0x14b62058a3488ab 0x1b44170835b066d) (w 0x1a7c4ad85c70b9e 0x103403184f30d2e 0x7fc09186410a0e 0x225c2438295043a)))) (q (q (q (w 0x1882170c5770b2e 0x107c21082e10df2 0x1e943c4870712aa 0x92c5c985ab0a42) (w 0x1d6c3b885ab0546 0xf9c20b42e18302 0x130430c8416866f 0x1b144c0854512d2)) (q (w 0xb1c43f85a106ca 0x1f8421484311142 0x1ca422a87c902de 0xa521adc709006e) (w 0x184430e8bab0242 0x15ac42986b70172 0x1e2425f87430516 0x2d2a20fc24b0f4a))) (q (q (w 0x137c3a1858d0516 0x1c2443f86bd0d36 0x141c20f8c248a0f 0xb1c14e887f00fe) (w 0x102c0b785770e12 0x2c74297866a883f 0x261a283c4470b52 0x28d43e7850712ce)) (q (w 0x102c20f82c10fba 0x1f5c1ad83d10f6e 0x6043ad870905c2 0x1ca40b787710aee) (w 0xb8622a87c9006e 0x191a1adc42d0fc1 0x25542cb81ff024a 0x225c5d4821d052a))))) (q (q (q (q (w 0x107e2bb861d0dae 0x162c3db83f91501 0x16ac20f86c91036 0xf3c1ad87d70546) (w 0x1f240b782e10f82 0x148401b872908aa 0x6043ad824b0e12 0x22ea01bc7710aee)) (q (w 0x13b43b885770b6e 0x40a01bc0370faa 0x2c7a068c0d102be 0x2fbc2d3418182c2) (w 0x48c2ee42e1885a 0x241c056871e86b7 0x6444e6878f0fda 0xa7c35c88590c1a))) (q (q (w 0x176c02186b70c22 0x1ec0b9441f8d86 0x15e4421445580ea 0x175e11b86448a0f) (w 0x213a2eec4ed0eed 0x233c35c461984b2 0x1a5e4cc86b88c8f 0x1a6e1bc83cd0745)) (q (w 0x2b3a0ccc1bb0331 0x2cc45b9469f80aa 0x9044cb88bf170a 0x1b1643f8b868d7b) (w 0x1fa2117c22f0a3d 0xa6c41c46f98b6e 0x15b2374c6e9000a 0x141c4934707851e)))) (q (q (q (w 0x31434d47098e22 0x3448b884c8e23 0x1ae4405800f000a 0x1ca602788c08e3f) (w 0x34346871f0ac9 0x12aa38fc00f000a 0x2f2446381b116e2 0xfc376803705f6)) (q (w 0x28ac42647438dd2 0x1400685650d72 0xf2c5a7475b801e 0x1d6c428871f06f2) (w 0x1dc6038807900ee 0x1e403b87090dd1 0x159435b86d700e2 0x1dde0b78bf88e13))) (q (q (w 0x1c140c08b410dc9 0x27fc27885e30e1a 0x87c2c4884d13e2 0x1f6c2a9854b04ea) (w 0x3438485910762 0xf4377802f000a 0x1adc32f8611087e 0x1ae440586c30bb6)) (q (w 0x2f9c06a828d0aca 0x1dc3ad88510eee 0xe438f807100f2 0x1dc437e86e9001e) (w 0x1094206883e805f 0x27c455789470b16 0x34426888f0aee 0x1bbc379800f000a))))))) (q (q (q (q (q (q (w 0x4d4083421f8dd2 0x10fc10f802e884b 0x1ae440586b70c22 0x2f9c06a828d0aca) (w 0x1dc3ad88510eee 0xe438f807100f2 0x1dc437e86e9001e 0x1c61fd8bf2805f)) (q (w 0x1de12084bf0a8d 0xe403cc24103dd 0x13844bc421f807a 0x14fa2f1c28d0aa7) (w 0x1e437246ef89ea 0xe444f8bc7030e 0xbc2db870d007a 0x87c131811680f3))) (q (q (w 0xa2c37086e502de 0x1ba401c803b051a 0x16dc38685b90e02 0x119453f421f805e) (w 0x143c38284b70322 0x194c01f803d0dda 0x3c002800d0b56 0x1bce01785b70e1a)) (q (w 0x13c42b5867d00f1 0xf45a040798e0a 0x19f601785b70e1a 0xb84426829d142d) (w 0x16ac32986e90076 0x1c040078005001a 0xee01b802f0b72 0x15443bb87430d25)))) (q (q (q (w 0xe458088f50dc2 0x1400685ab0ca6 0x1c342dc8701001e 0x1ba40d8802f0b6e) (w 0x19f4372803b0dfa 0x1adc308865f0d0e 0xe601b80790ad6 0x13c425e86f30dc9)) (q (w 0x1bb42878705096a 0x194c01f803d0072 0x3c002800d0b56 0x87c01785b70e1a) (w 0x3625084c2800b 0xda007c4b9006d 0x128417f402f8fbe 0xee250851e8073))) (q (q (w 0xda01ec473006d 0x12bc01b403f8a1e 0x87e259803680f3 0xda170c4b1006d) (w 0x12840e742ff896e 0x11ce250851a839f 0x13020e6c4a10399 0x12ec01b44af8942)) (q (w 0x12ce25e80368963 0xda0e1c1c3006d 0x142c01b447b88f6 0x12de28a8036896b) (w 0xda25cc519006d 0x144401b44ad895a 0x71e0e380368977 0xda0dec1bd006d))))) (q (q (q (q (w 0x72401b41c18382 0x12f648e80368393 0xda260c91b006d 0x286c01b44c38d9a) (w 0x143e4b180368a17 0xda288c8ad006d 0x9bc01b45158dda 0x1466474803684df)) (q (w 0xda28dc847006d 0x1284114451f92ae 0x19f657180368453 0xda366c8b3006d) (w 0x209c01b46e19622 0x1ba65b480368dcb 0xda376cb5b006d 0x21e401b447988f2))) (q (q (w 0x1bf65ab80368de7 0xda380cb6b006d 0x1284595470592be 0x1c3641d80368e13) (w 0xda38fca2f006d 0x28dc01b47439576 0x1dc652e80368eb7 0xda3bbc8eb006d)) (q (w 0x1284584477b95a2 0x1e3e57880368f13 0xda13bc277006d 0x2f8401b47a5915e) (w 0x1f0654d80368f6f 0x2a2a3e4c4a11659 0x2afc01b47cf8942 0x1f5e60780368fab)))) (q (q (q (w 0xda1c0c381006d 0x29bc01b47db9802 0x1f7e46d80368fbb 0x11fa3f0cb77006d) (w 0x2c1401b447f8942 0x1fb625089a4806f 0x26723fac4a1106d 0x128411747f98942)) (q (w 0x128627a803a845f 0x16a2403c9090b19 0x159a407c513056e 0x1d3408248138b56) (w 0x18242ed89df009e 0x2ad40758ab68e9b 0xa2c0c8898c904f 0x16e42008936906f))) (q (q (w 0x1f6002807c9073 0x21ea41dc0051141 0x1443f483f800a 0x211e00289429087) (w 0xb5a18cc0050631 0x1419242d7800a 0xc8e0028322864b 0xb4a16cc00505b1)) (q (w 0x144ea42d3800a 0x21460028a58909f 0x144243cc0051151 0x144db4511800a) (w 0x54e002815290f7 0x19f243fc0051425 0x14564467d800a 0x22a60028b129143)))))) (q (q (q (q (q (w 0x2e1218bc005062d 0x1438f48ad800a 0x1a9e00286a68e3f 0x2502457c00515bd) (w 0x143db48b3800a 0xb6002802c8f6f 0x1af2462c00517fd 0x1436246bd800a)) (q (w 0x1b1611f8934800b 0x288a045c08b00f9 0x46246dc65f0d0e 0x33c08248e9818a) (w 0x142c4a2827e91d7 0x354447450b838e 0x1af615a86bc9213 0x211a48bc847058d))) (q (q (w 0x25c21c0c38100ae 0x584483491b8072 0x47248ec109020a 0x211c41f4927915a) (w 0x24fe1df811c907f 0x5e6421817900f9 0x14c41881cf0965 0x250e01f85a29283)) (q (w 0x2f5242ac8550ad5 0x964346494584aa 0x8dc522495384ae 0x257e1ce826492af) (w 0xe4e1be88c50725 0x1fe24b1c5770a59 0x28ea4b2c5a90afa 0x259e144824b053e)))) (q (q (q (w 0x13ea4c2c0e71571 0x16924c3c50f165e 0xf43ea498d807e 0x2cbc5ae47d5801e) (w 0x265623b82d89323 0x1c142bf82411321 0x256a4c8c03f131a 0x16ac18f499d8b56)) (q (w 0x21c64618870863f 0x1f1c12a877b0e7e 0x174e2e9858e8ef7 0x3143d989a58816) (w 0x9f408b49b789e2 0x217c58788ad108e 0x15dc3b6427d84aa 0x9f439f8a41138b))) (q (q (w 0x1f1c3bd8467136e 0x31458a87b28ef7 0x17ec0b249b78156 0x165c28287fb028a) (w 0x1b2436a86d70bf2 0x5d43a1840b1036 0x2ec062868d0f66 0x1e743c086ff0156)) (q (w 0x5162d5857101f6 0x2abc1e681d91111 0x202c3d9859712aa 0x102c20686d70c12) (w 0x2e8c35b86c30d72 0x1cfc0c380410aca 0x9f41328119022e 0x1db4456807f028a))))) (q (q (q (q (w 0x20bc14e82b1108e 0x1e0437f877b128a 0x27a43e685ab0ae2 0x20ec4cb414584aa) (w 0x13b42d587cb0f9a 0x102c1b6890112de 0x2ac08580c50f66 0x51407587bd01ce)) (q (w 0x68c2ac847e8217 0x1a340e4880f1162 0x265c13f817f115a 0x9542d587cd056a) (w 0x21c42db87cb1076 0x2e7c39f8a4d0f8e 0x38c12a810b04ca 0x27140a280eb01ce))) (q (q (w 0x251c1d686408217 0x1db4151829f141e 0x226c55784ed09e6 0xa2c3e685ab0f02) (w 0x1b5c308810b0eae 0x15a435b86b91016 0xa2c3e685ab0f7a 0x51608587570e7e)) (q (w 0xfe420587110f65 0x15c40a2892b02cb 0x1cfc14587cd0b56 0x10520a2c10b0eae) (w 0x5945d141d9867e 0xcfe3e685ab0ae2 0x1ef42d58571136d 0x12fc47787ca88ff)))) (q (q (q (w 0x46c1e988b70962 0x157c4a982a300aa 0x67c5dc82650eda 0xcfc23f831f0f8e) (w 0x42c3ab87cd0ae2 0x27142c4411b828a 0x12ac1198508828b 0x6c417d81871252)) (q (w 0xbf44a9851504ca 0x5943d987bd1562 0xa2c08d85910816 0x1f2c08587570e7e) (w 0xcfc4e2858a867f 0x13cc3e3862d0d2a 0x51426f84ed09e2 0x1a1c4058947155e))) (q (q (w 0x1e743c086b70d72 0x1d5c39f828b0ace 0x89c0e5433f8216 0x1f5401e850f0932) (w 0x14165be82fc88ff 0x11fc27a84f716ba 0x12f601e803f097a 0xdf440f81d90749)) (q (w 0x1cfa0ecc851149a 0x1426085875703fa 0x2cdc27e8a05075d 0xbec47a84ab0a9e) (w 0x1ef417e85150362 0x76614581d9079a 0x16a44568819058d 0x29322fdcb1d101e)))))))))) (q (q (q (q (w 0x22c42ad82650152 0x20ec16388ad024e 0x17ec21b83b9077a 0x231c125876c8773) (w 0x6c41dc83bd853a 0x3c25e43b98516 0x18241dc83d2897b 0x1a1c0ec84bd0d86)) (q (w 0x142435b86110cbe 0x1cfc19f85b70f96 0xee608587570236 0x106c59b829d0bf5) (w 0xa2c08d8bc911ea 0x190608587570362 0x9941248561131d 0x1ef401c80e5149a))) (q (q (w 0x182414583b90c82 0x1ecc25e81b10d86 0x184432f868703b2 0x16dc3e585090d6e) (w 0x1d5c08d873f067e 0x22c445640e58216 0x17ec21a883b058e 0x6c4072857f077a)) (q (w 0x1b0c3088609097a 0xa2c08d85090d6e 0x1f2c08587570e7e 0x25f2072c33f0b6e) (w 0x13c408587570516 0x76639f80e50f8e 0x10e42b581650c8d 0xbf20b3c11702ce)))) (q (q (q (w 0x5f446782ff02ca 0x8c0ed81a50c0a 0x9d406581670082 0x1f1c0c884f10516) (w 0xfc2d4873f01ca 0x156c132857f0aae 0x7644c6876d0496 0x46c19f85b70f96)) (q (w 0x1eca0b2c10b0eae 0xbfc1dd883715ba 0x15641328165034e 0x26342d485570ab6) (w 0x13c439f810b0eae 0x76401f80e50f8e 0xcfc2db87cb0236 0x150c2ae886c82cb))) (q (q (w 0xbf404487db08f2 0x1ecc08c8117079a 0x9cc41b81a70196 0x5ac122824b04e2) (w 0x59414e88430eda 0xa2c08d81d9007e 0x1f2c08587570e7e 0x1f1c278833f0b6e)) (q (w 0x1cfc14588ed01ca 0x1632072c10b0eae 0xe8c1fc8165938a 0xda0b3c80b115e) (w 0xb6c241846508ce 0x22bc1e683a705fa 0x16dc3e5840b0f66 0x1a587f2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456732573873734306121345474368300143268118532),(2,1148555358362779792),(5,128657491853445),(6,131957033074791),(7,132506789388390),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(13,11953940565911115702281),(15,55531914076165),(22,108312969625746),(23,8892154899028178436198),(24,31060032041904160412696564435997506873484902563856),(25,212949262803023434589264822288),(27,9408924969360170492006),(28,1630311),(29,1144045712696524903),(30,15369789542),(31,140203907735654),(33,10330428905398617710597),(41,1044928033289543813),(44,83572548509828),(45,92368641532036),(46,92369178402948),(55,14942214005766452543494),(56,186923084324884),(59,1085497267938001065),(60,1071984269831225446),(62,11678236816),(64,180324605132817),(69,97318457319582),(75,15237560097918054211603),(78,130869245464505973024653331),(80,9224371956933029175443),(82,963870387829194903),(87,1531274456545304595),(91,1531274456545304581),(97,7969952794534355280005),(104,10330428913095131996180),(109,84022521422228299733729303),(110,6288235297787831907632744384102418),(111,10256777044239291965458),(114,1008898685776592992),(121,819742003801809042),(122,963857191877664914),(123,963870386419859607),(124,963870386419851410),(126,103366625956788306146697225),(133,123157584486496),(137,10805747849),(141,139653010366560),(148,14631002261),(151,8188076088),(155,10478164997470417002516),(160,84626873556996129510555656),(161,10330460438842279403528),(162,1711491012293918816),(163,11585104749882079698967),(167,963858841145106578),(168,7969961814379671527572),(169,1148555355745534096),(178,1711491010951643228),(179,1032509700579858367981474906208),(187,1056826),(188,1148555358631215248),(189,1022569000003632902621112860707),(191,104465886912675),(192,10330428905398147923985),(196,2150158270771006118232481115291654),(197,3969995446140691040246159557540570184915402756),(201,15385039467768126316549),(204,8560320675133026279587),(208,1044961018973921413),(210,3969879770575495859757707500295645025220165725),(214,1582191373794258791636246970105860),(219,10846928735012546469922),(222,92919941062758),(224,96218610196582),(225,100616656707686),(227,100616522457190),(228,100617059360870),(229,819750800968704165),(230,783718705347706983),(231,819750800901554279),(254,25233383465),(257,70730499177513525762621603),(263,954851092134363177),(270,945881095413808785509635735599),(271,1044959371652808806),(274,124825649438162294101368870),(276,76775681939150651088568423),(279,1144045712696664167),(289,1085498367449309329),(294,7971754517009027084520045758431236),(311,1148555360107487334),(315,562185021781502156762055163576728391442457),(318,824251650810232980),(323,104465886994601),(333,12013568054),(335,11437247068867953811497),(340,118479416146543790589607942),(341,103370168164055398719610962),(356,89070240825411),(361,108312768168068),(362,109412279795844),(363,116009349562500),(364,124805442584708),(367,262473817026211139639362863110),(368,1071984269830963302),(373,206716776407065),(374,11953940565911115702276),(378,116561924366468),(379,125358017388676),(382,1753287),(383,1071980969417031782),(394,14942340130748496445506),(395,11879653534),(396,112710814679172),(399,1040485),(400,93695551328666912121233430),(401,120407396073604),(402,129203489095812),(404,1053968221517553861),(411,122610379292876),(414,131957301846160),(424,1130525566690705558),(425,743124728063270950),(426,6752084861555900661847),(427,972894629782691993),(429,15237393443291700338707),(431,12396716473473078755344),(435,123159329734800),(436,131955422757008),(443,1825629815405912092242252031639556),(448,72844532932838838890471526),(449,1148542164492017842),(454,1531279404348096532),(457,1044961022195704019),(470,1022577162761888688517029486633),(475,886458763938100011655152197673),(477,14967054535),(483,7261870228035007897929715076751401),(498,15238541878790879404052),(504,8590688315),(507,572019281996030039),(521,15034196180),(524,25233858616),(527,513163755943434807831453333217874454773785),(529,12913153249393756520478),(530,84628238719637076710694920),(540,1008928926708973726),(541,1144037465621479582),(542,1144036915530088606),(545,576527829760925721),(546,576520132441538585),(554,123157047681176),(568,14905446649199623692322),(569,1080995317913337959),(572,1148547110884655206),(573,15235047526),(575,631422266524083885417084289126),(579,1414200106143932451),(580,127243427466073787505082404),(592,76775681952663099036516455),(598,131407277252710),(599,128108406833255),(600,128108473950310),(601,132506788896870),(602,132507192090726),(603,140203773485158),(604,140203772993638),(605,132507191599206),(606,631422266265793413748668285024),(608,1126015367510253670),(609,1148547113166618726),(614,1062975417148006469),(615,126941712560545388294848571),(622,69827176472632),(624,15238159079419756863513),(625,195720251220009),(629,208915800137805),(631,1603336999258398788),(639,1612350796187099206),(642,140203706245319),(643,14093889002891697938487),(645,7748454928088090540812045057474662),(647,9408924974860010389606),(648,824256598612508774),(650,1148550411500175462),(651,140203504681135),(652,1085497267937640550),(653,1085496718383169638),(654,1144046262788374702),(655,9408924972658705547366),(662,8188108885),(681,9408303396186004840473),(682,1544801748974714930),(701,2576128491667288936085706539925510),(706,104465886863513),(727,27985436769),(730,999917878962077875),(733,25502294113),(735,14351864145614343290884),(736,14352044320389790793794),(737,14499438098204019703812),(738,14647012050794166001670),(739,14647012050793696116740),(740,229253878980613),(741,14794766178158820032578),(742,15089733908562725355524),(743,15089787958356128956422),(744,14610172612439680614406),(745,8590819420),(746,3481897),(747,10920981429183024668677),(748,2271867584580155762065474714730502),(749,3547417),(750,1657395039200477225),(751,14462598659850004201478),(752,3800484181233398898723),(753,1148474535667228697),(754,302088503152122024917348048946),(755,886458763938100008356550066198),(756,1896082519909613618),(757,8523522104),(759,129757943210147),(760,3350807),(762,3514649),(763,1711438235333173349),(764,3547421),(766,3088713),(767,3481959),(769,3350823),(771,2433080),(772,3547433),(773,4722915977552743178252),(774,3547437),(775,3481969),(776,3383607),(778,3449143),(780,117108324352147),(781,71949049537185222856821988149388836919),(782,3383611),(783,3416379),(785,3547451),(786,311984466277949301900057903110),(788,3350847),(789,89070240825423),(790,14499618272979467206722),(792,3252549),(794,3726683694140282404872),(795,3449161),(796,3514697),(797,3514711),(799,8590934101),(801,14610298737421724516418),(802,10920724719606218039301),(804,15053020595190753755202),(805,125905155538984),(809,1144003375592931454),(811,1697927434437566532),(812,3449173),(813,4538385486423817625668),(814,576520131636248601),(815,3383639),(817,3449175),(819,1026909785281298532),(821,8707908163813708112084),(822,186922815889433),(824,963859390498111574),(826,3514721),(827,819744202422255670),(828,729666712316706840),(830,77078245457964533376819302),(831,3449189),(832,196277657616492),(835,3383655),(837,3449191),(838,1008895386771816544),(841,954852191243370580),(843,1697927434437566484),(844,8188207205),(845,990910129816936596),(846,311994743918519630106273644550),(847,8560320671284265689221),(851,8117526748223207784580),(852,1053962173800874068),(853,1860053722890649650),(854,1130522268021661844),(855,1067470223769706644),(856,7933059316282608001171),(857,75566313316601913243377842),(858,3080289),(861,13909421562156481888318),(862,1148550408412930201),(866,7674606730971398152332),(867,1130524467246309524),(869,8560320698771720708229),(870,140204511191142),(875,3383679),(876,14757827656764711682078),(880,9408911461859823255654),(882,8449369985365667102822),(884,1071980970490773606),(886,1148555360107683942),(887,8892402629447505453264),(888,10920927385987966115848),(889,1062977070777794662),(890,1080961229026295967),(892,67077793480760),(894,140203504623718),(896,1148539963052466278),(898,140203504681062),(899,206716776292377),(900,107602810669865305176277077),(902,963870936511217766),(909,8560320698774942154884),(911,824256049930510438),(916,89464310932993561550159897),(922,10920724723454508818440),(924,8590934129),(934,8782476496976644119590202094288900),(936,8590860347),(941,70126036357782601903415398),(945,5903674260050381267080),(947,70375254220856),(952,1031433178601300070),(955,855784546461098086),(959,1582191373794258791633498526580740),(961,427415755929323171560023963161679183790084),(963,8523710520),(964,1067478471247413351),(965,11437553315291949621286),(967,1071984266005733478),(969,1860043274912604195),(971,208915800137787),(973,1540287703718486098),(975,3080305),(977,8590975061),(978,1085496718383431782),(979,7583998011),(981,104465886920727),(983,11437373172956055093273),(987,1022438076189417574),(992,9408924953966001070182),(996,999917328870326375),(999,574463724540408509378176524391),(1002,1148550411499913318),(1003,9408924969358224310374),(1005,77077433733652600155586662),(1006,1148547111690059878),(1007,1062975417483559014),(1008,9408857408767146664038),(1009,1044935730609332360),(1010,3121529),(1011,1017936126030790834),(1012,70376932343864),(1013,208915800096827),(1014,824251101054394471),(1015,15772393684),(1016,2150158270771006118228631549427716),(1017,3416405),(1018,972895731307429991),(1019,4722915984153370075172),(1020,1080995317913362535),(1022,125355601207443),(1023,8892393618945487437969),(1024,3984960646214058295332),(1025,4058770141607484645417),(1026,3088695),(1027,14021056779272367808532),(1028,1085497267937681553),(1029,3416445),(1030,1085497268139327537),(1031,140203907596463),(1032,1585337444088922137),(1033,25233973304),(1034,10330901836137660358678),(1035,1085471975143628953),(1036,6004190002021597347451566245093414),(1037,208915799908411),(1038,990910679572709523),(1039,990910679572750483),(1040,38690127719644967297499162),(1041,999917878962200774),(1042,13208364209366475661353),(1043,7969961814379738693785),(1044,2940984),(1045,1697917539571220518),(1046,3449209),(1048,761199607497760901),(1049,316951037953344636073884237904),(1050,4722915984153974243376),(1051,486444290797920297),(1052,59380138156088),(1053,16174686366),(1054,72544293942492117423653012),(1055,824256599686324368),(1056,2150158270771006118235229424582662),(1057,17114325136),(1058,1044961020786016419),(1059,12819292304),(1060,1085498367650955433),(1061,756693258352721960),(1062,89070240825402),(1063,1125997774250328196),(1064,1031443076219175060),(1065,414379000178606100),(1066,382851052867092500),(1067,1531277205324726292),(1068,3416421),(1069,75868766168444007664091299),(1070,1044950023857815697),(1071,100617059377302),(1072,140204511707319),(1073,1603338098971418660),(1074,6494042136800291741832),(1075,100616656674966),(1076,549495786166779945),(1077,208915799965755),(1078,8744810658609753637012),(1079,208915800252517),(1080,8590762025),(1081,4058747605464386035753),(1082,1085495064887869604),(1083,1148518522240098457),(1084,132503030800542),(1085,1148550411768488113),(1086,1044931881915932808),(1087,968374537145401488),(1088,115154907256795580531720251),(1089,972864940955304072),(1090,125906363687060),(1091,10920724719606218129433),(1093,1085495064887853192),(1094,208915799965747),(1095,11437553315291949621270),(1096,3121493),(1097,9408924972659376513193),(1098,8376952117345392167856703013314601),(1099,11585127269531094761514),(1100,1540282755446382614),(1101,208915800252524),(1102,25692736069540179337207812),(1103,1603340847884836900),(1104,8117540287063797284996),(1105,7969817686545936883848),(1106,8449581680390569140357),(1107,1085496718383685828),(1108,1144012172759810180),(1109,3121463),(1110,11678261401),(1111,117112149713044),(1112,140204511731887),(1113,990910679573217442),(1114,55313079185865937751892006),(1115,8560320698775009304709),(1116,8449599696438547857613),(1117,8590934124),(1118,495452589698514982),(1119,104464947290257),(1120,89464310932993561550159880),(1121,229256765153321),(1122,125908242702482),(1123,93695551328666912121307177),(1124,968374537145335961),(1125,25233727544),(1126,8560320698772056490117),(1127,1878060425020145700),(1128,3088665),(1129,4722618702042641907732),(1130,576483293969694740),(1131,104465886945443),(1132,53198971810228306418278551),(1133,15237474523479162535958),(1134,10330428905398617710612),(1135,968378385771675801),(1136,8590630971),(1137,7969961829224420925593),(1138,1603340847884836949),(1139,118209782268051),(1140,972894628239057046),(1141,84628017358708192061841416),(1142,2547768),(1143,572024230469492798),(1144,180333127974920),(1145,12987084341976316379161),(1146,1612345298024849446),(1147,8377170021392622182696822606594103),(1148,963870936913961112),(1149,4722875449007340650537),(1150,4722915984153370034224),(1151,69825766842424),(1152,4501491993328126410772),(1153,1697916439925375012),(1154,1031448570488528965),(1155,1582191373794443236556237485244420),(1156,93696436884974090198638617),(1157,255045572327589054522597621764),(1158,1715930838434856996),(1159,486444291267649572),(1160,972894630655066260),(1161,67077793423416),(1162,208915800211553),(1163,100617126412432),(1164,8265132254051043573908),(1165,968391030155190375),(1166,381129212263187681758577856305790416125956),(1167,12618523306555163205702),(1168,3022976),(1169,84628017358724685071810568),(1170,1144045712361414830),(1171,972873187292528776),(1173,70376932212792),(1174,8523579448),(1175,16107995245),(1176,1540278907021344790),(1177,1878071419532386372),(1178,62870636635070971071570060),(1179,70375992688696),(1180,3088727),(1181,3210012722792375926809),(1182,77077876437491573635530921),(1183,67405584405338751046459528),(1184,596742111480573894287602884741),(1185,1148555360108003430),(1186,125906363555973),(1187,25502416987),(1188,824246703007883400),(1189,1531274456680013844),(1190,11585104776272170934322),(1191,999917878961709203),(1192,11437661400033671921702),(1193,123157315879008),(1194,1720445434923302974),(1195,69826572509225),(1196,972865490711117847),(1197,208915800252508),(1198,1860040527677186098),(1199,977398230349660324),(1200,139650796011665),(1201,6778691643),(1202,77078282346943581194166375),(1203,6288279868767992620968602809737241),(1204,1085498366912733360),(1205,70376932343900),(1206,8191327264457341984921),(1207,4722915972607424217108),(1208,968391031162069145),(1209,17047617665),(1210,138001461469350),(1211,9408920463560983109801),(1212,3375160),(1213,855784545655709849),(1214,486445391383298089),(1215,968378385771675807),(1216,547234787033035532597908938897),(1217,3137913),(1218,65288746524213662130053264),(1219,631422266597879870563531751526),(1220,117109935079571),(1221,8449410519962276364451),(1224,631422266376473882589039214688),(1225,93694961005834405559975961),(1226,125909316288644),(1227,140200014905504),(1228,1878071419532386324),(1229,13208364209366676987945),(1230,25502408796),(1231,131407545991345),(1232,954852741401976978),(1233,116559172534421),(1234,8590819413),(1235,1126024163603177619),(1236,1053962173263822902),(1237,963857191877664917),(1238,10330856806738456420360),(1239,130872971733842556021317640),(1240,1603340847750594601),(1241,1085498367919587377),(1242,18611139252880031170941630281695674372),(1244,5679545161552319703692239127650312),(1245,1540353673946349590),(1246,14093889002889348898839),(1247,1053962173263708200),(1248,1860086709849972795),(1249,210015311880271),(1251,7748573753707249881307815738548244),(1252,34894779011851728526658842801992958729246810325022),(1253,10921269720583078486052),(1255,10920981429183024775176),(1256,10920724719606218145817),(1257,12544276913065118244884),(1259,10920724715757726105625),(1260,1585337444088905807),(1261,1612420069446180962),(1262,1080992568060772464),(1263,10330428905398147907601),(1264,10920724715757591732232),(1265,11585104751532957909039),(1266,14094316845408269058110),(1267,1540282205959020614),(1268,140200014921878),(1269,17114259606),(1270,17114259479),(1271,17114259622),(1272,11437247068867953680409),(1273,554629177676250378731163729936),(1274,1062975419295498403),(1275,140204578537530),(1276,10920724723454978629667),(1277,250093812170447533423001124868),(1278,564532698138107373520033136656),(1280,70376932384824),(1281,70376327962680),(1283,4722938490605561069636),(1284,628911625031406149845175746576),(1285,186923084324932),(1286,70375992418360),(1288,1715922041267847188),(1290,137454121795731),(1292,69825498619960),(1294,67077457846357),(1295,196827951161423),(1296,140203907703006),(1298,1603340848153272388),(1299,277332120402588647808542720049),(1300,10920972421984172711972),(1302,137454121869459),(1304,12282265748),(1305,4501491996627131056178),(1306,67076988043349),(1308,195719848542249),(1309,51513588684947395550956777070414602265),(1310,576507486111490073),(1311,1044928033423917201),(1312,576527829291515945),(1313,792726454156722215),(1315,59152795997940253249619037013284012036),(1317,107607015973563659131887638),(1318,1031447471044313184),(1319,68916889258322026468884684),(1320,8412706208291128754380),(1321,3800421123141765742617),(1322,12752183462),(1323,12214820918),(1325,131955422757001),(1327,4538362960727622598678),(1328,1126024166086713522),(1329,117108861214778),(1330,3468402264857574424596),(1331,13577380161132323184688),(1332,1612349146651181143),(1333,8707908163813708038348),(1334,1607845547023835206),(1336,15237506057473788264470),(1337,180329101525062),(1338,990910679707459780),(1339,972895731307806813),(1340,2941257),(1341,4058747620859159560260),(1342,1540282755446382662),(1345,140200014782623),(1346,1603389776487817314),(1347,13134658300613910822948),(1348,100616992088208),(1350,8560050449808729768085),(1351,881477691019384337814998720548),(1353,486444288851730468),(1354,549498534006267929),(1355,13135613063734913310740),(1356,1031449121452834983),(1358,486445391383298084),(1359,9408970009754893353000),(1360,14462814860124271362078),(1361,1540287703718486038),(1362,186922815889428),(1363,208922511147100),(1364,11811676193),(1365,16107020346),(1366,13134568224772871299081),(1367,25502417003),(1368,1062975420436217989),(1369,197369250226217),(1372,7969750132551123648656),(1376,210565067694181),(1377,1085497268138287153),(1378,4722915984153504423972),(1379,549494685715570713),(1382,1144007225158811774),(1385,990909029164441747),(1386,1148547111690158258),(1387,1044931881915957381),(1388,1148518522240229545),(1389,8412688192243149996164),(1390,8412688192243150135444),(1392,9408965508355631825110),(1394,7584096281),(1395,1148518522240049299),(1397,100617260679327),(1398,193138595433869481400909053961),(1399,1612345298226176038),(1401,8560050449808729768068),(1402,1031424381300129846),(1403,1044935730609332376),(1404,13577871061738245177424),(1405,1144042962843959422),(1406,1085493416090214536),(1407,534854781218009700555769921681),(1408,463918594066292761),(1411,97867877523589),(1413,7969714099905545527432),(1414,1144036915731415198),(1419,1085496718383685796),(1421,71335072983983906331328644),(1422,140202968072382),(1424,519972726879294641713184756069171007684674),(1427,9408924974310053511344),(1428,227061365989443),(1431,1085498367650930864),(1433,28253757496),(1434,7969754636150751002769),(1436,20871905336),(1437,571989592027619366),(1438,11437233557518174855187),(1439,8590975084),(1440,132506520461478),(1441,93693817303195486355890195),(1442,140203706269879),(1443,229256765366364),(1444,596757829656321447083443396813),(1446,1040492),(1448,8590975068),(1449,8523620408),(1450,1126025815018324131),(1454,1053965472738410592),(1455,1148555909796561008),(1456,70730720768154582065520804),(1458,1085497817693896837),(1459,1540353678241357894),(1462,7748821341715107196078866930581553),(1463,1080981019430133872),(1465,9408663734191557648528),(1466,1085498367919587473),(1468,1053967671761666148),(1469,1053962173263577112),(1470,140203706245335),(1471,68916741670855888057041033),(1472,8412688192243149996169),(1473,180333933264904),(1476,140204578537635),(1477,7933059319033064849561),(1478,7969952822023823892628),(1479,92370050875529),(1480,945851177082421079851427061822),(1481,3137664),(1482,104465886789671),(1483,97867541979269),(1484,3088737),(1485,963863240063991894),(1486,954856040809250900),(1487,1008899236337696864),(1488,14462814868921438257198),(1489,8590934108),(1490,208915800137820),(1491,207262640013320),(1492,945881095413808785509635735583),(1494,1396149973103861767),(1496,93696436957031684236566569),(1497,8855166822642858737776),(1498,10256772556582583205911),(1499,819748051988135990),(1500,11007107219),(1501,235850613440520),(1502,1144003376062832766),(1503,13208364209366475726895),(1504,761199056936648728),(1505,47189460025186645023230103027148029958),(1506,1080956830375624816),(1508,1540287703718486101),(1509,196819964190787),(1510,1080989815724458096),(1511,121510666338513),(1512,231452566929416),(1513,6494015113553259995281),(1515,959355791273533464),(1516,1008923425392205920),(1517,8892375604549595537584),(1518,1837528577391312962),(1519,269898132273143560851442155524),(1521,421967250374600801396880600083942627999748),(1522,118210252169369),(1524,269898132273143567449317310470),(1525,529870376669163829950157144080),(1526,188030850342991),(1528,1026913082607599656),(1529,1531274456948449300),(1531,463926292795293734),(1533,7969817686545534189715),(1534,15301869660),(1538,529893349174646373061598748805),(1539,999521),(1540,15906668763),(1541,794683),(1542,28253880376),(1544,25502408812),(1545,576527830096920624),(1546,564565947804558441058688770196),(1547,8560320691075139526788),(1548,8744815134718435819683),(1549,972894631594631315),(1550,8707894651365222940835),(1552,140202162446489),(1555,70375522631721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446302,get4 s2446302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c1618089023d 0x12cc01f89910a8a 0x7662db87cb0482 0x13ec26a84d30cf9) (w 0x12cc01f850f165e 0x9262db87cb0482 0x254c47a80551485 0x1ecc1e682650f7a)) (q (w 0x119c44f818711ca 0x16dc3e582410492 0x1a1c24080e50236 0xcfe367867f0d92) (w 0x25721dcc16b1669 0x102c5e143bd8496 0x24442f487b3070e 0xb6c1258577042e))) (q (q (w 0x6343b6807d02ba 0x205c1638483030e 0x9044218467113e 0xcfc3e583b903b2) (w 0x19fc41685650b6e 0x1bfc36a86cf0bf2 0x42c3ab879d0f02 0x17620ecc11b01ca)) (q (w 0xc1c04082950242 0x2bbc17d8269036a 0x1a1c31c86b90ad6 0x19ec34188590c3a) (w 0xb6c3de81a50492 0x22bc1d3869b0746 0x92c205840d0f66 0x1bfc2db85830eda)))) (q (q (q (w 0x120408587570f3a 0x7640b283f90236 0x6960ec814501ca 0xbcc55884bf1079) (w 0x9942b0855f116e 0x16dc39c41b5833e 0x7662bb84bf0f96 0x21e2134c7e50f3d)) (q (w 0x1f3c3d387cb04de 0x1ecc0ec849b03ee 0x254c3b68055036a 0x9942af855b04ae) (w 0x39408d810b033e 0x1f1c27881a481cb 0x22440b240e581ca 0x102c05582e3071e))) (q (q (w 0x13c407280c50f66 0x16dc134858e8237 0x6d620581a589da 0x76607280c50f66) (w 0x1f2c137c00f0e35 0x11dc52680c503b2 0x2ec346811b0f8e 0x2f7a0ecc0e50182)) (q (w 0x2fcc1c581650136 0x202c2e4824b04ea 0x1ae43b686110fe6 0xa2c0d8856b0d6e) (w 0x1bfc38d84bf0e7e 0x42c3ab879d0f02 0x3143d9840b0156 0x1f1c23b8a4d02ea))))) (q (q (q (q (w 0x30405d868d0236 0x1f2a04dc1d901ca 0x1ecc205809b034a 0x309a04dc0e5018a) (w 0x15dc45d40e5851e 0x16dc276876d0217 0x2f64132411b8f96 0x1ddc51f884683b3)) (q (w 0x240c2b242f38386 0xfe4543433f8a92 0x22bc24582db074e 0x9541758756870f) (w 0x20b41c3818704ca 0x1cfc0a286cf0cfe 0xe1e04d872501ca 0xa3439f88850ead))) (q (q (w 0x10d604d8725051e 0x15a435c880b0289 0x2f641c387c7086a 0x1e044b3876c828b) (w 0x184404d87250f3a 0x12f436186090d6e 0xe1e3ab811b0e7e 0x7642af88b712a5)) (q (w 0x142608d819f097e 0xdf407783d71141 0x59452681a307f2 0xe1c12a89e903b2) (w 0x142404d86b91016 0x3be5ec84350ad6 0x1cfc21ac28f0ad5 0x151a2aec09b0e4a)))) (q (q (q (w 0x2a2456a808d10da 0x22bc5cf81e5132e 0x9fc2ae824115b2 0x46c12a82b503b2) (w 0xa342b5455d97b2 0x1c942ae87570b07 0x15762d587cd0136 0xfe42338a85074d)) (q (w 0x22bc0b381650492 0x202c42c87c717b2 0x1f34077855d0d72 0xb6c48c41678b56) (w 0x644467848b07f2 0x1ae442c81670e7e 0x26c07787c70aba 0x5142d587cd17b2))) (q (q (w 0x95c0cb826481df 0xde41bd8ae0828b 0x71c4f741678ab2 0x138c1ff89f28493) (w 0x233c0b0815f053e 0x1ae420f861110b2 0x9243ab856b0d6e 0x13045c4876d0656)) (q (w 0x6444be803f02ce 0x1e743c0873f051e 0x3bc12b809b0e4a 0x1f5a0b3c7c70236) (w 0x2f8a20fc47b037a 0xa34125856b100a 0x265c1638757053a 0x164089801f00fe)))))) (q (q (q (q (q (w 0x1c943ce878103de 0x119c08d82410136 0x6541ff83768983 0x227c2c680cd01aa) (w 0x1aac42c880b04ea 0x15ac35b86b90c22 0x6ec3ab828d0496 0x107c23384c1034e)) (q (w 0x65c0a2876d0aee 0x1c943c086ff02ce 0x241c2811b0136 0x3363e380ef02ea) (w 0x65c0de84b310e9 0x3345a687cc82cf 0x145460887cc819b 0x202c31c830905f2))) (q (q (w 0xa3c2b586b90d82 0x126c39f82db009e 0x26c392800f02ce 0xdde23b819b0236) (w 0x15ac3c383870f99 0x1cfc04d8725051e 0x26b41324387819a 0x1b0c2ed838713d2)) (q (w 0x1e1c3e6804f0ad6 0x95c392873f051e 0x26c06680ef0336 0x1f341c187bc870f) (w 0x1db41468b3b14a6 0x6640d383290eae 0x12fc5a08b170936 0x11dc1bb83870482)))) (q (q (q (w 0x3bc12b80cd0336 0x33608d809b0e4a 0x46c25f85ef0a11 0x3be27887c709be) (w 0x18240ed820913a1 0xa34027856b0d86 0x1cfc0d8809b0e4a 0x9fa0ccc0cd01de)) (q (w 0x23c41d24377839a 0x239c3de83d705f6 0x182431c81db034e 0x13c2b586c30d82) (w 0x66c5268bd906fa 0xa3c27887c7030e 0x3bc39f809b0e4a 0xe0e0cc8757019a))) (q (q (w 0x32c17d87f50f79 0x176c31c81050612 0x13c2b586c30d82 0x27d4055839d05b6) (w 0x9541c181d904ca 0x1f1c26f81990eae 0x3bc39f828f09e2 0x66604d8725019a)) (q (w 0x7664438ac30619 0x1b0c36086090c72 0x61c16d804f0ad6 0x66400785190de6) (w 0x1f1c077873f051e 0x1c9406684df09e2 0x1222066c11b0136 0x13c40b286cf05c6))))) (q (q (q (q (w 0x102c0c3819f0f8e 0x54a077c0cd0f66 0x17ac3e688b11282 0x254c12a8757051a) (w 0x51407782650ab6 0x3343d9811b0482 0x1f1a077c09b0e4a 0x66608d800f146a)) (q (w 0x277c0388be9100d 0x1fcc40589f1053e 0x1b0c35c86110bb6 0x1bfc3ab856b0d6e) (w 0x1cfc147879d0f02 0x26c39280b50eda 0xe0e06687b30816 0xe1e1138455132d))) (q (q (w 0x15fc0ab83bf0871 0x1bb428f83bf8b52 0xe1c0e6803f0332 0x27a4518817f04fe) (w 0x1f341c18255056a 0x1db42bb85eb0816 0xa3c06687b30236 0x26c39280ef0e7e)) (q (w 0x5fe278883681df 0x1ecc08d84bd0f8e 0xe0e3ab873f019a 0x202c0b2c40b02c9) (w 0x201a1c3c56b0d72 0x202c3f983d78816 0x1ecc1478386883f 0xe1e04d8725019a)))) (q (q (q (w 0x153c0d78a29094d 0xe2c09b89f30312 0x1db420589df015e 0x1c41c384e509e6) (w 0x176c2fc86090fe6 0x1adc36186b90d0e 0x1bfc39f828f0ad6 0x3343d9879d0f02)) (q (w 0x3bc055809b0e4a 0x1f342898152870f 0x28f42d585410ffe 0x126424f855705b6) (w 0x137c27887c7097e 0x26c39280cd0f66 0x3bc131811b0482 0xa043ab41538eda))) (q (q (w 0x16ac2cc8507053a 0x28420d84330f9a 0x13dc0648b5d013e 0x2c5c24f80210aae) (w 0x90425f8afd0936 0x104c13082630236 0x2a543de841f0db6 0xe3c16d876d0aee)) (q (w 0x54c0b286cf0cb2 0x1c9407780ab070e 0x3343d9840b0136 0x594367867f0e12) (w 0xe1c06687b302a6 0xa744c887cc8143 0x1d5c1468271125a 0x26c39281a70386))))))) (q (q (q (q (q (q (w 0x46c050840b0966 0x1b820a9c0cd0f66 0x1bb44f482b5077e 0x66449687cd007e) (w 0x70c39f840b051e 0x3343d9811b04aa 0x15dc050809b0e4a 0x2841c141658eda)) (q (w 0x107c30981528333 0x904259850f09be 0x17ac12587cd0332 0x46c0b28757051a) (w 0x26c39280cd0f66 0x1db405080ef0156 0x12cc28d898682a7 0xfc3ea81990482))) (q (q (w 0x1d5c14685eb0f9a 0x1c9406687b30236 0x3360a980a10136 0x46c2598b9f10e9) (w 0x28412a8283013e 0x2860778153019a 0x16ac05088d50e7d 0xa0c15a80cb0f9a)) (q (w 0x54c066825504fe 0x3bc055809b0e4a 0x2862bf81788137 0x217a017c381005d) (w 0x33645681bf11b2 0x1652077c1b11675 0xa8c30d411b8b56 0xd2c1a784a482a7)))) (q (q (q (w 0x5e62d589c282cb 0x6663cd89390ad5 0x1a1c1d7854f02c9 0xc2c31982838cbe) (w 0xd341a58349009e 0xe0e23381648703 0xd2423382e314f5 0x15aa1c3c34f0696)) (q (w 0xefe027830b0bfa 0x104e20085b913b1 0x299222ac5fd060d 0x2c31544898156) (w 0x276225ec0150026 0x26a260c5691732 0x111c04d43d187a2 0x1046208809a888f))) (q (q (w 0x26a1b0c3610135 0x10a404d442d885a 0x10ae215809a8853 0x26a218c4310135) (w 0x112404d442f885e 0x112e225809a8893 0x26a228c4510135 0x116404d436586ca)) (q (w 0x114e229809a88b3 0x26a22bc4570135 0xf3c04d444d889a 0xf2e1e5809a879f) (w 0x26a227c44f0135 0x103c04d416f82de 0x109e213809a881f 0x26a0b4c1690135))))) (q (q (q (q (w 0x5b404d417182e2 0x118e231809a82db 0x26a22dc45b0135 0x117c04d445d88ba) (w 0x26e230809a88bf 0x10ea21cc43f0871 0x10fc1b3443b887e 0x105621f841486cf)) (q (w 0xf4a0b9c43f02e5 0x5ac36243d3887e 0x118618d8b48887f 0x2ea20bdc18d02f5) (w 0x15e410e45078af2 0x13762b884dc843b 0x11fa284c5771041 0x12ec2a2447f801e))) (q (q (w 0x159228fc07d1076 0xd2417183070bfa 0xd2c141455d8696 0x11542b64283869a) (w 0x288222ac34b0692 0x23422d4595885a 0x13b4419408d88ba 0xd341a783490ae2)) (q (w 0x104452d45d98b6e 0x31422e809b023e 0x1c043a745fb82de 0xa3c14685fd8e6e) (w 0x17ee1e585fb0e3a 0x18ac25e82570fb9 0x31c05f8411081e 0x1152302c3a50742)))) (q (q (q (w 0x1eb42fd860505b6 0x16dc1e583790bb2 0xf2c41180390f52 0x16dc490852288ab) (w 0x17ee273834f0692 0x191e3d086418f52 0xd3c1a484ed0a45 0x3144ac46838f52)) (q (w 0xa0c350468d82de 0x11542db87990d06 0xb6c30246838f52 0xebc183836b0c0b) (w 0x1adc360865f0c72 0xd2c1a486830aca 0x11542db8799069a 0x17643d646838f52))) (q (q (w 0x1cda2ecc7a90d06 0x354027874f0ee2 0xa0c31c83b50616 0xbf435b86c10cbe) (w 0x17641e885650e3a 0x11543cc86470b6e 0xd341a583490f52 0x16ac5c989c288ab)) (q (w 0x191e28a85d98f5a 0x12fc0cf80411115 0xe0431987370616 0xd2c1a486470506) (w 0x15ac31d80fc8703 0x18cc35b868f0616 0xd2c1a482830706 0x17f43d640fd869a)))))) (q (q (q (q (q (w 0x15ac2d5828d051e 0x1f0439b43838aca 0x3543d6804f0e9e 0x18e41da81790616) (w 0x1adc360865f0dae 0xe043d080fd0706 0xf443cc871d05fa 0xd341a583490796)) (q (w 0x18143d645fd88aa 0xebc0bc830706d6 0x1b0432f86d70c72 0xd341a583490d6e) (w 0x16a41b288428c0b 0x1eb40b7803f0136 0x15941c185ab0e3a 0xe0e2fe84550c0a))) (q (q (w 0x191e1b0841108b5 0x16ac4e18b470db5 0x103c25e8a210f5a 0x11542fe864707f2) (w 0x1a0c1bc8a4e8d07 0x1ac034838317d6 0xc4c188830f00da 0xe0e2fe84550c8e)) (q (w 0x10438e816f0239 0xed418580fd0196 0x18e41a6834b0692 0x119c0b2868f0c76) (w 0xe44118bea82cb 0x1b4035806902ca 0x17f41898311061e 0x1ada1c1c7a10706)))) (q (q (q (w 0x1adc0fe46838506 0x1a6e0cd862a8d2b 0x1a8622a8a210bb1 0x17ba362c28f11b9) (w 0x1cdc25f8afd0a76 0xc1c31e85db0d8a 0x2ac06281130e3a 0xe841d1815d05b6)) (q (w 0x103c22e845b1166 0xe0c35084bd06f6 0xd2422a85fd0c8e 0x29e418343838696) (w 0x6f424d84ab05b6 0x2a3431581a70306 0x214406380c5017e 0x67c1a7834b0692))) (q (q (w 0x1e641c0871c88ab 0xe061e583d10776 0xe0c1c084bf08a9 0xefe14783be88ab) (w 0x204a2fec34b0692 0x15aa31ec1791306 0x1e6417e85150d06 0x1a0e31e87ad085a)) (q (w 0x66c0b78bfb0c55 0xa2c428874f0346 0x17f438e80c50d06 0xe0c1c084550e6e) (w 0x183c57c87de8703 0x1adc35f819f0506 0x16dc2fe85650e6e 0xf2c1e887990e3a))))) (q (q (q (q (w 0x148a141c34f0692 0x183c50f8307120a 0x1b0435f86870c72 0xd2c1a485650d6e) (w 0x67c22ac5b7069e 0x31414188508d07 0x1a0c39b85fd0e3a 0xfe44058ba48d43)) (q (w 0x18ac2ee881f0d46 0x1c7435081a30336 0x16dc34187370bfa 0xe043d482830692) (w 0xa0c2fd87a08507 0x1eb44f5874e8703 0xed40bc80cb01aa 0xd341a5865f0dae))) (q (q (w 0x1a0e0b781188bf7 0x17ec1da868d0e39 0x17ee1a6834b0cbe 0xdc38e85fd0e6d) (w 0xfe41d487b7018a 0x1b24183858d05b6 0x13c42bb85fb0c66 0x15942d587ad0eca)) (q (w 0xd2417e81650c0a 0x1ea414187a10696 0x1d3a01bc7990702 0xa340b2c7ad0f82) (w 0x3f42b2856b0b56 0x5921d4c5fd0e6e 0x1b5c1da817901aa 0x1cdc1d486b70cbe)))) (q (q (q (w 0xeec38e80fd0bfa 0xd2c3cc803707a2 0xe0c14187a1069a 0x5e201bc3810f52) (w 0x10b43d685ab1582 0xe0c14187a1006e 0x19d42028440806f 0xd341a485650d82)) (q (w 0xde01b80fd8b72 0x5963a78c210f59 0x1e5420085b90981 0x25143154283806e) (w 0x2ee21c0c25515ce 0x67c1794383833e 0x2d42179c2550962 0x9241c043a98b56))) (q (q (w 0x1c7420583a90f5a 0x1e541798737051e 0x9043d44249806e 0x67c38d84550d3e) (w 0xa2c38e87370962 0xf4124874f051a 0x14145b24249806e 0x1eb43d4803f0a2a)) (q (w 0x1c6c24c863d08aa 0xdc01e84b1033e 0x68c34d43818492 0x115400787a88777) (w 0xb6c4a783bb0936 0x2fb418383cf085a 0x1adc360865f0c72 0xa0c2b587ad0e3a)))))))) (q (q (q (q (q (q (q (w 0xd2c1a4863d0bfa 0x92401b8795007a 0x16a2124c3810e6e 0x20ec15c82838862) (w 0x104c49986728703 0xdc3ca84010b72 0x1c7414581648777 0x17f42b58bed02f2)) (q (w 0x1b040b2c0370f2a 0x18cc31c865f0dae 0x12cc39b82e3060e 0xdc3ca834b0692) (w 0x1cda209c2490f42 0x1eb40b2803f1092 0x16ac32f86d70d82 0xc1c2ae86330c72))) (q (q (w 0x1e541a5834905c6 0x104c12487a1006e 0x2df451084bc82cb 0x2fb43ca4413885a) (w 0xfc2094441806e 0x11040b283bb06c2 0xd2c18386330cbe 0x1e8401b879505c6)) (q (w 0x1eb20b2c3490492 0x18cc36b816502f2 0xd2c1a482e3060e 0x9243d080370f2a) (w 0x59612487a10c82 0x92643f8847050d 0xd3c1a5828b10e5 0x2eec347428782ca)))) (q (q (q (w 0x2bf425580410777 0x1ea45a08241034e 0xd2c1a4819f08aa 0x5941c389fd069e) (w 0xc4403580370f2a 0xc4c034806d061e 0x1d3c1e7896c80d3 0x1cdc2fe82870e3a)) (q (w 0x1ae0b2803900d2 0x1ae035842d0bb1 0x12ac3a781a713dd 0x1eb40348737050e) (w 0x198c2ff86dd02f2 0x1ac3cc8a7d0cca 0x1e541a6834f0696 0xde07e8165006e))) (q (q (w 0x16e420086970ac9 0x10dc4b2800480d3 0x1ae11f83170472 0x1b635c880b0b75) (w 0x158a07ecc0b0ee5 0x1c6c1a083991712 0x51423b85ef0936 0x68451f81cf04ae)) (q (w 0x67c42182b7056a 0x15ac30d86c282cb 0xe3c26f84cc82f3 0x68620587f3083e) (w 0x9d2143c40b1331 0x35435583b30946 0xc3e32f861106da 0x12a2188c3ef0fcd))))) (q (q (q (q (w 0x1bd2136c55104da 0x20ec163431380f6 0xd2e2ad883e8693 0xbf21a6c28d10a5) (w 0xd3e3b881c311ce 0x241a1c3c17d0399 0xdc4854399806e 0x110601b85d08827)) (q (w 0x1dfa22ac0370c85 0xdc03744a3806e 0x12f601b85de80df 0x1922260c0370b9d) (w 0xdc31644cd806e 0x172e01b85ca8abb 0xc522e0c0370b81 0xdc0184315806e))) (q (q (w 0x173e01b88408063 0x28ea154c0370551 0xdc31245d1806e 0x6b601b81ac8bb3) (w 0x27ea16fc03705bd 0xdc01945df806e 0x17ee01b8aec8067 0x1fc22fec03717c5)) (q (w 0xdc5ee45ff806e 0x62e01b818a8c0b 0x1e0a0c4c0370311 0xdc523461b806e) (w 0x18ae01b874c8c4b 0xc201bc0371239 0x103c4d4462d93be 0x18c422a46338822)))) (q (q (q (w 0xbf45be80128c63 0x1d6c01f84f509ee 0x1bba31ec03d08fe 0x9542b14641896a) (w 0xc8c12c80a88c87 0xfa41f6849b0336 0x19962058ba48c93 0x19ce208840f15f5)) (q (w 0x147a346cb1716c1 0x45a28fc17102d2 0x2442028c0c100a2 0x31456e811f16fe) (w 0x118c32086728d2f 0x7f43af4641801e 0x1a861bc86968d37 0x1b861e8852d0f75))) (q (q (w 0x10f402d80890135 0x9941bd80e70046 0x1a5c0a88119023e 0x5bc29687bb018a) (w 0x15dc3e986e104aa 0x10d439681d10eea 0x2612370c69b0d6a 0x11dc60e46ed80e6)) (q (w 0x2ec20b86530686 0xf9c21e8151018a 0x211c1b284630136 0x5bc376883b058e) (w 0x45a377c94504aa 0x144402d82fb0912 0x106c21e807301ce 0x56c09481168913)))))) (q (q (q (q (q (w 0x16c163883b01ce 0xec0074129908e 0x105c1a189690a8e 0xd94122845f0fde) (w 0x5bc244812900ea 0x2a40cd86528253 0xfa41f6848984ca 0x24422f8111022a)) (q (w 0x1bd60b78365048a 0x20ec37fc0e70501 0x5bc37a8847058e 0x251418d806504aa) (w 0x44408a84888deb 0x20ec16388470122 0x11341f783f30856 0x4a418d80650dea))) (q (q (w 0xf3c3dd87c50816 0x9544a286ef07a2 0x7440b7856512e6 0x1a6c35a84350e5a) (w 0x11c404b41118dc2 0x1aa204bc3150bfe 0x169a094c4f509ee 0x29cc0f74315885a)) (q (w 0x2fdc36081a70c72 0x1d9a1f7c2fb0ad6 0x92c3b443f38b72 0x11c61b28542889b) (w 0x11661b28459122d 0xe62244c3f302dd 0x1cd40c78233046a 0x6c4027872913a2)))) (q (q (q (w 0x1a6e24482c68733 0x8f421b83510009 0xa7434d883b048a 0x2ec412587bb118e) (w 0x1c82002c28b0ed2 0x1b0c30480050732 0xe4145877903fa 0x9d2002c6110196)) (q (w 0xa2c0d88005089a 0xd9404d40058c22 0x26c1bf8bce86a3 0x25e21bfc3c108ba) (w 0x1da2002c28b000a 0x210c21bc7bb11fe 0x16e40728720889b 0x12c4466871a81cb))) (q (q (w 0x1f2370c03d033e 0x232a377c16902e2 0x190a37ac721051a 0x1d4a380c48508ca) (w 0xa2c3f447098516 0x1c7614585668e23 0xf02392c4fd14e1 0x1aec4094737885a)) (q (w 0x143c27e87bb0b56 0x16ac2cb46bb8a82 0x1cfe17e80788e73 0x77c24583050a51) (w 0x21642748191046e 0x1b0c35c86a50c12 0x16dc3884305981a 0xc142b344e98aee))))) (q (q (q (q (w 0x48c09285fe860b 0x1ee42bb86988a53 0x16dc3a847438f6a 0x98c52182788e9b) (w 0xb0408e811f0196 0x21c23a7c29d0586 0xa2c18247578b6e 0x1d0e3a187688eb7)) (q (w 0x1d9614581b117ed 0x179414e894d0c49 0x92c2f08195058e 0x1da444f816f0aee) (w 0x1adc12084f10d6a 0x1a1c390862310b2 0x23d414686910d12 0x119c3a186f717ee))) (q (q (w 0x1ed43b2873b05f6 0x19ec39285428bcb 0x61c032889f068e 0x15c21f81ef180a) (w 0xb1c42182b906ca 0x1da42bb8c0702de 0x9ac390824109e2 0xeac3da8743051a)) (q (w 0x113221fc1a70ea6 0x227c34d818717a6 0x1d0c12084f10ed2 0x138442c87210f6a) (w 0x10fc2b586b70d72 0x1cec17d85e5034e 0x10fe3da87530eca 0x10fc2f2c31f0f75)))) (q (q (q (w 0xc7c3da443f8f6a 0x16cc20e83548c47 0x63426782de883b 0x13c43b488010906) (w 0xdcc1ba85a909fa 0x18ec55183b30836 0x1a24347868b10b2 0x29540d388f514be)) (q (w 0x1eec4f482b50196 0xbec21f82550c46 0xdce3da84670dee 0x10b40b8880f10fd) (w 0x265c3b48577180e 0x9544f480f11076 0x10fc31187ba887f 0x10fe1b987b10e86))) (q (q (w 0x133e22e833b0135 0x188e27887eb0ed1 0x15ac35c880b0b72 0x1d4c390828d0f6a) (w 0x20541634625887e 0x9cc0d3829d03de 0xdac1e480cb04ea 0x1da412585770d56)) (q (w 0x16ac0c387bb085a 0x119c2788623113e 0x1439d82410072 0x18443a183730f62) (w 0x216436185db0d6e 0x1ed42b586b91016 0x189421f8753051a 0x302c3b446238e42))))))) (q (q (q (q (q (q (w 0x16ac5c989548c4b 0x18ee20d842d0f76 0x2ff442185ab0f75 0x117404d83f906ca) (w 0x5bc163829d0c76 0x9043118625079e 0x10fc3a980050e76 0x163a183730f62)) (q (w 0x1cea1b9c25510ed 0xa3c39d443f8e12 0x1ddc15a85e48c47 0xa3c3a9873b04aa) (w 0x24fc17e45e5851a 0x210c16180570cfa 0x135451084c30e0a 0x143c59784fb09a6))) (q (q (w 0x90418f87bb007e 0x142f287210966 0x173a312c7b50e86 0x87424583e105d2) (w 0x255428385090c36 0x11a4235861d0cfe 0x1b2436786db0aa2 0x16ac43788c31482)) (q (w 0x1da43dd829d0aee 0x9140b58997058e 0x1d4c12a851100fe 0x189439d81910516) (w 0x1bdc3bc85e50e42 0x1ed427880050e86 0x5ac4cb843685d3 0x1ed412a8511048a)))) (q (q (q (w 0xf8617480050e86 0x117c2f2c34309f5 0xb9c0d6461b9442 0xa5424580d90132) (w 0x187442c827304e2 0x15ac35b86b90c22 0x150c30d842d0f62 0xa74226807f06ca)) (q (w 0x1c442dc83810d36 0x1da42bb84890496 0x1d4c26e87bb007e 0x1de439d819107c2) (w 0xba43da84f1000a 0xfcc21640998e86 0x13ec51084c305fa 0x1eec01f850f165e))) (q (q (w 0x12cc120876911fe 0x143da87430132 0x1bf43a9409985d2 0x2cbc41684fb0dea) (w 0x162425986cf0a1e 0x13c407285b90e76 0x1c12173c03f0f6a 0x151427d83651086)) (q (w 0xbfa1f0c03f165e 0x76c51c81a708ca 0x644027860910b2 0x1cec17e86c30d72) (w 0x122601f84b30ad6 0x117a1f0c3e10a1d 0x11341b1896902e2 0x2df451085a90d52))))) (q (q (q (q (w 0xb9c1f08489085a 0xb9e01f87210f6a 0x1cec2d480e50861 0xb9c41d82410572) (w 0x1ed401f87690aee 0x26417480050e86 0x163da82e9086e 0x1cec21a85af0d71)) (q (w 0xd8440640998f76 0x12640c38a6b110e 0x264002800f007a 0x16ac2b8858909be) (w 0x202c36186090f76 0x26639d84350d72 0x2dd411e825510fd 0x2df4094850f08fe))) (q (q (w 0x26428a803f05fa 0x1cec1478005001e 0x226c455878a8133 0x69c0e187530ed2) (w 0x1f7c26f85ab1682 0x3960028099033e 0x1eec28a803f0a09 0x67c3ef812901ca)) (q (w 0x1d4a072c0050132 0x264072828d05e6 0x90434f4099800a 0x1b845dc81bd0d26) (w 0x9ba072c00f033e 0x192422f426f807a 0x4a424a8c070622 0x38c08b80890a8e)))) (q (q (q (w 0x9bc0cd82630d26 0x9140b587690aee 0x1d4c12a8511128a 0x3c072873b0516) (w 0x2643908005007a 0xb9e26f878681cb 0x38c08b80890a8e 0x1eec0cd82630d26)) (q (w 0x9140b5899704de 0x3c12a8511128a 0x264390800501ca 0xa8c26f86ba84df) (w 0x3c31e87bb0f0e 0x1d4c3b4857701ca 0x68c0cd869304de 0x1d8a137c005033e))) (q (q (w 0xb1441d82e980b6 0x1a4c05d826f048a 0x140cd819f0346 0x250a137c0990e42) (w 0xfcc3dd83118852 0x1c6c5cb855b0f0e 0x9bc28c84df0252 0x1401e800f0ed2)) (q (w 0x26607280990e42 0x2c5c16d8b830451 0x8b449240e5893e 0x2cfa114c4990a82) (w 0x904114826f89be 0x16440cf84bf1682 0x1d4a1b1c0050b56 0x137c1b28711108e)))))) (q (q (q (q (q (w 0xb1c11785410a8a 0x15c42d5859102de 0xf8604c83630e76 0x1b0431c82e701c9) (w 0x1644147804f0e0e 0xd8c39d80050b56 0x301c1f040e58132 0x2c5c2b880e50e42)) (q (w 0x4a42f740e5800a 0x3be14580ee85cf 0x2bac1f0c7690ea6 0x12642f7855f039a) (w 0x8f441d826f0e76 0xd8c00285ab01ca 0x3b414240e58132 0x20ec1c3884704df))) (q (q (w 0x9ba21bc23d048a 0x12842a2426f8566 0x1f460383650a8e 0x9be21b838704de) (w 0x137c2a0822d14a9 0x5bc390828f0f0e 0x9bc15882c70e76 0x1a4c21b85910ae2)) (q (w 0x39400281a30336 0x15c4603809906c6 0x9be077876881cb 0xd8c39d80e507c1) (w 0x9bc39d40e58132 0x76a137c09906c6 0x28c40c382c3172a 0x1b1408380ab0196)))) (q (q (q (w 0x176c304820f02ba 0xa3c21a804f0d86 0x301c0b7420f8e42 0x10de1fc845e87c3) (w 0x10741aa8ba30836 0xb1c5f2853d0f62 0x16ac072820f07c2 0xd8c39d826f0ea6)) (q (w 0x117a072c0990ae2 0xfe41b286d713ca 0x15945d18c070d6e 0x113642385710b56) (w 0x83c1f080e5053a 0xd8c39d826f0ea6 0xb9a072c5ab0ae2 0x91443d81cd0142))) (q (q (w 0x2640028241047a 0x3943dd82b514aa 0x150c0b98360841f 0x15fc09486a907c2) (w 0x1f428985171162 0x2a0c00287690aee 0x1eec10782b5058e 0x188c495417381ca)) (q (w 0x16e42028afd0e42 0x5cc0b8808502d6 0x1da42bb820f058e 0x1407287bb056a) (w 0x22341cc827482e7 0x1844304880b0362 0x1b0c35c873b051e 0x1bd457e87210d6e))))) (q (q (q (q (w 0x2140b585b9080a 0x2163bc824502e2 0x10a422881290a85 0x5a403e8513101e) (w 0x14042876907e6 0xa2c04c80e50f76 0x4a616281730ea6 0x22b45dc81b90d25)) (q (w 0x224a107c19f0d3e 0x5a403e880f08a2 0x83c390828d025e 0x2d0412087690aee) (w 0x214094873b097e 0x1d4c04c80e50f76 0xb1a042c00502e6 0x4a625f824102ca))) (q (q (w 0xb1c14e88ed118d 0xd4c24c412f8516 0x10c42978533163a 0x8c441d82c10702) (w 0x6c414583f3025e 0x1da412581290e76 0x26407287bb010a 0x160b98753000a)) (q (w 0x21624b83390a7d 0x47c44182270115 0x94015869f0dc2 0xf4258819f0936) (w 0x202c3cb87688057 0x2662768b3e8117 0x16dc2b2808b0d71 0xc5a002c0050f72)))) (q (q (q (w 0x116a045c7f90506 0x9f2072c41b06b2 0x194a05dc0bb01c6 0x9942af8257116e) (w 0x4a61c1819f018a 0x1f64097c7a70ee9 0x1f62107c4bf02e7 0x1a7c3dd812f0482)) (q (w 0x12c4094803d0e36 0x8ec0e74129833e 0x15434f894503e6 0x194a097c19f0012) (w 0xe0c0cf812f182e 0x5cc10783850252 0x5ce60587748253 0x1eec062885107a2))) (q (q (w 0x16d2094c19f0252 0xe8c60a811f0896 0x28c401c8c0707a2 0x2ee412b865300aa) (w 0x9943ba8577115e 0x1f620f9c129018a 0x15dc0f984b30d32 0x7ce3ba81290fa6)) (q (w 0x15dc47e835d07a1 0x90444187d912e6 0x7cc0fb8231062e 0x95c3ba865300aa) (w 0x4a43e98bb904ca 0x301c1e841f3818a 0x15dc11dcadd041f 0x31445781290eea))))))))) (q (q (q (q (q (q (q (q (w 0x15745d041f383e6 0x14b4278865a84df 0x1dd213ec2e30816 0x1eec09487d312c6) (w 0x1024266412983e6 0x2c41c485cd07fa 0x28942a7846b003a 0xb8c2418a970916)) (q (w 0xa0e205838e83e7 0x1fcc094872d016a 0x1cb42c1875e85cf 0xb9e17386b90252) (w 0x1ae4405881b0ee9 0xb9e17182e68673 0xa340848aa904e1 0x9040d38afd0082))) (q (q (w 0x1dd412580b51682 0x17cc30981290e5a 0x4244b982ea8213 0x426094872d0d72) (w 0xd8e3ec89730cc9 0x90411484df07ad 0x202c1b184bf1682 0x2d40cf81090fe6)) (q (w 0xb9c094872d0fa6 0xb6c53b41098ebe 0x216440584830b1a 0x13c4233856b0d72) (w 0x16401d824285cf 0x12fc57e81b9162e 0x90e0b382411682 0x176c1398aa90205)))) (q (q (q (w 0x1adc36180d50c22 0x1f4c173856b0f8a 0x1dd42bb824b0486 0x1cb414682630156) (w 0x59c120875f0252 0x1eec05f80c70ca6 0x2ab408242438212 0x176c42c83ef01aa)) (q (w 0xf2c36186b90f8a 0x13c423383f30ad6 0x12fc42242e7851a 0x90c1ce82e70fa6) (w 0x2ac3ba824102ce 0x2fc063865304c6 0x1eec3af81290e5a 0x25cc50142438212))) (q (q (w 0x1cb414682430fb2 0x90e3ba875f0252 0x1f644b984ed0885 0x15dc3af81290e5a) (w 0x177c24142e78eea 0x1f4c08180b3015a 0x69c1638b4102ba 0x3543d78275053a)) (q (w 0xe8c16d83cb0f8a 0xfe41ff840d074e 0x176c42c880b0b1a 0x1adc36186b90c22) (w 0x22bc2bb824b0e1e 0xb9c50685b90482 0x4243dd87750486 0x1d7c094872d051a))))) (q (q (q (q (w 0x90e0cf8b168213 0x1cb414681090ad5 0x8a2084c1290ebe 0x1f4c0cf8b41097e) (w 0x424114c4df09e2 0xb7a084c2e70482 0x90411442e783fe 0x2fc47c86528453)) (q (w 0x4240948a31018e 0xbec536889e86c7 0x151c2a184b309fa 0xe9c340870087af) (w 0x1abc57d82f709aa 0x2b6c22c83d71812 0x2b3413187d306fa 0xd8c0c3819f033a))) (q (q (w 0x1cb41d58a950f76 0x15dc12081090252 0x1d343ec8c0b0452 0x306427d42298eea) (w 0x6ec16184630822 0x2b34063865311ae 0xde41e58c1b171a 0x9543e9852d0f76)) (q (w 0xec2a242f78212 0x12fc12182f315ee 0x904084812905ee 0x14dc57b887e8487) (w 0x954094824306ca 0x29843dd41298212 0x8bc29684d909b6 0x1f4c2a385430966)))) (q (q (q (w 0x5c44048365058e 0x8a43e281290492 0x9543a687d90482 0x1dd460585770212) (w 0x4a61e688a48213 0x3fc0af81ad03b5 0x3fe09d81390166 0x2b4083815f0359)) (q (w 0xde0d480370946 0x1b6209dc34700c9 0xb1a114c14d0b96 0x7ec2e7424382de) (w 0x3c3a242f783fe 0xf424c43638962 0xf5e11c88ac879b 0xec21f0c571180d))) (q (q (w 0x1e206bc37501ae 0x147c22f43b1807a 0x117c0ac843c87df 0x117a18dc31b06c2) (w 0xdf416b43fd86d2 0xccc19783068813 0xf2c1bc87368667 0x120e02b891688b7)) (q (w 0x1442244c1ef019a 0x1474374449f84aa 0x232415a832505b2 0x1ddc05d8197033a) (w 0x70c24f807504aa 0x127a017c71f005e 0x1c7c01781ef00ae 0x1adc2b2402f8386)))))) (q (q (q (q (q (w 0x32c24fc2fb11b6 0x2dcc15a88be8943 0xf5c06644a384aa 0xf5e1fb8652819b) (w 0xba1fbc4a30211 0x130e1fb841d883a 0x39c13d88bf00f9 0xc5c160897a89b3)) (q (w 0x1362244c48909b7 0x245a26cc489037e 0x1224066805703ce 0x15942a4882a83cf) (w 0x14042d888ef09bb 0xa740d381090a03 0x95425184890502 0xc6a282c4d9005e))) (q (q (w 0x24d40138065068a 0x211c1d5802788b2 0x47426182810582 0x95425184d9022e) (w 0x2eca18dc1e7019a 0x45c0dd831b0176 0x33424484d903ce 0xe34002431b8a0a)) (q (w 0x1ae436b87f31722 0xe2a1c6c5650d6e 0x1b5c3f984031722 0x130e2b286b70d72) (w 0x16cc1e9838d0f6a 0xe3601c80ab018a 0xb1c42383cf004d 0x79c08e81170482)))) (q (q (q (w 0xe3425180cd09b2 0xb1c0fb84bf053a 0x79c08e81170482 0x42401780cd09b2) (w 0xe426140278946 0x237c14e80050b66 0x47412a891b079e 0x13640f381170156)) (q (w 0x33601783f7019a 0x1f0c280829d0501 0x12240d38255019a 0xbc013831b09b2) (w 0x211c142402787ee 0x33601381e300ae 0xb1a0f1c98108c5 0x22b408b41e784f6))) (q (q (w 0x217c493431b90be 0x38c05e831a871b 0x12260cb802687ef 0x128e0b783d1023d) (w 0x211a261c19d004d 0x13660b7824306a2 0x2e6c20e83d106ad 0xbc01c8971004e)) (q (w 0x10e40b7435787ee 0xad435e8977058e 0x12244f78652883b 0x7941fb84c306ae) (w 0x2ec5ce41e5804e 0x22fa0f2c02703ca 0xc5c03e81f504f6 0x1f8c456838d1146))))) (q (q (q (q (w 0x16cc20e865284f7 0x31418d43578646 0x19c41ab849f0196 0xd5e1fb802f1236) (w 0x39c20ec2630635 0x9c0fa81a706ae 0xf5a0fac27b07a2 0x1fe400b834b10c2)) (q (w 0x19c40fa8241047e 0xfdc017891b064a 0x25ea0fac27b07a2 0x136c43e427b8566) (w 0x7d20bec02702fa 0x7d60be8027033a 0x7d426180bb0d25 0x9a0bec1e502fa))) (q (q (w 0x78445681e7083a 0x218a0f0c027037e 0x7443258667030e 0x102c48786aa83cb) (w 0x19ec42684f10aee 0x192c333846703ca 0x744261867106da 0x5f40178027030e)) (q (w 0x118a05dc4890176 0x10f41f3884706ca 0xad4191843a82fb 0x15841e48029079e) (w 0xc6c1c6828510ce 0x3ac46488e70072 0xbc0f0827b0176 0x43c2414029804e)))) (q (q (q (w 0x9c01481ed019a 0xa61b28090804f 0xbe148854d052d 0x2ee2a885490529) (w 0x33609281210b9d 0x542087c16d03c5 0x20d20f0c255079e 0x11e410141e389fa)) (q (w 0x216c2b141e588f6 0x134411741e788fa 0x12fc1b285450a8e 0x7d6440879683db) (w 0x1632101c6ef058d 0x18742f486c907ba 0xf8c51942918c42 0xa46148829507be))) (q (q (w 0xd420fac5ad03e9 0x1bbc10188430b42 0x4c42c642978a26 0x183436782990426) (w 0x19ec342867f0c3a 0x1a0a098c577090a 0x11c2ff421387a2 0x15740698aa08637)) (q (w 0xbec4f383b30f36 0x12a411081b681a7 0xf2c53a4221894a 0x10c441d85428697) (w 0x1bbc22f43578b36 0xc5c101438d901e 0xf7612d8b5487af 0xfc41d81570b51))))))) (q (q (q (q (q (q (w 0x90c1b9883a87bf 0xf8e14789d686e7 0x274a1b9c2b506e5 0x20a441243f7880e) (w 0x93e1278b42883b 0x6600c801d03b5 0x153c1b884ef0315 0x62e20d8198803b)) (q (w 0xa7c13a80b3006d 0x41435b86110496 0xe8a01bc6c30bb6 0x3e20ccc3790796) (w 0x23ca0edc37d06f2 0x12c1544439880a 0x11e620d845e8877 0x14a20a9c57902a5))) (q (q (w 0x120e2bc8295090e 0x2efa242c3cb11ed 0xdbc2ff44898446 0x1c8a24fc38906e2) (w 0x208a252c7210796 0x20c08344c38796 0x1b0c2ed804b0616 0xbb226dc6c10c72)) (q (w 0x1212176c2cb0c62 0x10c418b448586f2 0xf5e21883d689df 0x21640c9801d0711) (w 0x1b9200ec2e30fe6 0x1b720c9c34f0386 0x70e2108599181a 0x169a1a7c6b70e39)))) (q (q (q (w 0x1492210c20309de 0x1972277c5b709da 0x1c4c1b685b709da 0x1cba280c73d0e8a) (w 0x13b447d4505809e 0x22443e81ce8a1f 0x2cbc1b3885d00ea 0x2c2c1dc43678a8a)) (q (w 0x11ec16c43b995fe 0x2c00982d485b3 0x10ac41d447b802a 0x10ae28f854708be) (w 0x6e185801b060d 0x1a8228bc5ab07e1 0x21228ec3cf02de 0x147e007808589ee))) (q (q (w 0xeba29ec23714cd 0xa2c20e43af8aaa 0x203c2288356883b 0x266a1abc6ef1162) (w 0x1524495453f9566 0x16e420e84050516 0x160e2a48c068aab 0x77410c82350b9d)) (q (w 0x37404a88550602 0xfec203855d0bda 0x9d40a586c30c12 0x1adc30888c70362) (w 0x25617d828b0ad6 0xe2c00c824f0005 0x18440d882fb012a 0x1fcc36186090d6e))))) (q (q (q (q (w 0x1c64145856b0d72 0x11b4237854f0dbe 0x106c08d40038aa2 0x129422d83c70e5a) (w 0xc39082fb0e46 0x1b5c25582f90aaa 0x1adc2a486110d0e 0x6c4145856b083a)) (q (w 0x6614586068007 0x2f2c304828b0731 0x1b0c30886870bce 0xc0d8828b0d6e) (w 0x2ce2001c28b0ad6 0x1a1c1a740958516 0x25414583b701bb 0x6440c8380812b))) (q (q (w 0xb1c3b580ef0f8a 0xa74412846502de 0x18441458687076e 0x6c400185550d2a) (w 0x6429f87be8033 0xa2c0d888bd0f86 0x1b0c30489ce8033 0x6c400c828b0832)) (q (w 0x16dc181852681df 0x1afc30784ab046e 0xa2c20c86b70d0e 0x6600c80ef0362) (w 0xa2c2ea86bf0acd 0x47404f811e81df 0xc840658ab88237 0x99c121829d12c2)))) (q (q (q (w 0x2ae210cc16f03a2 0x864122883b01d2 0x8660b783cf03a2 0x1554001828b12e6) (w 0x3742f3424f8032 0x774020811d0196 0x3bc14e82c70462 0x6c4145824f012a)) (q (w 0x15540b78019079e 0x37614588ed0006 0x2541b285b70ee5 0x27dc18a829d1086) (w 0x5bc04d845d0676 0x3742168003079e 0x75a04ac5550032 0xa4c2c68207040a))) (q (q (w 0x185c30f880b0baa 0x92c0d888c70c26 0x14d43fc40ef8aee 0xc5412185a90afa) (w 0x11741fc80ef053a 0x10b41e7816f0136 0x374001828b012a 0x133200cc5550032)) (q (w 0x2561b78bb50be2 0x162c264840d04dd 0x3762bb89470b12 0x37208ec2350d39) (w 0xa7c35c880b0f2e 0x27040d886110f16 0x6413385770d6e 0x8dc08e40dd8516)))))) (q (q (q (q (q (w 0xb3416884a8823b 0xa2c06e856c849f 0xc060cd802c84df 0xe92181c1b70955) (w 0x8040c2433b85a6 0xeca0dcc47d0372 0x2b41ba809d0cd2 0x117204ec2530246)) (q (w 0x18fa100c3cb085a 0xf5c49e434f92e6 0x25cc1b7c2b515b2 0x1d7407e877311c2) (w 0xede3ae82550f72 0x1b3c32c867f03e5 0x7ce20584f10b1a 0x1ac2d4822d0405))) (q (q (w 0x7a42f743c7885a 0xe0c5838243002e 0x178c480872b09be 0x102c1e387c306da) (w 0x7a60cf82650156 0x11b430e89e30d39 0x23d406c86550956 0xf3c3e1894b05f6)) (q (w 0x184c34482790e9e 0x73c0f589a30342 0x210c15b816500fe 0x99405581e9053a) (w 0x69c0f987d1033e 0x92c133878d0e16 0x1dcc2bb8591076e 0x1caa06cc7b90816)))) (q (q (q (w 0x2ac02b8853051a 0x5960cf826503de 0x1f4449784671465 0x596205836d02ca) (w 0x32404f80a30f91 0x99441881ef00ae 0x10b429687d1033e 0x210c16081650f86)) (q (w 0x17c018409f8f72 0x27c409e83e509ca 0x176c2fc87f3083e 0x1adc36186b90c22) (w 0xcac05a828d0ad6 0x2d7c395821702ba 0xc541218203058e 0x102c3b983b700d6))) (q (q (w 0x2d41a640318f72 0xc743f783fc80bf 0x22fc18b808b0862 0x17c395816f0486) (w 0x36404f80310f86 0x1dcc2bb83b70496 0x1952018c7b90816 0x1ae146866d061e)) (q (w 0xc63b98c0b0061 0xadc045c1cf1061 0x90c395409f9086 0x10843e1823900d6) (w 0x2f1400b809f062a 0x3f42bb825904ae 0x99c3dc80310ab6 0xc63b983b70496))))) (q (q (q (q (w 0x1f642bc834f0f71 0x1f42018c0310ee6 0x267c39f409f8a5a 0xac34f82f1079e) (w 0xd8c01e871b0936 0x74404f819f0fbe 0xc43b985770f72 0x1fcc141402b81fa)) (q (w 0x2d42b582e30d72 0x1cac14687b90fa2 0x163204fc3b70056 0xb6c2bb840b1422) (w 0xd8c01e849b09be 0x2d404f819f0fbe 0x1dcc0e8802b0e56 0x2142015c0310f72))) (q (q (w 0x22bc34b4031833e 0x54c3618812813f 0x117c19e849c8147 0xda206cc39b073a) (w 0x36422e809b0822 0xb1c18b823f0862 0x1bbc089886481b3 0xa740bc413d858a)) (q (w 0x28c3ec813d01b2 0x98423b872b051a 0xac2bb8b6f018a 0x1f62051c19f0ee6) (w 0x12c426f85530f0e 0x5c14688b71562 0x157c12c872b0f86 0xc413283d10796)))) (q (q (q (w 0xac0cf80a3028a 0x1f4418f87d88147 0x54e02a84a281b3 0x1ebc366829d0841) (w 0xfe40cc87c309c2 0x1ae4308880b0b1a 0x92c06c856b0d6e 0x28c49787730aee)) (q (w 0x54c395828d0ab6 0xac0a28259002e 0x216454788ce81b3 0x1cac146856b0d72) (w 0x36413281870476 0x1f443b98577115e 0x36601580a3125e 0xb640de87e103c9))) (q (q (w 0x8043e182fd0aa6 0x1ae4405858d07f2 0x24bc2bb813d0ad6 0x9845b780bf018e) (w 0xa3447f87d904c6 0x1f4406c80c50e56 0x28e3b9802b0146 0xc34124807f06bd)) (q (w 0x173417d80450f86 0x1c2c2a882530442 0x18e435b868702ea 0x181430182f30d82) (w 0xffc557855d0c9e 0x15e45d1840d0f1a 0x74449789f505b6 0x1ae4405889b09be)))))))) (q (q (q (q (q (w 0x1dcc013872b0aca 0x2dbc13189730fb2 0x28c3ae825506de 0x37c08040458056) (w 0x22d4091812d0096 0x225c14c85cf036e 0x7e40228507043a 0xbcc4c585f10c06)) (q (w 0x226c557892f0c0a 0x187436b85db1016 0x1b0c35c83ff081a 0x6ec2b28ba30d6e) (w 0x2dbc131897302ea 0x9541b787d90af2 0x7443c6870b0156 0x9c395802b0ee6))) (q (q (w 0x1f42015c0a30eba 0x1f640158885063e 0x954051875d06de 0xae07e80a30eba) (w 0x1b0c35c85c90c55 0xac3a2828f0f1a 0x1d14147856b016a 0x20da022c7b90056)) (q (w 0xac3a287d1125e 0x77410485888097 0x28e027828f07c6 0x8cc2e381430881) (w 0x1cd40c78321046a 0x13c394839913a2 0x1b0c30485db0362 0x15ac35b8611167a)))) (q (q (q (w 0x89206cc28f0362 0x28a411981af0912 0x6242a7862d0d0e 0x2bc1c584e509e6) (w 0x1dcc205841f026e 0x18243f980b500e2 0x1b0c35c85db0bf2 0x1e34385856b0d6e)) (q (w 0x1ee40158745051e 0x1bcc25685a881bf 0xb6c15a842d13de 0x16e44b984df125e) (w 0xa1c20f838f0f86 0x1ae43f9840b0cda 0x2d40158745086a 0x1ee4022875d01be))) (q (q (w 0x12602489e0808b 0x26ea06fca350fa1 0x4340d0809b0cc2 0x2f3400b8a310156) (w 0x102c2bb80df128a 0xdb4123808f0ee6 0x1f0c12182270196 0xad44f789e915ce)) (q (w 0xac0b782551842 0x5c0fe875c802f 0xac3a2856512e6 0x77c04985fa811f) (w 0xa841038205179a 0xb6c14a8299093a 0x6a401e849f0a52 0x1d143c6870b0362))))) (q (q (q (q (w 0x37e12584df0056 0x119411883530939 0xe24355824305b6 0x9c40a58095053a) (w 0x1e342e480df04ea 0x137c3f9861d0c22 0x92c01587450516 0x5c3ae872b0ee6)) (q (w 0x16344b984e509e6 0x1dcc20585771036 0x1d7204ac72b1016 0x21ba00bc0170096) (w 0x1f4400b87d912e6 0x1b0c30486b7012a 0x3f404786b91016 0x1f9438e40178e56))) (q (q (w 0x11400b404b9036 0x1ff45dc40178f72 0xd041a183a0808b 0x2560628bd6811f) (w 0x37e06380bf1151 0x2c61b880b10715 0x2c5a07ec28d1275 0xac3a24101897e)) (q (w 0x1ae44058914821b 0x9741bb41238222 0xb4c24d41378022 0x90c0be84d8827b) (w 0x50e0b786ed1076 0x46e003805b0235 0x151a0a9c22b058d 0x257c24d416588b2)))) (q (q (w 0x5f6260860482f3 0x90425f8af70405 0x6a61b08bda831f 0x176c14780b511b9) (w 0x4243a384350d86 0x2b436241bb8f76 0x1c3c4d880430bbe 0x28c43af41e5851e)) (q (w 0xe9c3e2849501aa 0xdec08380ab0332 0x13d457d804f0d8a 0xffc0f287d309ee) (w 0x137c2c683f9081a 0x21642ed81bb051e 0x10d436186b91016 0xf4c1090e8e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,684607623412506665),(2,1736788),(5,128657491853445),(6,131957033074791),(7,132506789388390),(9,128657491853459),(10,128657491853475),(11,16107864176),(12,60480052191273),(13,99143871148965503710101574),(14,1032472521535536170470050308102),(15,55531914076165),(19,12282306713),(20,72844274606351017906864224),(21,16107511920),(22,108312969625746),(23,1414164371814563866),(24,1031443076219216020),(25,25993897577256564964868112),(27,62641208086491853147315874918983401480),(28,1630311),(29,1144045712696524903),(30,15369789542),(31,140203907735654),(33,10330428905398617710597),(34,125355601109139),(36,10920724715757591797777),(37,576507485507477545),(40,720660063086321797),(41,1044928033289543813),(44,83572548509828),(45,92368641532036),(46,92369178402948),(47,414379000178597913),(52,6510256148),(53,36876037919385274512982041),(54,25300967521),(55,1823983139865886726),(56,186923084324884),(59,1085497267938001065),(60,1071984269831225446),(62,11678236816),(64,180324605132817),(66,8892402627798036660429),(69,450662768808769832755271868519),(70,999920078052008032),(71,1067471873238515917),(74,117108861214744),(75,37726371503357715204032227153418223024574346346500),(76,8590975089),(77,999917878492004448),(78,3210048753236648837139),(79,68916741670833345585684628),(80,140202430808208),(81,114858873912409232916135961),(82,963870387829194903),(87,1531274456545304595),(88,186923151433747),(91,1531274456545304581),(93,1414184712981143578),(97,7969952794534355280005),(102,262466260354309251631188934662),(104,10330428913095131996180),(105,465527215438967893095715708209959012941849),(107,1540282755446136851),(108,3800326546998895517702),(109,84022521422228299733729303),(110,13909421548958114045993),(111,1144031415287169173),(114,990910671720538193),(119,31133234335241880054718505),(121,819742003801809042),(122,963857191877664914),(123,963870386419859607),(124,963870386419851410),(126,391847256133091353),(127,27040947121674773629075971189352133175983135129612),(128,1085496718181867684),(132,17047036030),(133,8590819387),(134,16107044904),(135,65289668897451092026204256),(136,206725232705577),(137,10805747849),(141,7969750132551123624080),(142,311994441502340580533862645766),(145,9371522519474176270377),(148,8449577176790941769861),(151,72846340952448842677133415),(152,32644723813283079477608484),(155,7010587002410225524839),(157,15905955972),(158,70126147164337937719640196),(160,84626873556996129510555656),(161,628946385707562271835904221280),(162,11342733460),(163,11585104749882079698967),(167,963858841145106578),(168,7969961814379671527572),(169,96768768663712),(178,72846488539938621528342624),(179,132502493880422),(180,10805829728),(182,88520954880096),(183,10805780576),(184,10805715040),(185,17046683745),(187,1056826),(188,70126147164367078200590500),(189,124825317383255969558241315),(190,32946549295694778917322758),(191,55531041906729),(192,10330428905398147923985),(196,262470491963644306756775067654),(197,1004359347591594040),(199,72846230096351712607666272),(201,1031424931324428390),(204,990910129816895584),(208,15385615971959326810132),(210,925788),(212,8892375604549393973344),(214,163424709428498568361369796612),(218,925781),(219,10846928735012546469922),(220,8670771451595771379875),(221,1144030862040629273),(222,92919941062758),(224,96218610196582),(225,38690312250149843272925215),(227,100616522457190),(228,100617059360870),(229,819750800968704165),(230,783718705347706983),(231,819750800901554279),(236,446499651724760398250046744539388381962248),(237,959382731321753751),(240,968374535467466848),(241,8818120195063262576688),(242,484608618627312876889545055005451854544921),(243,8670915568432913350819),(244,628946386481929172624559308825),(246,5152328795644510462875233386553440),(250,572019281995743291),(257,104465417224288),(263,119311307055226),(265,959350843336982624),(268,51512737165456901942835395104266969129),(271,1044959371652808806),(272,886453927976544622506294968354),(276,262472306053458114634186244119),(279,1144045712696664167),(289,104465417052256),(292,968374537145360528),(294,7971754517009027084520045758431236),(295,196819494133798),(308,3121265),(310,13208332666024256495639),(311,576517381112127529),(315,562185021781502156762055163576728391442457),(317,100616455315609),(318,827477),(328,36876222436368906514292786),(331,9408924976508204089440),(333,12013568054),(335,11437247068867953811497),(340,14462819345579271913478),(341,103370168164055398719610962),(356,89070240825411),(361,108312768168068),(362,109412279795844),(363,116009349562500),(367,32040260867452464355491846),(368,1071984269830963302),(371,250091091312504562877768810502),(372,415996216099426105089445724292),(373,206716776407065),(374,32040223973972566092587012),(377,125906363687014),(378,116561924366468),(379,222852179097177081185350844422),(382,1753287),(383,1071980969417031782),(384,125907303178386),(385,7261830580099658199337906934710306),(386,576522881488846889),(392,9408965510004562772064),(393,131953274978463),(395,11879653534),(396,112710814679172),(397,2150158270166174160949852086804486),(399,1040485),(400,93695551328666912121233430),(401,120407396073604),(402,129203489095812),(404,1053968221517553861),(409,180327222452294),(411,122610379292876),(412,1697996706086371413),(413,65289853518010367826083972),(415,576528379517116452),(420,132503903142046),(421,990910129817288800),(424,8892330561403274535008),(426,6752084861555900661847),(427,1148550411969634400),(429,15237393443291700338707),(431,12396716473473078755344),(432,132505178579040),(433,1049464614775734312),(434,132505178087520),(435,596759038581929365039051759713),(441,1148550408412799072),(447,67103352950442243128557664),(448,1148550412103983200),(449,125905424031891),(451,783718705347731559),(454,9408924967162623950944),(457,1044961022195704019),(460,732891635532022648989645217815),(468,1040476),(470,1022577162761888688517029486633),(471,36875853483470836132790322),(472,1071984270032552038),(476,534854781218009700555769913480),(477,197367706468360),(478,1860040527677186103),(479,43985163067417),(485,119311441764448),(486,1062977070777532518),(487,119311441272928),(488,119311307055200),(489,119311374647393),(494,1126025815018365091),(495,9408924949567551758438),(496,1040481),(497,1333088032240467993),(498,15238541878790879404052),(503,72846340920951686522781792),(504,8590688315),(505,6510043192),(507,1531283802394566676),(516,117112149655684),(519,121510733455456),(520,121510330736736),(521,31133492715769044853112836),(522,121510666272865),(527,229255422844948),(529,12913153249393756520478),(530,84628238719637076710694920),(531,122610245099616),(532,140202699612256),(533,596758434119190718152421720160),(534,140202699579488),(535,122609976205408),(536,140202699120736),(538,25233268761),(539,999913477223743581),(540,1585337444088807449),(541,118479416078985396119216134),(542,1144036915530088606),(543,954863187835650105),(545,576527829760925721),(546,576520132441538585),(547,122610379333728),(548,122610379268192),(549,122610378874976),(550,8892190931672884043838),(551,122610110439520),(552,122609573568608),(553,121510599204960),(554,1783483732595408962),(555,121510061940832),(556,8892308039558390743136),(557,1148536116775272544),(558,999920078052130912),(559,999920077515260000),(560,72846414752968926645887181),(561,990910679237263456),(568,8892402629993502482528),(569,1080995317913337959),(572,990906277969002591),(573,128657491853511),(575,77077913394051556247404646),(577,52174774963043872127941037995356897284),(578,8377167544905055431580227796926519),(579,1414200106143932451),(592,680113919390048294),(593,959350843202666592),(598,131407277252710),(599,128108406833255),(600,128108473950310),(601,132506788896870),(602,132507192090726),(603,140203773485158),(604,140203772993638),(605,132507191599206),(606,1765436344710070278),(608,1841997538375368710),(609,999917329072046176),(615,999917878290677856),(621,13909160314338921332753),(622,576528379651350566),(624,15238159079419756863513),(625,195720251220009),(628,508966135480639529),(629,208915800137805),(631,202317723713584),(639,1612350796187099206),(640,8855401018070020038696),(642,819747494782246921),(644,4722852905718221520922),(645,7748454928088090540812045057474662),(647,576522880885063721),(648,824256598612508774),(650,1148550411500175462),(651,8523579451),(652,1085497267937640550),(653,1085496718383169638),(654,1026938926835900512),(655,8892402626148567720038),(660,262466260354309245034119086084),(662,8188108885),(670,13577380161132323184681),(681,9408303396186004840473),(686,1769972933713297474),(701,2576128491667288936085706539925510),(705,811105),(706,104465886863513),(714,1148550411902967904),(733,25502294113),(735,14351864145614343290884),(736,1751958535203815490),(737,14499438098204019703812),(738,14647012050794166001670),(740,229253878980613),(741,1806001730732261442),(742,15089733908562725355524),(743,262470491963644309505084358662),(744,6288279868767549849566289473118233),(745,8590819420),(747,10920981429183024668677),(748,38083487868848175575072774),(749,3547417),(750,1657395039200477225),(752,3800484181233398898723),(754,130307833233629),(756,1896082519909613618),(757,8523522104),(759,129757943210147),(760,3350807),(762,3514649),(763,1711438235333173349),(764,3547421),(766,51509674088281491799233474916081860612),(767,262470491963644302907209203716),(769,3350823),(770,224307687669826),(772,3547433),(773,4722915977552743178252),(774,3547437),(775,3481969),(776,3383607),(778,3449143),(780,117108324352147),(782,3383611),(783,3416379),(788,3350847),(789,1072076023363446016220665643012),(793,8634071639123921993782),(794,3726683694140282404872),(795,3449161),(796,3514697),(799,8590934101),(800,42207877493927386863481213422842724448),(801,137454121795767),(802,10920724719606218039301),(803,8892330561406831796320),(805,125905155538984),(809,1144003375592931454),(811,1697927434437566532),(812,3449173),(815,3383639),(817,3449175),(821,8707908163813708112084),(822,186922815889433),(825,9371999953267587006560),(826,3514721),(827,819744202422255670),(828,729666712316706840),(831,3449189),(835,3383655),(837,3449191),(838,72846340952480183121256612),(843,8412688192243150094489),(844,8188207205),(847,8560320671284265689221),(851,8117526748223207784580),(854,1130522268021661844),(856,7933059316282608001171),(857,75566313316601913243377842),(866,1261030437799796756),(867,1130524467246309524),(869,8560320698771720708229),(875,3383679),(880,1031440874243145830),(886,7969817690944050552985),(887,11678261344),(888,10920927385987966115848),(889,1062977070777794662),(892,67077793480760),(895,855784546461016217),(902,963870936511217766),(904,576527829760925737),(909,8560320698774942154884),(910,206716776407081),(916,89464310932993561550159897),(924,1720444884832075838),(934,925755),(936,8590860347),(939,7584129065),(941,576522881488838697),(955,855784546461098086),(963,8523710520),(964,1067478471247413351),(967,1071984266005733478),(969,1860043274912604195),(971,208915800137787),(973,1540287703718486098),(975,3080305),(977,8590975061),(978,1085496718383431782),(979,7583998011),(981,104465886920727),(983,11437373172956055093273),(987,1022438076189417574),(1002,1148550411499913318),(1005,77077433733652600155586662),(1007,1062975417483559014),(1013,208915800096827),(1014,824251101054394471),(1015,15772393684),(1017,3416405),(1019,4722915984153370075172),(1025,4058770141607484645417),(1026,3088695),(1029,3416445),(1031,140203907596463),(1032,1585337444088922137),(1033,25233973304),(1037,208915799908411),(1038,990910679572709523),(1039,990910679572750483),(1043,7969961814379738693785),(1046,3449209),(1048,761199607497760901),(1050,4722915984153974243376),(1051,486444290797920297),(1052,59380138156088),(1053,16174686366),(1057,17114325136),(1059,12819292304),(1060,1085498367650955433),(1061,756693258352721960),(1062,89070240825402),(1063,1125997774250328196),(1064,1031443076219175060),(1067,1531277205324726292),(1068,3416421),(1071,100617059377302),(1072,140204511707319),(1076,549495786166779945),(1077,208915799965755),(1079,208915800252517),(1082,1085495064887869604),(1087,968374537145401488),(1090,125906363687060),(1091,10920724719606218129433),(1094,208915799965747),(1095,11437553315291949621270),(1098,8376952117345392167856703013314601),(1100,1540282755446382614),(1101,208915800252524),(1102,25692736069540179337207812),(1103,1603340847884836900),(1104,8117540287063797284996),(1107,1085496718383685828),(1110,11678261401),(1111,117112149713044),(1113,990910679573217442),(1114,55313079185865937751892006),(1115,8560320698775009304709),(1116,8449599696438547857613),(1120,89464310932993561550159880),(1121,229256765153321),(1122,125908242702482),(1123,93695551328666912121307177),(1124,968374537145335961),(1125,25233727544),(1127,1878060425020145700),(1128,3088665),(1129,4722618702042641907732),(1131,104465886945443),(1133,15237474523479162535958),(1134,10330428905398617710612),(1135,968378385771675801),(1137,7969961829224420925593),(1140,972894628239057046),(1141,84628017358708192061841416),(1146,1612345298024849446),(1147,8377170021392622182696822606594103),(1156,93696436884974090198638617),(1158,1715930838434856996),(1160,972894630655066260),(1161,67077793423416),(1167,12618523306555163205702),(1168,3022976),(1169,84628017358724685071810568),(1173,70376932212792),(1174,8523579448),(1175,16107995245),(1176,1540278907021344790),(1178,62870636635070971071570060),(1179,70375992688696),(1185,1148555360108003430),(1186,125906363555973),(1187,25502416987),(1188,824246703007883400),(1189,1531274456680013844),(1192,11437661400033671921702),(1194,1720445434923302974),(1195,69826572509225),(1197,208915800252508),(1204,1085498366912733360),(1205,70376932343900),(1207,4722915972607424217108),(1209,17047617665),(1210,138001461469350),(1214,486445391383298089),(1215,968378385771675807),(1220,117109935079571),(1225,93694961005834405559975961),(1226,125909316288644),(1227,140200014905504),(1230,25502408796),(1232,954852741401976978),(1234,8590819413),(1235,1126024163603177619),(1236,1053962173263822902),(1237,963857191877664917),(1239,130872971733842556021317640),(1241,1085498367919587377),(1242,18611139252880031170941630281695674372),(1244,5679545161552319703692239127650312),(1246,14093889002889348898839),(1247,1053962173263708200),(1251,7748573753707249881307815738548244),(1252,34894779011851728526658842801992958729246810325022),(1253,10921269720583078486052),(1256,10920724719606218145817),(1261,1612420069446180962),(1262,1080992568060772464),(1263,10330428905398147907601),(1268,140200014921878),(1270,17114259479),(1271,17114259622),(1276,10920724723454978629667),(1280,70376932384824),(1283,4722938490605561069636),(1284,628911625031406149845175746576),(1285,186923084324932),(1286,70375992418360),(1290,137454121795731),(1292,69825498619960),(1294,67077457846357),(1299,277332120402588647808542720049),(1300,10920972421984172711972),(1302,137454121869459),(1304,12282265748),(1308,195719848542249),(1317,107607015973563659131887638),(1320,8412706208291128754380),(1322,12752183462),(1323,12214820918),(1328,1126024166086713522),(1329,117108861214778),(1332,1612349146651181143),(1333,8707908163813708038348),(1336,15237506057473788264470),(1348,100616992088208),(1353,486444288851730468),(1356,1031449121452834983),(1358,486445391383298084),(1359,9408970009754893353000),(1362,186922815889428),(1363,208922511147100),(1365,16107020346),(1367,25502417003),(1368,1062975420436217989),(1372,7969750132551123648656),(1378,4722915984153504423972),(1379,549494685715570713),(1385,990909029164441747),(1387,1044931881915957381),(1394,7584096281),(1401,8560050449808729768068),(1402,1031424381300129846),(1405,1144042962843959422),(1406,1085493416090214536),(1408,463918594066292761),(1414,1144036915731415198),(1421,71335072983983906331328644),(1422,140202968072382),(1424,519972726879294641713184756069171007684674),(1427,9408924974310053511344),(1428,227061365989443),(1431,1085498367650930864),(1433,28253757496),(1440,132506520461478),(1442,140203706269879),(1446,1040492),(1449,8523620408),(1450,1126025815018324131),(1458,1085497817693896837),(1459,1540353678241357894),(1462,7748821341715107196078866930581553),(1463,1080981019430133872),(1466,1085498367919587473),(1468,1053967671761666148),(1469,1053962173263577112),(1470,140203706245335),(1472,8412688192243149996169),(1473,180333933264904),(1477,7933059319033064849561),(1479,92370050875529),(1489,8590934108),(1490,208915800137820),(1491,207262640013320),(1494,1396149973103861767),(1499,819748051988135990),(1500,11007107219),(1502,1144003376062832766),(1504,761199056936648728),(1508,1540287703718486101),(1510,1080989815724458096),(1512,231452566929416),(1528,1026913082607599656),(1534,15301869660),(1538,529893349174646373061598748805),(1539,999521),(1540,15906668763),(1541,794683),(1545,576527830096920624),(1546,564565947804558441058688770196),(1549,972894631594631315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c118849302c9 0x66c20488a1110e 0x1d7c5188ab1030e 0xa3c0cc87c501aa) (w 0x28220f9c1090e8e 0x12444381470466 0x1e4438781890bfe 0x8344434147851e)) (q (w 0x51c09281390416 0x19cc2c684c709e6 0x2ac05681f307f2 0x13c3628043020e) (w 0x1adc30e81bb051e 0x202c30485f90bb6 0x1d1c21a86c30d72 0x51e2bb81e90212))) (q (q (w 0x163420683ff03c9 0x15dc0a387d309e2 0x202c42c86c30bb6 0x4243a384350d72) (w 0x2b408141478eea 0x1b040884103819e 0x6ee08487470bea 0xa3c28c8187110d)) (q (w 0x221c056818883cb 0x6ec387828f0d8a 0x1e444a386c30c12 0x19d421c832f155e) (w 0x202c2dc858f0d82 0x1d1c21a86b9080a 0x4e20ddc1470212 0x8cc1058a090292)))) (q (q (q (w 0x163c19781bb046a 0x10e44088947155e 0x17e40a385b9080a 0x19d435c880b0d86) (w 0x4243a384350d82 0x79425a89b28273 0x10d43618609001e 0xb6c0ec414789ea)) (q (w 0xa3c34688a7030e 0x526027847509ea 0xb1c2298091108d 0x10243af80bf074a) (w 0x1ca4032805d0ca6 0x61c0d1819b0926 0x1044084874701f6 0x150c27e80028377))) (q (q (w 0xc3451883590ebe 0x6ec24e82db073e 0x11d427a828f02ba 0x3ec0a48147009e) (w 0x1b0431c840f0ce6 0x1d1c21a86c30c12 0x28c2001c1390212 0x61c3af849d073e)) (q (w 0x8c44e881df0362 0x11d402781470006 0x1824147867309ea 0x4243a384350d86) (w 0x526041835e8007 0x7740d689af0ebd 0x1e4430481090e8e 0x6ee26f841e835b))))) (q (q (q (q (w 0x414119862b0065 0x2d40d685db009e 0x1e440af81610cda 0x2bc361828f0272) (w 0x10d435c87f3016e 0xce0848747009e 0xe1fc80030f76 0x2e0a019c40b0065)) (q (w 0xd2c23180af85b6 0xdc3ba41d98796 0xe9c16d830d0106 0x2ac2308afb06f6) (w 0x414007803d028e 0x7643e280d51602 0x1b0c36085db0c72 0x4243a38435009e))) (q (q (w 0xc09c815d0f22 0x20e14680330f76 0x103401781ff1411 0xf64302858d025a) (w 0x15dc1b2845f087a 0xb1c3ba82b3108e 0x1bc2608627055e 0x1e4438782310466)) (q (w 0x23aa017c75f02ba 0x19140d6406f815a 0x1adc30e8083005e 0x57c35c880b0c12) (w 0x7643e2806f02c2 0x57400186c10c72 0x10d436185db0272 0xcc3dd828f009e)))) (q (q (q (w 0x211c0f681928007 0xc3a38241031e 0xe07d80830ebe 0x1e44387840b0039) (w 0x1d1c21a86b90fa6 0x3fa00ec0030212 0x414099812b0322 0x18242fc879101aa)) (q (w 0xce2ed806f02c2 0x412017c02f0de1 0xbc06a8033026a 0x1eec02781d90f8a) (w 0x5740af8161003a 0x1adc30e87d3051e 0x202c36186090bb6 0x10d436086390d72))) (q (q (w 0x4e400181090e8e 0x64427888ce803b 0x10d435c87d3005f 0xfe400181090e8e) (w 0x7609c8163003a 0xce273890d0bed 0x80a041c28d0bd5 0x13f425d8739053a)) (q (w 0x15408f40ff8ae2 0x28420b411f8182 0x42e278810a8143 0x28c41d2837d1189) (w 0x4b612b8b548257 0x1dd2099c03908b5 0xce408841358f2e 0x2f243f784788273)))))) (q (q (q (q (q (w 0x5942a1800f045e 0x16c12283650502 0x252407187c50232 0xe145de865303c2) (w 0x1cb44a2816f04aa 0x2ac0d04147803a 0x1f4c0a3819b1462 0x102c2c6802f09be)) (q (w 0x25cc2dc87750aee 0x1ae432f880b0272 0x4e60e881110d6e 0x8c02d807303b5) (w 0x84c25186971222 0x14740b783d10286 0x16e40914143818a 0x122c2a482db0286))) (q (q (w 0x1cb40c884f11472 0x1ae442c87d3003a 0x48e08487470222 0x1f4c09189731185) (w 0x4243a381110d72 0x4e40bf875e8247 0x1d1c3e981230f76 0x207c46241238212)) (q (w 0x3141e885190746 0x1eec3ec84df07f2 0x3743cb87eb10d6 0x1ae440581231036) (w 0x5cc08487470222 0x23041b2864081bb 0xf44251811b0082 0x5cc0b786c30c12)))) (q (q (q (w 0x4243a3828b0222 0x61c3ba80dd12e6 0x48c0d1819b0ca6 0x8c44fc80968237) (w 0x6a42e48a0b071e 0x3c3798a6b05b6 0x12043c8870f007a 0x1b0c30486b70246)) (q (w 0x137c14581730fe6 0x102c2c684e509e6 0x44435c880b0f76 0x47204bc1090e8e) (w 0x6407781d70542 0x163427280970362 0x61c08d87bb0816 0x15dc36186090e1e))) (q (q (w 0xa7c12586b91016 0x44435b86110516 0x3744b981090e8e 0x9408b411b8eea) (w 0x137c13a849d0196 0x102c04b858d0362 0x202c35b8611070a 0x1d1c14581110d72)) (q (w 0x95c329855f0212 0x4760918bb904ca 0x1eec0a1c3d110a1 0x5cc0b7811b023a) (w 0x3744b9824b0aee 0x1f1208dc1230eea 0x1eec04b8aa50432 0x25cc08d80ab018a))))) (q (q (q (q (w 0x1844145824b01ba 0x15dc0b987f30d6e 0x1d1c08886b90eea 0x38c18040978212) (w 0xf44109812b1462 0x1d7c09c87bb018a 0x48c0848747012e 0x202c09a409782e6)) (q (w 0x4243a381110d72 0x1cb400e89730fb2 0xd74287401d812e 0x118c586809a812f) (w 0x42602b83b881bb 0x372088c3110039 0x192c13240dd807e 0x4761348ba48237))) (q (q (w 0x48e20581a50219 0x203c1b283610141 0x10b41e7809b08ba 0xb1c29a83808143) (w 0x1d0209ac3651086 0x2c7422f852d0cd6 0xe04218852f0a66 0x4d41c282c71076)) (q (w 0x12ac135856a8273 0x198c345882d1262 0x494090817c828f 0xa4c14a858d03f6) (w 0x4862bb86210d9e 0x13f4092c96908bd 0xf640a3841b137e 0x2c9c20982fb1792)))) (q (q (q (w 0xb8c16e87410a2a 0x2c41c480b905fa 0x196433185e9154a 0x210c160807f0242) (w 0x102c3718733053a 0x1cf41b6824b0aee 0x1cbc0508139026a 0x15dc1c2812306e6)) (q (w 0x20ec12140a18e62 0x742d5863e8247 0x212c05081398aee 0x1cc460587130e62) (w 0x4342db8c128143 0x21fc1018231048a 0x27bc2d4822d09fa 0x51e2168255056a))) (q (q (w 0x17fc1e481b312a1 0x139401c836b02c3 0xe2c03880b707ee 0xd6c3f9841f08fe) (w 0x1adc35c81bb0c22 0x1ccc296856b0e82 0x2d42bb840b0dc6 0x1e9c086828d0496)) (q (w 0x15dc21681470e5e 0x2d403481390e7a 0x1cbc4f6893080d3 0xbf428a805f05f6) (w 0x16ac2dc865f0006 0x14044b786550e82 0xeac1b68aa5158e 0x28407d80b500d2))))))) (q (q (q (q (q (q (w 0xe398840b0aee 0x1cc202fc577041d 0xfc439840699816 0x12541b2842a80e3) (w 0x11841d38a890026 0xe4c06f84bb0c96 0x145403c81790f4a 0xf2c17e803d06c6)) (q (w 0x1d02050c52104aa 0x1c41fc80a10216 0x17c03483cb0e1a 0x1c6001873b0e62) (w 0x2860e483df0405 0x7415a89ef13d2 0x1a412a80710b56 0x10c41cd838c80e3))) (q (q (w 0xe1c09a80f51462 0xad41e586ef026e 0x37e12a89e913de 0x8f4407844f132d) (w 0x13f418140df81be 0xb1417685430002 0xd7c22f80670102 0x193c317801b06b2)) (q (w 0x15742e084df0c02 0x202c31c8aaf0fd6 0x1adc35c86c10d0e 0x106c1ed83f9081a) (w 0xc7c1aa8ba30aca 0xbec06f801d0b56 0x15dc399852100e2 0xf2c39e873100be)))) (q (q (q (w 0x99c001873b00d2 0x7427087d48003 0x184413a888f034e 0x4345f885690d6e) (w 0xa34398824b0e9a 0x1f6a033c73d01aa 0x18442ab8275034e 0xfc14e86b70b4a)) (q (w 0x154c07e856b0a2a 0x35403385ab003a 0x4397824b051a 0x1cf417e874d021a) (w 0x17c38980690796 0x639880030e76 0x118a02fc28d1325 0x17c389884b026a))) (q (q (w 0xfe43db87db034e 0x14543a084f10b1a 0x42bb80030e76 0x18442d5801d0b72) (w 0xbf435c880b0d6e 0x17e398824b0756 0x84c09a8b670135 0x138438980c51096)) (q (w 0xc39d805f05f6 0x16ac00e85b90002 0x236a02fc6b70cbe 0x32c050807185f6) (w 0xad44f789e9034e 0x16e402f872f04aa 0x17e35b85ab003a 0x4cc4a18647153d))))) (q (q (q (q (w 0xd5a050c42d0b2a 0x167c4df82c7011e 0x37e21485590afa 0x150c34b848f0749) (w 0x46409a81db0a8a 0xa3438980c51096 0xa5c001873b0e5e 0x7400085b91076)) (q (w 0x37c430410b8b56 0x10c441d82970216 0x16e400080030e76 0x26a06fc5ab003a) (w 0x37c40786ef026a 0x16ac00e85b90002 0x37c02f856a81bf 0x16ac00e80a10e7a))) (q (q (w 0xc39d80010b72 0x27a40d384a080bf 0x19c397825513de 0xe4603845b0e7a) (w 0x1cc42bb80030e76 0x105413183a281bf 0x147c1bc80a10d1a 0xf41b182fd16fa)) (q (w 0x4001873b0a2a 0x80a050c03f0a42 0x2d141ef841b1022 0xad44f789e90392) (w 0x1b4c397867504aa 0x1d0427887eb0886 0x15dc06f803f0142 0x1a5a050c05f0e62)))) (q (q (q (w 0xfe45d140df83b6 0x301c425813508c6 0x1cc42bb80a10e26 0x2142050c05f0002) (w 0x42e062881f0c96 0x19c2b484850d6d 0x192a033c731051a 0x1d0428c8263103a)) (q (w 0x202c3f5886f09be 0x15945d186b907f2 0x1cc42bb80030e76 0x28400e805f0002) (w 0xa740e282028233 0x20ec2c0895503ce 0x3c41ee841b084e 0xf1445984c304c6))) (q (q (w 0x95400e83790332 0xd54072801a8267 0x18bc099873d05f6 0x2abc03385c10e5e) (w 0x1b5c40586390e26 0x1adc35c86c10216 0x1d041fc83ff081a 0xe418f8ba30aca)) (q (w 0x1cec39980690232 0x439885770006 0x6050801d00be 0x1cc4000874d0219) (w 0x157c01186ca8003 0xa540fd80cc8007 0x2d41f2401b8526 0x1efc48487588047)))))) (q (q (q (q (q (w 0x12ec2a0405f8ede 0x1a620888b880cf 0x99416d80ab10ad 0x3140a140a18936) (w 0x84403182f6819b 0x5c401440e5842a 0x42e01e86428053 0x211c16083650a8d)) (q (w 0xf4420783a28233 0x914174413386f6 0x132c2cb41359076 0x187436b82930906) (w 0x92c05c86c905ba 0x1dbc5538a0712de 0x15c438187850816 0x17a09cc5ab0f6a))) (q (q (w 0xa7409c41438c22 0x4e63ac87b506da 0x16ac0a3c63f0f69 0xaa42cb41658ae2) (w 0x5ce2ae8235144e 0x720bec40517f9 0xc74230418f885a 0x28a415287388327)) (q (w 0x10bc1e141a18af2 0x10a400e40f181e2 0x3e405289a6834b 0x6a612a8776814b) (w 0x2ac20d6c4091141 0xdf460d41b3818e 0x5ee128817a8377 0x1592097c4bf025d)))) (q (q (q (w 0x9c60241d78b7a 0x276067809c83b7 0x372067cbad0499 0x13c409840dd8a62) (w 0x7862ba82908263 0x18aa0f2c25b0a15 0x15f400e41e78512 0x7b62bf801c83d3)) (q (w 0x720f9c59d0039 0xfc00e41f98b42 0x7ee286801c807f 0x720fec5130039) (w 0xad400e42018b3e 0x81e25c801c840b 0x72104c4330039 0xaec00e420b857a))) (q (q (w 0x83e15b801c841b 0x72108c2b90039 0x10c400e4215896e 0x8762d4801c8433) (w 0x72112c5a50039 0x168c00e422f8b4e 0x8ce2c8843c803b 0x160201dc5910075)) (q (w 0x164415f42398b22 0x1a1c27f80d28477 0x7d2069c2fb0cbe 0x50446e41f58546) (w 0x13f410e4141809e 0x91e1fc802e847f 0xf0a126c2fb0611 0x94e1bc83cb031e))))) (q (q (q (q (w 0x1e2033c23d00cd 0x155c0f681e908f6 0x20e041872684c3 0x9a6145828d0e25) (w 0x9ae4df828f16f5 0x89213cc28f0001 0x1c9c18f8283840a 0x13d413482790e2a)) (q (w 0xd0c13584d109aa 0xa1e102822e84d7 0xb041b2803b0a89 0x2e8a144c8470562) (w 0x1c5c2bb82870b56 0xf9c1fc82690e2a 0x9ae13c826b07d6 0xc8a13cc51d01f1))) (q (q (w 0x4444a2812d0fda 0x4b61f583e91812 0x56e0b7815b0245 0x124404d81151461) (w 0xb0414483650122 0x56a08ac16f108e 0x42c08a812301ce 0x3024096894500ca)) (q (w 0x105c19383eb07da 0x4561a183370686 0x1ac401c81c705a9 0x8cc5c588e31192) (w 0xd9406181270136 0x5bc10288470566 0x39c47440c387a2 0x103c1e880c30246)))) (q (q (q (w 0x48a08ac16f022a 0x26a096c5610dfe 0x105c1e883790466 0x81442382b306ca) (w 0xd0c08a83e9025a 0xe5c061411582de 0x8cc4138151082e 0xacc1b2809b07ce)) (q (w 0x30e0b78205108e 0xf9c0ab88e9082d 0x872096c16f0136 0x14ec09684470752) (w 0xfe412181230a5e 0xea4108412d8686 0x7540a680e482a3 0x12a41d9807f03a6))) (q (q (w 0x2f2417d807d0826 0xe24088820f05ba 0xfac1b680b90752 0x1d544a580b107b2) (w 0xf441e78753082e 0x1d243a586e70686 0x183436486870cbe 0x163436786590daa)) (q (w 0x4b40a884df14ae 0xfe4135828b022a 0x1f41d4820e8163 0x37c47440b986ca) (w 0xf9c4d4841709ea 0xd0c05880b90136 0x454096815102de 0x41fc826b0516)))))))) (q (q (q (q (q (q (q (w 0x7b40f48b788163 0x3960cf84fa81bf 0x112c088c1fd0439 0x45610282c70406) (w 0x90408a83f90751 0x16ac4b5412d8162 0xd9402c414d8ae2 0x2c20a8c54503ee)) (q (w 0xfa41e141578482 0x55403c847b05fa 0xd9422982c700fa 0xf42a2844908ae) (w 0x55c25981f10382 0x67c1a180b109ea 0x56e2f281578162 0x2e020e9c4b31091))) (q (q (w 0x105c0fb80c7115e 0x6ec20b40c7833a 0x114c3c780c7064a 0x12cc1a181d30a76) (w 0x56c19381570162 0x115c0a981ce818f 0x2c4120854515ae 0x54e00480c7025a)) (q (w 0x137c1fc814d041d 0x1f40a6821082af 0x137c1fc819d1062 0x2409681cf0162) (w 0x720abc2c702ae 0xfe40ab844b029a 0x54c29c84d509be 0x55407c4153818e)))) (q (q (q (w 0x105c062809e82af 0x844107807c813f 0x27c1e8841682b7 0x2c419384f502de) (w 0x56403e409f8686 0x80c37780910136 0x6140dc853703d6 0xc9412b819702a2)) (q (w 0x134c1a181bb00ca 0x27c120815309ae 0x285419240918162 0x2441cd8391028a) (w 0x13542698153082e 0x2460588343064e 0x103c319828d16f5 0x8ac00481ce813f))) (q (q (w 0x12fc0cf8b4102a2 0x54e12082c709f6 0x115c2a284bf09f5 0x2c41a1824102a6) (w 0x54e04880c7025a 0xbd20acc9950e35 0xe0c4ca849b019a 0x31c29c84fb025e)) (q (w 0x2c404880e502a6 0xe0c0ac40c78686 0x12fc0acc0cd0d3e 0x3940a980c709f6) (w 0x2461a180b10122 0x2a6424d80250e35 0x7dc0f88159013e 0x3940f8822d09f6))))) (q (q (q (q (w 0x24429584d10a5e 0x2461a180b1025a 0x5400982d70675 0x103c1e880c50016) (w 0x5612f85628017 0x3f2058c57702ed 0x44437740c78496 0x130a072c2c30896)) (q (w 0x2c42c74111831e 0x137c35c880b0b1a 0x24604883f90ad6 0x3ca058c18f0039) (w 0xf3c10e8155040a 0x11ec0c783c10792 0x83411240f38026 0x7b40f480f2825b))) (q (q (w 0x232406e40f38ab2 0x4644b484af095a 0x1bb441d81230186 0x7e206ec16f0122) (w 0x26c2a183e70466 0xec00741538122 0x81408c8543063a 0x8ac41d83650186)) (q (w 0x1bb455c80dd11be 0x9c07588271192 0xb1a061c16f0122 0xfc11240dd840a) (w 0x55612282c681d7 0x56603c80b105f9 0xf3427c821503d2 0x23442b64185807a)))) (q (q (q (w 0x98407540438086 0x26a0cbc03f02b6 0xcc40a6419d82de 0xc1c026857b0666) (w 0x24bc274414d8616 0x302c3b741b98fa2 0x1f4449786f88377 0x20d20e9c2191076)) (q (w 0xfc3e8892f0b6e 0x8c40e9821d09fa 0x29540e486ef01ba 0x104406441d5840a) (w 0xe1c22f800904ca 0xd843778137039a 0x7a406f822d08e6 0x295412a8287043a))) (q (q (w 0x22cc3da4009840a 0x44053844f0896 0x1efc07a80dd1132 0x106c0c7821903a6) (w 0x15ac35b865f0012 0x3ec0e8828f03aa 0x32c0dd876f0aee 0x2612a82050502)) (q (w 0x24bc10e85b703c5 0xc5c12082190fa2 0x6fc37780dd0462 0x81452a80090e82) (w 0x260dd876f0aee 0x6dc5388593090d 0x1efc03882fb06aa 0x85c42f82490196)))))) (q (q (q (q (q (w 0x6a4163820302e2 0x1adc30e875904aa 0x463a082410aca 0x4414e82c30899) (w 0x226c3e886050c06 0xffc35c880b0f2e 0x1dbc3c283a90aca 0x240dd85ab0eb2)) (q (w 0x1eac08340118eb2 0x70a053c15d0586 0x68402485cf054e 0x7643df806f0312) (w 0x13c05181a7014e 0x176c304880b0c72 0xffc3da84e50dae 0x1ae436083f9081a))) (q (q (w 0x17ac50686b70d86 0x441478813125a 0x1e1438180090b56 0x1d640dd876f0aee) (w 0xdac0c781608013 0xfdc1c587bf09ca 0x2dc1ad80230b1a 0x20c20580b500d6)) (q (w 0x15dc07d87850e06 0x184401c876f0496 0x1ae440587f30d6e 0x23da008c28d0ad6) (w 0xf2c1bc81110b56 0x29c420d823e8047 0x1ebc17d829d076a 0x8c3df805f01aa)))) (q (q (q (w 0x184432f80110f6a 0x99c01c856b0d6e 0x463b7824b051a 0x50a011c0090376) (w 0x204c3da86b7090a 0x1dbc07d85ab0106 0x65a024c28d04ce 0xfc2a28b2f06ca)) (q (w 0x8c259804900bf 0x8e00481bb0482 0x1f4449785b71419 0x2414687410046) (w 0x201413a40238ede 0x1ae14680d50ad6 0x1b0c01b85db0301 0xa343c2856b009e))) (q (q (w 0x1be3b787bf01aa 0xb0c16083610249 0x63c058821d01be 0x1bc0088049007e) (w 0x6ec00480230372 0x6401f40098ede 0x2442a1401189fa 0x137c238402388be)) (q (w 0x15dc122871107e6 0x1ab41f983d08093 0x162c20587b5018a 0x1c9c38e86b91016) (w 0x3ac06f85770012 0x9bc008804902b6 0x86409140498ede 0x102c090406f843a))))) (q (q (q (q (w 0xf442b587b5105a 0x150c04884630107 0x56c03f824506ca 0x16e40b7806f053a) (w 0x1c0c12580110092 0x24393876f0f0a 0x39c1f981228093 0x1dbc12a82050502)) (q (w 0x5f2053c0090e4e 0x1c9c12180b18b72 0x1243a082410012 0x43a05bc0a70eb2) (w 0x1fc0dd83650106 0x90405b829d02b6 0x1d6412580490e82 0x1dbc3c28703014e))) (q (q (w 0x117a024c0090e4e 0xd142a1808383f2 0xf3c0ed8065068e 0xa2c3a08935021e) (w 0x8443ac824506ca 0x29e0b7820502b6 0x1d0400c85850eb1 0x48c12084fd007e)) (q (w 0x2c4053824300de 0x12600487270092 0x2ae4053c3d102c9 0x22b412282410092) (w 0x2c60048727047a 0xa8c13988051025 0x39c3ac828b0496 0x1dbc1f080b10196)))) (q (q (q (w 0x9043a0883b0092 0x90a058c0090e4e 0x2439380b107c2 0x145c3b740b18092) (w 0x1ed205bc4050092 0x1242d5851d0096 0x2439380b70ede 0xf440ab88e88097)) (q (w 0x12c2f587b5008a 0x2c402482670516 0x2439380b702de 0x54c231404b83a2) (w 0x32406184628193 0xacc1608365014e 0x1240258759108e 0x1c9c05b816f0162))) (q (q (w 0x14740a3404b8012 0x2dc02485ab0ae2 0x3052053c0090e4e 0x4e406283d1115e) (w 0x1d0401380a70f7e 0x2dc05880490096 0x2e3a004c0090e4e 0x1d443b74049810e)) (q (w 0x2600487d10b6e 0xa0a025c1a5050d 0x12cc02f40a789fa 0x63c07a40b18482) (w 0x9fc4ba825d050e 0x5a437781bf10be 0x174a05bc205004e 0x102c2db80c389ce))))))) (q (q (q (q (q (q (w 0x2e208800a81bf 0xd42087c20b12fd 0x1094491412582da 0x2c363413981aa) (w 0x2e06283d103d2 0xf44474807304f1 0x63c064414382de 0x1c8a092c365024a)) (q (w 0x8544ee4147831e 0x13f4208840f0032 0x56a0a9c21d08ba 0x4960b78211024a) (w 0x55e0f482150449 0x58627888370009 0x4920b2c5b70609 0x50a092c2111076))) (q (q (w 0x56c1338161008a 0xffc16f41438012 0xbc06b84e30916 0x1ae432f817b10b2) (w 0x63c391856b0d6e 0x20ec1b280230836 0x1c5c274872b0022 0x56c0b881430dbe)) (q (w 0x64414584f10422 0x584004402f8012 0x8640c780f881af 0x99c0a9804511d2) (w 0x1ba022c3d102de 0x35c0b280450022 0xd22022c0090516 0x23a06bc21d0432)))) (q (q (q (w 0x55c0758b7b0ab2 0x113c2288543153a 0x8640d2883b01ae 0x5943958011043a) (w 0xbc022817f0e42 0x24278828b0322 0x7ec31940118002 0x96c140402f8eba)) (q (w 0x116073827b039a 0xf4406bc27d0009 0x18c29485088287 0x1544234846b00c2) (w 0x16dc11b80330c16 0x1d2c0a181250eba 0x8143a48a570dce 0x6442788011053a))) (q (q (w 0x2b140ab40338012 0x118c52b80050c66 0x16dc0b7814301be 0x2c3fb800480c3) (w 0x13f403082830ade 0x1a8c2ee852506b2 0x13c42db82371186 0x14d40ce40618322)) (q (w 0x90c091806f0432 0x128a031c75d0286 0x48c0438017018a 0xa0411380e700fa) (w 0x18c163825514aa 0x44004803300c2 0x21a2019c00102de 0x87401f8535086e))))) (q (q (q (q (w 0x186163883b0432 0x113c20588b30e41 0x71410e855910d2 0x3940fe812d0392) (w 0x1c5c2bb80610dde 0x8143ab872b14aa 0x2401987130e2a 0x643ae40118022)) (q (w 0xce27e81fd040e 0x1f0c10f81a700d5 0x54c1e584c505fa 0x155c3b9824b002e) (w 0x1d6c3a44061845e 0x2ccc36787eb040a 0x18e27885b7051e 0x18c112856f1225))) (q (q (w 0x2ccc352853d09fa 0xf8a031c28f0b6e 0xbf4035c2ff034e 0x182442c8a3908ca) (w 0x25f42b586c30d72 0x7e4147819109e2 0x91c0464087831e 0x1f0c35c80170796)) (q (w 0x2a4c3ae80fd0ad6 0x37e0c884f1051e 0xd9401f883b0045 0x5c4043897d01be) (w 0xa74102821102b6 0x21e031828f09e2 0x1ae432f88591495 0x1f0c06a856b0d6e)))) (q (q (q (w 0x1aa06fc28f0eba 0x89417e86090aae 0x25f42b5803f0d86 0x13c420d818f01be) (w 0x21c031828f0322 0x200c030406b8012 0x1bbc27e84f10eba 0x21c035821d0066)) (q (w 0xfa019c00900c6 0x1ac10e803312fa 0x24043828f09e2 0x153c12a82aa8067) (w 0x1ae432f88591472 0xa3c3e1856b0d6e 0xbfc0e4820280c3 0xfc075855705fa))) (q (q (w 0x63c030883b12fa 0xa3c278841b0432 0xcc004808700c6 0x272c16340618022) (w 0x1b0c3778a550c12 0x6444be856b040e 0x21c10e84f1051e 0x24008803300c2)) (q (w 0x103400d40118002 0x187c090829303fe 0x6e2bb86130c2a 0x2692019c3d10211) (w 0x5c401940618b6e 0x18e3a687168067 0x13c403080050066 0x295c07e876a8067)))))) (q (q (q (q (q (w 0x1a64030c54d0aee 0x76c09d40338066 0x19e2035c317126a 0x18d2043c1cf1062) (w 0x188206fc13105ce 0x193c149835f17a2 0x6542ff85c303fe 0x7bc195804101be)) (q (w 0x158c23e818316f6 0xdac1ba808704ae 0x2f040f085e1075e 0x1c8c2bb824b05f6) (w 0x1c6436f87150e2e 0x21e23384f100fe 0x92c00f801b0bf9 0x1df437d876b051a))) (q (q (w 0x110a00dc4670eaa 0xa6a06fc74902ee 0x882045c2570116 0x1934300835f0776) (w 0x16fc2e1832b0082 0x60c0ba89a903de 0x119c0e8878908fa 0x39e3a586e70012)) (q (w 0x99407383950ac5 0xbec00f809d0116 0x6c06f80c7176e 0xf5430c808700c2) (w 0x119c064806b01ee 0xac05883650a86 0x80409384f10066 0x106c0c781a503f2)))) (q (q (q (w 0x83c102829d0012 0x1fc0088211062e 0x7200dc15b02e2 0x183c29184fd01e6) (w 0xfe41ac858f0da2 0x7e04684cf0136 0x35a019c0330011 0x16dc019801f0796)) (q (w 0x5c4102829d0022 0x24278801b02b6 0x35c208809e803f 0x69c0c381ef00ae) (w 0x20b4253889f0ad6 0x1b2436786870cfe 0x174c0bb85770b1a 0x117c27e81fb07f2))) (q (q (w 0x2c41b2802308ce 0x6c278801f0056 0x8440ad831702e2 0x6e0048011040a) (w 0x87427e892109dd 0xb1c11883170432 0x7e2db801b0022 0x176c2ff828d0205)) (q (w 0x1d8437587170ed6 0x1034361818d032a 0x15d42bb857314ae 0x1a640618565067e) (w 0x57427385b7031e 0x15bc34c403382de 0x2400f8033045e 0x156411240338036))))) (q (q (q (q (w 0x15c0478a5080af 0x11442a1827d000a 0x7f4072821d089e 0xac1208203058e) (w 0x6c00880090066 0x90400f802a8037 0x4400d80b701ba 0x13c4dc83e28023)) (q (w 0x16e420285d28037 0x11403e401f89e2 0xce10288ad02aa 0x42022c23d058d) (w 0x12f2008c009003e 0xd9a00fc5d9019e 0x15e120887513b6 0x16ec367882d03ad))) (q (q (w 0x1ae10288d680c3 0x42043c0750475 0x2600484f1169a 0x4605e80e30425) (w 0x22e147828b0e29 0x173a021c1490085 0x17fa046c9df138e 0x2952047c0ad0166)) (q (w 0x954423887f038a 0x11e02383088137 0x276390828d0ea5 0x19da04fc4810011) (w 0x67c0b3829b1312 0xf4146872f116e 0x2de0048363021a 0x1b8c09c843b04ed)))) (q (q (q (w 0x4fc4e4819f0e5e 0xd941e5807d05fa 0x106c37783ef08ba 0x1574590851900ce) (w 0x202c44d8aaf09be 0x10341ff86d70bb6 0x1adc36186b907f2 0x16ac5a985691256)) (q (w 0x2408683630ae2 0x16e41ac844480fb 0x2dd402f854509be 0x1f401f8197048a) (w 0xf41b18193016e 0x26202fc009021a 0xbbc0c2407d8b6e 0x12c40cf80b78936))) (q (q (w 0x1cc205ec009007a 0x2f439784430aee 0x16dc03e8ae509da 0x1a3202fc05f0a42) (w 0x1d40e582fd0412 0x9841708079003a 0x3c0c9803f032e 0x267205ec009007a)) (q (w 0x57c00f40c38272 0x60401b81070166 0x1adc30880d51246 0x7e02786c30bb6) (w 0x2d4c05e83f30ee5 0x2cc036856c8167 0x3ec04581d10b72 0x1f0c02780c280db))))))))) (q (q (q (q (q (q (q (w 0x1ae440586c30bb6 0x14d407f40b39026 0x2cc00783ef0762 0xfe435b86d705fa) (w 0x3ec0458813125a 0x2ac06840b38012 0x2cc1d581990846 0x2c842e5841b0cde)) (q (w 0x2abc4a383f9081a 0x1b5c2d58571125a 0x202c36185db0d6e 0x3ec04588130d72) (w 0x2bc21540b380da 0xfe426f89a90de6 0x69c496889b0a36 0x141400781930146))) (q (q (w 0x202c31c80b30eba 0x1b0c35c86c10c12 0xf42b885ab1026 0x1b407d808b03a2) (w 0x136c01b40af8012 0x44412982f90196 0x184414f801f0f86 0x1dcc2b5804f0d6e)) (q (w 0x2bc05e875d0e16 0x1b407d808b03a2 0xde276889a803f 0x1bac2ff80ad03cd) (w 0x2abc4fc84eb128e 0x182411b87970bae 0x15b435c880b0d86 0x1e5c3a4406d8b6e)))) (q (q (q (w 0x15b435c880b00da 0x3ec045801f0b6e 0xf405b401f80be 0x298417e405f8012) (w 0xfc0c9826100f2 0x1b6004803d001e 0x25433c825904c9 0x22dc0cf8af3037a)) (q (w 0x256004803d0962 0x27e40ef80930635 0x17bc0b98187005a 0x148400783cd092e) (w 0x1caa056c009007a 0x137c27980ad006e 0x202c3888aaf128e 0x1b0c35c86d70c12))) (q (q (w 0x1c4c134871d0d6e 0x1c5436f85ab012a 0x51409e40378ae2 0x12c445b819f0706) (w 0x2b600480c5007a 0x1d4039823b058d 0x128c0d1805b0092 0x2b41f080cd02de)) (q (w 0x2400f8037018a 0x13b42748716806f 0x25438980bd0e56 0x2aac49b40498e2a) (w 0x16e4000828b07e6 0x25c3ae4095880a 0x16e420280950e5e 0x66c2048014812b))))) (q (q (q (q (w 0x254066800b0346 0xdc02480ad017a 0x56004801f007a 0x95c17e812905a9) (w 0x1b403c856104b2 0x2401e800f007e 0xde0f6804a803f 0xb414080ed1075)) (q (w 0x19c37981190406 0x79444d84df0a32 0x1adc35c86d71016 0x1594004800f0ae2) (w 0x12612a85ab07c2 0x22025c19f0011 0x12340044067897e 0x2be24e8008812b))) (q (q (w 0x22059c4990011 0x124c00440b7892e 0x30e24a8008817b 0x22063c4f70011) (w 0x68c00440c98336 0x34624d8008819f 0x2206ac4f50011 0x2d0400440d79636)) (q (w 0x396194800881bf 0x22073c71b0011 0x17bc00440ed95ea 0x3ee535800881e7) (w 0x2207ec6b30011 0x221400440ff95fa 0x41e0d980088207 0x22084cb650011)))) (q (q (q (w 0x2f34004400f801e 0xf601e80088233 0x22092c7df0011 0xbcc00441298962) (w 0x4c64a28008825b 0x2209cc69f0011 0xe0c004413b8dc2 0x4fe3468008827b)) (q (w 0x22097c12f0011 0x27c1764085810a 0xc60188008813f 0x22095c12b0011) (w 0x46c004414382f2 0x40608080088237 0x2203bc0770011 0xc00440a18142))) (q (q (w 0x1a603480088007 0x22066c0cd0011 0x2654004410b8216 0x295414e8b6c8013) (w 0x28c02781a7135e 0x13b436b86091016 0x1e1c35b86c30d72 0x16ac2b8828f1026)) (q (w 0x1caa0a2c12d0002 0x1242d581450132 0x51607186188133 0x52609883f50646) (w 0x8e409381450649 0x324204810b0292 0x4c42888a3100e6 0x5412a8099018a)))))) (q (q (q (q (q (w 0x18240c3801a80e7 0x2ac3618a310bb6 0xa3c0b188d30ada 0x16e412a82810196) (w 0x6c04b872a8037 0x46200dc5b9080a 0x2774518841115a6 0x26ba04cc0e516de)) (q (w 0xa3c2b686c3009e 0x8c404c80630b6e 0xdc37782c702ae 0x1b409680010036) (w 0x71c0e482550502 0x2a031c20514aa 0xc8c18c86a7082a 0x31409880e3109e))) (q (q (w 0x295414081c700c6 0x5412a8073040a 0x4a4058805e802b 0x1b6033802a80bf) (w 0xbac35b83bd0ec1 0x1c6416882cf0b72 0x1ada039c0150e96 0x1d2c14685691652)) (q (w 0x26600a87190b56 0x2ae2b5804f174d 0xb34055805f0e65 0x1c643a5828d0596) (w 0x17e04c8073002a 0x17c02580ab0e65 0xb2c38c874b051a 0x1e3202fc015059a)))) (q (q (q (w 0x4024828f1402 0x1c642d58571025a 0x2aa024c05f002a 0x17a039c2cb059a) (w 0x2b4024c04900c6 0x2ca435b881280bf 0x1d2c02f87330516 0x44164405f802a)) (q (w 0x15c451880c9180e 0x12400a80c50262 0x13a43b0405f80be 0x7c399878d09da) (w 0x12400a874b015a 0x38c426406380be 0xa043c680c90e9a 0x4c412a801f1462))) (q (q (w 0x8140248015018a 0x1400ac06300be 0x492024ca19003f 0x10041d4405f8096) (w 0x18e00a805f087e 0xf4c18b80e9022d 0x47c060813900aa 0x6f406888ad05a6)) (q (w 0x4ec09e804b0382 0x287202ac015007a 0x1403184df0ae2 0x1da2024c0150092) (w 0x18e2dc8a0d1072 0x14c0eb8197002d 0x28412b825905a6 0x27436786570cb2))))) (q (q (q (q (w 0x16e420280630b1e 0xd0416d801509be 0xf402580d100be 0x12409480550252) (w 0x156145800080a7 0x18e00a83f30ed1 0xb6c00b800f016d 0x20e432b84df09da)) (q (w 0x5401e85b91196 0x18e02a80630806 0x35400e82091351 0x21417e80fb04c2) (w 0xf401f800f00f2 0x25c00b401d802a 0x1cbc20185b9003a 0x5402980630ea6))) (q (q (w 0xfc0ac401d8092 0x2141304049807a 0xfe024803d007e 0xfa023c2e5008d) (w 0x9407f400f801e 0x34400a824101ce 0x96025803d0252 0x54012879f002d)) (q (w 0x102c2c386cf105a 0x16ac02f84df003e 0x17ac00240258ae2 0x960128055002a) (w 0x5401287a30ea5 0x102c08e40258b56 0xf600b85b7000a 0x9400a800f801e)))) (q (q (q (w 0x102c1d4401d803a 0x5401fc005004b 0x14e2b78ba28093 0x16e4202801b01d6) (w 0x3c09682050002 0x3e00e8049002a 0x38c2db8053109d 0x29541408017038e)) (q (w 0x102c024820502aa 0x54288816b003e 0x74007813104aa 0x9c0228032801f) (w 0x24da00ac00f040a 0x8b401d401b89da 0x1e6c2a78a68803b 0x7e007865f0d0e))) (q (q (w 0x772019c0730e31 0x6c41548235009a 0x244041403b801e 0x56c1b280770a8a) (w 0x31c2a140458482 0x155c07280ae8093 0x81410e828703f6 0x14e088876a809b)) (q (w 0xa742a7818b0439 0x1a1c136827111ea 0xbec35b88db0c22 0xdfa02ac00f0ad6) (w 0x50a02fc18f079e 0xb4c062803104ae 0x4bc00480d101ce 0x4f4025810d00da))))))) (q (q (q (q (q (q (w 0x3a018c00f0002 0xc08d401d803a 0x740a880070042 0x40406f824101fe) (w 0x434000804b00da 0x110c38b400787c2 0x16b42b884ed03ea 0x1d343a44063801e)) (q (w 0x1e003806300e7 0x1e003807d0061 0xc8444a83ad0451 0x157405186df0076) (w 0x1c444ce8947066a 0x15c40d880190a06 0x1adc308803307c2 0x1ae440586c30c12))) (q (q (w 0x16ac003808b0ace 0x57c260403b801e 0x181404786c513be 0x251c0d781ab081a) (w 0x28c4ad8787155e 0x202c01d86e70e2a 0x1b0c35c85db0c12 0x22c2d580330ace)) (q (w 0xee00780070ae2 0xf4408380c90359 0xfe42058005019a 0x202c388899d09be) (w 0xec2b8871d0d72 0x18e2d583e1000e 0x38402d80870245 0x84c25180cf01da)))) (q (q (q (w 0x943a980c5019a 0x74401d80630eba 0x1c4ab83e1000e 0x160c02b4007801e) (w 0x4007804b00da 0x16e42b286b70d0e 0xb0c022403b821a 0x1640018264808b)) (q (w 0x80c16380750226 0x1b412080ff008a 0xec00080038096 0x174201dc007021a) (w 0x274410d80a30a9a 0x3c2dc81b10032 0x1844304880b0e2e 0x9bc35b86c30d72))) (q (q (w 0x22c01985b91196 0x362022c00f0076 0x15e38b800f0dd6 0xa7410e8399028d) (w 0x15c12588c704ea 0x1b0c308860900aa 0xcc022856b0d6e 0x6404581b109fa)) (q (w 0xee00780070076 0x152c00280d300a5 0x13b437c84eb0816 0xe41468761174a) (w 0x159435c880b0d6e 0x18438b800f0b6e 0xee01d80070e9a 0x301c3a680030eb9))))) (q (q (q (q (w 0x1c397874914ae 0xfcc3a440458076 0x27c326804280a7 0xcb455789470b82) (w 0xe2c44e81048087 0x172405a840b0282 0x11e202bc7f3009e 0x7f4017801f0dde)) (q (w 0x4443aa875d09fa 0x7e00780070072 0x7a44d480c7015d 0x87411281a50aae) (w 0x3540d289a8805f 0x5c42a18023018e 0x1c108815b1076 0xa6c05f80a88047))) (q (q (w 0x3b409380f70812 0x69410c80c9019e 0x7c011821d005e 0x9341df82db06b2) (w 0x1d4c088875505f6 0x14c3a4879300ae 0x13c00380390eba 0x1b0c2ed86b70e2a)) (q (w 0x15ac36086390d72 0x3c022808b0076 0xc200fc03b00e6 0xc2017c01f00c2) (w 0x12c0668005036a 0xbe017801f0002 0x18a40a582230559 0x22343028275118e)))) (q (q (q (w 0x93c20289470ba6 0x1ae430886871016 0xa2c38e826f0d6e 0xbc00380190362) (w 0x301a018c00f0b72 0xe92018c03114ae 0x33c204825f01fa 0x3341e881330192)) (q (w 0x1daa005c00b018a 0x1bc02a829d01de 0x13f414581b1002e 0xe40b7805f0032) (w 0x3c00580050816 0x5c2db801a802f 0x2c002828b0816 0x2cc2ab822e802f))) (q (q (w 0x48c29785330432 0x35a00cc24300de 0x117c04880510012 0x2e407c802303f2) (w 0x2ee400c821102b6 0x1d74205803900be 0x140b787490f4e 0xbc01880170016)) (q (w 0x660078007003e 0x1734185865106bd 0x1a2434785c90c72 0xbec2a8825114d2) (w 0x11bc4da401b801e 0x18dc2f4830b008e 0xcac020801b0242 0x28b405289a9022e)))))) (q (q (q (q (q (w 0x117c0488547012a 0x13f40fd81f303f2 0x56c05c807f0046 0x4d4163829d0422) (w 0x33c07682630126 0x1d7417d836d0032 0x17c20587a70eaa 0x1b9c3a5874914ae)) (q (w 0x140b78039002e 0x7c01781d10016 0x1e00780070062 0x842a2808900b1) (w 0x19c07f8103003a 0x12c08080df0482 0x29c26e400b800e 0x69c2dc8c070ade))) (q (q (w 0x1c1f0820514aa 0x17140464017801e 0x20ec03280288033 0x22cc07880690136) (w 0x5c00383790796 0x26f406d80ba8037 0x1c445a88f50be2 0x93c38b87230c0a)) (q (w 0x42b882670146 0x1b5c343861d07fe 0x6c36186090d6e 0x137c083800b00ba) (w 0x159435c880b1136 0x141d483f90b56 0x760078007004a 0x1df4147801908a9)))) (q (q (q (w 0x10a00cc76b0e46 0xa3c1df824d0066 0x1ae44058017009e 0xbec2b286c10c72) (w 0x26ac1d3401f801e 0x211c16d8169050a 0xd6403f808108be 0x7c38c814d0af6)) (q (w 0xbec1aa891f0836 0x69c0d781ab0032 0x17400d801d006a 0x226c55784df020e) (w 0x1b5c2ed880b0c72 0x1b0c35c86c10cbe 0xfe41ff840d0d6e 0x5c2d583a90aca))) (q (q (w 0x94002800b0002 0x22ca000c00f000e 0x137c1bc83cb01e6 0xea43c387c307f2) (w 0xac147801f001a 0x5c000872b021a 0x3c01280050b56 0x30c2a3400180fa)) (q (w 0xe8c1d38459017a 0x4540038a31002e 0x3241c38409047a 0x81413f80171462) (w 0x16007800704aa 0x132005c109020d 0x86409f80dd0a72 0x2fc4d58009029e))))) (q (q (q (q (w 0x444005800504c6 0x81414080370072 0x5c001800704aa 0x80a002c00f0a42) (w 0x43c10e883b03fa 0x1c1028255031e 0x124009400b802e 0xa0c10e81e908a2)) (q (w 0x8f40fe80f501ba 0xa0400b803700f6 0x2c0038255040a 0x4dc4d08a308017) (w 0x140058387039a 0x95413f85210006 0x3c00b8007040a 0xac3a68a628007))) (q (q (w 0xc003810300d6 0x113c1d140058002 0x8b406e821d0896 0x33c1c38409044e) (w 0x9fc00b8a310192 0x3c0038255040a 0x53c18980dc8017 0xa0400580bf1356)) (q (w 0xc0038255040a 0x3c00b80390222 0xc01e8001000a 0x32401640018002) (w 0x3341e880110256 0xe00b8007018a 0x39a002c001007e 0x89c0068009070e)))) (q (w 0x37400a827f0fda 0x5bc0018005040a 0x9540008131004e 0x78017000e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h58 h59 h60 h62 h92 h93 h94 h100 h122 h123 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446302 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1062,(R u62 Z2341 62),Z3500⟩,⟨(R u7 Z341 7),(R (R Z1390 u92 92) u123 123),Z2541,Z3780⟩,⟨(R Z568 u44 44),(R u36 Z1822 36),Z2811,Z3926⟩,⟨(R u65 Z847 65),(R u121 Z2106 121),(R (R Z3155 u93 93) u126 126),Z4089⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1148 7),Z2401,Z3593⟩,⟨(R u65 Z418 65),Z1565,Z2594,Z3826⟩,⟨(R u14 Z602 14),(R u101 Z1896 101),Z2859,Z3951⟩,⟨Z906,(R Z2164 u122 122),Z3257,Z4120⟩⟩,⟨⟨Z141,(R u96 Z1226 96),(R Z2456 u44 44),Z3663⟩,⟨(R u90 Z480 90),(R u96 (R u94 Z1634 94) 96),(R (R Z2697 u100 100) u124 124),Z3863⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),(R Z2907 u128 128),Z3993⟩,⟨Z950,(R Z2217 u123 123),Z3318,Z4142⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u94 (R u90 Z1320 90) 94),(R Z2486 u128 128),Z3718⟩,⟨Z520,(R u36 Z1725 36),(R u62 Z2758 62),Z3896⟩,⟨(R u14 Z769 14),Z2051,(R u121 Z2944 121),(R Z4051 u93 93)⟩,⟨Z997,(R u37 Z2291 37),Z3385,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u22 Z1089 22),(R u14 Z2347 14),Z3515⟩,⟨(R u71 Z367 71),Z1402,(R Z2566 u58 58),Z3786⟩,⟨(R Z572 u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2830,Z3930⟩,⟨(R u22 Z865 22),(R (R Z2138 u44 44) u58 58),(R u62 (R (R Z3180 u30 30) u58 58) 62),Z4093⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1165 71),Z2411,Z3612⟩,⟨Z436,Z1571,(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R u101 (R Z1904 u69 69) 101),(R Z2885 u52 52),Z3955⟩,⟨Z919,(R Z2169 u122 122),(R (R Z3262 u123 123) u128 128),Z4124⟩⟩,⟨⟨Z158,Z1235,Z2463,Z3670⟩,⟨(R Z488 u78 78),Z1659,(R u37 Z2703 37),Z3873⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),(R Z4034 u93 93)⟩,⟨Z961,(R Z2222 u123 123),Z3323,Z4148⟩⟩,⟨⟨(R u7 Z306 7),Z1346,(R u57 Z2493 57),Z3724⟩,⟨Z526,Z1731,(R u22 Z2766 22),Z3906⟩,⟨(R u96 Z794 96),(R Z2060 u100 100),(R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60),(R Z4056 u93 93)⟩,⟨Z1003,(R u101 Z2307 101),Z3401,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u22 Z1098 22) u30 30),Z2366,Z3572⟩,⟨Z386,(R Z1468 u30 30),Z2580,Z3792⟩,⟨Z581,(R u37 Z1879 37),Z2839,Z3938⟩,⟨(R u22 Z877 22),Z2144,Z3211,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1182,Z2418,Z3635⟩,⟨(R u14 Z447 14),(R u96 Z1584 96),(R Z2642 u123 123),Z3840⟩,⟨(R u14 Z661 14),(R u37 Z1910 37),Z2891,(R Z3983 u93 93)⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),(R u60 Z3269 60),Z4132⟩⟩,⟨⟨Z178,(R u57 Z1253 57),Z2470,Z3696⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3877⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57),Z4040⟩,⟨Z970,Z2262,Z3330,Z4154⟩⟩,⟨⟨(R u71 Z319 71),(R Z1363 u59 59),Z2511,Z3756⟩,⟨Z538,Z1757,(R u62 (R u22 Z2771 22) 62),Z3914⟩,⟨(R u96 Z804 96),(R u57 Z2074 57),(R u62 (R u57 Z3106 57) 62),(R Z4060 u93 93)⟩,⟨(R Z1018 u92 92),(R u101 Z2316 101),Z3430,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),(R (R Z2381 u78 78) u126 126),Z3578⟩,⟨(R u1 Z398 1),(R Z1472 u30 30),(R Z2589 u122 122),Z3822⟩,⟨(R Z595 u92 92),(R u101 Z1890 101),Z2850,Z3946⟩,⟨Z894,Z2152,(R Z3234 u59 59),Z4116⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1213 96),Z2430,Z3656⟩,⟨(R u14 Z458 14),(R u96 Z1589 96),Z2674,Z3859⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 Z1932 101),Z2898,Z3989⟩,⟨Z944,Z2197,(R u62 (R u60 Z3276 60) 62),Z4136⟩⟩,⟨⟨(R Z189 u100 100),(R u121 (R u90 Z1271 90) 121),Z2479,Z3710⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R u101 Z2738 101),Z3881⟩,⟨(R u71 Z751 71),Z2011,(R u121 Z2940 121),Z4044⟩,⟨(R Z993 u52 52),Z2276,Z3338,Z4164⟩⟩,⟨⟨(R u71 Z328 71),(R Z1367 u59 59),(R u121 Z2525 121),Z3773⟩,⟨Z545,Z1765,(R (R Z2803 u86 86) u126 126),Z3922⟩,⟨(R u1 Z830 1),(R u121 Z2093 121),(R u57 Z3118 57),Z4085⟩,⟨Z1023,Z2329,Z3458,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1073 u69 69) u86 86) u93 93),(R u14 Z2342 14),Z3506⟩,⟨(R u7 Z343 7),(R (R Z1391 u92 92) u123 123),(R (R Z2562 u52 52) u58 58),Z3782⟩,⟨(R Z569 u44 44),(R u36 Z1825 36),Z2817,Z3927⟩,⟨(R u65 Z853 65),(R u121 Z2109 121),(R u62 Z3161 62),Z4090⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1149 7),Z2404,Z3596⟩,⟨(R u65 Z422 65),Z1566,Z2610,Z3827⟩,⟨(R u14 Z605 14),(R u101 Z1898 101),(R Z2880 u52 52),Z3952⟩,⟨(R u90 Z910 90),(R Z2166 u122 122),(R (R Z3258 u123 123) u128 128),Z4121⟩⟩,⟨⟨Z155,Z1227,(R Z2458 u44 44),Z3665⟩,⟨Z481,(R u96 (R u94 Z1635 94) 96),(R (R Z2698 u100 100) u124 124),Z3864⟩,⟨(R u7 Z713 7),(R u101 Z1939 101),(R Z2909 u128 128),Z3994⟩,⟨Z952,(R Z2219 u123 123),Z3319,Z4143⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u94 (R u90 Z1331 90) 94),(R Z2487 u128 128),Z3719⟩,⟨Z522,(R u36 Z1726 36),(R u22 Z2760 22),Z3899⟩,⟨(R u14 Z771 14),Z2053,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4052 u93 93)⟩,⟨Z999,(R u37 Z2294 37),Z3386,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u22 Z1092 22),(R u62 (R u14 Z2348 14) 62),Z3531⟩,⟨(R u71 Z368 71),(R u60 Z1403 60),(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨Z573,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2833,Z3931⟩,⟨Z868,(R (R Z2140 u44 44) u58 58),(R u62 (R (R Z3181 u30 30) u58 58) 62),Z4094⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1172 71),Z2412,Z3613⟩,⟨Z440,Z1572,(R (R Z2619 u52 52) u59 59),Z3833⟩,⟨(R u14 Z653 14),Z1905,Z2886,Z3956⟩,⟨Z921,Z2170,(R u62 (R u60 Z3265 60) 62),Z4125⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1248 57),Z2465,Z3675⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3874⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),Z4036⟩,⟨Z964,Z2250,Z3324,Z4149⟩⟩,⟨⟨(R u7 Z315 7),Z1349,(R u57 Z2497 57),Z3733⟩,⟨Z529,Z1732,(R u62 Z2767 62),(R Z3907 u93 93)⟩,⟨(R u96 Z801 96),Z2064,(R u60 (R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59) 60),(R Z4057 u93 93)⟩,⟨Z1006,(R u101 Z2310 101),Z3410,Z1006⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u22 Z1101 22) u30 30),(R (R Z2378 u78 78) u126 126),Z3574⟩,⟨Z387,(R Z1469 u30 30),Z2583,Z3805⟩,⟨Z583,(R u37 Z1880 37),Z2841,Z3940⟩,⟨Z880,Z2145,Z3231,Z4102⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u22 Z1183 22),Z2420,Z3652⟩,⟨(R u14 Z451 14),(R u96 Z1585 96),(R Z2644 u123 123),Z3841⟩,⟨(R u14 Z663 14),(R u37 Z1911 37),Z2892,Z3985⟩,⟨Z932,(R (R Z2194 u44 44) u59 59),(R u60 Z3270 60),Z4133⟩⟩,⟨⟨Z179,(R u57 Z1254 57),Z2472,Z3706⟩,⟨Z500,(R u101 (R u65 Z1692 65) 101),(R u101 Z2732 101),Z3878⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z4041⟩,⟨Z972,(R (R Z2270 u100 100) u124 124),Z3331,Z4157⟩⟩,⟨⟨(R u71 Z320 71),(R Z1364 u59 59),(R u121 Z2516 121),Z3759⟩,⟨Z540,Z1758,(R u62 (R u22 Z2773 22) 62),Z3919⟩,⟨(R Z806 u78 78),(R u57 Z2076 57),(R u62 (R u57 Z3110 57) 62),(R Z4061 u93 93)⟩,⟨(R Z1020 u92 92),(R u101 Z2317 101),Z3433,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1139 7),Z2382,Z3579⟩,⟨(R u1 Z402 1),Z1473,(R Z2591 u122 122),Z3823⟩,⟨(R Z596 u92 92),(R u101 Z1891 101),Z2855,Z3947⟩,⟨(R u90 Z899 90),Z2156,Z3251,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1215,Z2432,Z3658⟩,⟨(R u90 Z469 90),Z1597,Z2677,Z3860⟩,⟨(R (R u14 Z677 14) u30 30),(R u101 Z1933 101),Z2901,Z3990⟩,⟨Z945,Z2201,(R u62 Z3278 62),Z4139⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1276 121),(R Z2482 u128 128),Z3712⟩,⟨Z514,Z1712,(R u101 Z2740 101),Z3882⟩,⟨Z754,(R u36 Z2024 36),(R u121 Z2941 121),Z4045⟩,⟨(R Z994 u52 52),(R u37 Z2278 37),Z3339,(R Z994 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z1384,(R u121 Z2529 121),Z3775⟩,⟨Z546,(R u36 Z1773 36),(R (R Z2804 u86 86) u126 126),Z3923⟩,⟨Z833,(R u121 Z2096 121),(R u57 Z3124 57),Z4086⟩,⟨(R u22 Z1025 22),(R u62 Z2335 62),Z3469,(R u22 Z1025 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u22 Z1080 22),(R u62 (R u14 Z2345 14) 62),Z3509⟩,⟨(R u71 Z365 71),(R (R Z1392 u92 92) u123 123),(R (R Z2563 u52 52) u58 58),Z3783⟩,⟨(R Z570 u44 44),(R u36 Z1831 36),Z2824,Z3928⟩,⟨Z859,Z2117,(R u62 Z3172 62),Z4091⟩⟩,⟨⟨(R u65 Z65 65),Z1151,Z2406,Z3610⟩,⟨(R u65 Z427 65),Z1568,(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨(R u14 Z609 14),(R u101 Z1899 101),(R Z2881 u52 52),Z3953⟩,⟨(R Z913 u86 86),(R Z2167 u122 122),(R (R Z3259 u123 123) u128 128),Z4122⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1228 96),(R Z2461 u44 44),Z3666⟩,⟨(R u90 Z482 90),(R u96 (R u94 Z1646 94) 96),(R (R Z2699 u100 100) u124 124),Z3866⟩,⟨(R u7 Z714 7),(R u101 Z1940 101),(R Z2910 u128 128),Z3995⟩,⟨Z954,(R Z2220 u123 123),Z3321,Z4146⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R u90 Z1338 90) u92 92) u122 122),Z2488,Z3721⟩,⟨Z523,(R u36 Z1727 36),(R u62 (R u22 Z2762 22) 62),Z3900⟩,⟨(R Z783 u32 32),Z2057,(R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60),(R Z4054 u93 93)⟩,⟨Z1000,Z2299,Z3388,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u22 Z1095 22),(R u62 (R u14 Z2349 14) 62),Z3534⟩,⟨(R u71 Z369 71),(R u60 Z1404 60),Z2571,Z3789⟩,⟨Z576,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2834,Z3932⟩,⟨(R u22 Z871 22),(R (R Z2141 u44 44) u58 58),(R u62 (R (R Z3183 u30 30) u58 58) 62),Z4095⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),Z2414,Z3620⟩,⟨(R u14 Z441 14),(R Z1577 u32 32),Z2627,Z3835⟩,⟨(R u14 Z656 14),(R u37 Z1906 37),Z2888,Z3959⟩,⟨Z922,Z2188,(R u62 Z3266 62),Z4130⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1250 57),Z2466,Z3689⟩,⟨Z496,(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37),Z3875⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z4037⟩,⟨Z966,Z2253,Z3327,Z4152⟩⟩,⟨⟨(R u7 Z316 7),Z1355,(R u57 Z2499 57),Z3752⟩,⟨Z531,Z1737,(R u62 (R u22 Z2768 22) 62),(R Z3908 u93 93)⟩,⟨Z802,(R u57 Z2067 57),(R u60 (R (R (R Z3077 u44 44) u52 52) u59 59) 60),(R Z4058 u93 93)⟩,⟨Z1008,(R u101 Z2311 101),Z3424,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u22 Z1102 22) u30 30),(R (R Z2379 u78 78) u126 126),Z3575⟩,⟨(R u1 Z389 1),(R Z1470 u30 30),Z2586,Z3820⟩,⟨Z587,(R u37 (R Z1888 u5 5) 37),Z2843,Z3943⟩,⟨(R u22 Z883 22),Z2147,(R Z3232 u59 59),Z4114⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u22 Z1194 22),Z2424,Z3653⟩,⟨(R u14 Z453 14),(R u96 Z1586 96),(R Z2645 u123 123),Z3854⟩,⟨(R u14 Z665 14),(R u37 Z1913 37),Z2895,Z3986⟩,⟨Z935,(R (R Z2195 u44 44) u59 59),Z3272,Z4134⟩⟩,⟨⟨Z181,(R u121 (R u90 Z1265 90) 121),Z2474,Z3707⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),(R u101 Z2734 101),Z3879⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4042⟩,⟨Z975,(R (R Z2273 u100 100) u124 124),Z3335,Z4158⟩⟩,⟨⟨(R u71 Z321 71),(R Z1365 u59 59),(R u121 Z2519 121),Z3762⟩,⟨Z541,(R Z1760 u100 100),Z2780,Z3920⟩,⟨Z811,(R u57 Z2080 57),(R u62 (R u57 Z3111 57) 62),(R Z4064 u93 93)⟩,⟨(R Z1021 u92 92),(R u101 Z2322 101),Z3437,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1145 7),Z2388,Z3589⟩,⟨Z410,Z1553,(R Z2592 u122 122),Z3824⟩,⟨(R Z597 u92 92),(R u101 Z1892 101),Z2856,Z3949⟩,⟨(R u90 Z904 90),Z2158,Z3252,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1217 96),Z2434,Z3660⟩,⟨Z470,Z1598,Z2680,Z3861⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1934 101),Z2904,Z3991⟩,⟨Z947,Z2203,(R u60 Z3281 60),Z4140⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1277 121),(R Z2484 u128 128),Z3713⟩,⟨Z515,(R u36 Z1723 36),(R u101 Z2746 101),Z3883⟩,⟨Z758,(R u36 Z2028 36),(R u121 Z2942 121),Z4046⟩,⟨(R Z995 u52 52),(R u37 Z2281 37),Z3382,(R Z995 u52 52)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1388 u92 92),(R u121 Z2532 121),Z3776⟩,⟨Z554,(R Z1813 u100 100),Z2806,Z3924⟩,⟨(R u65 Z840 65),(R u121 Z2100 121),(R u121 Z3142 121),Z4087⟩,⟨(R u22 Z1028 22),(R u14 Z2336 14),Z3477,(R u22 Z1028 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u22 Z1083 22),(R u62 Z2346 62),Z3512⟩,⟨(R u71 Z366 71),(R Z1393 u123 123),(R (R Z2565 u52 52) u58 58),Z3784⟩,⟨(R Z571 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2829,Z3929⟩,⟨Z864,Z2126,(R u62 (R Z3179 u58 58) 62),Z4092⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1161 71),Z2409,Z3611⟩,⟨(R u65 Z428 65),Z1569,(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 Z1901 101),(R Z2884 u52 52),Z3954⟩,⟨Z917,(R Z2168 u122 122),(R (R Z3260 u123 123) u128 128),Z4123⟩⟩,⟨⟨(R u36 Z157 36),(R Z1231 u86 86),Z2462,Z3668⟩,⟨(R u90 Z486 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2700,Z3868⟩,⟨(R u7 Z716 7),(R u101 Z1941 101),(R Z2911 u128 128),Z3998⟩,⟨Z958,(R Z2221 u123 123),Z3322,Z4147⟩⟩,⟨⟨(R u7 Z305 7),Z1341,(R u57 Z2490 57),Z3722⟩,⟨Z525,(R u36 Z1728 36),(R u62 Z2764 62),Z3905⟩,⟨(R u96 Z790 96),(R Z2059 u100 100),(R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60),(R Z4055 u93 93)⟩,⟨Z1002,(R u101 Z2304 101),Z3390,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u22 Z1097 22) u30 30),Z2356,Z3536⟩,⟨(R u71 Z370 71),(R u60 Z1414 60),Z2579,Z3791⟩,⟨Z577,(R u37 Z1873 37),Z2837,Z3937⟩,⟨(R u22 Z876 22),(R (R Z2143 u44 44) u58 58),(R u62 (R (R Z3184 u30 30) u58 58) 62),Z4096⟩⟩,⟨⟨Z88,(R u71 Z1175 71),Z2415,Z3632⟩,⟨Z444,(R Z1578 u32 32),(R Z2641 u123 123),Z3837⟩,⟨(R u14 Z659 14),(R u37 Z1908 37),Z2889,Z3982⟩,⟨Z924,(R (R Z2191 u44 44) u59 59),(R u62 Z3267 62),Z4131⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1251 57),Z2468,Z3690⟩,⟨Z497,(R u37 (R u1 Z1677 1) 37),Z2722,Z3876⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z4039⟩,⟨Z969,Z2256,Z3328,Z4153⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1358,(R u57 Z2503 57),Z3754⟩,⟨Z535,Z1755,(R u62 Z2770 62),Z3913⟩,⟨(R u96 Z803 96),(R u57 Z2070 57),Z3105,(R Z4059 u93 93)⟩,⟨(R Z1017 u92 92),(R u101 Z2313 101),Z3427,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1129,(R (R Z2380 u78 78) u126 126),Z3577⟩,⟨(R u1 Z396 1),(R Z1471 u30 30),(R Z2588 u122 122),Z3821⟩,⟨(R Z593 u92 92),(R u101 Z1889 101),Z2847,(R Z3944 u93 93)⟩,⟨(R u90 Z892 90),Z2150,(R Z3233 u59 59),Z4115⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u22 Z1195 22),Z2427,Z3654⟩,⟨Z455,(R u96 Z1588 96),(R Z2646 u123 123),Z3858⟩,⟨(R (R u14 Z675 14) u30 30),Z1931,Z2897,Z3988⟩,⟨Z938,(R Z2196 u59 59),(R u62 (R u60 Z3275 60) 62),Z4135⟩⟩,⟨⟨Z184,(R u121 (R u90 Z1270 90) 121),Z2476,Z3708⟩,⟨Z509,(R u101 (R u65 Z1703 65) 101),(R u101 Z2736 101),Z3880⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z4043⟩,⟨(R Z992 u52 52),(R (R Z2274 u100 100) u124 124),Z3337,Z4161⟩⟩,⟨⟨(R u71 Z327 71),(R Z1366 u59 59),(R u121 Z2523 121),Z3763⟩,⟨Z544,(R Z1761 u100 100),Z2791,Z3921⟩,⟨(R u1 Z814 1),Z2086,(R u62 (R u57 Z3112 57) 62),Z4083⟩,⟨(R Z1022 u92 92),Z2325,Z3439,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1146 7),Z2394,Z3591⟩,⟨(R u65 Z415 65),Z1564,(R Z2593 u122 122),Z3825⟩,⟨(R Z598 u92 92),(R u101 Z1895 101),Z2858,Z3950⟩,⟨(R u90 Z905 90),Z2161,Z3253,Z4119⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1225 96),Z2435,Z3661⟩,⟨(R u90 Z476 90),(R Z1605 u93 93),Z2686,Z3862⟩,⟨Z705,(R u101 Z1936 101),(R Z2906 u128 128),Z3992⟩,⟨Z948,Z2214,Z3317,Z4141⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u94 (R u90 Z1319 90) 94),(R Z2485 u128 128),Z3716⟩,⟨Z519,(R u36 Z1724 36),Z2753,Z3895⟩,⟨(R u14 Z759 14),Z2035,(R u121 Z2943 121),Z4049⟩,⟨(R Z996 u52 52),(R u37 Z2285 37),Z3384,(R Z996 u52 52)⟩⟩,⟨⟨Z334,(R (R Z1389 u92 92) u123 123),Z2537,Z3778⟩,⟨Z557,(R Z1814 u100 100),Z2807,Z3925⟩,⟨(R u65 Z845 65),(R u121 Z2102 121),(R u121 Z3143 121),Z4088⟩,⟨(R u22 Z1032 22),(R u62 (R u14 Z2339 14) 62),Z3479,(R u22 Z1032 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
