import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214255623) (lf 155653) (lf 155653)) (lf 11611185285) (lf 8412670170696942895236) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 100067101294636) (lf 112710479093893) (lf 112710479093893)) (lf 97318390292645) (lf 132506252353741) (lf 2007219)) (node (node (lf 84023517546408279781031942) (lf 15033172035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1098979476296319140) (lf 977398781112287384) (lf 9445881521099734106334)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 12953575599) (lf 9445746397715736690848) (lf 3260711))) (node (node (node (lf 872488965) (lf 15033171975) (lf 872488965) (lf 872488965)) (lf 15503515811) (lf 40136872591368) (lf 139104127590605)) (node (node (lf 1302663) (lf 12886376512) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 14430150867) (lf 16443547829)) (node (node (lf 252215324504653832) (lf 123158724870216) (lf 252215324504653832) (lf 252215324504653832)) (lf 135802505339063) (lf 68725987057749) (lf 1157564759124345024)) (node (lf 88521357631641) (lf 1581121) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 319495) (lf 105563317338136) (lf 319495) (lf 319495)) (lf 1515697) (lf 1794243) (lf 132507192090799)) (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (lf 1369121227842879504) (lf 1098997070630109380) (lf 16980599019)) (node (node (lf 87421711769747) (lf 1966287) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974297) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 8264866511433774596240) (lf 1153027620231119008) (lf 495452590436827174) (lf 3178833))) (node (node (node (lf 110511187370117) (lf 12215091254) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 1695823) (lf 16175177937)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 9076798002144061571222) (lf 1153060609606975724)) (node (node (lf 10738704524) (lf 138552827412566) (lf 10738704524) (lf 10738704524)) (lf 137451705548954) (lf 53332690051105) (lf 3277077)) (node (lf 12013838499) (lf 55531042054213) (lf 7315742763) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 548871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 13429788191944845393964)) (node (node (lf 918828891648401540) (lf 109962706092076) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125901) (lf 123709085524113) (lf 2023603)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 134152768102564) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 14966841503) (lf 106115691372703) (lf 7181475939) (lf 3326251))) (node (node (node (lf 1409392645) (lf 15435874311) (lf 1409392645) (lf 1409392645)) (lf 127005875298467) (lf 14564270279) (lf 9298240007368016167084)) (node (node (lf 927837191354318982) (lf 1474639) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 14430134419) (lf 17114783959)) (node (node (lf 101715631349911) (lf 138551887888456) (lf 101715631349911) (lf 101715631349911)) (lf 9076653869361651925158) (lf 12839492374438441861196) (lf 3162371)) (node (lf 123705863954585) (lf 35738356162593) (lf 486444291670442020) (lf 3227973))) (node (node (node (lf 1368199) (lf 10201194520) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 1679437) (lf 140203773485287)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 12953460911) (lf 134154714497220) (lf 17114816731)) (node (node (lf 120407060603027) (lf 17047347326) (lf 120407060603027) (lf 120407060603027)) (lf 12953526453) (lf 123710025195679) (lf 3178765)) (node (lf 8265006124671490523280) (lf 1597507) (lf 1892581) (lf 3227987))) (node (node (node (lf 13490069641) (lf 13423050824) (lf 13490069641) (lf 13490069641)) (lf 33538124898341) (lf 909391) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 1378131176212152338) (lf 123709622509781) (lf 139105000128748)) (node (node (lf 6375612447) (lf 16107962464) (lf 6375612447) (lf 6375612447)) (lf 173727132655660) (lf 53332622835744) (lf 3277079)) (node (lf 1351717) (lf 55531042021381) (lf 4501501009324950700074) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 8486430125394151096454) (lf 139104127639781)) (node (node (lf 385041) (lf 117659287601196) (lf 385041) (lf 385041)) (lf 1062946280693907596) (lf 1728595) (lf 1859795)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 8255168603) (lf 141304359002305)) (node (lf 53328528793625) (lf 12819292335) (lf 15772459235) (lf 3309875))) (node (node (node (lf 4630814725) (lf 16912449543) (lf 4630814725) (lf 4630814725)) (lf 1368229) (lf 876635) (lf 1957999)) (node (node (lf 5435957261) (lf 15033860192) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 51132995625029) (lf 16577650871)) (node (node (lf 972865490711134344) (lf 14362001487) (lf 972865490711134344) (lf 972865490711134344)) (lf 9076653868811560468630) (lf 69825498701915) (lf 3227907)) (node (lf 123705863938201) (lf 292768064666468384) (lf 9003074083391570215076) (lf 3260743))) (node (node (node (lf 40133315338245) (lf 123155503644696) (lf 40133315338245) (lf 40133315338245)) (lf 129204361732267) (lf 6241755205) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 51682885648454) (lf 2072701)) (node (node (lf 14698111123) (lf 126458065109076) (lf 14698111123) (lf 14698111123)) (lf 864792845495992472) (lf 140202699612375) (lf 3162383)) (node (lf 6644080675) (lf 811075) (lf 16175112393) (lf 3195229))) (node (node (node (lf 1207006482650996740) (lf 14362574934) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 33538124849165) (lf 1958095) (lf 811091)) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 123709622509721) (lf 69827243663423)) (node (node (lf 6375596055) (lf 16107995236) (lf 6375596055) (lf 6375596055)) (lf 35738356211743) (lf 123710025113761) (lf 3178785)) (node (lf 10773348923200854310916) (lf 112713432342661) (lf 16040943787) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 14227767303) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 40136939708425) (lf 132507057823917)) (node (node (lf 1187975) (lf 16107536428) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 6107619411) (lf 16980549861)) (node (node (lf 7896026205551422750854) (lf 13422420040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253966913945622) (lf 53332555817045) (lf 141304224686305)) (node (lf 53330676293657) (lf 17114325151) (lf 8634112179769926238370) (lf 3277117))) (node (node (node (lf 882795696314450053) (lf 10470227992) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879620745) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 3288604689) (lf 16912908412) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 50583239802948) (lf 8389615707)) (node (node (lf 972878685320454280) (lf 15302516836) (lf 972878685320454280) (lf 972878685320454280)) (lf 3825655833) (lf 69825498701855) (lf 3293443)) (node (lf 106113677861009) (lf 141300197744801) (lf 60480052543558) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 138548666662936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129204361715875) (lf 15906480325) (lf 17248952559)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 122610110881991) (lf 68727664902236)) (node (node (lf 87971467575436) (lf 123159664394326) (lf 87971467575436) (lf 87971467575436)) (lf 16845725851) (lf 9371954918370892693662) (lf 3293455)) (node (lf 3422904355) (lf 1859779) (lf 131956832239816) (lf 3277151))) (node (node (node (lf 95118293082253) (lf 1966236) (lf 95118293082253) (lf 95118293082253)) (lf 3984712917445207425036) (lf 53331750363153) (lf 2023669)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 1466531) (lf 119311307448473) (lf 69827176415294)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 69823216672815) (lf 1153045214564909264) (lf 3309861)) (node (lf 15369281699) (lf 117111747289221) (lf 68726792478821) (lf 11543085063))))) (node (node (node (node (node (lf 286725) (lf 12214919222) (lf 286725) (lf 286725)) (lf 12148056197) (lf 8412670172895966150788) (lf 59930162339885)) (node (node (lf 112711552835717) (lf 105564659515436) (lf 112711552835717) (lf 112711552835717)) (lf 97318390292621) (lf 123709085556881) (lf 2056439)) (node (node (lf 87421443301523) (lf 15033983072) (lf 87421443301523) (lf 87421443301523)) (lf 134152768102578) (lf 1008925627905540248) (lf 9445881521099734106302)) (node (lf 14966579355) (lf 12953575583) (lf 1153045214162190496) (lf 3309863))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (lf 12282355879) (lf 43985364631560) (lf 139104127590573)) (node (node (lf 1433735) (lf 1474627) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 14698586323) (lf 16443416757)) (node (node (lf 252219172996694024) (lf 125357748158536) (lf 252219172996694024) (lf 252219172996694024)) (lf 105015642742935) (lf 68725987057741) (lf 1157564759124213952)) (node (lf 106113677910173) (lf 35738356260921) (lf 59380406698052) (lf 3350935))) (node (node (node (lf 581639) (lf 10201096216) (lf 581639) (lf 581639)) (lf 1515657) (lf 1925315) (lf 140203907735783)) (node (node (lf 11879456909) (lf 109963377180726) (lf 11879456909) (lf 11879456909)) (lf 11879702701) (lf 118761551708356) (lf 16980599003)) (node (node (lf 10671595675) (lf 16912449615) (lf 10671595675) (lf 10671595675)) (lf 12953526455) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 8265006124671624773784) (lf 1153027620231053472) (lf 131407143526599) (lf 3211601))) (node (node (node (lf 13490004101) (lf 12886179904) (lf 13490004101) (lf 13490004101)) (lf 26941055131685) (lf 663631) (lf 132507057660081)) (node (node (lf 46730922074117) (lf 117660629778496) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 9076770979996205891734) (lf 1153060609606975724)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 137450900242586) (lf 53332555735073) (lf 3326229)) (node (lf 11476983971) (lf 46734143692805) (lf 7449960547) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 1105987) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 132507057873125)) (node (node (lf 918828892453707908) (lf 11543371820) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739076749) (lf 132505178546321) (lf 2056419)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 6778806307) (lf 3178801))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (lf 127005875364007) (lf 119310502125705) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 1695924) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 14698569875) (lf 17114783927)) (node (node (lf 119307817394327) (lf 139651399532616) (lf 119307817394327) (lf 119307817394327)) (lf 9076653869361651925142) (lf 12839492372788973043788) (lf 3187075)) (node (lf 123708011454623) (lf 35737953509409) (lf 59380406452260) (lf 3162439))) (node (node (node (lf 1630343) (lf 13892780056) (lf 1630343) (lf 1630343)) (lf 1342130966160048171) (lf 5436448837) (lf 140203773485231)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 16174686383) (lf 134154915848388) (lf 2089211)) (node (node (lf 14698127515) (lf 117661971955796) (lf 14698127515) (lf 14698127515)) (lf 106115288703129) (lf 140202833862871) (lf 3195149)) (node (lf 1335331) (lf 565315) (lf 16175128777) (lf 3277139))) (node (node (node (lf 13490135177) (lf 1278031) (lf 13490135177) (lf 13490135177)) (lf 33538393350181) (lf 1712335) (lf 1007715)) (node (node (lf 17044108140563) (lf 16107700288) (lf 17044108140563) (lf 17044108140563)) (lf 12282405043) (lf 119311441764553) (lf 140754468897004)) (node (node (lf 2080595991) (lf 138553498501216) (lf 2080595991) (lf 2080595991)) (lf 173731159187500) (lf 53332488618016) (lf 3326231)) (node (lf 55528357404707) (lf 97926090784102505085681668) (lf 16040960235) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1695751) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 8486466157489704943750) (lf 139104127639725)) (node (node (lf 253959) (lf 123156845821996) (lf 253959) (lf 253959)) (lf 1062944631225090188) (lf 5839167571) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 16913031292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 30239992635415) (lf 14967070931) (lf 141304358904033)) (node (lf 53330676293663) (lf 12819292319) (lf 15772475619) (lf 3178813))) (node (node (node (lf 11074117765) (lf 16912539772) (lf 11074117765) (lf 11074117765)) (lf 1450151) (lf 12175328519692063703106) (lf 69826438324327)) (node (node (lf 2214731785) (lf 15302295652) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 51132995624981) (lf 2056315)) (node (node (lf 972878685320454294) (lf 15033172047) (lf 972878685320454294) (lf 972878685320454294)) (lf 1515577) (lf 53332690034719) (lf 3252619)) (node (lf 106113677893777) (lf 292768064398032928) (lf 1892455) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 125354526933016) (lf 40133852209157) (lf 40133852209157)) (lf 11611234467) (lf 7315497029) (lf 16175194349)) (node (node (lf 3422724115) (lf 16107618358) (lf 3422724115) (lf 3422724115)) (lf 16174686381) (lf 51682885648406) (lf 68727732019293)) (node (node (lf 981871590655615122) (lf 16107864148) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819259547) (lf 140202699579551) (lf 3211535)) (node (lf 2886000675) (lf 1614019) (lf 1974501) (lf 3244381))) (node (node (node (lf 1207006484530044932) (lf 15033663584) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 59927477723173) (lf 1712209) (lf 811059)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (lf 1499315) (lf 119311441666201) (lf 69826438225983)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 69823350956087) (lf 141302345490593) (lf 3277089)) (node (lf 1315106069726666756) (lf 125908377215173) (lf 15772442795) (lf 10201653272)))) (node (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (lf 10847144912193109417990) (lf 44535120453641) (lf 139104396091597)) (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 5839151123) (lf 16980549845)) (node (node (lf 1253401) (lf 13893173320) (lf 1253401) (lf 1253401)) (lf 252231819058266134) (lf 68725987057755) (lf 141304224686273)) (node (lf 53330676293649) (lf 140200551833775) (lf 1876069) (lf 3309885))) (node (node (node (lf 1105927) (lf 94568200896536) (lf 1105927) (lf 1105927)) (lf 1450149) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 5436088337) (lf 17047126142) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 50583239802900) (lf 8523833451)) (node (node (lf 1269787) (lf 15435874383) (lf 1269787) (lf 1269787)) (lf 4362543129) (lf 69825364451415) (lf 3326211)) (node (lf 123705863905425) (lf 141300197630113) (lf 60480052543526) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 15772016811) (lf 13758931085) (lf 16175194289)) (node (node (lf 3025491222364862709779) (lf 13087801408) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460881) (lf 122610110881943) (lf 68727664902204)) (node (node (lf 10738704538) (lf 125358687682646) (lf 10738704538) (lf 10738704538)) (lf 104465551409306) (lf 9371950412022486253726) (lf 3326223)) (node (lf 3615787041520735256611) (lf 1613893) (lf 1925227) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 16912711804) (lf 112710479126669) (lf 112710479126669)) (lf 3984766962290204688396) (lf 12396576851988690042896) (lf 2056437)) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (lf 1466515) (lf 123709622395033) (lf 69826371108926)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 1013431976446263456) (lf 3326245)) (node (lf 99517413499043) (lf 125908377182341) (lf 59930565189677) (lf 11543830572))))) (node (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (lf 15369412773) (lf 56630687899719) (lf 68726792233005)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (lf 95119232770189) (lf 132505178579089) (lf 2023651)) (node (node (lf 100615582834835) (lf 15301640259) (lf 100615582834835) (lf 100615582834835)) (lf 1098979476296319140) (lf 1008925627771322520) (lf 9445881521099733975230)) (node (lf 12819095703) (lf 17114341567) (lf 1859683) (lf 3326247))) (node (node (node (lf 2483101701) (lf 15301640199) (lf 2483101701) (lf 2483101701)) (lf 15503581351) (lf 43985364615176) (lf 139104127393965)) (node (node (lf 1433759) (lf 1597620) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 14295916691) (lf 1135041811574325428)) (node (node (lf 252219172996677640) (lf 126457259802696) (lf 252219172996677640) (lf 252219172996677640)) (lf 135802505322647) (lf 68725718556749) (lf 1157564758318907584)) (node (lf 123705863954589) (lf 35738356260913) (lf 59380406698020) (lf 3178821))) (node (node (node (lf 1122439) (lf 13087473688) (lf 1122439) (lf 1122439)) (lf 828759099600830600) (lf 1925339) (lf 132507192058031)) (node (node (lf 14026940557) (lf 12214460470) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 134154915848402) (lf 2072827)) (node (node (lf 120407194837147) (lf 16913129596) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 123710025195735) (lf 3293449)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 9076870067985174806694) (lf 3342673))) (node (node (node (lf 10268844169) (lf 1278019) (lf 10268844169) (lf 10268844169)) (lf 33538393350187) (lf 647239) (lf 17248952529)) (node (node (lf 1243006692703223812) (lf 123158187999296) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 3691405347) (lf 9076798002144061472918) (lf 140754468946164)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (lf 1126004372394033306) (lf 53332622934096) (lf 3211543)) (node (lf 15235113123) (lf 55530236715013) (lf 8255299691) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 1597575) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 127008023060679) (lf 139104396091627)) (node (node (lf 139271) (lf 13892943916) (lf 139271) (lf 139271)) (lf 792728653582860428) (lf 132506252353681) (lf 2056403)) (node (node (lf 100615985488019) (lf 1966147) (lf 100615985488019) (lf 100615985488019)) (lf 34638441930775) (lf 8255152219) (lf 141304359002353)) (node (lf 1318945) (lf 140200686117039) (lf 7181492323) (lf 3211569))) (node (node (node (lf 2483200005) (lf 1966087) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 9298226494919463764140)) (node (node (lf 1140957193) (lf 14228553812) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 8043744303020015894674) (lf 16577781975)) (node (node (lf 119309428072601) (lf 14227767375) (lf 119309428072601) (lf 119309428072601)) (lf 9076626847213796245654) (lf 1826911) (lf 3195139)) (node (lf 88521223381137) (lf 292768064666533936) (lf 15906676933) (lf 3211591))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 1342130966160039970) (lf 6241787981) (lf 9372026984762366017742)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 1761367) (lf 2056427)) (node (node (lf 10671579283) (lf 123159530176596) (lf 10671579283) (lf 10671579283)) (lf 12416622745) (lf 123710025162911) (lf 3260685)) (node (lf 2617548835) (lf 581699) (lf 1974503) (lf 3293523))) (node (node (node (lf 7379382255801213173892) (lf 1695900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416805) (lf 1695943) (lf 1007699)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 1482931) (lf 119311441764505) (lf 2089087)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 141302345490649) (lf 3277083)) (node (lf 55528357404677) (lf 97926681079912863791333380) (lf 15906726059) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1105999) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 1646665) (lf 139104396091621)) (node (node (lf 385055) (lf 125355869110316) (lf 385055) (lf 385055)) (lf 1062946280693858444) (lf 6107603027) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 17046683715) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 14967070875) (lf 141304358904001)) (node (lf 35736342700049) (lf 17114325175) (lf 15504007331) (lf 3195197))) (node (node (node (lf 13221601413) (lf 17046683655) (lf 13221601413) (lf 13221601413)) (lf 1515687) (lf 1695949) (lf 69826438324271)) (node (node (lf 3288473609) (lf 15436513382) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 46734814781461) (lf 8523849851)) (node (node (lf 972878684850667656) (lf 15034081376) (lf 972878684850667656) (lf 972878684850667656)) (lf 35737953558553) (lf 69825498701911) (lf 3260675)) (node (lf 123705863938193) (lf 292766964886405152) (lf 61029808365639) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 15772000427) (lf 7315628109) (lf 141303419363565)) (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 47834259308566) (lf 68727731888189)) (node (node (lf 88521223397517) (lf 138552693194836) (lf 88521223397517) (lf 88521223397517)) (lf 12819194011) (lf 8265145767599913156766) (lf 3244303)) (node (lf 3422871587) (lf 1630403) (lf 1876169) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 15302099044) (lf 86321394720901) (lf 86321394720901)) (lf 2213825486369090469900) (lf 53331750395977) (lf 679987)) (node (node (lf 47832447000599) (lf 1695811) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 123709622493385) (lf 69827176546398)) (node (node (lf 3468267126628559306774) (lf 139653278580836) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823350956079) (lf 123709622460577) (lf 3178789)) (node (lf 11611185315) (lf 117111478853765) (lf 9224444023324234498218) (lf 1277959)))) (node (node (node (node (lf 873787397950718084) (lf 14362001415) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419427) (lf 44535120437257) (lf 139104396091565)) (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 6107586579) (lf 16980549813)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 279253966913847318) (lf 68725718605909) (lf 141303419248833)) (node (lf 10625612834976808763408) (lf 140200551833759) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 73735) (lf 12080840728) (lf 73735) (lf 73735)) (lf 1515685) (lf 1794255) (lf 132507192090855)) (node (node (lf 5436219409) (lf 105565330604086) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 46734747664404) (lf 8523833435)) (node (node (lf 155037179559963) (lf 15436734566) (lf 155037179559963) (lf 155037179559963)) (lf 106115288719541) (lf 69825364418591) (lf 3350935)) (node (lf 123708011454617) (lf 869299194036617376) (lf 56631426072614) (lf 3293515))) (node (node (node (lf 9731907717) (lf 11544002604) (lf 9731907717) (lf 9731907717)) (lf 15771984035) (lf 15906480269) (lf 141303419363505)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 16174817457) (lf 9076798002144061571270) (lf 68727664771132)) (node (node (lf 87971467575436) (lf 126458199326806) (lf 87971467575436) (lf 87971467575436)) (lf 137451705614506) (lf 1843297) (lf 3195157)) (node (lf 11208532131) (lf 46734412161093) (lf 7449976939) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 17046929534) (lf 112711552868493) (lf 112711552868493)) (lf 3984766960640735870988) (lf 12396644407632502292496) (lf 2007267)) (node (node (lf 84022336846697872777953286) (lf 14362001475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973740197) (lf 1008925627905638600) (lf 141304358887647)) (node (node (lf 14966595743) (lf 16913399932) (lf 14966595743) (lf 14966595743)) (lf 11732696719070564040734) (lf 1153045214564909216) (lf 3211559)) (node (lf 125906229436579) (lf 8412670172896167502018) (lf 68726792478765) (lf 1474567))))) (node (node (node (node (node (lf 548883) (lf 12886007872) (lf 548883) (lf 548883)) (lf 15369281669) (lf 98530627489893313900199942) (lf 13429720636300764741676)) (node (node (lf 918820095555379332) (lf 13087637548) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739125925) (lf 132506252353737) (lf 2023635)) (node (node (lf 118207768879251) (lf 15302418532) (lf 118207768879251) (lf 118207768879251)) (lf 134152566751396) (lf 1794139) (lf 9445881521099197104318)) (node (lf 14966579351) (lf 106115691372719) (lf 6913040483) (lf 3195179))) (node (node (node (lf 4630585349) (lf 15301927012) (lf 4630585349) (lf 4630585349)) (lf 15503646887) (lf 119310502125765) (lf 9298240007368016167116)) (node (node (lf 1695903) (lf 13423247432) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 14698602707) (lf 17114783975)) (node (node (lf 88520954929289) (lf 16107765832) (lf 88520954929289) (lf 88520954929289)) (lf 7010591510958326464662) (lf 12839366271999406669900) (lf 1157563658807279808)) (node (lf 106113677910169) (lf 35738356260897) (lf 55531914428452) (lf 3195205))) (node (node (node (lf 1237127) (lf 109961363914776) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 10805715081) (lf 13893025846) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 1098997070630109380) (lf 17114816747)) (node (node (lf 10537361555) (lf 17046683727) (lf 10537361555) (lf 10537361555)) (lf 12416639129) (lf 140202833862875) (lf 3326217)) (node (lf 8265006124671624741008) (lf 1153027619828400288) (lf 16175128805) (lf 3195219))) (node (node (node (lf 110511187435657) (lf 1597596) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416811) (lf 778319) (lf 17248952497)) (node (node (lf 1243039678052057092) (lf 125357211287616) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 3691405331) (lf 9076798001593970114710) (lf 140754468946156)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 53332622934048) (lf 3227927)) (node (lf 8338730055520019054755) (lf 55531042086981) (lf 7449960491) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 13422362631) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 7896134315035445444742) (lf 132507057873069)) (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (lf 1062946280693907620) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 118209782145171) (lf 1966275) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680295) (lf 6376087635) (lf 141304359002337)) (node (lf 35736342749209) (lf 140200686117023) (lf 7181459491) (lf 3326257))) (node (node (node (lf 4630683653) (lf 1966215) (lf 4630683653) (lf 4630683653)) (lf 11208532105) (lf 876621) (lf 9298240007367613317292)) (node (node (lf 2214731789) (lf 14362771542) (lf 2214731789) (lf 2214731789)) (lf 12819226795) (lf 1744981) (lf 16577781943)) (node (node (lf 828750302635278472) (lf 14228774996) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651826838) (lf 53332690034775) (lf 3219847)) (node (lf 106113677893785) (lf 292768064666533920) (lf 130307497435301) (lf 3227975))) (node (node (node (lf 13745036271621) (lf 117657945423896) (lf 13745036271621) (lf 13745036271621)) (lf 11745468587) (lf 7315529805) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 47834326425623) (lf 2056411)) (node (node (lf 14698143899) (lf 125358553464916) (lf 14698143899) (lf 14698143899)) (lf 12953526425) (lf 140202833862815) (lf 3326221)) (node (lf 3422855203) (lf 680003) (lf 1892553) (lf 3178845))) (node (node (node (lf 1155085) (lf 14228357204) (lf 1155085) (lf 1155085)) (lf 59927477755949) (lf 1827023) (lf 1007667)) (node (node (lf 47830433718291) (lf 139650862661696) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 123709622509769) (lf 69827243663455)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (lf 35738356211759) (lf 123710025179297) (lf 3326235)) (node (lf 1315075282931302404) (lf 117111747322053) (lf 16040943843) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 1695879) (lf 1335443) (lf 1335443)) (lf 10846928735012479320070) (lf 44535120453701) (lf 132507057823949)) (node (node (lf 9961593105864873607174) (lf 126455380754476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 5704933395) (lf 9224480056518695862450)) (node (node (lf 7896026205551489900678) (lf 17047249022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 279253966913945638) (lf 1126021967331868826) (lf 141304358772929)) (node (lf 53328528744465) (lf 17114325167) (lf 15772442787) (lf 3244349))) (node (node (node (lf 13221798021) (lf 17046757502) (lf 13221798021) (lf 13221798021)) (lf 1368201) (lf 1679555) (lf 69826438291503)) (node (node (lf 5435957257) (lf 1966260) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 51132995510293) (lf 8389615723)) (node (node (lf 7969822190145161576584) (lf 15301640271) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543159) (lf 53332690001951) (lf 3285391)) (node (lf 123708011454621) (lf 141300197744817) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 16107372568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745452195) (lf 15906513101) (lf 132507192107217)) (node (node (lf 3422740499) (lf 139650191573046) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 51682885550102) (lf 68726792364093)) (node (node (lf 87971467575436) (lf 139652204838996) (lf 87971467575436) (lf 87971467575436)) (lf 12013887643) (lf 9371954918371161129118) (lf 3260687)) (node (lf 6644097059) (lf 1728707) (lf 1974473) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 15436316774) (lf 95117487743109) (lf 95117487743109)) (lf 3984766962290204688420) (lf 53331750395921) (lf 67076786634802)) (node (node (lf 30238650327059) (lf 1695939) (lf 30238650327059) (lf 30238650327059)) (lf 12282388627) (lf 123709622493337) (lf 69827176546366)) (node (node (lf 10805829787) (lf 16108011622) (lf 10805829787) (lf 10805829787)) (lf 69823350956063) (lf 141302345441441) (lf 3260709)) (node (lf 12148056227) (lf 125908377247941) (lf 1941613) (lf 1278087)))) (node (node (node (node (lf 1089541) (lf 14362402902) (lf 1089541) (lf 1089541)) (lf 12282290339) (lf 43985364631620) (lf 132507057627309)) (node (node (lf 1695889) (lf 12215287862) (lf 1695889) (lf 1695889)) (lf 4228243499) (lf 102157552558725185994768402) (lf 16443547861)) (node (node (lf 252219172996694036) (lf 117661166649416) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253416822489110) (lf 53332555767885) (lf 1157564759124345056)) (node (lf 10625756950164884619280) (lf 9371810785588483047582) (lf 59930162520101) (lf 3211583))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 1351817) (lf 1925327) (lf 140203907735787)) (node (node (lf 2951695242168969035784) (lf 12214362166) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1369129474381430828) (lf 50583239688212) (lf 17114833147)) (node (node (lf 155037179535378) (lf 1966159) (lf 155037179535378) (lf 155037179535378)) (lf 12416639157) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 123708011454609) (lf 1153027620231119024) (lf 60480052314150) (lf 3342667))) (node (node (node (lf 10268778629) (lf 1474716) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 1062963875027648652) (lf 17248952557)) (node (node (lf 945853788618670227) (lf 13893107776) (lf 945853788618670227) (lf 945853788618670227)) (lf 16174686353) (lf 8191327264458147414166) (lf 68726725247036)) (node (node (lf 10537353356) (lf 16107880534) (lf 10537353356) (lf 10537353356)) (lf 137451705614490) (lf 53332690051153) (lf 3227925)) (node (lf 11476967587) (lf 55530505183301) (lf 7315742819) (lf 3309933))) (node (node (node (lf 95118293049477) (lf 12081004588) (lf 95118293049477) (lf 95118293049477)) (lf 3984766962290204639244) (lf 123709085556937) (lf 2007251)) (node (node (lf 84023517438318590189256710) (lf 14362894422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217918116) (lf 1008925627905638552) (lf 141304358756543)) (node (node (lf 10671579287) (lf 17047617662) (lf 10671579287) (lf 10671579287)) (lf 12953575607) (lf 1153045214564843680) (lf 3227943)) (node (lf 12148121765) (lf 8412634141899923931268) (lf 68726792429645) (lf 1474695))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27444c4881b104629d4539883314f6200a4c4c34d026a04bc52189d113ba0d344c4890314ea29cc48988c114f71a7453cc2eb060526260d089bf131202a449a8a75142625124c4ca3514ea29cc1a6830313121a7446a8223065929c6355832a84ff0bb44f7413180a2229c0748023004e0134526813113da22840d7827f14f204da533c9ff11fd26861cb89a094b3175c4b44a418a961aa438241318046009c53d8a71149a007c0268027004602ac05980b501d21ffc45588a51482299c458813111720d9c53a887f115a09fc0d080a90586093c52c8a3f13c20d6c345801d056607d40f34a59828e055452c4131826a04c419986c5114a1ffc52088ab034228fc0548147003a095c53e835c94cf01340748a67149929fe042828c94fb0db41d94a71804e008c5388a7b89f229e627988ad13fe22ba53bc68d09c129c602680b3016a03a4538813494eb148425f4a73866e0ed2538c333076929be129836294db175c4bf4a5994b20072535c69b14d312842624a67836204c2532c6c50d962602531c81b13fe207a513c2f302860e4c513438387020e0a530c5350df1297e0bb8a3f86be0d8c0bd8a3e94bb0b0c0544a5b872a0caa52cc1f50519295e1118391064d09fe27c8130849b09d413f85e10499295634884c494a729344344a07869a283450382fe94a31b043618446949f1a6c3724a4d8bae21e2525c38d071e02a2524c37f0655291e11180a8948b094c1474a4389f606c409b4a4185f60be400e4a3f855e02a251ec1fb060d28ee0fd830094731aac1ce832a946f1afc3704a3589f613cc4a689ff12b11ec63f287b09467175c4174a318b0a169a517c33711a528b635183029457103435684e294531ad430086da944f0cac512c68306bd288e50d88dc9443087c17a832c943f0e2c355870287070e0c0544a15844628541c3832f8d120cba50ec21f05ea0c9a50dc5d711d528661548a1782f602a250ac387064d284e34e8a0c9423175c44c4a0f859202a2506c34d0605282e0fb830094130e141af4a078cfe037c4ca4a0585de0c02501c61d0dc5280625184c493ff124c25e49fd8d5213824fdc69d060527e64fc82cf05a623aa4fcc88305ba22624fbc9d111c127d64e8888e93e7279444b47878fde1e1a4f8c68f0dd127be34e830093db0d341a788a093d7009c25f49e98d420c024f3c8fb003927962c385a693c7206c49780a893c3129406f49df91e620444ca49dd869a27444edc5d712a5276642385d710ad275e45389d58bae22da4e9c8b30ba222da4e8c4f90269273e34e86a312a91e063f287809397025c21987530fde1eda4e4c4a109c5271617883029383174c49349bf85e20bbc00e49b582fe037408949a98a6a159a4d2c1810a2d266e25084dc8e5f06ec054465b936a24a44cd86431022246c32386311396230c453865b06720cdc42388dd05ba26a41c789a50151196e45389b51252266c32189cb1186191c318865b0e0a1aa439749a98696273c1e2472f8d1219e4408891b0e5e02a440888f3135126de04b80590ea21fb439f49a986be0c1c0a6899492330814183472f924a230c48f82df136e23744d489a5108e03d44d3891f01ea02ac48c88f1101e085410989c10cea0b9c26989bf00121ca4396872b0e5e1cfc3a98059012e05a409149a585be01941a689a4938302ac48f8919101e03d418c8371012e1d4c397872d138226fe4e289bf023d271601189bf0245270640888f311e2203c00480cf132a0c1a4d4c2df01562494461891911e2203c0c680c7134a0d3442380f50246047c01180590e7e1cac3948751134e0854109809700120dc40698318934f16ec339831a934b24944d382110b76161c4d4465b8cb626924d3c925048a07fc44481e9040a248c3adc5871391196e3188643124a0db432388111236196c32985d31246161c2dc85bb042a1d6c33783990152269c1b3888910d207fc4dc49a78db61b7430089c51112270448e81ff108e1a8c1a683088eb70db448c88f1101e0c644e88367134e0ebc1d6840702ca02e43d9873d812e1cf43ad49d19022246c44481ff052a21a41cc80790151273e0d381b9015127360f1822c93971aac1ca8704939318042d249c783320eba4e2c811123614844908869132e26f24e1c2050609270619d83af031a26fe0cc8921137b12342bf49bb85be26e603c8294936b26d434e88a6936f0d241df49b59362266a4d9c4ab0d2d26c632986e2935f0cdc1d747338012025c39687ef0ea51cc600487330e6126b625384e6934703a418c499b933624a438086a7124a1a2433c86e30bee18544d189229357002421987310fd61ee24cdc707134a203c47889190e021c1c1b686a9123e1aac46186a7124a266c44489a71353174c49149a786ce0cdc30085870b4a168c36d86df03da07ac33786b70d72114418c843301f21efc39dc0090e7a1cea4cdc7011336186449186790d1217dc35389251347161c2d281e9134526961c288dc93470c1c453499b8e0e0e5c4cd870693430e64054499f8172267604b82c10ea21fb43c5499b9022246c453839901520b6433480c503fe0a524ccc3550521265e0da81a5015126560fb82030039264e1f084b88887110c00e499181ea13524c7c0fb0a6e0dc44c6c4d30cea0c624c5c3f30981262634489878cf20c0a4c2c803066e201a4c1c3351079) (ReplayFast.packedGroup 6 0x25a39cc755012d002639c80088e6b1cd40044a0f808e283a59ccb39168d291e1a38a4695bf00fc56f49f585e627d23dbc4690f6d297e0538a5e936f00f44db4b3985ae2ce25c7c4a30a2d2a061ea8a8091f70bcc47d4a5785e6295a51ec2ef1479085e020821681fb00fc07e42198082086210dc0410435127e1e7849e8c7711a431d447b88c611ea1f6c3cb07d918e623486388a87119c2a1453f88ce14fa2a0c4670a810fae1e583ea80b300f402c4057807a015a205c043081510260218408880f010c203447d88c611f2080c03f020103fe01f80fe96ff0e545bf4a9388de2a4a547c69b151d2e3635189c480db0114036448f88d6123a08ac0470229046602381188227011c0894117808e045a4e6c2ad1399193e238864e845b0124116455788de155a256c3d709590ff61e983fc87ff0f4c1ff440187a61002326c4710c99194623886508b330f642cc455b88de156a2aac46f0aa91566237855888270f54209440f87aa103a208c3d508212c261588b0894cf11bc53349b5808e26d25c5c38b0e2a0f125c4c5870b752e1e57086dc970b152c2be4b8389262e0607a84d28eaf1d5c04b4a8380122a0c3b24b398e2a2ce25bfc6ab0d961c2a342c6850cf216c2112c225056d1cb6396800896fb01741224b7b86fe0ef250cc5210db103260648a1894bb0b4452e4b798ce616925bbc6b50db12dd6087832a96e701e40b04b718a96121c2778578858f0b6416380a896df094c1ae4b6d8d9a0d725b5c2d101511ede21986390f6e1fbc3f04b698d6204441954b67808e012441b86ab06612d96323866896c7042c26f4b6185e6011c024832696bf0bcc5aec6cd04aa0d725adc63f0e052d661a183bc96ab1b342f585ed16aa1c0a5a3cb4716712d5e032812e96ab1a241ae4b5382a60d7a5a8c875169f174c43c4b4d8a7a14ec4e54b4b896a12e25a4c5d311312d1e3658385059a1c54543814306b60d7c34482f916121c0a5a2cb45012d067604b819d168b1d443f6877089cb01ac09c44df89be1a1c2724b438d5a10342724b41869e0ef23abc7e50ead0d8618a84d486b70d84347835a967f01e40ab4b3d8c3e19a259dc36d15fe20dc1c1440387a6100a59cc385078501a603480cc94ef1aa42a584ef14ee1c1259bc40d09b92cd624984b89667061406f44b58ce212d42d34b31820e1382523c32b065204245234b2f820a04ba596c6310ded283e1e083c7030a283a595c389070e02a2594c2db141d2c9e097832304892c961cd839d01512c8e08581369643124c20284d4963f243c223462d8ba618b2384c06501991c1e38486830e0d2c762eb88dc9637180436f4b198dba2c5e33684b8962b124c26a4b138c0225c2588c2db078d2c3e2e98964961b1ad436e4b0b81d21382584c5f104bd2c1e0fa825305192c1612981e69607051c0ad4b01893214bc2684aff8d6a1be2394c7ed0e5200223d4c7eb0f512bf614c831695f703a426a47438fd61d0a57cc6a70b2a1a5a57bc6830cf2186c3704a158686285257ac4e309ca129c2ab4af38992130c250850295e30d2417f47bf8f7e10ca577c2ed060d2bb62fb86e895d71a1c2604ae98d362b9e25084eb09892b9623c8422942f0cb419582b3142d132e35184c70d2a0c1a261c4c30cfe132a571c52109752b8633684ba95931a845644adf81e203b43994add84220cb255dc3e115752b6e07a831895b310142de42c585aa0b140544ad781ea047a3a9c753012d2b562c385b895a702141494ad18c4a2a8a567c22706512b3624984ba95971c6c4bf4ac9840a0d241804ac784160c1a562caab12e92b0e087832c8f731ee42194ac186062afe11e8306957b17344bf4abb8b0e168a55cc561023d2ade0cc811e956b169c33884bc95670f844ff4ab187c212fa557c10b068e0caa556c08502c129461f085a28dd719ec37586bf122e2524528861b12fd2aae2e9897e824f049c1224aa987c22a9e536892a954b087c19447bb8faa1cde21987370f752a8e04282948e5f06a4397430982160cb217fc2ff0d020c22550c03f00820c6a54fc6b514c12a762d2866b0db52a6e1ae835b0d9e05fc0a94a9985e60dfc1af47b583720b6c3da4a9785da0c0254ac09706fa1d5c3f287a0952705f4548c0c901512a3e25184c8951b0dcc1d64a8b89461302165c2cb01512a263458702950f0b8416680a88f6b0d3c1e2472b8e561ed42194a858b0e1692541c7ef0e592a0620985cf081d072635a86da8387070c04d81c894fb02d405983b294f717742f185a294cf060c28a855694c7124c2694a43884202dc20f4a358cde1be2506c6810cf601e44fa46e78dce19ec3754a038e32280a503c49109c127de33786dc93eb23ec05489bf82860e4c1af48fb849e23ea4cac40d09cd26260f3867d060d04c63db843280a3013c098805113b123ee1c8835c826303a40288023004e013400f8131069a23ec4c4812f035e06c446d880711ba27dc47289bf14ea284c476498990d21fdc1a689d110de0d344e88989146a29d4433887b137e284a4c4c34d026923ee09880e900a2007c47d88f31022265443448fb82620d3407480b5016602ac0118027009a007c4e88a4d026a13cc4c48a63069a04d427989d1140e23ec4df8a0d05fe273c0ff836713e9281e5338995869a26fc50382ff028e26524eec96b06ce224a4c4c34d1486)) (q (ReplayFast.packedGroup 6 0xf0a639c5350de931c616b83c698df168c33884b898db147436e4c6b86060bfc17882ef0416083c3e44c69938a1f22633c5e30ced2b8e29084930a6a2b8c269811d0acd319629086dc988324cc6204c6392da24ac4b1848709de160a630c1990a4215ac25c844b08f5317e173867698bb05940b8856698b7125c33b4c59853a1eda62bc5890b45315633885bc98a718fc363870098a31ee42c58730989f1fd443289ca989b1a8410583008c0f181c3efc4330fbd312e35083069893125425c4c478c6a1bda622c835122a272a621c82d121a272a620c8211202272a61fc195076930f64b889650e2625d23ddc7bb0a4d29c61c58a7088c7118c233856498770f3c1e584b898732a844004bdf97be2ff44e54c3791161fe444289ca986b24dc4828825139530ce253869698631a7437249958d5a26525f5c33d078e2fac1e04c2f832a1ce2616c07f007130ae0c783ae98531a844b94c27810a117a075c0e101d6047a612cadf0631308e4a2801b0022006440d48f7925e23da5d7c6c30d82212c0088bae98431a6430a86e09783306c5e04c1f976a186c4754c1d890215fa58fc61d0c4a2c7a60dc6150c422c7e4a08b1e978325c449c861b003600445e04c19890e15fa60bc6c10d862eea460c8c1110530566098adf0ea614e40c8817498270dec1bc875298230bac19e8300981f05bc08f4baf90961b043618bae8a532fd42944c0d853a1bda605c5190acd00f601f803d02453026175833d0605301e602897f0e3225b2602c70f0e1a25a2601c44d089612fa600c3d707b21a5a3cdc0090f352ffe23184670ad12fd625d8451097914a639b87d50a511f3e5fa87510eae1f3c3ec853f092627fc25d84510a512ff61e783cb09792b2e56588ef0e1a23aa565c71115952fee31186990dd12fe63eb853e97ef063c0b8811e97eb125428484ba9507124c24b8a830201059e0b381690df12fce23484670de92fc61e783d10ced2fbe25e83e90e592fb610482fe97d70e245434be9892a146425d4be78d82184437448f7802223da5f2c52d09a52f8e1e383c107120b125f0c21101d20cc25dac8df17692eb60088bac97bf00fc01e812097bb0dd41bb873897b711ec39587c097b318843088bbb91562eea5ebc19910e52f56463801b002200643f74bd38e762f4628c851f0f7d2f3e23c847517892f3639c8bcb8f5e10225e4c5870b792f1e30e86e6978b14c429c89ca81b7125c07680da9787223444c861b176700445d94bc180321f325dfc49709752ef645586e70dca183430d86c31777006c00c80110fd52ed600d801900221fb2460c6e50d861b9c312861311be2ed400d88c09773025c3f3863894770bbc51d4bb785de206a5dac6e50dce1b04361862500212ece00c801b0f912ec634884dc975f006c00c8810975b006c00c87d0940f14b450348f7803623da5d5c52d0acd2ea656d8b8306da2e9e2968704974b0f8c25f4ba380f20a325d0c67b0d1a1312399c901126620843994b9f891a1c4c2c14b9d8d6a2bfc1d783ad0dba05a4284853f01722e6e39e87dc94ab19f452a4103820a040c0978a5700ca02a25ccc25316da006a5cbc2fb16ba00625cac67b06bd2e4e36785169723137c27086ad08212e3e17d82f90881262e34f898a968f0a241438038848708dc12183289673116c2644a8188b2132252fc6cf12060d7a512c2f3072a1b2c1ae4a0980ba03324f3c6cb141127363448a24922f14c429a87bf0e6e1d6439d858b0ced244e17d89e082070bec2528103029a037a487c3830152050c1ad490b85f20d8a483c6810d2a1322481c151088123fe497825304aa004447bc0190fed23ce1e984c88e53093c12987a3015107c639487310eea1ee42ff81f091b7237c12a801111be094c12a88c180321fb2443c7151671219e0508a5e803b20bc00e48459046221a40dc83310cd20463f988448fdf200c3f747ed900e1fb23f5c7ff0fd51fde40d89e68fcb207c3f247db90561f6a3e8c7f70fa11f3641387cc8f9720dc3e547c98ff61f223e3c8110f8d22963618b8e88db11b45404447902e111a1eac04b07a90f2640583c8901b01244e6441388da104a207c46d081d104623684108f47205c3d1440b88ca102a204c4650811101e232840688170f342054409879a1022203c3cd080d111e40684468037006c22340118022111a00cc019088d0076487801c910f240c00e486792260072422c84500391fbe460801c8fdb236c00e47eb914a00723f2c8ff00391f6e485801c8fa3219c00e47cd920e00723e5c91700391f26443801c8f8f23cc00e47a391ee0072220c44100390f561ea801c87930f2400e43d787ae007221bc43700390f4e1e9801c87b30f6400e479d8f461e723c7c7a30f1d1e263d187888f0b1e8c3c2477b8f461dea3b7c7a30edd1dae3d1876a8ec71e8c3b1474f8f461d3a3a3c7a30e8d127e3ed849e88671f6c21940978fb6025a004c7db00111d163ed87448e6b1f9439a47778fca1dda3a6c7e50e991e463f587908eff1fac3bf47678fd61d9a3afc7eb0ebd1ebe3f587ae8eab1fbc3aa41318fde04c2396c7ef0e591ef63f787d08f4f1fbc3d347958fde1e523aec7ef0eb91d2e3f7874a8ea31fb43a847ab8fda1eaa24fc7cd093d1e463e4849e8eb31f2c24f47558f8e127a219c7bd08650ba63c882e8812f1d6404b47518ea2) (ReplayFast.packedGroup 6 0x36fc6cf8dc70fdd221e44382d71b9236fc1de4dc9910e0b5c40188c7070601e40ae89990296187c3078bd4910f221c6cd815b1b7e051c3f7889f1b8f07dc17f4dc58c7e19a26e1c3e11a1137060a5815c9b7f0d2444f4da185ba0ef2625ca29119d221e6d0816108ba36fc46a808108b6056c4408803118e221c1c18143028e235c54380a90fde1ad41e182f904ae1c741ae88cd0cf61a3426488c91432180444f88cf03fa312a6dfc71b0dcd36860b08da1011136f60a1815a9b770b741e14db98c1a1b9a6dbc907060d36d603f82949b671be415286f4989718041768c4b119d36c61a483029b5f025c3f34dad84061fba6d5c3c707820b845254da985ba0f1a485c6cd1215369e127828c9b4b1b3c6d1c14b06bd368644f8d9f8692367610182fe96db17b45b64d9b8366366603a81609b2f03440914b3189522cc26cac1b11605364e091812501a204026c8c5ff0a461b7a6c7c6b51a16072436e85ff0a36272a5a2cb45033d36362968b7e9b1707ec104881a960b0be42ca81f5160935ee1b181891af5362630f860f1845361e0a5815e8c7b0954307863d0be936160a58b9297e31a6c370491797e2245a081c013020532461e68c9095070f3c54140db81c2036a52fc01314bd18be2908b0c8c5318a421d862e922f119c48b4ceb874a33aa3e7c4670f9d35461e58d50979f119c5e74ccb88ce332a5a6c4671699040e1a38102978b119c5e24c9188ce32426c1c6a3098935961a18d64990f0f3c6434a83807e2a0a622c9471889310e49f8c42989f21ac6274b9985f22e6250bcd3b142d33e630f8cf898db1ae463640db85ce036a52fc6cf14bd2df61688b7c9a4b1c546924d398d5634e2678c6a919e131ae3508c6a9b030bc41834bc3963e2f0a433c09b10cd2b0e3588ac29ab71ac46ad4be78d322f9a58fc613163d306e3088c1a9aff1c6c5e34bb3911a2eca68ac6cd1a2911b6025846c8827012c2094411809610426bec16102b601fc0a387ca9adf25240088d6e9af70abc1cf4d79849e0d726bbc58707c2169a6bac203060935ce12a83629ae31cf43ee85409adf252400d80190f95349e343867909890a1e03b8037050e117a289c1890a26155a52fc15105f6005c006844514be349c1b14cab995613526b6c37f05e60ca25bec20116f935ae3588d189ad3139c21484e0992314d42988c909acf1acc3744d659aba2c44595440f8096103a6b1cb2b16d202a26b0c2f304460e441944d5f8672227a6aec3bf07820b2467a4d5b8952043c2734d5988f2066c2b54d57828e057a6aac58715b1354e51488589aa30f7c1f289aa9a9f14d4530866d09a1353619681850651352e0c484e69a93299c2734d478d6a1bd26a2c6cb072a1c0a6a1c07502ad35062528d3f0d2a0c1269fc1f704060f5a69ec147122534ee0238049065934e6111839b065134de0f48304954b0bd45524c5598aa135269ac2270659346606e8d188b83161c35a89cb0e7217e431985e90efe17040e982169a670dd431b86f69a6307dc10187ca94170bbc5054d2f96121c2a696c6c510d934ae1b38a289a5333d41de4d27855e097a692c38d1a47191c3814d2198261d4c29c86f89a3f14d4531830d14c1347617887ec9307260c4504d1b88e211bc38049839306227a68cc17f0229345e2a386c90e0908a617a822906592eb617a83d495870bdc561486d85da0d7a197c86d17590c9e1978326952305dc5484d158d8a1b3c6114d13855e0acc0f34c338d921aa46194a058d4207f45024d1185e20d2c18149ad88821f941ea80470d5226b2687c4470032006c1eb83d50fca152c35484e709ba13c40894d0d8d460c1a685c6b70bf21b6a684c4bd0ce2168a628c58918a1341e08289d09a0b042c35884ed1391340e2fb86e69a0318fc50f4cff827205e409a4cfd853a0a642dd4cfb8c361ba267ac1b319e933e61698aa299ef0d3417f4cf5834602a2679c18d023d332666486da99e3152c389870099df02dc059856899d70dbc1b8873d0ea21e2c675851b0a461efc1608ced8d6e17f436d4ceb8ea21e2c36e86df0d6e1ae44e58605058133a60cc83b499cf101426b4ce58fae1502671c187022533860cc8cdf8a42159a66ec67509a9336e07a8b2099b303d40914cd781c2038c3964cd58896272a669c51b0d721b72668c36d031a0ef2667c3ad076a32741b7819b139533360c38118999714dc29789ca999319ac2d14cc7997e168a662c37506ee272a661c0d101f933062028422997f19ac36c4cbd87b6168a65dc367075932e6372865f0dd12a2635386430e262a242e24cb789be138c57a869503122da24f7c1ff13dd32d63a8874900e12b761718adc995b1aec6564cb389261342658ca35062d32be25084c0995b1af44e54cab8ce216e2654c5930d2d329e1fa84c6994b03d456d867509a5328e20285b8962306cc5884ca18406110a64fc0e90a5a2e4264ec3711937064c1d74c95855a325264ccc9710362dbe17c8b6e992f0bec0a3835e992b078c12f42cb85be0b2a649c1ff152d29261798a489923101c647c7af0f71323634a86810989322e33786f699130bac1a0832c990f126424d89aa990b0bd417b83d299070b94173872c990303d418e4b3d85b2121459e4c7f8d462bba63ec54b13352d6e3668713072a1aac5ad4c7b8c961c0a63cc6b518ef0dcc37c4c7585ae))) (q (q (ReplayFast.packedGroup 6 0x2a4604f8a909abb027c6ae4d0f813e343a6b1c09f1ac5359604f8d64996f027c65b4cf5813e33d2165c09f05952fae04f8bea97c7027c5f14011813e004200cc09f00312e5e04f8b968207027c08142c5813e0b12487c09f121d006e04f801a9657027c59540c9813e0322592c09f1649268604f89a09497027c5254a0f813e283a59dc09f1675291e04f8a46858f027c1634a17813e285a57ac09f15e92a1e04f8a86941b027c506472f813e1cba51fc09f147d27d604f89f48707027c1c140a9813e02a24cbc09f132d221e44388608c7b164c366863c931713ac4c54df5894e36126b5c567089a15a268dc767020133060748c8185e60cb2557c6b105e62aba5d8c33915b52b1e01b83fe929310642dc477980121de40f7406d80da09124a2c40509a1250603f815e927b1d8407349398d422b1a49ac3291ad60c9a497c345123706bc1de48f58bee09e246fc53514c5231e66b87ce91571a74237488d80fe0582425c1fd041e204e25283d68f470bb4516478b8b16076a3b8c0e909ad18b61758341060911c6082832c88df0bac712443f83fe2bba04fc09f087e22aa11ac331046a0caa21fc9450d3a18b421ec6c50dd110d64838302813f22ac46f8941013e24d468d88c7066e381c2378367111a10fc21e843488df11bc238836d06e625243898706887b19b421e443f91be027c49a89411a36231c19b8e0708d624e436b8e1b03d21b5c2358939128237d449785cd0bae383c49e443591be027c68d88c708d624e436c843f0bfe10d2235c6a104162bba21fc09f126a2504316846b08e210fc57f881288c32ec42e2443f8a1e10f62e985d703fe24e448d8df5132624ba21ac935087e10f421a82ed065e1e8c1308337128218b447a846108d611c43b88095011e212c1d982b90cd21c4c4a486f70bba1cac3c582c09097063c4254771926a10fc21e843505da0cbc3d18337128218b4235847119821dc4409c9490e260b4c3344771876623d423086f90dee177439587370ee21f6429f881301220a8c640819e90270ecc47a881308c2272c0ca884b869a212a660c941126a18b447a881308c211ac23882b90cd21c4c4a486f90dee177414e8c5913961cdc05e80b50fb214fc2eb8cc11235381e47a881308c2381c4a486b506e62a3437c86f703922c341d785dd053a115428481670172272a68dc09f1a36237a3d1c2ff060608240fd867b0f46051c1b1828502bd346e4a089350ba60cfc49c8d1b129234ac6e3888c9a370cfc175862d128211ac23887130cd2346c11d867b060138961a083029c4306342bf4e078c5a2504235846f08e21c4c334870705720db41d6409f91be388404f481783361cf2053c28502ad027e4a089491c0e15741d0862d087a029c04f843f086a174c2e685d7127224f448d8e25118e0cdc7158367111a0cbc0ff829500fe205c0a382ff02b60d340e34e2b8b0e23d440984611a163274715851b0a46333c3df813119fa1f5c3f0873d0c76066c05e85b90ad210142a14e2b993a342c2c388f51026118436f86dd1ab217fc35c89cb19fa333a714c5211c4f0f8458c4e2588de11c45bf4e1783fe3432703c2b90cce174c1698939111a18041b38e07066e1b6c70b88c69c43157446f86d1074218b44a0846b08e21bb439186690ba60b4c49c8d2b1119237e4a085d30b9a175c49c893d11be246a6f8c1e915e1237e46f8df11c4224ba711c2011b69205e40b80a7013e1e8c39481f5051d388645586a306922e345788a0b04061e8a6f8c3e113ca07a46f84e1f899e16f270ec4ed1335334629a8a6119a2159a70dca85127a172c2d5891b07b63864455892f0d4637d426481fb041212943d14e1987c216aa6fcc1ff15e118b64a0862d0c3224e42e6893d0bee2a140f48df89c2f11bc23886b516fe252270ac1ff1c270cfc17f4e118d62266a707cabb1235383619f8c929c170af46754e01857a272a316c9411c0210fc21a862c9c1304c415d82bd0ea5381e2378471075a07241b687071291381634e8a79867e29e2701c33f0601346e3558d1a9c0322ac1768dff8d3a37ec11e83029bfb1bb41cf4dfb8d3a0c1a6fcc9410bae246c55d892f1beb37d417688aa9bef0b9c076831a9beb34344554df385462c1a6f8caf1115537be1a4869d141537b655d88889bd72c441c18d5c9bd335346b080a8973300546de80a896d70b1c30f8290960f19cc18b4a6f8d9a1b2c328490b802a003c537890b1bbe36244be490b84a6242c0fa8292921700540078a6f010a242c5cc4b0584422c1252ec253002a003c5378b6b17320d6c0428143002a29745834de785220a342fb81e90b4937863628a4e96d700544858de101920aa40ae818116d537964bf8a9f12f9378e1d981991079242e1298015001e29bc17c808500f2006c1c189a10b2e242c366818113ea0e7c68982b5051617d26f0c253002a003c53782f903ea2c1c5d180850036165c4858d13030202a26efc6250c26006a4f8c9f1060d37760ad815f018202226edc2ed0605376631186c30dd129be0a586cf171e29ba5dfc0e1177d221e44388d29baf0e041ad4dbf8d8a1b92443c803118e221c0d983831b7d324664885b89bab1a3c6924dd387f6241a6e8c8cf1102373e3008a189b9b08146254dc783fe0bfa6dfcdc71b7e227c176835f1b9719ec1814dc98822139a6e3c89f028e) (ReplayFast.packedGroup 6 0x101448e4f0d8ba61c92033c06719fe35840544f0b81d204d2030c34700c13c26023804919013c1e08281349e0b14d4781c4051c4b1dc47124cb7821632da77fc34105d63bca765c4bd07c23b2445945138a260d7a5d6c1431d950186358810b196e3bcc09a841100c22eb2779c6b102163bc609a8133018e285a74fc0bd0ad1302e45c8ea70c5d29b62988c0a94b3345451f4a2794b20d1c74f897b144e22ec1758a6d12c625b44a38915125613f420286a3060a07a40ff8205113a25d42c38b011aaa16e42d38a8505460f7c2fd81311dd71f8431d4edd85a202a276cc8371dd5289e43e86b10216289a749c5351db1352e1118244944f0d1c77482f314ae289c1c98d3b015129661a38d4b1dba0bac749810b020a3bbc18286a314b213f2749cd4b1d3e3b7452c8e929ddf07dc10188449d270bac1a384111de20d1c3588a211d2636744224edd9a9622c274bc3af075a02e415d8b449caf3ba476e4d5b8e5a1df410b4d4b868e395c1758d5b1a9603a4085810511c614d477788e10d460c1470dc1f704061fb26a5cd5b1d3e23a472b8d4b11c614d470d8863068e01ac74b4e1b91c60bac1a388dd09fa10143518305040a239c2688bc90cda084470d86f89a973a7c27984111a96218a4f4c20513d1356e72b8d5b01d2042c08283471de613e477f4f01868e3bfe77d88df1dfb0bfc0fb82030fed3bee17f8ef983ee080c3f24d5b9cae3be46ad8efb0a6a01ac1a38e9710e13bee03584f9068e3a5c455886f1db221ea74bc2eb060604bc33c8e969df3395c6ad8ef385d60d1c778ca2d09f93b8e1088d549ab70bac1a38e9f0d6213cc69d832b0822352c771852d09ce356c33f8d3f06093b8e1b688ab1dc5352e1758d4a9ddf298c4714e2589a219b433886f91c4a16f2773c05f1dcd3b760d080a89caf3b7474f8ef31cae03a40858e959de222d44538ce7115d395e7778edd1d3e104474a8e571de314d44574e5790be0d1c7748a57144e0db41c980a915fe20ca513c3471dd2289c72b4e959d2a3bc277bc8b31deb174c45b4eef9dba3bbc779c4f913b53bbe777885e9de313b44374eef9d3e104474a8eef09f923ce1eb88f29ddf1a6c36286e50dd23bb632f87249dd301947744eeb868e295c773c12f1cfb068473e4e9385ee3a4a771caff10f53b7676e8ee309e603a47738a631dc93b8e771885e9dd306b40974ee3868e3b740358ee3025d3b9e29a8ee58bae257a771c347035a068452b80a90026002c00a87ea9caf2d8472b83269dc31b147644edf8dee34cc3198bc49dbb3a7c42f84af09fa104474ac2f31a97042c35883471a760cac1968e951d26087c159812f00be01941eb8d4b01513b6e2b083ae9db318bc2908ed29daf186476ac2c705293b4e57f8ed1874e159a767c3cd079e23f429a84d09d9b32b433b4ecb8342055a764c6990dd21b9430a87249d8f21dc762c40510d13b0e01f804309ad3b0633c86831d5139d60228e74967f004c0a38b3f01513afe30d8bba9d7b0cc40f1835c9d3f1abc75c82eb068234ec1138c890652042c08285cd1d7a11b415a86511d3e07dc6504e9f8d5e089c644810b06820bac74f4ebd8cfa16546ba83d89d77258446f89549983238c29a82270d5e3adc3368cc109a53ae62e688b69c5b1a6c7164eb78a6a089c3578a610dea0db431883290d2611b275ac5671ad614640984c9b86ee326a759c53519652f362328bcc9d630f346a788fc9d5f00fc0218b151039323e29a8a611a9e2cd42b286bb0d7a10242258c8e9d5b1aec3dc4ea99d521b92755c07f0fed3aa6374861d0e4908a635782289d4f22e41b3887e9d4b02040b04ea387c22d2c55843e387c612e2750c1930acd3a7e18285cf0d4613f274ec6c50dc53a6e6d987b70de93a560958e949d33128c6c2422b8d5e08ac1c883309d2f04b474ac1ad142d3a4e254810f01be299c6ad4e91828e037a747c5cd10ad3a362108a4300ad3a2e03d81609cff004400d8e7e9d13050c0544e878d3e0fec2634a39821228e2742c6cb192d069e0dc81a701513a0e2e687269d0313b45354e7f8032204273ec1ad015139ee008801900361f32687c0111a1d39e669d8b25148d39de1b686311ce714b4383406780ce39ca73ac067015139ce0d681389ce3017c09a4e6f846e04da736c5dd18b1192635f870f0e0111b623685c48b2719242c985c49cd7004c00587da9cd3259c2e689689ccf189412f4e6585a218944dc45b18c2216c2731c5cd11a5398647485cd11d5397e38686e49cbb052c7274e5b88a2107a72cc39505e60cc272bc223015139560ad815f02f203040e34bad85ee2eb2729c4ef0b013946008801900361f92727c0190022006c4224e4d88f615921fbc3fb07ee111c725c01900360f4a724c019003600443ed4e478e221b92722c64319e1296e1798a5a966f13bc59b4e43809a10b2720c70f0e2625f271fc0e9024538f61fa84c29c77006c3e34c1f91d6183460f4e398e1a308271bc0470096138a71acb250e0a1c0c2a98e338c8e02a2718c41109b938be0a185549c5b1bac3724e2b92ca2aec4b34e258422386e1b683269c1f0db45204e078332048a6f5c7dd0a85338e67184dc931712844c5409f813e37aa6f4c09f1bd12e6604f8b9896d7027c5b54b29813e2ca26efc09f1bbd36ae04f8daa9217027c4854a5d813e2972694c09f1a51)) (q (ReplayFast.packedGroup 6 0x1b1428988b504262b441f481ed13c93d9645187fd06e619bc51a8edf0a5a118623088b49ec313341b9833710fe3cb445187fd02363a8462e82e71ec63d844594c5d862e317418c4f638cea0b9425d84b907d23c4a7b0c3370baa0f8a750c5391d413cbe1d9856b053a3cba5dcc3731e1a3c8429a8f41191e263c75986fb033610141518bb89ebf3c345e8878f102e0ecc74f82c09ebb147c3db86fa9eb7066c1d98f59817a15aa1fec6d107fa3d5e4568f55939e3cd61a68efd938a3bf21fec3fd1e4727b4450869d1caf282c4e28d9d0fd90ff672b8f4f066e0ff427e8415191e3bec45743fd9cae0ff477dc34d1b8d0ff642f84f31cae0184311890b111a04ac1fe490b8da2242c79a87ea9caf3d3c19b8f4f1cae13f420a8c8f1d6f22bc1a6869d138a3bea647c3730a6a323c75986fb146a16dc18b4e579e9e13cc1f1cee1099a0dcc08d83e31e8e3c3479088a310fe229c45983e11d6e07ac0f68ad1092e034425e43e386e6046c18c82e314260dcc18e83190cde1bdc1518a350a7214c417286731e1a3c84451887f114e22cc5a183e307c2168c53d851f04e609b46674b43914e2d0c4594d21840a33da4e1c34d138531767868c5d097619b479d86f70ed20a8c3ab4c5d9e1a034407f87650ed21d743ab80e5054600bc79143fd8402017c03f803900160ff44464ad18e761cd4396876901fe02540478c5d1a421aec5e843fd825a395c1fe82c315a13c3623484670df5188e3118f0d0dcd3d4e1f08eb68b93174c2e489769ea3225c2e688989e9f01847a54f4d869a12a4083813500d62e426d3c2c31b4d3d2e44f834d1e893d262e988d29e8f0d3478c4f458d3a0bfc4e28dad83ee36b279cc35d1e720d8a7a1c8b9115e1ad429a8c769e8314d419b837318ee19bc33686bb0d7a0c5c4c784d10df615a415185b71e7f18e43db87e908ee1cf264fc319193e2bfa304c44f0c113cf633585a69db71ad41b98b0d1db631da79dc493092e03fa79cc18102a53cde30688f69e6b1b1417d8147192e0d8c127817b82f6056a6b9c2fb028e35cc00c4bfb8d8a2fea799cc510b4d3cc614c829d19160c5a797c0bd133929160fd8a4499230e7c0bd809b0112055a3efc5870a6227941f083e719221bdc76f86330fbe3cb60cd82bd0765324635d86ef19213cae5768a84968719bc33982e505ce2de437b85a70bba3542585c2e30d2a2c2c18c4461881a2d0c07484609d23082418343e39e42356474887530632320c33a83e29e5307f410787da9e4f0a8c18b4f258eca03fa230c6ad063a0c64108866f146a1bdc296863108c1144e5a18a2b14ce1a5428947df950a27941f386098fbe182240bc193102d3c8e58b86f69e4300fc020831c998707f46614f1f8d363b245f3868d0d860fdc2644f1d8d8a3aa278dc03507fd3ade4f28eb680cf0bec0334f1985da27ea033c10700cd3c5617d806682f705ec1cf4f138e6a1d840724f0b889612e2748cd5918ba1d4c39c8e910ece000407f4eff8296056a74fc0b91d3d3b6625c87b9005a125c3af80e49d6f0f842d58ea30b4e115428c866b0b12162c58387b90dee0a8c3bf8218991f13347588eb314c2119420486bb0d7a323c3d6851f026130e62968c76977331dc51a86fb0d7630e42348bb89d2330ec3968c83092e0c6406884ba9ce319dc37885ba9bd3051c64b868d01bd3526464862f11a9330e10787ee99831a744f84a278952352406f406789523a42030c067144e018411488ba80c3019c0308956996f35dc4ba4abd8926101426a84d1097612e40b880d1005e330c072875d0ec90186030806715790186033896d10fa0d1c41b8947106a289c185811b12f601844b18493196e0134035892b080a134458a84230a6e03a42af84790976330c09987691cae0a5c3ab4cb780ce289c43e806112c6124c4bd8ed901d213542028aa694430834616422985d60d1c4098f071dc9019e11488e5068e019c5138a211dfe3302510c2291e322392114c06705d60d1c5138e71008a019440982290d5e089c6f4481380be0114351830503ee204c262422980ce3c2c738806500ce0bac1a38a270452041450b81328453289c1a38e7100d6104465b804d00ce3a541148967129a24844ac8965080a0f84210422980d6019402f80451d6e0bac1a382290fb6087c6f442298a6a0d1c78187c70452288275bc3471df539c603382eb068e289c7838ee51ce21abc78485cd12d20d1c17586af044e3bfc64480e906523c1c75b8ef9048a032409c4ee58d4604d41828d75008e07dc69f83d3098d39c67388a2700ce01842eb89691dca254c74988ab12f939c60338e711e1719e42374f018a6a0d1c7814e718822289c1a38cb71ce2259c4a6892112b210147858b149ce3289c1a38411196e39c40334e9585d60d1c4f44e71868e3c1c09a822981d23c02033c8b1144e019c7898347115e08a40748eb68453089c357834704520cb473882f70fd5019e42f8a2700ce19e434384c51e2a0d1c5138f1b008a01940358e9501d2295c05481a102653c6e78a88af0a6a3c6c0748a6311593c6e1a38a270269019e78a8347144e3c241a388af0a6a22d478188a700d6019a78cc8e91e2a238c1a385351e06288a78bc69b09893c5651380609d6f14d4269866d1d6d3c4e11386af068e042c65b8ac3144239c41ea4f11808a04d2787ca6309ae) (ReplayFast.packedGroup 6 0x10bc2e985190a3e00f434e8c0304c23cb413782bb01d614e40b1876f14a30f4409f476f8dee14d429c852d1e1a272c2ed85e314a23d8a0b1c66b027e32b2075c5d30d3a1be4359866b19f61ba430680eb027f0f2c2d4890481d70bb437c86bb0d661bec78685190a3e066434e87b713962f4479581630ede39ec075813f029605d4696836301d203cc157839f192a256c19f86b11901300e0cc83b31e1a0ebc28f803d08961be437b85390abe0a744ce8a7d024a12dc212444b8da21acc7b08ea9110910be5138f65033200f4132cf5b03320ecc4e385670a6a15ac7508a6d1e1a2efc61d8c47085e112c60184b901c619d433686710dee0a7479787391e7e26dc13287670e62048c0ed821302013d965138199007a2f4c34e856b08ea159c29a852d1ab23a8478686d1075e3a8c1d98c3b181a0aec5e785db0ba63d8e4ad86c51bea33ec73d4c0d9ec230344ce4f618d761af41b5879d0f7d3d7e5ff85690df211ec35d8eb50f85311e23d87c30f8204c43a886bb188d38c6764868d0d061744282891f0b8e38c25e9cbd3116d3d060138f4097a7289c5e987df8bae229a304c3af14da2a143ef826f0ad21bec2ee86089dc31b146fa8cfb17752f4e45888a911461ff47af8ee111660f842d38ab50b16162407180e117a53d7e7518f538ba622ca513ca270666000478c883c9e9f3b7c42a4f4d8c361b9a513c00110ae000441e8a2706e6381441f4a278002214441e869d0fe2210c42488390ba6214c6b38855144e3d3417f833f107e3d4c2e788469e9b07dc1018810944f0004428884310920bc44e2833f107e0f8c7a9884f108e1ab42068a27136a39526b3c6d1150a1f7c2fb8d670df1393639e8bc50f8a3932150c2a10b753d0e31086e89e8312fc2b58125016e300c20e847b00b21d1c3e24e0199da3802791ccef024526ee4dd89f4800f0f340038eb302013c7e1f384be8c4b18943744ee58cfe361276dcf2f0ded0a1e14389b89da301fc4084ecd8d7a14c437c4e578d7a14c476886f89c1332747048cce8003000472b88bb193f1a8c64f4e87866e32746768e01199d395e00088ef12da395c4c0895711763a1c35089751d8238a45534ec1869a0d9c6e3889c9d63033c0a38f631346037a743cc9f1175398e0f485aa9caf000445d8d418d3a327e1a6884b938a132e69882fe87e70fcc265884b098d018615e8a728003000464f88e500c2233419b896b0d6a0dcc410893302361bdc458834d1a822a341d780b9053a059c5a24d419b8e277264fc001193e22c2658ceef05fd327e1a681f18d3a07c22d8c5910b6107c61768a0b138a35d44224001800207c464f86a3069a395a64fc1f11141323e34d8a0083e300040f88bb98d46323a5a1c203103528863518d4083e328840308bb900c200045108cb11172227c19b8edb11720dcc42f86b51152228c3fe87ff09420d9c753806714ba1fac00f805f040201fc743803911660f6c1fa8c770a62327c37b867305ca0b9c5a18a7b03e2168a6e8c5d712f932c62768bb99e86227a409c8131dca12946c14a219e8e2882535c0131e99288642f8061113e00045dc8a6b144222ba647c34d1bb52ee65dc8c5d9e8e217a5dcc00109f2323c34d834d1e3e317417f830317721c92647c00109da01847a58eb7144322dc34d8a2098bb1a6c37286e70d1e1a3436186c11502284c5dd4bb984061a3c4838cfb07fd288629a87fd114622a47a08c77031a1acc3748cfb0c1a281e77f8bba826b398c46840f796da2f52000c061000203dc46488e112aa04d4485c3670f3722b477d888e826b0cdc76d40f78002018407b879a825b19ec340867d04a62dbc1b18d1303020e7a07bc12d18ba03dc1b983371d620f8c4578961069a18bc17f836703fe224207bcc5d066e03dc510834d177103de19b83731e42046c5038c0b121601ac09a85210c5e30ec07b836705c60b9c7b183030d42225209ac2ff026a07dc10181071035317645e88d5113e188c17f81ff11020d9c6a4412d825a1e6e47686b513da228472b86a105fe239c0ff8dcf110504b63cd812d09fa105462e8efb1e85317619b8c8f12c22b44448412d89e6281c0968bb9866e371c510c11b1172217c3fe88a30a4203dc33a82e700ce297425c87eb1ec60f6c02f8a21116504b61a6812d10be22340338a5d0fd5281e503887b10ba2b4635a836718c9281e605890b05fe0cdc605820303ee08140f48373140e18bc1b380670f91281e786891112523d4c4b9490b869a302a3cdc8d50d6a188c44f82ff03fe08146e84623869a227a289c14b1281000600084618da23d5a000c0011e450ff631985e881ff073410c40019e8e000207bc3731e42144c1f183cb166900067a7833706e60ff4368806102361ff445183e3115e03dc1308ad11d82217c31188b300020b941738a350ac2242c1d7801f0f360daa000c8af1152228c3fe8373062e0c640748a0717a21dac3bd8bb901fe3cec002800101a207bc25e83e1114e317429687df08c1317637d82a31ebd2ee604a85391ebd281e35d858918ee281c33b4ad1866e228c3fe862311662b441738f6295a30dcc289cf5b1d4231721f1c3730a6a2ee465840f786e60cdc43f8f2d1152228c3fe811b07c63d8428f8ee111663d9418b83190a26125c07b8ad10b9e22d2568c587042a3b32289c0e9099a21fc45488a30ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x48a09fc58f027e15aa039c1990766049453e87810a3e3d8437c853900e51e06570858e8c5f043c02881e90dda0e8400088590d3a0c1c34789f11dda1b92304c3331e310996028810f04ca0dcc0f482ed1bf6113e19f88d484cb0dcc1b681e9095e09fc132441d86762162087c6ed0742000435a8521083a20f43fe8199021e0ccc227841d0da201440f4836d06e6227c605885f0c1222da087c3a10dda000420e883d03321ff429086b50da201440f4833b161a2ddc605836710be2b8c457858f14ba17dc3ff836d06e6227c17986b106562da445b810f058e36d43f5460985e62d7c67c8da51775107629086b5083a0ccc3048199007a113c20e805103d218bc1b38aef0d0219ec1b9836d06ba0d7c19f888110c209540a588d319f22f52317c3730da212bc19f8d488c13148436880510dda0e840008843109227ac41d8b0d16ee0bb472b893910a616842fc85ff0bc33b6425f444f944e163a20ec051041b07a417f40518dda0e84257805082c7083476b4051800e23d4028833b02c600044f5416386760ccc00088591076324c35088530a423a8c4ec40518002001c47a816306da0dcc0288ad104cb2354175833f02023aec07489870655040619f82eb0d620cac552810f1b3a206a028c37304ca066401e86090a421ad40cc837506ee0dcc3178a1917e63b4c7498c3b177e1bcc028852117a501460cc856b089e29b45df8c3b06ea0ddc1b986070bbe178420e80b71ab2049409180e302021d943b487a719ae1e043d883ed080e014220ecbbf187606641ba837706e62f743a887530ece1dfc3e0810108f6048c55b841d0836014466b460986e6226c70a88d484cb20ec70a883e82c7058c4f58199144e00f44888943075e3cb41d98a6d05da0aec137897d04ca174c4b98609190109961328ea312e62466350891893d72b4442c41639806066401e81630d6a14842c7c6f908ce163a0b1c199007a24444a18163075e147c28c89eb14c21be41d9853900e602d4092812301c60384259876f8ede0daa601c8430fe2216441d86b50a4228641768aff1eb624e442b88530b9a17fc7a74bd394da15ac5e985ff0bf202dc3dc8d1b02452f4e29086b514da2c2c4e58bd18bf21b62585c5ff0db1289e1b389c693d71ad448881630a3e3d8247ac8b90a4222dc2eb85d3114e3a8c459458f9d423b6a003c00717a6163c702826110e61a744b486c519f60bb41838eef0e9b080c0a38c9706c60abc64845298a522b822c7c00717a609244494477961610a627384290a09092634e8f1c81d7080c0fb801c815b3534165824480e73c34606406f93d60492010c5f304bd001e513833b01d6289c0cc8bd3000200f400380730a3e0dd41bb836d03322ffc03783a5057a1d443a48249024a0084056424986da038c03880ad8d3a1b14176835d0dd2091c2fb827c80df11dc1b9836d033202ac130869d0d8a0bb4124835d0dd20c1c03780b1015a2db40ef85690246325412f853501d202940e3816110c221c4358833088ef06645ff851f06ea0ddc1b68477024a0924010c021196911de1bb83750ea21d241b680e300e2092634e86c505da0d74374824711e901ce0038a2701d6066401e837506ee0dcc61d8bbf17fe29b42b3856b0a6a1bcc0398d5908ee0af405b80b1024a048c07181010eca1da43d3813119ae1e043d882490b1e101c13c85fb07da0142039c19917fe0ddc1ba875318762efc2b3853506e62f743b38101156e335c07181230e7a1f143bf86f30ad601cc23a89b680e730ec5e282490b1e11ec20e841b00a312e42dc86750436076a003cbd30d3a03ac6b38dbf0e4a146428f8a27033200f41ba83770da200045ff8c47000e02f474f80b50a5a14d409280e301c212dc2128e3100a218740ff89f080a322143628c02800f1b44513819901d60ddc1ba803d1ace2f4c34e8bff188e147c1b983b506d6112c3cb879d0f521d9c0038bfd023e04945e8805519de014429a810101ae125c33b84bd0b120fb2003c6d106d61e643a687970ece1ebc3ce869d17fe147c2258dbf0e4a146401e800101c6038425b8073000e15a405f852d0a6a01547188ede800f157c05b84790dea048c003810117a23acc31984089dbf3c744428f331129359e5138199007a03ac3688d6693df0bac19f89ee9acf06642b385350ad62efc1bb83731ace02dc05e8123076a04041b587950ec9359e0cc8bff06ea0ddc623c7570f320dac4ce83b494a304947a084be81d703ac43c8a2703320cec53683b31e1a00f41d780eb17a61a74528826f05760af44328c470ba621d46b38c81990216242d24c818a3e2f147ae4c4790ca0cec78681991d42159c2b5826508ea32b42e68edf10ed29465138199067600f41d78bd30da2311c0b140eb97a603ac392842f8d3a36fa0b1c33b033215ac7508f0d075e3b6c09fcc3b0cda3c2c7b040eb944e0cec5e9842f0ba6147c5138199007a1a741d78f0d076603ac6238f2d04de0aec09f852d0a7214d40b186f7190229445e24c818bb6178c7b185a9096e0fa44db8124827f1be47af866b027d311e0cc83b31e1a174c28c851f007a1a7422586f90dee14e414e899d14fa049407180e1096e311c75488851805311e34e868f1581300e75486e9112a17dc62885a88edf1e5c3cc87670e621cdc08082e50b1e19da075ca2703320ecc78683af17a6) (ReplayFast.packedGroup 6 0x30be15187b6981b08245774c0b90c2220452e8aef04121fbc601cd57010a29b256ec2ed10ee2b7444b4bd386aa055a5a2c16916892da60c78c2e95c30bb452e8ae096c7056c0b0814700fe00725a9c8bf02612d0e1e583d10b452cb64cb815c964329740b0815b00fe051c3f54ae39a2a368c6114ae195de082400e8ad180262b4256eca5d1cd62bbc10487db15a3051c567cd5702b6021403c8a3f14df1b3c536cd730d9a0062517c0e902162c844b0414186760022086c10d0282037a2dfc1b10271002600485bf066e227a397c33711a116fe2df85d3145d16fe2df832d066e0ccc7a245bf86660cdc46784ab9a5612aa2cac33711850cb619b88d481fb0cdc41f400981fa3ae4004419f80ca04e2004c0fd13ae03f419686b1115e124c45a88a30ffa002419984051e061bbc45b8d330dee18cc2e988b307c22aec25c8455033d0cb607e89d701fa22d43ff85bf0666001c536872f115e042c1798595065929b607e85bf0666001c27888af0e5f124c20286ef162a22dc074868b1ea51bbe33586ef1c491a2e2c38bc915ba19da2cac2230e5e04ca0cfca4316990246048819e81fb16fc00480fd0b291946239842c8b2b172419982eb000e1bb425787650d1629b435782271e120ca419681050b2a11b415a85cd0ca229bc22284ad0d2e1a744be4a6d915625e2345c0070eca0bac35a89eb0d5e089c784832d020a1654596846c8b2b19f434585951aea30024f5c96f1a56371c44b40fd8b7e27ac07e8a6c957b081413f4a8383ee206a536c8ab1387374449440fd93d60bac2df80090666001c3b280fd0ed31a844e1476585d60f762788ef281fb0bac1858eaf0eca124c781840509aa03a41ee80fd0cd61bbe37785b881fb14f429d84050926135478686f71a6618cc07e43dd8cf21a746448ee312e503f62028d75060a07a40fb8d77120a1f3406783dd01f91d96455896087bb1d943b481310eae0f7452149eb8b7e0ccc4f58a6d0baa2702536c00713e213ec0358f070bae289e07582fe93e3248c6958dc7111127ae175833313d216cc20a84110d6a16fc18580090666001c7868aff0dee34cc296863313d63abc2e081b10b1e124c20284d5157a03a4292812f009a108421183cb07c22d344ec82bd01760d9c1d8458f8b1e256a2e0c87510ca21c41f08abb080a14ec29e85ff148617024f5c4f116c527666e3889491eb0f341e885b88f63124c4a245bf8b7e1e9e74788548b7f20f419988571bb61a8442984e50b1f0f8410689e489cb175c423446f8ba6214a004c3730012227c004883d06da0bcc557833308de0ca43578413064e03a44578007116a163c45384fb00d613940f485bf090e22da2dfc42d0baa0f6c4f288b289cb01ac199832702122d84272458f9e0610143798caa89cb091416588b688df0db455788af06662d840038211044e088c27288b508de229a272c72f066613ec272446f9e06101437985be889711143668b5280130dcc199800908963c6446a444b80120db4199844b0b1e0ccc08782eb08de27ec33c832903ba2d0a2c7cf1910b1002600483a306e6163c6e6837305da0e8c19983050d42312a2c7c58f00120db419982eb16c2043c225846f0cf219ec194835d03ba09846508c948f03282c10187d08edf2aec434458f8b1e0022317c6af159d163e1d1844b040a28a4429444b86660bfa004c37306da0ccc004844b0957371c440444b86660bfc19983e3821e0ba60ff81f704061f22087c2eb020a271433c832a80130ccc6e3883a800f00241d086ed095e22c4087896b0d3a001c132c1e915dd043e132810f00121bb41d0800110a22404410893306ce0ba458685250a3a32ec1d782bb031e3802174c33b10a1099608780090dda0e8425788b106e6233419f826512d6001c0f4827e84cb34ac124ca79027f1a844b2410f80121bb41d088b11126043c124896a821f002437683a11162224c00088510676043c57f852d10e607fc1768a5d15de19fc09f83b305723614028884500fe25040b08295051a050c1aa8b6d038e393c02e81d188b200e209fc0090dda0e844588893000221cc52e82ed031a0584028807f1089043e0ff83731c262332039c1950ea501460a38e551aae037c042868d095635ca004c6ed07420004028810f04ca20f43fe88a311520f8c0048199075e163c03980e101c604fc3bc851f0966073c0e88f610ced002613286ed0742000441e83e30332043c45c805103d20db41b98377113e1b1442f844b10fe002408f8125004a3b2445981eb15063b2c4eb400984ca1bb41d0805103d2043c45c836d06e6227c000883d0ffa22a436282f306be217c225887f14ce066453688a301c2038c317851f09663b2445981eb18a21cc400482e91d5a19da317c0e301c207a41b68373113e112c43f8375033222a445187fd0ace15ac45b85350bae22bc4538d59179e2f742ed87311dc207ac34c88b288971b14179835f16be1b143ff814b13ea39945dd43e3867620f2132c6ed0742014408782650c5e0cec1f1869d033200f40f4830705c61a3c1d7807301c2038c786858f14da04fc28f84b31d52112c7648677110a314444a407383320ebc786858f17fa01ca2c7c199138e09ac1d943e3833200f40f4891112860ebc1d98a6d04d601cc07080e305fe0cfc22783e3027e147c2598f610df214e46068a7d0ede)) (q (ReplayFast.packedGroup 6 0x13964f4883f10ae139438c86ef907a30c437786e689cb216400487f11086212442b855d133e0d9c41d84e5107a07fc42b82d30d6a2c2c37b8aff1092210c1f08a7b1156320436c8abb0a3a2fe65fc80950f6d320641e883914ba2bbc33f82ed10861fc42fb86d7052a3ac476848ab87c214ec59a86d71576168c6f98c808b1f354c2c789e91cf21c64455885f0362281e3738db90c36281a78dc5cd116934d60748d349cf3163c6a988ab116d2d8e5b188989aa7163c4f4883d1cf2215a517cabb04da35da2e0c29d1689163e6a983e313d2163c45c88a90ffa228c517899e8b1f354c18583410b1e050471283410b813b8e2eb89289c4b17344bc4d5390a621647718d529b6b004c00588109aa7354c6da4ad39b723cbc37343e387c60dcc1b689e915a6234c38c88610dce36fc6dc861b0d0236945ea4ad387c62b4c45582f306da27a46fdc8b710be1c643738da51b9b36e475f4ad387c60db44f4885705e620e438c86e71b4a186c6dc8e7e87c70f8c4f445c18b9a17024f4c6ed07420004003884c87c70f8c4ed85d702810f8e1b983e3129e22cc0a088cf10a60d042c785cd12dd0f8e1f189e9107a28be5698ea693d30f8c1b9889f06da28bc426891d05e60d1c557862f129625442c389e8945f0f8c7128dfb145d2fe65f9813117f23a6a569cdcd10bd28be0a083e31c4a0db43f888431092216441d86b50db631b441c85f70bfe17e43b28cc5010a28bc0558401001600dc4fa8f1b15a5389669588b887c70dcc1f18f4f06ce3d747a783671c493d3e1b9836d10b2255446a834105d6163c7af43e386e63d3c1f18f5d907e220443081b11b2a29743f743e39e9e0db41f18db49e9f0dcc7ae8f4f145223527a7c37306da0bac7a78d2b1ebf3b4c4bc4f5d945225527a7c58f0682354a4f4c40513d23c0a7a1c5250c0d3d062db831c9e7f14d465240f786da0dcc07b4f338bda0d8a797c61b11ed39b627389b50a2d11560e48b0d08aa14247364f2b8a363c2a78ec2051c053c6e1ac815e9e1718142fe87be9e130bcc19f8a2c9e0f02145964ef380f22f4c5d14eed8ea21f0423e4ee78d9e1a5a66ec0f519b93b861b388809b1336945718d891545337666e8ada9dbf1bcc2dd4ddf8932134a613c50909321342517c4810c3e309a4f5c03707a527a637985b88ecb0bcc5af8da51cfd1bbe30d8bae8d17377c37445c185d627a44f5458f85d6001c76f858f10f61d940d88b9d12c224a42028a2f025e013421083e113d225ca2c7cedf000e050437785d3000e34cc5f987651d5e175c4f885c11bb6163c17f86790926080c0fb868b1b2a1f322e0c8710b821ec2377c6b50eca25842eb8929080a1bba541c2031505010e02180410b793b7e42c8ee110a63b7c771c3671b693b8617589e89dbf1ad442188490fe2001c36d899f0c0238961b68e249db717fc2d14ed98d5e089c1984ed79e320cfc34e82ed060e36b458188609da70cfc3174d35867e1abc69a4c8b99162b6a765c4ef08213b264cb8b729803004400d8c009ceb39d42164ebd85d20bfa75dc6990d3a22ca0b6c16502ce19bc18c416b82da05ac51a8318968b0ebc1d680b91689380615d8e009817302c4304eb98d3236fa73cc69d1d5939363558e78989b0bb46264dd98d323762231c4631c9938061b38e009d0f0d9c74345298d6a14a275ac4691e7d3ace5ff8eb4815b34ec05643e386820f8a756c7191b7d1d961a0876490270d344094c5185ea3af21e8c3d118a138d63558e349afb29746be4ea986820bfa4ecc34d13b1058e00581629d27002c7734de985f637a273cc3471cf136ae38a8daa821b0bdc086410f8682043a5e6c043179926fe17989be9d1f13e46534e6b869a35d272fc6bf1cbd3996362835e8b631a642d8422b85e608aa72cc6ab1cb1296e3558a5a8b271a9c2c94e5786960bfa6c4c61d1b1138c622d8f1a9a9b019412247ef911a1fba6a4c6991e852f6634c8bd90dd1346e0238111015130e66418318828305044be4b9d89f638c2390cefb1135050645b890d127e20b435a8141000e15746a6872110ae21e457f86f70a5a267c1b38d1b113219fc35081ff14ba36144b88b6316160bfc0c6833f0766234c15c8bf70bee1b6428e8ad718b2176c313845d1aae0a3400e824f1a912b5e35a86d90c66161c2d18b9d096e2b5a5fbc28f1546093c12a8447132d2e7658586d90b46147425b813117ee2fe24cfc6b50dee0504003855d133e0eb414e8b9c8e430d34390836705fe07fc44c4721800e1ad443c81b1069a3534486893f105a1bb41d08721133e257c27887650afa30e4469499f961a147429286b502822bfc37b83ad075e14f414e8e01133d3536003837311a60cfc43c8d4d11320d9c5148d7312e138ee1a68d7313b138c603585be9c4b36d41a383e31bf7217c43f8dcd83622c821f1c3e305fd36d641e8e151075368e19f8d73840a0bfa294c6bb0d7a19b42944d6790f60bb45af8aad15c52d8e52e8b629a9b0db41b988d314ba2b8433d8c9711f60074005807f1925352600589969a370d9c650cae11131324e4cb81609617149458543098d620c224d9c6cf0ffe1fac5c789b29923187474e468b880a2bec3454c818b46315c2c58b0702621df410c4073831e01ca625c019002238ea623c6c31785016e02d80cc9817200c1768c0b0d9e052c0ad81b5147d) (ReplayFast.packedGroup 6 0xace419876f06ba095c4cb82b302c11dbe689839e85670d7412b825d173201ec57142858f8e0d9c44a888506761ad45f981470286052c48582ed000e157408d828513122ecc2408161031a0acc3e4800b132e29641b680c907220ad457f86f7110226d42968203060e19e433f85cd0ede225a52cc00b031a001c24087c706ce2254442833b0d6a2fcc48582ed0aba046c10182cb060e0bfc33c867b0cfe173419f835d112e22044da82b106e631dc37b852d0edf2b5c2fb86d708be19a41ed8577166a2962159c90b05da001c00a899704ae0acc3b74989850a26240b049e984060c1a4c4c33b0d6a050c1428367028e001c48582ed110a1f1c44a89890f9227a41b686f70c622bfc1aa800b0d9a2fcc2ae818d132e0e444408203060e19f42e685f5112e17dc56b4a5989c222424f4c00b0d9a242c176800706ba096c4cb80a9091a0b2c50449898d9a176c35a8b0b17e6005412e859706ba0db437b86310bea17dc5bb851d02c204c44cb87e1052e344c31c88ab83d22a12142c367028e050c0a5890b05da0554142807b01021f245cc825711560ace15981f7131122ae1b387c90edf242c176835d0cf61ca60fb8306850b1ad43e38367112a2c2c442890b05da2ecc2ed86cd050a002c0198075060e02a433e82970c82096c2fa835d0bee0db45bb86f70a3a175c6f687b6850b1b3435a80070f92022412e859706ba0db457f86f70a5a18c44de865f0be903de07b87c7121625cc096c3a10dda04b40f481410bae24a42e68d7712f105ee3668f3281ef242c17686ed074205ec10180f682f70d9c043890b000e0e8417686ed025a07dc1748013050a056c0bd8a3e850b06d40ad417b8cf608f4634412d85da03de18382ff0cf60cfc1af8363055e05ea043c14101ee021c3e388750bee173443b85d70edd021e07b887b0282242c37683a103fe0b4c14a828f049e09540438083025a004c0a68151015201f41974083801601dc04180a9029e0cba043c2d3121607fc1478255049e0a5419d86b50f8e21d4585800707421ca41428013010e01f405482ed15de0a2433f8b32810f07fc3768087065e026c367886d1c260e7a394c2d303fe0a3c12a824f052a1ad4432886b001601dc0418aef05fe0a24054832f0cf219fc19f836d0a9206144308aff0dee175c2e68869082222ac2738870825b1f4400a81fb148a2bbc16386790cf604b40bf818118a10a26176886d06b619ec4f4428585da1f4412981fb159d03de13081411216001c142860f0c3e283435a8b9d0296050c0a38011088e0b1c17480f713660a3207bc14714ba052c008844707b20f5c0a182ed06760a2403c872915de2f5407b86790cf631dc37b835d0a5a29625cecb9d02bd2fde05a899c973b242c176826114de0ba41448acf86c62af633d830694b3111c318836d07aa046c05481130566139c2e28e510fb6337407a8f40941b0bb44198c23029627c2394c28b141a2bba149ca5d1846362c40d825500fe0a4a053c2ed10da0d6c33d824f060e265c053428584c205044858a59050a052c0a18147133e0ba467c82d3051e26e412a84470e510a1613082ed000e0a1457f852d14de0ba4169815b060e3b945fb4a6f85da004c567428585da0db46d2828494b32974176883313e2050c0a3899f103527c60af815b010a01e452c428586b6057c0ad828505062fda4f4c285060d26ce1278ec90e51267e005807f04123b52485c90b0d8a001c45b885f0ffe1c646df86e71b721a0430d8dfb1776052c1b182af132e056a485c7c7000e12bc0a08ea70d4a22e442f86b51216183c30f8bbb0d2236142968aff18ee0db444f82f31b491a46367814b14ba1ffc348490b94ba0b4c424ce2310921faa348c6910d2a1a1c4d98da506c601fc1578b2c90931ffc17d81471642355c0da8a3f010a29ba3e3c7c71013174c0a047c7800e178434c88b7040a2bba2f0c7191d710f761a68abc80131784048800902db174c5fd8898801300242f084ab012227a42ae87c7075a0ebc0b68f0d0576118441688d3168a3a5c1a3816514c6257c17983dc8f8f0db41b98f490d32166c2e988790d8a0bcc5f38da517821ba23cdc8090261178623081408b83174c42b44ab90ae11862e98091812221342308091109a25544858091109a1e6c04884aa8b1f29740b08b031d5512ae4aa8a29129d0f8e2eb891c81230f8c4f486ed0b1e024442988cf0b8212ac4b945c190a617041b389d9116513961a68b9c812327a404886ed0b1e0f8c27284ab874212ac38c8f4710be36fc36286e70d0219fc6dc861b1bf62eec0a58d7b1b0912ae7a388b682db3c8478683af02da3a5a048c4ab07c6163c27289e902822124048887b0bc2226c16985d7125238940d88abb1aee17dc0f4829500fe2974581881a8bc321ec1308ea7069a0bfc10181f71b2a206a048c84906ce1ad40a0855d1e1a1bdc2f080910bae1f1a2f0c6b5161618cc2f085d7114e0d344f845e187c22aec6bb87730dae30ec2f048498aba170400483af1062250c45c816d069a3a5c6e3889a8b8300242ae86b51e423c3457f86f70b820eb2255c3e30b1e13947a588d5113e0d3425547c790d222240d88a5d160622343e340918d6a1bdc5858aff07c229ec3b9809118761b5c5a140918dee02445fc47738a3a3122048cf0d001214ec29e873718b21edc3b980910765))) (q (q (ReplayFast.packedGroup 6 0x1b4e5eb8871096f2904389887884930bb41b6835f0236325c0a182491196207468c8b670d562a5462882970fca3664054424985da0db41ae8247096e24044668c6d19da10cc3df874f0056180412445299b32211225bc6a905da0d7c0a18da506ba09842a5870b056217c458480150526006a1f6c261011a06640ca818f031a0bb41b6808706160dbc6368ced086631046278c45095a36941af835d02860fb2256c8fd103a272a219c525014d0fb6354854b0e160ac42f88b091a1e0054149ce8b015109de36586cd0d9e227413b887c84fb227443e82551b4a09de5568d6e80e31b2c6d28c970e060d742568b0903ca1a5a015c27b04ee00ac038408d86760232133c5f11929086e0438371170603d42a08b150fae0f3409841d78a822c543eb87d9079a04c4292808e814f181436f409383ae0c6a046c293076a023404382bd096e31b4676827d0dba1b7c33586050c0209b413385291632024c0b783cb0246047c5df84330f72008c05387830fce1ea41f6821b0c76252213ec60719da31b41b685250a52024c0b7817314c609f2303c6b30d961b6c46b85df8c02181a13ec11f0a4a148463680e101c633b413082ed06ba16843dc873103962c2413e86db0c02177c46b86079b4625d22efc6010c0e177c12488cc8c0f2c4c6d188d28bbf1c4c67887030d56232a13ec6d304f91686480891511fa07cc486427d8f721cac398874900e20bb41ae824704fa07a40f5830705fe1a8419f88ce8a530df454a879b0f3d12de1b68371007a31b467684b7163230ec36f84531c0112de15e873d0fba021c2908525188215046228e0118862e0c36581f311f90ace1be808f0f41023619d808d05270a6c1da428998da342c14489ca83b714b45c1408d811a303c046808703b60df43d082930eae00fc08f4293876a02d409241db94e600f45fb8124814f31b44fb81db1355023e63686dd0dbe2c6461d86b708a61cda046c36d011a023c1b8816f02e6021c1da8a6319be029a05cc2ed049624e44ad8975187a25943658a40814f029c05c82898a4a0f9c58c40b998da0a22053c0a701710a26160878d049607fc05382ff1a160cfc5a9424b913a224c44c88910d9607ce3898a40814f0bb449c8e15119d023604683b5007a2672046c087076a0ae405a812318da02ac0f980a7163230ec36f84530119029e05581f305da0db42908525011a202c480890d10ca221448a80a703fe2bbc38986cb028619e4381835d056202a20f9c36d1a161adc36d86dd0bee177c259867706220a2405cc8951b462202046c08d01c6038409887bf0f3e1e2439d837d04960c5417280b916321b7436f866b0c0e16840ed40b9811a1efc39d877b096e12cc05c86db0cd6076c2d181f2825b21f4439887910ee391443840f7913a224c44c8891161233c205cc6070da60f4433b408781ee02e445c80b9010e0cec29483af031e06341d680f712162c3428e852514b21ff456740b981ee021c19d8529075e212443d89111062063c0c683ad0172242c0a080070aba20244b9829311360aec159807301c6047461c844f05fe2a0c0a3812c852721ec0ff8cf9141a2c0c222860f05252126043833b0a520ebc0c7818d075a02e407b890b000e1ad458681c90dee147429285f7053a1774627815b0286051c17688491a562462424c2b9133a30dc174803b1c4626cc14745298a52212407b88b8909314a41bb80f71216021c586851d0a4a21246768ad7032a1ff44518cc495af021c19d8b0d0a4a147407b890b076a00f4567c8a31c0121262948849031a296642f8a07964221fa424c087067607242fb8529000e0ed415c885f10fe2974424452986e60db407b852910f6235422787cf94f20bfc33d8c97150514a629482ed067603dc485837506ee0dcc0438b0d19da34ac28e85250f9e065448cc91918691f3e67683b5007a0af47008c351b4622fa294c0f706ea0ddc1b9836d0282021c294818d032a1f3c58681c90a3a14942fb8a03110230dc6d18d0b1129280e0ff82d305120bfc4dc8989867e2182294c33b01ee242c1ba837706e60db40a08087000e0ed401e82b9133a02ac05a85290246072407485f7051221744408de9067e3af2144c1ff05fe0a54147833f0512093c43088031d11242e5f986b512851f3e46a8d6711351f1e1e885a68a530bb443d883311aa226c3e38b5f014e037429447c785da21ec46a889b1bd22d7c294cd8b1b110ace7868bfd0a5103de043833b000e03dc15983af031a22dc38c8a0710bd0ace07b800706da0dcc44f82f31bf503de36880870676001c2ae811b0d3a03dc756890d105a24fc44c843d05660eb41d782bb017206340c780730a52047466b8ed705ca0c62294c5290f9e1be2159c2ed0d8a0db41b98d2d06ba2db44698c95050b0cfc49a40f78d3a1b145018ae110f1021e4858007010e1b1434e80f710f21c6437240f79216021c34e82ed0f8e001c6df871915c203dc0a3817b81d60c1a07bc69d1b7e1c6421e86c505da34b41b1817b055e18ac12f845d002a2cb2043c08701ee21ec1b3885c81ef021c0a0890b0f8e0cec07b814b0286051c142897311362a0c0a082ed000e1bb41d0830705fe19f433d844f067e0dcc159881b0ede05840c683b30b9a09bc1358a8512f11dbe33d867d106601d404080a91846190412d85cd0bea25e42fb8abb1dc5) (ReplayFast.packedGroup 6 0x15ac19d8ce918da1b7458c80bd0d6e33520a8c33b19da380461f89ca829f14b438282770e1501a61658068801b00341b6808d012724cc0cc8bfe811b021c4a3846508ce32cc49886cb14821c4c49f408384ae097400d8997052500361768087011a0d9c006867b0d96227443e804d94ba3a443e581ff1b010036046836705da0db4043835f06ba003444e887d16de09546d28c9702861f2c6b7824912fd00361b6808d012615741b383a70da20e840a7885d001a21843558cdf0a5a2dfc38287270caa280a006c14f012614842ae808d074e0e8c257811b001a1aa4353887109fe104c24980f5166a0f6c26a81230ad63b1c0268650801b0dc41b782ed06da02341ae8367029e217412780930aba12bc36887f506be14841d383a101060034009814d02a22e5c49c80a9089201f4055873d0f8a337c2b5852d08e61c2c38287270caa11ec22f84150801020e176836d06ba0d9c42e824f04aa2dbc1af855d074e1b441d087d10412020c66f852d0e161c1439386550cba0a5213bc6590e4d092630f899e829f02341b6814f012615741b383a705da0e8466f852d03a219e410dc1ff060d0746176835d049e09541af8143192e3694368870b0e0a1c9c32a865d05d226e455184470151053e176836d011a0d7c1ae809306ce046c0a7888103a2078c14241d185da0d7458480b916fd053e176836d011a0d7c0a18c9702760d740498367074e0e8c1b78371029e086c58487c919be14b40e8870a843722143fc8521002a072c05480ab0ea601be66b80db00de1cb20a7c2ed192e0d741b3825705621f240a781d18cf227a20a7c70b017314b46704093811a0d9c176836d010e024c33d86cb0d9a1b3c13b883712da227443e8d6f132e2974127835b028e0c1c1048436812702341b382ed06da021c1ae8093106e25b444e887d04aa093c6d28d6f132e2ab2049c2ed06da02341af811b012602e44308873096e086a05cc367192e02e444988cd16de21141048e128173325c176835d06be0d9c043811b01722dbc127814f03a2133410dcd190a5107461768b67132e09220a7c803132e1fba05cc2ed06ba0d7c4408b670496133468c8e59055a265c303409385da0db4046835d06be0d9c1d383a3010e0dbc1b880b910ca1fd442e8873049e12dc438849301ea053c00980cf029a02a405587570fb2298c2a087730126009c091414f811a02e41b682ed07460d7c1b3885d10e60d7412a824f096e21c407a849316de1fd4432837106de04ec1d380870fa2002c00f82090106298c06d8093024602ac0268055015200e4434814f07e20cba05cc11b05da0db4046835f061626d41ae83670da20e846d28c97028602e40aa827d01ea086c5b78255049e074404682ed06da0d7c05c811b06161b441b389b504fa03d410d835d049e09545b78c971b4a265c005844705d20a7e67c801c84371b441b382ed06be26d413e8143192e0d744ee81b514c614b410d801504ae02a213ec2ed06be05540a18c971b4a0d741d0827d16de0954127829f03a3208c4228e4f038e2a4410480c703a226e214fc9970016012c3f2854b148215dc26f427d93ba2244354854b0e160ac45848015132d02e6176836d011a0d741d183a706de0dc405c827d049e095407a8493099a0d7c0a18da50276021c53180db1d5e135408f83cd01c6024c05580a9155a111a049c7570e721d4c3ec87311906150404986b90ced09f607a8c9705da0d7c09d835d06ce1b444ee87f9110a298c29680db023e038c10d81cb04ae2e6439880ab0e71086e584870b0e0e19e4389817a81730bb41af8143192e3694185813b06ba0d9c36880db01722dbc12a829f111a211205cc03d13ba221444886a90a961c2c15885f116122ecc00a81cb015202ac24187390ea615ec3988cd709de04940298888811b0bb41b68087011a063410d827706ba09f4176836d010e02340c6821b04ee0d7c0ca818f023602e41f68a95052e177c2668d190d0a14a4430468584ee325c3038b6f0a521fba303c2ed06be050c64b888116ce1aac62880a91b321f222efc18d0332021c13b86d304930bb413b835d06be36940a1824b04aa177c5b382488bbf0a7c46643ed80761fe43fa880104932dcc4fa40b9843602340cc8195031e0db4043830b06de31b405c84cd17063abc6b840b9810e06340cc8277032a063c12486d305da09dc1af81431b4a0d7412a829f1202208414480b8853f2ab46874249810e092a10dc08d032a063c043821b0d961b343678835122a35bc224860706de1d4c6368ced0261086e04683a9033206540c7836d010e09242668eaf18da33b4219821b152a0a5c14f83ec8a530cfc52d43ed886633b46368195010e0fb448a85df11ad0fb608d84cd05da0d7c68c835d04c206640ca818f010e0fb45eb88610d56314412f8b5b10f10fb608d84cd05da0d7c68c818d192e050c1f68823119a02a43558c510a510fb6176835f0286325c08d84cd1a320d74130818d07da2d9c3558c510152097c6cc844287db10cc6768c6d0926133413082ed095e22fc09887bf0fae1d3c2a0802b14c617dc300811d11a6233c25e87130d42330c1ed868500e109261f6808d07520654176836d010e0d741238249122a235c6368ced0866177e3df874f0bbe00aa3a4c6a1041e0c1a124c36d07da02341d48199032a063c0c680870492)) (q (ReplayFast.packedGroup 6 0x236046800d10c221c44d784b717ad0236006808d11aa232c4e380b9119a054638988d281731aa4520870501722332046c2ed192e00340468b6f1d221f941d78199108a07cc570408d801a021c1d783ad031e06540cc8f210496021c15d85a1011a0a144b5408d886631b46768c41011a0542143c3ad020310cc6368e00801b021c0068101130205ec080808711760404043800d13021b141b682ed10fa325c698830682f71a7445d416f8c360cba0a7c70d178d040619d817b10be05ec080816f06da04043628da506ba05ec1438679029d0a1e3628da5116e1c34159828684ef1a74123c6c5180a1b920bdc17b020108d6145814902bd05be3408e5f116d053e45b870d0e0617c427f41018d960404266800d11720db41d0823510f6174433c814f11aa19e4340836d1b4a26fc2aa870502de1c2a0a7c14f170508d6006887b001a13341b6811b0a521a0433c823511aa0d7c68c85de846b0034419836d170614b41ae835f1d0a3694385814301060ac42f8881b132e3a9457141018d960034080887a82df0c2c00686a112e61a04419836d07420d744df85f105622b8c054807b02de091c393416f856220cc649410182de00344b0800d11720db4080416f801a22e40b78961046a14a435089730cfe1a044888943106620c41d3836d0742046c46a836f06e20d741af813b028626d406d82770dfa0ac405480ab0ea21d4c3c9836b04c22c240e5872d19ae07b41f4812513ca014c4bc8995125109de46a868106da0d7c09d80db02863a141ae86a112e61aa408d870b0a5a152c4b587271ad6159c28c82771222250c41988310396094c12b889b015202ac4e587530b1217ec39681ed0b4909de41982cb15061a046d286a112e624444a1883110361dbc0b081c7015602744e585db1b12097a11ac00d12c21aa445c816f06da2904382870312d614b42a985290d021a844b9823512fa091e00688d506da1004108844f065108d6318800d1222250c4198831074e0db41b7837106ba0d7c12382b1027602a406d8d6b0ace02ac28c875313961e542c4836b04c217ec58485e9039619b466b872d024a009c25e416f82de09dc0bd83a3085e227c35586c506da1c142968a6301d21b9434082348c0f2eec30d88b6874705bc13b817b11520dbc1b880f50c0e19e435388b5074622c40cc83b519b62adc09180e30cab02d44db460782de09dc0bd80f50d8a0db4531852d0e0a10be38688b682f710bc386869d06da21e41768e8502f50a6e223829a84ef05bc0068277117110063188643171225e213bc6cb001a25f420086ab06da181c531852d04ed194620289288c0f0bac185800d06da03a42efc44f0655100600685d10cf2235436580f506da25f40ed8e4112d6066408f80e30332003446a82ed0d960dc41b7894310620db41af813b01b610022e8c00d10f614a600682ed06da3a1428fca83060d076e0ed870487471c3c6df42b38c3628da14dc01918010a1e3718b55177505be006816f050e25f470288b6850f1aac00686cb06da0bcc14388b910be1c346d2851f0e050a1e143887b067e1f3a0b7c36d001a05bc4be88b705da1a7418388791d0a03aa0b7c36d001a05bc35482850d960e8c1f8809305660384071829b11721c3438287030aa2147e31f84ff9e9a2eea14dc09307e20dc41b786a9001a0db414d8199050e1006176891110f636947428a7306ba100461185db0c7e0954385889b0a5a0af475987528803091c4888a83060e33e4350889b12e60af439c87530e62320c0f5878b0b9a084c4bc43f19042066401e416f92c205bc45742b386da003414286cb001a0e8c5fe82b2874723540b7889e85670dc41b782b311620e8c7a942b386e20dbc006829b05660e8e1d1851f1e3d0e8e0cc808714e604945f480b50eae1d444e5899d0fb21f042fd85430ad2370c23d42b3801a174c0b78972853725ac143c70d18610a163658e4114822584457895f02df1a7472f400d810e05bc00688ba82df1b2c006816f116d0926321870a82df00340b788b111521ffc124830b0da20db414282f31d4e28941af885f16be27d452e814b028e2eec16c87eb090a187c143429388ce0a4a0b7c249001a0a6c19d816e85371ffc3688ea710be1b2c47d8997164105be006824906da05bc42f88b70d921b1c5dd868f0ffe1aac38983a307e222bc2968a6301d208d20b7c00d116e00343ff82490d560db4389827d1a2e2904382870301361234457852d0c8618fc6598a63116a2eec0b78405114e0a6c1da818d0566217a14dc0ab053617442004249801a1b441b683a10236260c12483a71d4e217c44f86cb14ba3a143f585291162148466f856b0a5a11cc27f87050bbe1c9a27fc4af02361aa435388af09fe104c45a80f5166a336c09183db1c86229a2efcea70e0a1c2c32a865d1c4509260068529113e0dbc1b888a90ffa228c12488b08a53003444f800d06da1ffc36588b70e26290445780f514c614b442f87050e0e0fc4343863f1b0a2eea256c9310959100645487fd11460a2445943a38e26152c38383f10c86011c1d143f189021c1c2bf8647132d0fb64cb89bc8747152c341868d14ee3722159c07b00d10a4e2328cb312610a160cc829305360a140b98cde8527066419d83b4850b148404382b284fb1c4c38287030a9e38ca13bc7050cb21c2a124c1990a42) (q (ReplayFast.packedGroup 6 0x13444e408d867602340c281db017204fc25b83a3010e197427f818f052631b4685827d023a075c531427d89262fd45598bfd0f7204c43d787d708121504659413f916e1a844b840b9874602e40c2808d0cf219f409f827d1162240449988210d3a25ac20089670c86089c236427d827e076c24980b9030a023433d8679095e046c38985290aa617ac3218703073617c43ff885f04fa265c5cf85cb0a0117c638986790cf6190c38086811a6a2f922f5c9790d3a22d22a9c713027e076c24980b9011a161c1ca85ea8a53124c08d84ff031a0a4c7578c6d1a1617c45318cb3023a0f345fa8ab308022f2c3dc413f874602342a9813f0a51154e0c2808d09fe063405c867b095e046c2a986490b8e172c4138501173e09f2324c96f0d4222d22a9c1db011a057427f811b030a063438985f114c604742a945f1895e14b41424553801a0eb40c28eaf052613fc0c78bfd0aa5076e0c2808d115e04d4350895b12be061447e8931103a10042f840b9830a023405c83a3001a22c44ac890112662084466869d0d4203d44b5896509fe063c0ca8289063a0a641d640b9830a023405c81db096f25f434e88b683b704d4249867b0cf2076c34e889f01ea12dc45a864317ca192225bccdb0fbd076e389849311aa03d40ed868501c612dc4bc864317ca1c0225bc0f5106624444a18831001a0c7461c8cdb042a1d0403989a1096e048a342c0f50e2612bc08d8b830a5a33cc142415d9d7630a445c4135915e1a744b040b9830a0e8c046800d010e13fc05c818f032a1a841498eaf075a31b4342815d119e22fc20081348d0b061447e895b0802257c2f8c95d08fa172c48f45eb8cf619e438287030a5a18c433c868109a62f842dd424b8bae24920c2c185049622da2e8c0a91342348a0c2c185049614a20c2c24b011a19ec33c854b0e2639146788705085e191c0c2804701520fb442f442f8cfe19e42e8424b811a1a742f5897d011a1a742f5824b0cf6003421788330e26152c13e848d10f606d42bf45eb8bd617c41d189688be302342f586a1099a152c4b8865d12ee17c4486893f08fa249a32ec5870086243449f84008bd7023435084cd0bd60e8c480893310422594200896708fa172c490447d874600341f08c6d163214941d78d0b032a1ee439587af0f82102c23e841e8803003420045eb8496023433d8713072a2902125c5eb011a1a744be85eb001a0ebc0ca818f075a092c0c68b6310f117c633f8679166d17ae046869d07461a842f8896b0b9a17aa2f8c08d0cf6003433c867f1c8a17c22f5c3a30bd60034480893310422594200c58708020eb22f8c71319e2290432385f109de166471b818d132e26bc43045f18c8e152c389841109ce011c0c280a907da12344308e21135d17ae1d1896684fb1aac592827c8ba3174427345df89ce35a420845db8b9a10422e8cecb09c1163658385ba811b0cec006808d0b1a1742253c4a70aa239b22e8cdbf011916364e38c04811b023445c808d116e17342c645a18e262dc22ccc713090e152c729458d801a22a43fe88a3116a0ebc1d6818f0aa704042a9840199fa10022a9cc6d0cd6161c2c686dd1e861b6a05cc529017222da294c3a3116102e62ae800d010e02e445783af075a31b40c7819502ba227a05cc85f0e26152c27f818d183a152c26687130d9637d45208cf1073202e227fc00d075d12de0558058895b051c5374457872a0ca2200c00d075e0eb40c78195020226721b5ccd717dd023653c808c85170bac145432f867e0ca2145c33f1a750236046828b1062250c48888d501ea00345318bb1063a0ebc1d682e50532063c0ca8199118e01ca145c08d099a00340438eaf075e0eb4636818f032a06640ae88bf118a23340808c0a850b3064280857c82bb133475780f519ba2e0c18e84650a820a645cd408d8d960034046815d0bee0a2c142800d08020dac04983f1065d100638988d30e2600341d783ad18da1b7c36d818f032a149433786b7062e0a64621428b872e0bb4006828b106621ec4b08401085f271c4b544018d52265c2a587011bea17ac14d84570afd0a2e2fb828b06d60fc40068093065f0e8c480882313420ebc1d68c6d0dbe1b6c055818f0a4a19bc35b8afd13950a2e1cb828b10060cbc4d0428b8bee0bb400683af075a31b436f86db031a063c0ca85250cde1adc18c8317023a0a6462784ad17be1aa42a588150e0215fc6fa89a10bd6120c14d415d811a0034145815d050b0ebc0cc8e4112d50576006828506d605745eb89ae86d700341b5415d801a0fc404983a31202208c4d083af075a06340c782b9020205721d1c00d138d0a1638988790e2600341d783ad031e0654142428b872e0034145880313420cbc1b5c9c711990cbe46588611006152c1f688d285170e640068f21075e0eb40c6818f05720a2c43d887110ca21ac5eb810110ba21e4159ca450d52152c38082ed1c8a18fc60e8d0f1866174c2cc428b801a0ebc0cc8397051620cc4b0896b1342152c1f6897c851700341d682b9075e06640c7818d1e420a2c0498901104604044d0815d82ba224a145c00d075a0ae41d7818f031a3c84145893111fa207c4d081011122057603c899902b90a2e00683ad075e06540c7818d05da1aa42a58df503e60a16650824b98da10cc67682bb188507ce380863f183a0a6a05cc63f1a1d) (ReplayFast.packedGroup 6 0x46c0268367113a01744b68ce10a5a00342908f5b03320ecc52e82ed122a20d4257818b03fe086c07186790cfe11f407480f512c6138478a84e70a0a1f2c213842b1859017652e8837095a1f2c104807f1b4e265c6be401f8676007c02e885e803f020c00f819904ee22dc72f867f00e622c2041c05d116e007c0a7805d003e22dc72f804d116e00341d9801f0da221fc0ae826b04de2a1478d40738e1a1b9c14f8dcc80df1a7421f405d85da37fc00fc6cb003e21ec026836710be217470a804d06ce217442f87f510ca0034257811b10c207fc02e8bd710e60ecc2908ce103163d6c29680e315de11f433c867f01d203d4037887080bb218443587f510ca0034041805d01c6047461c831d00e60854049c8770b9a21e202ec04d10c2020c0c68367001a217c42e88610fea219443c82d301260c64090867505ce12ec25e86d7004e174c02e8874812721e4389886101ea024c4388599148221a41cc82b30bee18646e188748107013442f836710ba07fc006808301c62bbc1d987f510ca21e4049831d024630e414c8a7d0581024e07480f510e239142174083809a00341d9855d06ce021c092811f14fa03c407a886b0fea04b44ce829d05321632037c42913f90176172877916f1007e00f8185003e013475380b90cfe003414f813e803f007c0268395192e0cfc1d182fe803f007c04180b90d0207fc02e8397073201bc41980a905a22e8c1aa89f080df0e641cb81ff00de200c049406f87320e5c0ff8261001a0fc406d81990a4233841d98f5b187614b415c818b01c611f407480f5022a01bc05441158cfe19e402584e7103d036e1cc83971046024e05482d100df08845d1405d8cf21a04436835d1b4a050c1278255012601744198c9900de308a049c35d04aa093c43681431b4a325c52e8823108a393c037c0a900fe023422c81d680bb09841d08ce10a5a074200fc083009a27740cc800d08020ecc04983f1050e02e4350806f07322684055801f039609040cc800d076601341b385210316221444a8bbf01c6335c23e8adf0ef21f0c14c8ea318c219d418b401f8cfe1a041d0811b003e051c72a80de803f02ac02689dd0332003420083b301261a8408d83a302260a4c00f807500ba00e41ed80db1222226c4b9826b04de0aec2d486730b16309206dc3db009a277433f8679095e046c2908ce1166a14b414489fd03b61412037c083009a27740cc800d0766024c1f8828701721a843408c9706ba36941af813b0286036c08a81cb04ba095c00d80a9089202ac0378241913625cc135826f150a38642f585cf125101be06d8199009a0d9c290818b110a22542b5806f01c61f0c3bc8ea308f5045602689dd03320a4c25b801f0a5a33842b38d6b113625cc28c83d101ef09ac13785a48107020c0ff8e13010607fc2568a5d01721a8433f868102360bfc07b83970732044c08a800b0076205440580490096209c401847706c604ec0a580db0906164c223824114fd120e00687db085e1f9424980f51762336c18e82e5042a0dac3a08073023e048c0718a7d00b110be2a5842e88ef09541aa815f010a111c14fc5471b090456054899705a23bca07bc0b9010607fc2568a5d0d0221b41ae8da50286093c12a80f700160a7c22340f79d9202a2041c0b90cf2046c041833f14b60e544df8c97154a04542a584b6810701342ae80b90cfe19e434080870236100423b8083002e051c64b80df06c60e6408b8b09099a1c04720836701ed020e026828701721a0433c840108ee0ac44cb867d001a046c1d184831732026c08984ff01060a2407a831d0422079c110c35508d9020e340867d1bea10bc041822103cd13fe1ae8da50105120e14386810cf20ac44cb8293090612de33c86811a5e0d72241cd99134111de026852d0a962e0c14442938f920d9c40d40b9852602e40c2c8b111720134753800d095e046c241818505c61a2434a82f3113e2ec418c8ce1115e03a42968476890722e40cc804d1d4e297413088a30ffe1ff400683a102360e5c1ca89a106a2227c05582d100f2378c0c580e308fa03a407a88af1e2a1fac100808d16fa388c5d185ad045a11642f685cd0c4d11f618e8c3905320b063c682c08317148452840b985260134753800d017204fe52e87ff027e1fac03f82011b4e265c23e89a113ea02a40c2889f0a9e050c17189a3031511f6100807f05a226e45048ba30bda120c5dd446d82be03040ad44019dc223521d1ca8306ce0ba2158c39706ba0ac4385429385da2b02144c96106ce2242143c0130016005441983670f9109f658f8bc30c1a22620edc9fd084e139a0ebca5d192e0d741af8437049e050c76e8e22830b29743ff8c9706ba36941af87eb049e09545dd814300fe02a41688e2308b202320bdc399022d04fe3658147192e29b41cb8f068173151c3488d84811b01741008038809b0cec043808d009a05ec043808d12fe0234043898111760234043804d122a251c41a800d0d4225d405c84ff027e22740c78195023a07fc14482ff075a0a6419f831d11ad04fe043808d009a1a844ba8915128e20d4200897b074613fc0c78c6d1a1609f423e85cb12550136043808d074601344c08c071b7d01360468087009a22ea05cc087011a24544a38835001a13fc0c78286809b0234043887d122a251c41a800d09fe063c17683ad0202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac006854306fa03d408f81230046039c24d8059132101363658c97028e013200fc02100ba007a0f2c4c50d2a204a0eec0471e21076e2e9882e83a327cc44a418f8d4610d20c5cd0b19da22520c2c2eb067e35d20bdc6c7195105460ee81e1065104ee0dd81a70001020e175833d065101ce22787a280bb390402e807312f10176102897303fe00344aa8e4112d601740cc889b10f6063c63f83b303d209bc542405d92d606641444021803e01c4010805c80e70e84741405d913e10040a882411199008600f80710236008402e817b0dda01cc0c2405d8042007c03886ed06ce020c2ae87130276062a010c0710d52128402e8ea706ce1b2c351802080bb01c425086a9003e0e8402e87f9110a222c0398727112606641da89c703a20db467580e91d3e1b2c29689fd09ce13ac12440738e262262030c4510b450176038801f07420174393806104ee22c401e8bff11460482030c05d00c2271c43983af031a076a030c05d06da099c1b68ced0442053c03086a300ba128435486ed023600f436582ed0d2e0a4c14d8073136a136c1b2870b03ca17cc323825e84931aa426c8249082101ce01e814f00e60a745ff8120853b219463f8f1503ee080c1e440738d461aa401e86cb09420bb434b8585053a1734039429d85da16ec18a82130246047c0118733019e3bbc183429b8d4629a2149c4691b5e18ea02ec71309d212846c188b6803f01c408d801f00ba25ac1498ea70d960bb4351887b18fe07dc1d184a5028e3a14489836307320e5c08b825f0d5217cc34b4293833222e4144c3af031e21ea02ec01f00e2017420082891199090612089c68513271c44f824186da218463f8e851b59017600f80710dda046c02e818502f73a9c1b3885d18fe0e8c0a38e8502f6244a0c2c0830ff2222c448889301ea06640e840838442053c0308185010508861b88c2a830b06645ff803d02420f341e7899111f9020e480882112b203d40c24061832a018202ec01f0d52020c753824104420a2402e88b084831aa412082218442224a120c2890d960902144c9c7116109061b687030c62190c1208277833222c2120c03d14e601cc15e88b117fe23d46754083803e020c038889904820d9c4e3896884830db4120826783322f5c63f8e851ddd09061b3803d14e6243449f8e0b12d1020e00f80710d461284354808311260884365802185da217434b8c7f03ee0e8c0a38e8506c60e5c0104221911622143fc89c719d20db46758e9f0d962e9a041c083031a06645eb81db98fe2c0c7774083829e0d9c35184a10d5229cc01e83af057a0db41b886cb05da1c0c38286970c62190c31f85510b0a0a6c22480730106048c08f8023134e23d42dc830f042611943a98e010e5a1ae406a867681071a8c35486cb09420bb434b858506da1c0c31883150b7501ce4b389091276048200fc0831172020c46a889b106601c400f80730d960bb443d8c7f0746051c0ad81d788da28fa039c96101ea20c44a18073031a21ec0c783ad19ba2b6c18e898d05760b942968b690afa1dfc27a86510431063e1b68c7f1d0a2a0a039c96101ea20c44888943076a048c08f83af12fa0af415d802306da0dc439c87530caa320c20a831b081e08445448979080a084c26a849b0e61007e039801e810701c404181d71d4e088443f418b8316063c0ca81db12bd088644f855d0dda08840c78195115e076e07a81db029e1ff40c242218aba1bb445780f514e60af415d83af007a0dc40ed8185830a119423384d683b70f341e784d483af04ec038418b829e0ed41d782bd06e220b4486893f0316257a0e8c12314e60ebc05a836f06e226720c5c0f5030b1d5c39e87d9030a1b7436d8f0b0932142426941858cda1ae42a084d2829f0dbc15d8cba82770bb4096cc7f047a28b2041c073003e3a9c096818d010504b609d83ae803f1284354801f0d46152c35486cb05da29043808697072e17bc2e1864e80e71aa400f85a10bb501c600683a1111e2554038814f119204b44a68727115a0664006833f05d61aac1ca8a5b1da60ca407489510422175c48e85d3129e01cc0918587179210642d1412d801a04b20a7c00d111e23e440c892d024204fe4a6812d8e26254a038c00d115a01c419f812c80e3003403888ac82771b2c707412d85d61aac36583950e060ca408ec26706b901c60068955111e23e440c892d119204840068953129a23244aa888f06ce046c08e894b01ea33b4096818d00e21a8403986db0cda2f94142407190de223c4aa8ced05da253447c892d00e21a9c4a885d3129e01cc2c386df0db6168c35c84510f7501c64a5807106da0e5c1cc898d13c614b44de412d801a252c07a895311f2206449686ed14e60ebc08f8123057a0aec1b6837100461d4c39e865519061fa420a831b0c76103c1088a8912a21014655412186ce066453982bd19d6271a08ec6cb001a152c52083970732278c04c83ed10dd036e02a80be80a30bec02840b98d1e1c2a043c2f716e9020e2748b8480e72554300894e80b3106c02c406f8d7e38e202ecce9121a24fc4168e0a809b0e5c12f8362803f13a463e400d8676021c00f88bb003e021c43e8087003e00344c0869d14f2021c00f800d130201bc00f8087001a260434e8a6505da0e844bf8cfb060e1d34698400d810e007c0268367113a3854043801f11ae) (ReplayFast.packedGroup 6 0x13ce514882689b31b94190c71b105d0a2e401832105150026006800885170a2c3ff432190060bcc26c83210cf20c0c3ff44e5802a002c00987f7001a02442f0882e89b3200c5b0833f0ffd13060518015003e0d746d28b6d1cce111a259c06b021612cc50a81a6897b1aac35f838b0e221c12059c0b3084512de1bf82f306b912d60d3812b142905fe0ad83bd02fe2ca2259c4f3164512b63888a1e89071a6c21e4301860206cc67a83830c2d0c061e083c705c20e0a003c0071169092e1a7844884730d0c16e871517161aac3da81a71baa393211accf50492093c0aa8290814b124c4c9401f8d361ba2003c01f000e25e42f580a5105610f425b82351502129469f4235800e25e400f88770bd610f43628235014a12dc0a885a11c91054621c8d87029600cc6ee401f814a23a44a8800d10aa001c7a38978800f007c67b815112a2007c43b800712ce0bb40f4876909ca3bec4b78925112e07ee3008e1882a3007c003896705da07ea00fc0a511d21b440a8872f05da215400689510d4631fc56e821b06ce081400f896f090625ea0fdc4f71025001e003897682030db418c4007814a23a40a8872f11a224ec4848829020225440fd8897000e048442a4007869a001a0fdc2ed1c2d040605288e9000e003426040078aba0bb405288e9105604041b38877112e28b425682ff12a219ec0fd8007001a325c0a3897b10aa0e5c73e815a82030294474815111a21cbc49d8909105212cc11c8897060232740804239989a08e44b789511c52092a259c0a511d20544468872f1276242441484b3112e313411c896f12a2148463286b70d722c641f38cce89670bb42f78a2d0c022544258c5210dbd0bf63868a36846b25e443b80a5096e17ac25686130c4a0bf411a8e48814b0d24052436b8d72146c36c42358d46343411a84d8814b17bc05289790a8202944bc8c310dce1b0c36085991c91029605283018c16254211ccb8d03f60bfa052c8770472054446880a5060214844b381b706d612cc2588d090c02225c4bb871d18e10dae28e85250672164c1b6893b121220a41b586770632162c2c480ed13560fa407184bc86d7148428e84b50b260db4484882905ca0b9c1b5877d070a25ec37b82a3043112d619c836d121220a418e831701e203b407a82e506d61f5c1c2853f146a25ea180c15111a208e419c8877014a0db418082ff03d212d42a9831d062e03a407a8b7912ba180478a82e88aa712e418080e30b260db448488290aa625ec5bb86f706ca167415186390cee320c3f0455390560e3467a855286030ce42c9836d121220ac56684bb097e25742488675092a0f9c18c831701d20c044bd86a914962c4437f85de86031bdc1b28c2e847321dc1808855035e395c1e382391622283c09745938d6a0e144bd43018b9602941dc882b060225ec2a9cdab12ed0c062a985eb0d6a1a8c4a8885506023bec6e788968aa7215468885f0860325bc3248d110b81070616483be814b154c2c9882b014a33d443b40a5877e0bfc31385930602080c0fb87db192e029404e85c30381189e2c981af10ed186635487028c2f0b341df460b971a1a8c2f8ca0b1b3a1f6a2f7c64912de0bfc4e28f288b97259c2e1c71d12ed170679482fe8b270ef42a9c2dd12ed150638d897686031a3c6e5428185020a9c12f41518602054433d8c0882a30c041bf8151067a0bac54c8541043e302433c832b1a3204142a98ea88a830c0454c837f067a0bac6b68327126a19e408285411d5116361e383c107122ca20a8c301067a1ac42c6808702a22bc4180458d86fe0c020a8c1510aa50c0647483010bd619247848951001a21542c689670b2613ec49283e11df6225c2dfc3670b5b180466445939e122544474800d10aa0d042c9858d12ce0bac72680650b7e21da180c8e91e122544006830110a9168630689768b33186c4bb459391d216644bd858d12ce23a442a8da3012213dc114458d91d216342ae80070b2516364bd88e90b1a21542ccc00d0b25163643b83410b1a0bfa2c9cf0912a1163627f81f70aa7080c3ed430186820bac18089c50a8339ac0fb87da8a530d1c17a821f1a9a393227fc347020a0bdc7748e4c89b307ec18344b785fe12dc260c34d10a912de474800d18fe25420fdc20903f61f6a256c9c514762fb43ed448392120b041b98a2911a2383444b447d97ce0fec547801088f7182c30b801088ef1b7479586da88cf0bbc0fb8d0c87470ce420283a283af0bec0a381d688af32fc2d2445599da10cc63687b888930f1c1df81b9070510be24d8499190e354476d402980520344398442b8296057c4f8807f171d10a638883851b7e1a0433c89e71b4a38bc38244278cf22baa1f7c3f507de392a20dc6c718f5103e223801b002200641e983d70981100615785f487e3149425c4359810a057c1ac814316d50fb62968ce6879b01540cb812286fb1a843a4837c8793038c5d243a381ea33746558e7709ad0e0629a8b8286fb271450287ec86cb1adc5e842c18d6a2bfc37b845507590ace29a84d6853f1aac22b429d8cf61a041c08d7885131704429427783d231fa133c6df0a461ee2124ccf5049e375a120c2eb1e39034e26984d101f62f3202ec6ab0e061a3c3b8833080b3047c091802301ce03540698676807b06642b3817317fe0cec01e87570f421f6439c875f0e86)) (q (ReplayFast.packedGroup 6 0x110422186ed0002111c34d8428888f0e8420988110dda000404885e10039104e00687f708261a8c3f5442989ee103a209c00d0fee104600588f280bb39cc02e440d99c6138a0bdc647071a1c1a003c17b000d07462d981d087ff3b64003439f9da6001a145c62f000d08ae1158006850f16cc71542858c7a001a116cb05000d08961128006844f2be4003420b9456001a0f9c40d000d0776322800683b7089c00341158d4e001a068c6ad000d028e2e7800681431abc00340998b662032047c5b30459012e2d9864c8093190c00340478b66104a022c5b30bb100f62d9841080771734003400b80161ffa00ac2cf0785004e1a783c08017026405180a1007a278c01d800b0fe613dc0ee400b8076026405180a1007a278c022828b066e0bb400588330132028c05089e30d460a2c1858d0d04361fec1438021040a13cc41b400b87421a8c145830b0146028400a800b00261b146df870f073e13043e840458132028c050803d0a5e278a01ec03b0516012c02384af007a207c022800d0fe613c426f852d0a9620dc1b98aff09ca20ca022c03d103e00ec04c80150016011c00988070fa206dc04786ed01a21a7408a8045106614b42b68b3b0091034622e8806811f06dc40f804b002a002c02380130f96152c3548717022a26b427386950d1a07cc417404986920f02022c04b008e164a01ec0150026002c02487ed001a1fcc01d8045008e1f440d8803c809300ec0058013002a1f440ed81b70a7e0a2c00a8db5170614b426684af00760a14417403d869a04ba01dc0150026002c01e87d103b600540058013108a01243fb820b1066148401e828b0616202c40a803b0fda2614000808f06de0dc406883ff18ca31b436f86b708a6333c4e583a91eb10ffe00a80130016082c3f6803d08521ffa068c0150016004c42280490fee14840258047166a12e458c881f09220e9c3548bab09cd023e145830b130a00540058013108a1fb4105883300921fdc290803d02361ffc1ff8319088e023c01780d0888f00540058013108a082c41987ff00921fdc3f68521007a10a458c40d190662e1c25f828707d211ac413408f8ffe20cc290808f08522e1a047c7ff1066046c40a80d101ca1d8404784299df60a1a1ffc28b101600ec33a82e505ce12ec25c802f1e25082e01e8f470ffd076e0d78045008e1ffc1a5812e809301243ff41c78b9a111a024cbb9007b01242a0803c80931ffc0248c7f014202640e386a30852207c01e84eb002a002c00987d102c22bcc22d8e3104160222024c1db15e21a8c214881f007a13ac25080a10096012402381e90aa6139c2ab882f15e60f6c1ff882b0c86171c2e28a31104d0ffe0f489e507fd154e0f480130d061ab4003820505d2209c54285f70c021ba441941db8872076a1ffc205104d076e00586a30852207c01e84eb15e6076c1ff44a78d52129a2a0ca330a0914be26c88068a3b0d2478c4429807a133451985028643065c79140b7950a00c42d1403d802a002c00988450a8236d401e80b70d961f2a05bc04b0d1a011c34184e3103e0a2c05180a1013214d45c18ba113c500f601e881f0ffe002c0098015108a15046da83210096011c26f852d0ace1f440cc8807031a02dc35484e30d2a19fc6d840b794ce056a01ec321051600542a08db50672002c00988451016205401d80f5085206644c789a9023e048c2b3856b004614bc05b803d063a30e41d982990ea500f6145836f007910a640387ff0132028c050842913c61366351845d85da36c2223c405000d10a600a85411b6a0c840058013108a0054005801305160ce45c185350f962b343ff800d100e14bc07080e3085220cc223845d17521a2433c8db088bb0a2c4058815007619bc17289f70db21cc439d8f0b0f2e0da2223c00d100e0a2c00a800b00262e0c29a87cb0e2a20ba214c71118610c8614580150a8236d419c800b0026211426c881f0aa6166422e842906421a1c2628446885300540058013108a207c22e828b01ea202c01d8adb194a3cfc17282e70ac21f2c09180230e6a1d8407380150016004c422800d0a421f4440384291065117600a800b00262e843fb85210d8a20ca190c0150016004c42285411b6a0a2c26c881f0b320c8450084478fee00342908b83100e1ffc419853518621c443e54321802a002c00988450b320264190859d0a3a0584374845d088e184c044459d802a002c0098845051615046da84d9103e03d4050855506420db42cc80a3013220cc290859d0fa2278c3f684c306e61f2c382870b0e4e18fc0b0845b088d0c8614580150a8236d426c80a10016004c422881f0b3203d404c81c7014215541b6881f002a002c00988450b3a20cc1908dbe8b3b028c0508099002a002c009852113c6131424884d30a6a1f2c2d0882e8b33028c05080990b3a16644f145a18e2a1c122cec5210ffe1a7441944d98096011c26c85938cf219fc27144d9802a002c00988450b3a1fdc0068521100e20cc2c98e370d0613622cec04b008e137c29689c9195e1aa41ed883714ce167457f86f9106620bc335843d0bee18542d188268b3b0db44e6455385160ce405180a1013203d42a9811f13c615842698491098a166635187fe8b27028402580470d0e1a347238af48aa72e0c07a8ab88a831ffc0eec34d03b914fe38e882e8a3b005400580130fa1) (ReplayFast.packedGroup 6 0x26aa3e7c4651dd91f1e23287c68f8b119466247c388ca2d123e0c4651c011efe232899c8f77119470447b988ca3a1a3dac4651d2d1e862328cac87a311941e8479f88ca205a0cec46503391e6e2328d8e8f2711946a8478d88ca32d23c5c465199d1e262328c868ee3119460a476f88ca2f723afc46518251d5e23289ca8ea711943dd472b88ca1caa39bc4650e6d04c623281308ea311943df473d88ca1cf23a7c4650ead1d362328752812f119404b474988ca1d423a1c4650f711ce623287388e77119456f473588ca26da399c4810b051cbe0df85408cab1a0c347865480032ed400c801b00220002189c673062616f2393c83b001a220a392c54b09e21372094c12906091c8e24684f2888f07cc223471f8afa032c2bc43358a961c02090c335024101060208d5a824f0d3c0934221866a0882034c09b00d1067e1a7819e85b706e416d400b8686002a0bdc71502f504ee04e813a8e3b13e471e455d8aba1c7a38cc55d0e4513f62ae84fc8a0b157428241c58aba0712281c55d0a051c5e2ae87248b031574393448f8aba123a0e1c55d0385155e2ae85568aab15742aa45598aba1562028c58100a115ee2bd80508aff15fc028457d8afa01422bcc57900a1160e2c18050837706ec02841bf837e01420d2c1a500a106a60d48050835706ac02845458a8a01420dec1bd00a115be2b7805089d313a402845778aee0142278c4f100a113be277805089f713ec02845758aea0142246c48d00a115c62b88050891312240284487890e01422a6c54d00a115ce2b980508a9f153c02845498a9201422a3c54700a1152e2a5805089031204028447f88fe0142389c71300a106c60d88050836b06d402847118e3a014227bc4f700a11bf638c80508d231c5c02841b7836e014227ac4f500a111a638d82dd0495119649f803b08ca161c49b85d3127d119623284690b71099e685826681b711e406d45cf8de6159a168cb0d0a36148c64d8e0084931a8c60642358e2a173a0f8c2d1058602a2093c1a70446049c50a405190e601444b481f114ba239416782350492388c5818844849307c430f860f1dfe393a11ac1f1046a092430f860f1cb911b6236846b02b50146028885103e23bec458464d868e11c22f6c0a90be22822238c10514b50a1e17b847080a30e840f8811b10e60a1c1008050850f0e8408d887303e225a41698cf9050e01460f88a5d00a22112143c1f100fe388c14685ed1b0e393a120c6d11e1200820f8c241116207c4368828711ca1bf4428833b11260d9c3268965145225b401082eb067e0a7a120c28711ca224c0f8836712d209044b68a29161d1a161758e0284831a1445886fd10a20a1c472800d129a1a8c0f886d10676224c120802112ca0bac19f86011a6e2a12120c8b10dfa214414388e5001a2534351833b03e21b4412080208d0b1bf4428828711ca0cec44981f106ce1b4448081db119a00844b68373058119160508d6c850f39a445881f111261a4435089650c021a144a68969050e1912348c8b106922bc434883028d0b22c41a486848e1f1374383803d00911bf644981f10c9a259430086fc833f06e40cf46fd91620d344b482ff0cbb07a432e45cf8b9e0efc0dc84f289670bb44094345868a12ca364c25b01511abe69280a88d5b045402487028d4f012438041f18d4e22c41a681f08d4f214445886ad067e2334357895912d21a9c47286c90da703d419d837319ba322c18e85b70075082e275820a8d5f1abc43946c992d225ac458869d1cbe25b2357c8b10d4e2394428800d129a1284356833f119a25a419d896b0d3a2ba472f84c90ba625b41ed8e3112ca0dcc0b0818d075e0ecc357868f19711abe4b588b111ca2144006894d0d3a343410d81e9112609bc2d546ad8d4e2394428800d129a1a1445846a791620d240f8c1f112d51a461788eee8d0b2e34658465d950a00ea32ac54109c919460d381368c9f1aac6a2464d8ba625a2324c38306bd19162eb89208c7b0d3c16e863d077e0e1c0d3438b8a820f1211cc38b0471190e2fb8e9c8c7b0d141e083c705c215021dbc34f076e1174317c109064d18a61de835f02861172145c3470515189e7498617821202a2309c05515c90b6e16d87088c17005c1298a5d1e71163613086288017002c2c644b3801612ca25ac00b096905fe005817e8603002c180424b8016092a11cc00b047108d600582348277002c09d435980160d620ebc00b03ad10ae005842a8493002c12443ef80160fba2f8c00b1cf917be00589ea8893002c22445d180161742034c00b00d117ae00589ba87e7002c1f945e1801628820d3c00b034d177e0058e348bb3002c5b5409f8016027a2e7c00b1b5517360058d288b97002c54845c7801635722e2c00b1a7d170e0058d628b83002c6b245b3801633d22d0c00b19090b2e00582ca8b3b002c5f5459980162f8a2c9c00b12050b1600582c487a7002c1e943d980160f62220c00b0881110e005844287af002c1eb4437801610da2b6c00b121d154e0058b908a83002c59540c98016032229fc00b164914be00589a089e7002c52544e58016291a163c00b058d13060058a868977002c549446b801628fa22fc00b13e90e0e00583828153002c054445d80162ca222dc3f908bd059e29c81670acd111e27584dc88531a6c20840018016104c40883a1086e))) (q (q (ReplayFast.packedGroup 6 0xe0442680f51e1e00ea1c0cb830a4221621bec349014b02c40bb841508d20dcc29a84cd0dda1c64052834d1082140c07a8381085e134c351849109890296058837305da11a447687a306fa23844738521014911d6058837308d20db429a8c731a8e1acc33688ed10f60bb41af8143098206745c08858833b0d2c48d41778dda11a42ae80b106e623ac1b6817680b322dc23488b911461ff44ea88a70c721ad463980b106f60de40ce85210a46146c42f837306da14d437684750ad211e43af87570eba178c304883d01ea0162304c8a1035e182223ac4691172228c3fe89d5114e1ad463980b1033a148c28d885f06e622841b686ed031a11d40cb8609107911d63fe88a306f20dec3ab863300750676058837906f60dcc29a8b770ace1d242b285dd033a11d407a8ddf0ead18e6058837311420db41998339107a0b741de81af10bd0b2616481a68c1327b404f83bd05ba1572234c0b106e6182473080b106da182431c87a708d221e41a781af077a36f422e4749905e159a390c52b0acd18e629a80f5067202c4188831b0c12134c3368c7306f20dec7618321012e1f9c3c186710432073431c85dd0b4a172401d89708c1302c429a8609067203d418884d309ae0c6c33685b718e50c4633a831109a51bee37d831a89a314d433885b509a11bee70f8e708b6b19ac2da8c728c1302c41b986088d9f171418346098d9e3c6407cc349069a2102058c6fb016203e429a86ed0f622a7c7718de4816318240588339066e1b3e367883c81f302c407c87a08d9f1d2445040f98df602c419c83330a6a028c3db866b0d6a1af43048859122220c449486cf0e4205741f08a631566169c2d180f9005a2082304c60901611ede37d8d1f01611b3e35a89c50d9d1bee29a86fb0f6e2bfc4e747b78df614d4456869b15fe22e237dc6fb01621e8619b88a1067220f454f88b90e9311a445b473f80d613e409c46fb8df602c419c873f01620ccc5c6473f909a2a7c7aa46fb81620ccc54f8f190d9f2a0c54b40d38c2a1ba2058cf3f0a6a13347908ecf131a298437d8a3501f619b435e86bb062e134415185b71d6a15940588749012e034c3d0873f0f061144212805700060862058c53514c21af479084cd1d9e1bec35d898d01f628d418b82a30cda13442db8eb50aca1b3c677842508a21eda057c0af016215a2417c0bb0ac91b3e29a8a610df619b435d84d108121ebc36743c58e2206f41e2482b8a6a3a7a322c34305ba191438883be902f1ad41d08a190a4218044fc8cd08c8b1c4440b45ad8686076c32242d585aa01dc14a45a981c622ea265c487036213ec2c144bf86fe2a64497893487e31a8c342438b8e220e2a0fdc5d30e2d038e071895703f61a8c1768abe83f7038c4ab8b8d0995038e5628aa903f621f42d6885b001a23bc1a4883510561a744c08773097e038c07082ff1bf207a444e86010b5219c41f883d0897f12fc4ff8521036e25fc3888c6283f716b442d800d11de0d24415869d13020bfc6fc81e903f62272415c349109520a6202858707c21ec458a8d550b72290c0b882a314f60a4a413c20d08ad16b62d68aa69043180c2fd88208b5b16b46a089808b5b327c4ab8aab12ea0f8441388ef1d823bec2d6889c904f327c4ab8aab12ea0f8477d889d0c0237c42d5482385460a4a410c1eb0fb120560988eea901713dc2624807957600ea397c1b501511c9621789528b3b148c28d87b888930e0c1ae442f8ba6254c11a803a87c70bac51c423592a60f8c405888f129e10bc4e78601150a07a411a8af111c110be11a88e106923bf211ac11d1192253c4a9880b066e08d4426842f100d08d64a7811d11920cdc20a803d046a252c405888f0b0e206447c811b0122255c3548f350cfe273c1b38601029e1b6c2d186b907be1ee4392442f911e1b44695802112ad047619f82eb129e202c447842f11c211241b386011a561b6c4ab86b3072a193c08e829e8893201c4a9442f8b8221ba11ac235085e0bac4a7833f12ae3554108829e885f253c4a9880b111e10bc4708d2b100d10be11a833d1e0a254c2ce872f102908d64a988c9046a255c21788e106920b744108449109920862028415067203d466e8cab0de63c3a217c6d3012108d64a788c91016223c40c842f04260e8c426823511c220747aa481f83da0f942d3481d880a161c1b386010b461b6c685866d0d721e4c07c84d4846b0d344a982dd046910be6aa894e8503161c2178ccb128905de1a482ed077e0f0422e886702ee19ec366835b152e282c14046198c32155240bc541037e002a40ac33d077e0f040d5845c90270e3c22e480d858e19a2405c0c710dd20260d581bf0151201e4aa8807186222b2403c9550d862b4a2e5c6c51841163e30d8f3688cb02842324051891a01421c5c48d0aea0e2a22cc48d0cd10326354854b0e09031e52e82ed08da163c60187f704123a444a0807f0cf6050c40380c9052a0a3422c824f168e031c05440c9819235e42e5480791ee23fc5ae80c905191b3e3f1863888db1b3c0a5846c8d4f045435348039bba2ce40af48018d8a2f9c6a48018888f034425084468fff0fac3d487428ff70ccc3f9cf45113d1fbe4f281148fd31cc439c4465820a3222133c46504cd0b4623282d088ef119423b442f88ca10ba22ac46508a91f6e2328bda8243119409047d988ca) (ReplayFast.packedGroup 6 0x22dc01d85d7114e101457d812e817302e477a811b015a024445d86ab0072393429f868f0e061c142a780a90c8e22da05ccef5023602b404888bb00721c4c45b40ad807213dc1a380ad00ca02e40548109035204ca05cc03909ee067a056c03909ee0d1c09c81b110bd022e0988ce480733bd400b808b117614d401c80e9068e134c33686f905e60db41458f0513ad022e4ea80170dda22cc01c810901d21ff41a388a7116e00ec1658d55080a084465584d70c6214b429b808b015601941db82450bba22aa045c6ab0a7e02e47264039868e022c50e83270446217c01c85f1068e005c26680ac80730d1c42f80391d2602a43f584a5021902b6099812f00d613f2045c391068e0e4c01c80a8809722b400488ba802f005c358834702162abc1c98d610152019452d810280733ba442f401783720d1c00b82f5043e0a7a00bc017007217bc1a382ff115d011e24680cc807319340dc401783721aac1a3895f002e224401c80470462080414387e4808f06e401c81b9068e053404587e510e2062403f808d03c100e60fa8046802f257c2eb891f0076005c4ad8039129635dc0f480ac80730d1c0dc86ab00720a1c09a804b0fc904d61a381b905ea0a7a025c04b115d00e6111821f046e08c40a687e510e200e403a81e0815b2aec30081350d0a22ba00bc1b90d560d1c0c2801705ea087c0fc808b015a257a0c2c185029a1f920c2c185115d07861a38626837322bc00588e312c60bac77d8e95142622444ad8d2b12c1067e1a38d271ac1022e02f806501161f920a6c2f7033e04141a38a57029a02a406f83930d0e0caa0cfc065020a0d1c3268103827604ba022c045068e067c08184711255040e17b810513c20d1c3768103027605360a68a570151067e00588dd0236067c49589c10121067e27f8868830b1a840c241898586352a045c2f51c99012e3518184808b0114453404785ea14a416f8e4c808b277c754400b8312002c08582328017012c164823f020a0d1c0058139035e011410387d0808b0b241a38139035e022c16d823f01d216b400581e9008a175c11c830910e10116164819f0caa0d1c09c81af001608fc082804b0bde0b6c2d68047047606e4022842d091e10e40a982f30c91012e16d82c90b5a011c11d83470372117404584af0016003c0ef81e103f20c8c2eb8609033e0e1c69c82b7009610ec201848f08590c8e00581f903be0b2411d8347037211742d680450646196409c81a707720ada191c00b03f216b431e804486130c247828cb68613237c49542db85920d1c0de8138859312d411d8347037211745bd423b8462002a0dcc3890c5d022e2d6800b068e08c404583450bae011c11d82c909f2341c0dc842d05b6067c2a0848f086e109c55242db8b5a0d1402384f9085a0d1c683848908fe15042138aa50652110c2208681081d08fe1a3823e83730d1c683800b0bde16840ef82db037219542a0835c85b70d1c39f42c993b6022a11dc71d12a5022e0058231047616b41a382c906460c9404582070066011411982390216255c4a58f05037a0f1409c854107161c22045c00b046208ec2d683470fee07840fa81f9061201144a5823912ae3c140de83c50e2215042e0848d01160b6a192c5ad068e0bdc0828ac314e2252c4ab8f050c8a254a191c3230c2e0c9431c87cb0472007231cc5ad001607e40fb8045047222ea192c3230b5a00f468282c900160c9477c88ae864b0d1c1928f010b59185e2d6803d1a0a0b2400583470406081c0228239064a22bc78288ba876f31544118caa864b06f427b813885930b2448e4323820a08ca164c00b04760d1c16486790d0e08cc2628325096a0ef2164c00b04620d1c6b6423f942a1942119c347142a069c0974189847e002a045c189011504de33585ba824f01ac27d8136801708cc00582c9024d08ce1db822304660d1c084845d034e0c8c1de423384660edc11181a7068e39ba304c1a7068e067c30b8132876f0d1c1db8127048a01942a083bc846708cc25a8347077a15040328b26846708cc1db45e3837606a405445b7894a0f5a2dac27d0dcd15f6064871f0a5d156e33c84d18a5e1c12267c6cb192e14bc1cb8399035a2cfa248c4a507ea0f5a217c69b0d3202421bec57f0afa121c2804321891a0e0a188c4f5090e160a0c4c439090215fc0c4855a861b1c446dd42b39b7e1bf443c419d87c2398c17f40ff85da046c5168c4d012102c60cf8382814b0d3c6d04059816214d4052830d0a6a02945c180b100b20dcc234836d1966298c07f80e911da21ec42c8de91506395a052c05908d202c41b9836d0dda1244052819d01f20ce407a80ff0565067621782ed0f46376c47087250cf606742ae835f0286130207cc7a31099029629a80b106e611a402c80a509220ccc6a3832101f109e663f884c81ff14d46a380b10622133476786b500b202941bc837306fa1d24057882b0a46146c07f84cf0cee16d42f184090f5e1d0a07fc31b0b6e10243d687b30f2a04c43c285e70bba1b6c1b480ff04f10c8629a80f506420df426b449191da11d626c895486fb14d4188837906f62f3426885b70df50c361868a6282ef105c2b240a588d202941be817710f60bb45648875102e10be43786a307032e343c08a9682ef0df43d1837d014a02c40bb84750de21054234836d0a6a368416e81af19a2)) (q (ReplayFast.packedGroup 6 0x10c1e5872d0c661cf439c87dd0efe150c2b3856507560ea40bac417038a320c61c80d902e902be021877d0fae0a042a1874d015e0af40cd828b88f233bc05f4281832609140e284170ad209f60b983af0666099e19d80f90475091619b8c9c846304c439b82310fc21f5415e863b0a563a843ab418b84c2166c3008d2b06ce0dac0c588148083015c1ef83cb0b0e010c2028d550b722c0415180410c021ee41b38a8504ce07ac3bf81c48083161c021805707960f841ef84050b722c046aa82a3050217ec54281eb07ca091413f80410a6e09f43de872d0a56126c6ac817505ce025a13ec2a30efa1d3410b8d5903360cdc29583b30fa60c3c13e8730808310144a284d709361cb40208337131e0c54796874c850304c439b87510fc21f543cf863b0a56173c6a7427f84de09ac54242459aaa161c20285b905462c0402b83e507be0f841e58043048a0af413f81cd150a17ec39b875119961f543cf872084ff10142dc82a31602010c04b8337131e1eec3a6872d190609f624d8174812f10142dc82a30086071402087830936025c13dc4d502e22512122cd550b0e10142dc82a31602015c1f283df07c20f2c02182310bf6179c542827b03d60914020849b02ea035c26a4245866e263c539819b0f1908c609887370ea21f843ea879f0c7614ac1d8822b9ab21f1202bc5870086169c2d181e903da07ac13682730c0217ec301822b0462066402b81310e5a127411f8239080a2c0211fc519097108e61228239107e08fc19b8a8c84733d5c11c8c7f117108e67408eb680af06640cd819300861d043a68e8d00ae1014212856304660eb41998337047208ec122c017109a0fc441e423f90ae2164426885b0e1a38b211dc7f311a908e625c8497092a1f6207cc333002e03e441e4233854a0a82118c5870b4e168c300827304da0ed453981ed03d60cec1188405046e07a41194237883a005c46a423386760ccc3fd827f002e20f2118c1c51d1a1d143c1422b8b0e0f2c2d388a303d2180448885f71981074630c870683730694397419f8d36067a0c8c6c5003e2f9c6a4869b08fa06446ee83f70b5e052468682ef08210136264804d0985064623e8be70d362a3c264880100360f5a09ac4c9120e12942e28d0c809b1284281400790fe06e44478007009a226a003c007110604d438d889881e306441bd80f0826b1b9c09a8c30837321fc00384d91105046625284a10231060e3518ca682d714540c1855482a3111413e40378b061bfc2bd400782d6226c026888f006e22040038373113a0cdc010883b113205440e8400782d6226c026888f10ba001c43f41758bca319a0b5c16b001a12bc44c8b49112a024444e870d14222224681880682d7223c6f0889910fe00dc440870d03722272078c0f102d614e40ba402787d600bc0138124844f0d3439f421f801a0242109c6fd149d081e19c8059178a0de429886f70e860a8c31b87af1bee0c5c20582e50e621e4c029842083fb0d9436c85ff0ea107e625084e9098907d63bf873883730dcc0dc41e589922a04563830682a322640fa8891006e22040f2869b02a2227423484f70dfa323c2da41e590fe1a8c0fc8895113607d44488037110222143fc81e50076161c6aa8405069a085410985b90bc213241ed85a70b4610845218a7b0bfe009414041e58d4607920fcc87f069a31aa0f2c4f703c907d627684a1098a1a8c43f404d90fe07d4393834d11060034257885d18d60bfc04882e903ee080c44e82f1009a051c21d8ddc83eb2d2444a83491132217417f81e906021c442908ea303a107861b68aff0a5a0c842bf417f85ce316a01bc037068605fa0d5c711078206ac1df417f806e0dfc42e81e10d1e1a0c1948037065605fc01b82230b6621720f0c1e110b906ae0d584c083c300dc17984b703c218a425b82f3077616cc15684be83c30efc1e082a70b6505ee38a817b101215fa0efc7150d8e34020edc4e9195d07162dc81c50b7907462eb8888838b0a8c10b41b990ba001e0038c7e806f21fc01b8f09111d06a60ed8464833f1a3436086c307de13220c4c4f51b06061624884c282a3397c44c414d8e26032209dc4f9045100de508887f11121c9c1758883006e00342578769012100de39380170ff200dc4148f50806f1c9c17587691129001e351800703fa083c3e484a5028e200a003c6a3000e128426480371006051c1744007827622240dc87a306660bb435188910352053444e8f091102001c2028cdd069a20ea003c6cb022a001c113804d0bde13220a6c895112207a426483db006e38c40c289e50b4e200c0b084f70ce6050c68c81b5107602a45d8822b110104ee0f486a3027605341f98427112a0f6c0e887ef01a2054444e414d840a04ec0c4889d022a1a0c0f48895150a17dc00f889b029a3a14174418989d605460c4889082771a8c0dc84f509d622440cf84eb09ea0544176813b113906e635184c5035312942e241898d46062427a819f80b229e444041898d46131425282e8830b3cf4530414d8f460ccc1c28883069a090441d413b82761b2c1af835d0286077c2aa8d2e82773c243d18399069a045c69e82e8826b1b04623410d81b203d43c84069891601a2085c935139904262a4857e820704ec0e240b986820bac77840ad8d461a840484039807202e40dd8065015a005c4568493068e) (ReplayFast.packedGroup 6 0x124c33d8679066e228c3fe86a70e0a0db41d683af0bae1f044538169128904fe45080e506ce069c459869f115a012c006854b0e2620f4278813e834f039433d836704c21b442cd81a714521a9445d84e90e2615f2072c367066e228c3fe81d5115a1a7c4598601029e0dac07286de834f0cdc36881a683ab0d9c25886050bfa334c3dd40a786ce334c0a787b90a46029a0e0c8b70cf619e4296854b0e2622bc35687030c62175c4538ca30ce225120d3c8a30ffa22e40038ea71a5618040a786df11761b6c2a586b901cb148c3dc402f959a2cd401780e4832736cc3a4874c831f166400340e181c214941e8418b915a003441e417785ae001a0bac53f0e0905363068ebe827f19ec33c8705072e14bc2f18050826b0e5c1ae40f385521c0a071c7491b66118a06bc34f01ae069c1c681c081b322f4471805911dd035e1e08813078d02be02a84230176048a04bc587103e161c2d384051486355420285870b720a8c0f5802b080a161c02185b90b46107c53d86030f1209ec3e74071880a251426b849901e61d5a02ec58700e2207c6aa83b5057a01740f5826d1686025a02ec3b505720ebc06c8071015e035c6aa82110b0e10142dc802b07422a143ad89e50bee0f6c071805d0e261bf44c088d5089e04fa071c071015e035c06c86a311a60cfc21a405d86da18c42028669090204d446a844f00ba038c09fc6f31e0504d65f886c10d86000437540d980e202bc06b84050b0e16e4318881f1aaa00ac45180d9113e22dc01c883d06760ed415c82bd012e07ac542875b0bee22e434d86fd0dc219a42408c1681b300ac19b83af01b222dc3898071015e035c20285870b7218c440f8d55005604d445c869b0d7e28dc2fb8a850b462d0c0f583db027e0cdc1d183af107a0db427b84270e0504fe20285b90c62084444f809700ba02ac29f4135880a161c2dc86310086180454e81eb0c9e207444f40d7805604d44ab813f0b36035a09ac02b0b3628a44a989550dfa035e11a88ac815f161c02184af001220a2038c02b00e212bc0068009145e2aec1da8a730bee180411b86c5180e1b8434e80958082227a038c02b082a02bc1d7809500e2257c4a580d712c628a44b0811d8dfa378206bc36d0056098438986cb01ae1aac527802112c1035e38985870e0a1c0c2a386310c7e39442dd821101ae186c5f840d784c2258401088af05d60cba038c36d0056105401e826101ae1aa42a580f912a601c438986bf019103e6274899a81af03642d4802b0b3628a406b89531192255437e811d1159035e25084e91e2e131435188b8812b00f404a80d706da03e409a894b09ee12cc457413589e21aa42a5899b09ba254c346814c81f3036446b8a2901f103661b985a881af0db441f884d109e035c42b83730942216c354854b0e261c3a057c337067602bc04ac095002e035e42684e9109d02be41f88cb1192227c25086a31015025600b884d109e0a6c41e40578bf6180c0984041807220f2015c05707b60f84020802b0576161c11980af033202541f283cb008603640c78135002e03e410a831d062e035c6418f24826b2164426883d0d3604d207cc83f0c4608ea06cc05707b60f84020802b0576161c11980af033218041b38a9d197607a407c8337119231fc44f40af87660ec41b3818e8057010402b83df07c20f2c1ed8587008600ac2dc85bb082e1064057877d046215ac0ba80d90a56063c3ea87370bf62a140f5821702ee09fc138827d017e099c3a64177846229cc64e82bd0e9903663008367153a1ee40f58216815f015c2c3802b0b72106420b85bb00820f941ef83e107960f6c021817703161e0c3bf8785015e19dc0ea872d01ae03643a881750326066c39c417582ea15aa06cc5870bf617a4542826904c607a46768239031e381a057c58703b2127c09880d90bf617a4542826904c607a46768239015e381a0c5c5870086015c1e583e107be010401585b9082e05dc2dd83e5031619dc0ec81310eaa17ec2f48005150a09a4131821703d233b411c819914e505de3de817702621adc35d852b0ad615940c9879f1bd50766287850b0ac9062e0ea8c83042d05de288850d0ac900ae02b83cb07be062c02083e507c20f6c2c38043005610c40c7822b0326066c0cc823105261e343c385310d7a1be41d383a902ee07a411c41778b0e093413a81d903a619dc5e4850b02ed08ae02b822b076609fc1d7418f86660cdc19d823b002e21340c7883c84fb02bc1d9422b845610c42c3804304fa1dfc14082930de61bc41b985670ad2142c20b8677179207540e242818b0e14cc13385670ad2143428584170cee07545e4427d8fc61dbc31d422b9ab211e40bac5090ad100ae02b83cb07be062c02083e10b0e010c015827f015e05d409887370fc208c43ea863b076614ac115417580ae0f8402083cb07be062c01580af04fe0f942c380430bf618cc54281eb04e205d43be87d704620ecc133874d0a860a2a133c17306e215a420b81c48463064c0cd874c82eb18cc1e580430f7a1cb42958d5904620e9c0c9879f0e721f743bf854302ea1592118c567076605cc39e8dea815f0ccc19b82668057015c1e583df03160f842c38043046217ec2c3804300ae0f2c1f083df031608c42f3863300820f9454281eb015e1d2c3de852b1ab200ac1408193048a09f42b342819ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x176400342a194ba001a14dc939000d0a566f3800685272dbc003429196fa001a147c26114bd0a361308c94851731d4003428991b6001a141c2c5000d0a066bf800684fb0984584427b96be001a03cc079000d01de03b800684a3094400342758506001a12ac255000d099e130862a80ff01fc003425384a6001a131c2cf000d0226130808884bf098412f42598522001a042c085000d093e147800684830a54003421d8c1e001a106c61f000d082630e80068403080400342058412001a0ffc2d3000d07560ff8006832308342908b4b14e90626354833481d71b141ae401d803a21e2053c33703a9027e5228006803b007442b809f11d600340c8409f81d6062445b82050d3a029c2ae809e814f22dc0c481b7014e0bfa0ebcdf9000d03ae45b801d10ae075c4a9800d11d603ac0c482050d0219ec1c286288323064445b41d783120872075c8b701d625f40c681d711d616cc0db819119be14b410286810cf219ec1584205831209620c8c1890321075e0c4801d10ae00340c8c7a312a503ae07586ed031223ac56585b3071a171a0c4c189069222da0c4c333003a215c486882d11d6003445b8953067e1a8c4698189032225f409081c0832323ac075c01d10ae00344a988b70d8a31fc07581d71605062645b801d10ae00344a98467040a25f40c484670d460bb421f8c7f087a064410185b703c9081600e8857116e00344a986a3087e31fc0038241040a0d9c4bf8b130391007600e834d116d007645b801d11d606bc72b80a7960603aa00ec90d105a22dc77d800704c6007412788d3066e029a127c263116e3bec0038367049e0814075897109fe28a44bf424f85fe22da00ec2630da222dc00e84f712a6093c0a088d312fe13fc513426384c622da127c337003a13dc4a984f112be124c45b8efb000e046c486882d0da20d9c0a0897f029e31b42198ced0266134c0748ee90a5e37a451341338f8605cc045401d803a25c46b988b6803b00740d88133116e0bfc0ad80dd01d5007600e8953043b22dc10e82fe803b093c09c805f00d6249c1f088b71df6001c00e85210c02331a00ec8b712fa1a7450589c50039093e257859b121a20b40d785f111d6087c45b897f1df6001c12788d3066e0754131c97d0d3a09664e28a26849f0bac69c421d971a03aa0f3c597043a09640f3424d849e001a124c28d000d090e24a8f3b0ed61d4211dc8630996237211cc7251159054e2c98152846f2ebc42b871b1e9908d6056884080fb215c03e88410e36170441c407d815a216c42b870d0bae01f442342338a820efa0efc1df10ad08ae34d8a8a83bf1bf437741c38c1a18fc51b867d0cf217d46298703055e153c05482cb08b1032633c8e5e80fb11bc115807d10b2032401d81df108200ac003861d0d7e1aac381863115aa101442781c30bbd08ae03e8859019200ec0ef88410056001c30e86bf0a7e070e16c8839003e01e414a884d03d235da03ec395007608ac2fb8601000e0324355803b0b0e1b2c1798d450e0a18c4323863f0b762b54108840506520cc442781111a3615441638e7f090a01f41a18243047a03342f581c284571aac2c38abb0b4621341ed86cb05e6351438286310b762b5410884050662213c26d84c2842f3c2441e40c98d5600ec1ca86cb0e060324318884f0427101456a41df8d7e00ec25e81df095a18c47a68e7f0aa2213c037840515aa214a0eccb3d000d062e1f38b17161502b60568859095607640c58de083b302b442c86c5003e12aa0c5c6ed0742062c32f87168337183430d8000815b12ac05683670197001c41c883d14ba09241768ad1102102b605686b5031612ac3f8884319a61b740e488390bee0764003819b10ae084c1d7836d06e620fc52e82f31b4a1d946018085086e0d640b0845b0196117a109c3a90ac21be20cdc523075a0ed40cd85610f8a17746a341d9842e1ad416884770f3e0ed2056c337107a20fc05681d91c1a084c003418b8316001c2558839107a2974056824905da2b4420842178d6a34cc1ba82c08317062c42c8367042728a4144418b84262ebc0c5861b10ad062e0c586e68427215c10984aa83b30d9c0e0c43f000d069e3628eb901a61c5a0c5c6fd10ad05a619d883d066e059601c889e827f1a6c17e40e59bb2001a05dc00d10a502ce427800d129500de0f4827880430c2c13086d111461ff4450833706ce00dc05388b701660ebc07280bb00421b4c45d40e582d205944c640bb86ce1ed2059c7fd1146228419b8037014e275445388b706ce33b40a7836d06e60dc445d86cb0e261ab4202813f0dba1b6c61386050eae039405d80b2827f1014335866d06c22b62072c367075e0ed41b887c0809713ec27a818a806f228419b88a30ffa22bc0a7803701ca16741b384ef0096072445d854b116e03ee24380fa809713bc1b38601116622dc4c584870096152c07dc7130af103961b386df0c02274a01bc8a71dee22841b38ced115e00dc19b88a30ffa180436d866b0d72168c1ed83df07c21eec0ed88ac806f22dc45080e50cf619e41b3813f115e03ec34f88b30c0228a436d88bb0cde1c4c01b81c10e0900de19b836d0a5e0ebc56d848d031a20f427b803681f722bc0728367066e228c3fe88ad009631b421981a70a5a0704531836d01f61f041d641a7915a039445b836700961c4c2198c6d115e) (ReplayFast.packedGroup 6 0x22b2009c2ed01b2007c450812f002508ee17c815704fa036400f82ed1142366c097856d05562d020d8c2f90d1e1a240d8870b04fa192c31f88eb1b3615b200fc15705da0bcc1d0801f02810686483803502c1017e17982ed00be0e840ab814100be007e06c868f0d02046c77f8ea500220074306801f0dc61c3423085a880bf036417d82f300be082a097c1a10705017e1a7805f025d082e17688a0827308ec475412f827204bc26d8ccc836314bc0d0c3531a85055e03f80d902ae0d5c5d681f10402092206cc5f104da03640d782f305da050206cc1af05da2284340868f01b233ec00e40d983561a0434780d90dd20a6c0d681a10362082c133429b8d1e1a0415482c10021082e34786890e1a17420d8c0d90362068434a8681023616a404884c509da156474c801107f2241a06cc0d900760ac406c85f104b61a3c349820b0bea172414d42b18be2096c3478693041617d4112c60d003903662f881ad0d1203642d4852f0836089414fc70d003908962f8825b035a03642d4852f03621a24105841b0d1e1a4c2fa81af05da0bcc112429b8b1a09b603f824784020b22112c581043a050644f8021117103662f8825b0d1e1a4c10585f50bee11140d881af02360364112814108f602441234141844a17dc123814112a5091e47688e10d6a2862112c6110c1a024447540d9888a06840d886ed0aae17c412d868f0d26082c2fa81af05da0bcc34a86890d023a3c01e8e1d01b23784306871681b31bb42fb8225043a0364130889f00b207244b0422591a601644af420b8be2190400e41c58bae00720dfc03b003906ae2e9801c82e306c4004413f836e0022049c69d05b50026004886f10be1a8c049800910de0d241c041038e2206fc0d540938012218c5a78875027e21f40b88d2b10f6024c437869b0565024e431813f10fa05c45a788750126161c43287f5005621a40e281031072066410585a5016e07ac112827f05760af464d874d0e6a1cb46cb8124844b00244318093169e21d40b8813f10fa00ac43481c5020620e40cc885f10de34ac43d869b07660dcc4c483808417218c0818839033205c45a78875012600ac43481c50012180c105802713ca09cc13683b484172d3c43a81710bf6180c431813f10fa217c695887b10ca1e9439586bd0a6231dc702886082072d3c43a809310c605c4004802b10d2217c437813f09f20d34113806b19fe040a09fc171169e21d40498863027e00ac52941c58416217a09fc13f02e22d3c43a8863001221bc0b7887b0d36091a0b7c367163504fe0b7813f044a05c45a788750126161c431800910de21943fa885f0d4616942d180b703d60f6c228820f03b61d4c293841510e21f4c7628ca30efe1cc40e285e50936317a112c171169e21d4049858710c60024432802b0b4a168c0f6820f88a20fac3ff87a90fa614ac1b38cec827f04fc43c420b801221bc19d8337107204ec430416f90f21434283817110c604fc0b7887b03bb0d9c36d416f8e1a05ba09fc171169e21d4004886f0bee180409f887a82df0024437869b146e18340b741cb83aa0fc20b8c00910de217c0a9c6a3038104de2288752824f309c3a9844d1cb5043e6028bf08203128410540ff83ba093411240098126002443d820f10c6003462e883881170d04597400982a6083c431800d1072217c004852101160d9c176829b10ea03ee1a688268117002429081530dbd002607d8871001229340454009841e218c006883910be0d34107886306ce03ec438800910c2054c42f849310ca1fd463588750b0e2a1441380b70daa19dc0bf82e50ef1002607d887110be083c431800d10720bac1a0800906ce03fc087887c8013083c43184af001221f40a986db053e296c10880e9026e298c3188d8c8117083c43184af0012054c43288691d8a1ec458a86df0db631b40b885250d6e022a07dc85f01f6083c431815310d22aec43a800d1a4220e207dc20f10c6003441c84f1099a217c0a988650fea005c430833701f60d9c0808127069a38ec53582d90b0e2a1405b87d102fe072c3bc41278a5a152c63c887c82030bb4278866f0d661ad443e86a90a960ac459885e3069a0b6409387d101d2040414940fb841e218c006883909e212bc004887d0a9603ec43c4153864e0c8a087c3950d96217c1a0886d021e0a4c16c83e302a50c8e1078863001a20e4162885e841f217c1a4820f10be0bb456488751576294a107c85f064621d43508a0505fe0c0c10782f10fa10c8e191887b0c020c92193c60116a10c960eb885e8647147442f432182ee197c1df431d8d022e5218ac5830afe1514280430f80ba00ea0dfc383037e36a2184c847001a247206ac0d50eb10bd600d82f486031a643108a3685ef22f4464800d107d02ee05d894e8597241c26480c78596031c18342f5803200442098810830b061426240c7840a16da05dc0bb11cd001e063800685d3203400342df899e001a16ac2d5000d03fe07f800685b7324400342d997da001a16bc60b000d07c60f8800685a72d74003422d845a001a142c285000d005600a8006853b0a7400342d18856001a167c68b000d0b2e51e80068437086c003408d811a001a164cda7000d0b1e7068006858b3bec00342c39c46001a160c625000d0aa6289800682c7058c00342a793de001a130c2611d4d0a9653680068547)) (q (ReplayFast.packedGroup 6 0x1b1403380350136050c02d8e65012214bc2d44067800e003441e80130d8a027402d80910b5214bc02fc0eb1d0a095c3f5405b9a92022415080e5054a1faa01ac035005e22e434c83a1034e01bc00e4035815201ec003800d107a004c01a846d177500d6003800d012216a405480c5018600bc45c8035003901061b185f5028e165c1ec4035888a1c340a68dc4801f001c006883d002600bc45c846d001e02040198075006a2eec2d880910b5214bc73280eb02861b22007c02f1172001c006883d002611b43628bad001e16a410f842f003a306c6a486e317761644020805f04b603aa020c5f101521994333805a801f001c006883d005e22e45d68041002611b400786c502c206b429780eb04fa0a7c0e84041800e003441e80130d8a05b404885a9026a02f2017c007001a01041b38009107a0a8401787eb00fe052c5d68067012a0dac2fb808680cf14841b280cf116500be41e87fd0012148403382df005e22bc2d4875d0d6a059c29a8192829701040038521031622cc004800d107a0d9c03f8bad019f058c00e409580820024003800d107a0d9c15087fd0a4205a461d87510ec6025401787eb00fe2eb406782970be20582067c07f1eb6004c3cf873d0ad60ecc7508473057216a436581350bd900be41e8009019e019c01788ae812b001c006883d00261ff41b683a71b4a0b4c2b38bbb02e602145d68095052e02f62f88a06812b1cf4055801d015209341514041800e05a429086dd0d6e30ec66984b11632114c3a880950ffa010444f824506de1e2c3cf8f590e790106003800d0081025629086dd19a612c458c866f0d6e0f2c22983af075a04c405e800d012902f65508317053208c2003c1ab003a00ec00e894f000e02f42d488f9029600ac0ba89550e1a08e20bac3670c0216fc54e816f19a600c4107414b803a02f42d48713047104d612681348293075417f40bd800e02f40d58d2b129d02f64aa8145115a052c0a486ed10320e8439289cf02ea3cd438b8efd015a0cfc0cc88c902f6253c07883b3138e02f479887bf04fe00ea0bdc3a10dda07ec392417592aa0dcc70288c8829725541d081ab0122254c00088ad0332273c2b4852d0a6a10f44a5819b1bea00220a4c955067622b405683dd01210516000801c800f22b40038008825f1c4c2d4411d8a9616a2043c1f10585020e4ad80870106233a043c4af01920b8404e895b0d6a0ce400488b3069217341b686f90a5a1ad42908167095e0324170809d0156046c412890511660d242e6836d0dee175c01d89230a0a00f431b83c909be1d340748c38810712bc06488b30d620bcc1bf82e10136027419e80830656021c2e68a9b08960a340f187cd040a0c8416a41178692040a063c695018d044e35184c5191a031a087c68f157904260b0800881e70bcc773401f8d6a31ca008c2510be9000600480010dfa00440db801f090e15fc28a815a803f1bf400086c300221b9433f8679036e1b9c00f811d062a1234331815b078614540a281490a820df408985db09cd007e00881bd069e007a06cc5491349007e00880010dfa1b9c1e384c10cc60422008c6fd00021b0c52780110b521bf42e5801f115a087c45040d78296002200fc6fd00021b0c618401982f207e408b4001802216a400c86fd003e3d3400040c991ce087c4a74019803e006202fc6410801007e37e8db8803716242fd85a48033060401d861b178217dc54281e915e22eea008c6fd0d7e006461880110a8e0532008c0110dfa05ec39181b88033004400c86fd01ad006600886bf021e1bf400f80191012175c00d401f8022123427986bf0dfa0bf40dc86790a9e1aba00dc17b0b06152c2804019859a2d92008c6bf0dfa017c064810f00220c042408af70e6605d400f80f30a9618c402485e30bae02ec06c85870dda006440288e11052238a00ccca3016500460c486bf0192043c02f812f0dfa2ed400d801100320bd447b83d307aa05d4296854b0a9e394417e86790362312c3d8803a8363121c73a80f38c8e03cc33441758192017c35f86fd02e90626064805f0d7e1bf42a381758e3e156c17e40c98076032430d85f700be04bc2eb81750036004400c8c4b08522aec3fb41758d7e1bf42a38c8f04722aec32d40c98c36185402f812f0d7e1bf473d85470e3e0324268405f825e1afc37e81750a96151c61081810c36082460f8e5105ea13ec27b8c4b0b1e017c01d41818dfa1b9a0bac12f0d7e1bf435381b1090212342438c2102ea0624278865b0372032438086310cae191c17e80a90cfe060428b8e51042639ea02fc05f1cf506e635f87050e0e19e432b8a3682eb1aac0ba41898dfa1afc0d88575038618c40c481b883871bf435f81b118421a9c243803d090204bc0e188e7176a23742c38ca3094e238a0e1c6bf0dfa1a9c0d88487007a120409782f5094e06c437e86bf0aea06e61be8661021d06c635f81b10dfa1c1438386790ca628da0d8c6fd0a5e02742bf81a1837200220abcabb11b904be35f86fd0385036618488dc80bf0f8404b401f8dfa186c334873315ee03cc25d401385da0be417d87eb00be007c009871b0039007e00f820a80bf03640d0805f01b204bc34a8d8502c20204008412f803e0bb4009812f11421c4445b412f84760bb406c815700be007c0d885a90d1e1a4c0ad83570bea17dc45c86b51432) (ReplayFast.packedGroup 6 0x25c205dc00711ce0efc1e081a308b9029e0c781a303660a0c119408b836602a2035c36d0311001e1d0800701761a8c0c18307047a001c1d080bb0d46060c181400783060d3451683a103060d3405380c90336001c467808b00d6041417f80b9840607dc3e6406b869a0cac05c814d00d62d5c0b0408b869a0c1473581f70f9a041414380b9045e01ac04540a782ba0c0a003c337000e0e84064834d0236060c0bc8905104a0d9c053814f086631b467682ff060604cc10181f70cfe1f340a3831d01be0db40748107131a256a0cdc34d130e060e01f8853069a0bbc1788d9d0f9905e60bc86a303aa2764183803f10a505e61d089d9017504ae067816d025504ee06781730335024e07580928257050c1af412980f202a207cc4e9084e03e208cc119003a22e43fe88a3038a229c2028a9f010e1be431986370ba622cc2c3806114860f6c1f088ad09ee130a08cca610289018629e853b169a1cf42ff806103f9038e0b380e280d704ac0d68a1680970d34035813b044e17544e884f90d4605e44b98119098e060c1ed804b13ca07a4094404b85e22eda01fc2ed116e0bcc44f804b0d1e1a24340803f06da0dcc07589b10301012e45b81c7009609840e8c07f040207fc124835702bd071e17d82f90fd5012e1d0800d00be1a5434786890d02012c1b682f3113e05041b981c700fe042426285770ade06220e3c8b900960bcc44f836f06e608841d087fd114605a4006805f0332334c67481c71ba622ca0e3cd0b1b2204c43ab87d71d3e02d466c8542809705a41d0800d00be1a5434083af138e06346e984c5120e012c0f2403f8da20be417d87eb06760b8c56d88af0742003402f868f0d02071c02e83fb03b600fc0d88dbe838f1a046df80eb116d06a603f8108833709341ae410b85e6088c0858d60814301e403f83830526206c17d81470c91017602e80a1117102f601d88b68143017403383a1017a22dc24182090142066a0d3c02b007503ce0f284c2817b017405e80f282b31a6c64782ce817b019c02e8ae90d8a1a6c1d088af00b2227c17986e90dca06c40cd80d7114a05641af405d80ba071403386a305da01d405e84a50d9d01ce26484c51c6201ca04ec68f0d1a02f2039c577021101be177872880bb019c35183a100ba0ccc20e81a7038e0744316801709ee24a45418f050351017603386a31ba201740398373076606340f1405d9ba224a44b980670d4602741d2837300de0ea402e82c711a9027603389731ba202740c686a303c7078c26481e59c62042204ec92912221a8c1d787a3069a113c42c809d038209ac15e826f0b5616945bc83e50b161cec18c41e38d461a54252851e83a3107427c81c680df0db41b9806f11a9071e1d08229034d070e1b386de83170474069818a834f0cb447640fd80b603f4420410185ea2ed2066c101019a111a07bc69b17790286251869b0a0e229c77a88b3034e131444f82f301e600ac050858501ee00e428140f782d2228c3fe84e909da20f407b836d06ee0dd41ff80e9079a1d342648057197903de0cc89c701ee0eca0d3c1c301ae069c54741c38d8a22cc0798059115e1a6c275822b07b6070c2c38aed0b45070e2758a5509461a6c050889f01e6016457388ae81e7000445b40a1814203ca0dec8eb000223b20dcc1c719b9069e718815e832701e4084418784a6020406b836282b30e4c0c940d9859e16da066c187034d018e0a387ec808319fc33d868100c60c741b182af00820a2404281590011010628b80d91bfa0102031c143028e035c0f880810fda018c03f8247015206d424480cc82c319e434084e502c202a20dbc21d05d104d609a8180809318c4109804882b306d4235400982b200220afc15f0011056e0ad8008834b069400441b5836a00220d1c1a3001101e603c800880ff01fc00441b3836600220d6c1ad001106be0d78008810b02140044143828600220aac1550011051e0a3800883631bb438b41ab8dda15720d3c6ed0aad064e376855883171c042d441898e0a16a20c0c7030b5105ee38385a882eb1a442d44173872e16a20b6c3990b51058e1c785a882c30e6c2d4414d873a16a20a5c3850b5104d632385a8809301242d44115872a16a2088c7150b5103ae38685a881cb04542d440d38d5216a2067c6cb0b51031635f85a880e33b0c03840c382ce064a05ec6a303c902de2c380b6813b0de4798409b8a4a062a04ac3cb0ffd024635182ca811b0f3c1214089892a08fa043c6b50ded020617c82d6807f1a640694029807e00a203bc077011901ee2db8d8280eb1a7421e406f85d60e7a02dc33b00b5019e10f800680bf001c470405b867222f2020c5470b5100d635881110a9a1382017c69b0581004e1688008801f0024003802f11721b14006883d006a003c00985f11b822f62009c6c51a921a64006883d00260e8404e80410a5e069a020c0eb1b4a096c5dd400f801e001c006883d002600bc45c80910b5201041cb805e8083001c0068067005e22e441e8013006a17c46e0800f0d8a016c5dd8bd300de001c00680910b52010431f801c80df00bc11288b880b700bc45c805b00dd019e033806f800e003404885a9005e22e414f86e680cf001c01788b9001a20f42f88035002603ac00780910b523a143f5825d1b82181a02dc61b003900d60078007001a20f4009802f1172))) (q (q (ReplayFast.packedGroup 6 0x3401b801d05ba04440a580cf001e0f0c34489cd03660d74063810504ae09f2007c111019e052c09a83c3031205f4045400d801a003c04b88a0802f161c54285a303d20f6c6db400f801a003c00e80c501d630c2007c01d001a00dc00780c501d6293a006c00d006e001c00e8033002e00840d389c28043180401080230056105401c84af00760d9c300875b0db6070c0f686b90d6e148c04a85be8073017c17b8521067e209a015c02b0d4600ac2df83db009900ae02f80690611008e1b386010962017c19b83670c022a7436d81e90cde01ec5508b43024100861b38601001e12bc01084150046161c3ad86db0dbe07b435c86b70a46026a011c0a3004300840b48367107a066418788a6802f00dc019801d001a001c01c8045002e008c025803a8047069c4944017808a001c01b800d003a00cc01c805f0046235400b80731dc5008e7718337122220c41a6811b07c200ac0488089099a067430185fb00ae1eec3d6874104e6102c55a842100463a32022c007006e00340198039069a0124290816e8067003401b800711da011445080510d461804176806f060e07a470d8a85094a0394019405180be23b4420852111b220140704045806e001c00688a1069a0114024c7a300bd01161a688ed0c02037201cc039028100ce06781470d2e0d7c1b181730be6097a006c037001a00cc00e80eb01260314372869b001d00ce006801d04122b2c373400d81320114006805f007e011c019889f007e033c032811500a2041c1af8bbb02ba0fe403b4033801a017c01f811b008e007418583510066019409d80790076023c148815d02bd0116022806b10b1011604c8037000e0124022409b812a168a024c4af009220f40ea827880930b1400e804903a2071a022c00f008a17dc0ea801d03fe060a022c05f0a42003c0658843013605841b5836501920114055818d0fb615aa06ec521104d032e02f800f0a4203ea04cc8ed030e054c450406d8482093c03c807f013201b2059c06f1a3a0c1a028c11500a1025e0628acb18610126024812880a3035c1af4049835a0192022c193019100de00e8049006e0b740ba80448093052c01b4045827e0f0a01bc1450092011401b803f00a204b445c4051806e0114024800700a212bc1b386010db61ae40b78ced168604dc2df4051807e05aa01bc04500a200dc10b883e806f014442c8007008a01241858097028212bc1b38601006e2a7204bc0510196011203dc4af04f101460b18044808f1a8c10d4045828a0124022800700be011c006816d00d201ea022c04700be01440038049008a270c048c96100e70f8404b81be808b0124003807300d20112039c01d02820d342eb806906ce003448f88c3101e23c42ca809b029e31b4685845505fe04cc3d781e919661d6c204406987c216fa023c049000e011c034805e808f001c024804700a304bc08e84f1003a02440dd8050808f04bc02f800d008e1fc4059801d007620a4039407b803a01ce2eb830880d300340b68843107a075400e81ff019206d403c806904820c242fb8160808b00742eb804480d70b1445c4047858a0074023817100ca1a240e3813500fe02a40a1800880cb04ac09d80a8808f07fc0b8807900ca011a024c145000e01ac476860101ba012447588a10cba0fc2024c12f01ba01cc07e88bd1082001c47588a10d4607e402484f50622280426284c3191a06940da84a50b8a0fd41f780a903ce01ea024c8e301ea2374024818f02f60db40dc40e1813618045df8c6f08ae0d9436c83e903d61ae43ec40dd800e01ac039884100be288c40281bd07c218043b98e191b8631bc2d181ed01c101ce50d807301a705c406e4091823a034c067818b029a0622039c12f00be06f40358139000e180440388ea80d706f445081d5030e1a8c08984f709d20fc4183809100e6043c42088e3117a0b8c344856f00d62ec20c7c3ed0075058e0b1801c825f04bc00e4187800e23ac4fc88a1163a017c0ea88d902c217dc0c1c24100f2032617680c882c30f8463787730a4a0582020c041038106060db81d9020105e6106810082db077c42c416b827604ac0548079036a04220b1c171025e0c4406e416187c2370c2d585a318ae00b42c5872b0eea07ba019c0cf006505760678033028e1faa064c0c9025602a2094c12b027604a4084414d856a05b40544135819e05cc09a4107822a09ea081c1af077a0a0c0a1835b04ea0022073c26316b1037e0c9838281bb13dc07940b9827e064c1c18014800f001c459403385f2061a003c00711ce00cc4b980b90692367c4fd82f10f9902e60198973000e37bc473403392e2001c473803310a60d2c08180dd000e239c01988530696002c467805912b60bfc05c82f1020e12a40a380de81bb00cc429800711ce04441a581af07820f1c0b184c08067001c473834900650326176813a8123044c04884f503c9031e067817b0302034c0b540bb810a0422041c003000a039a039c6a30226031c27a807280670bfc0fb8083119e046c00388e703ae0bac00388e7181219e433d84b71ada292454c828d055a346406e84430b8600cc0d9810881070bfc06480bb1bb61e8c00388e7010604444b840838cf6016405c86d10356253c00388e705da051c0418648820b19240a180a88193001c47380bb0e2225c205dc00711ce02ec1c181b31b52) (ReplayFast.packedGroup 6 0x1e643ca802b0f5e1cdc20586130e9e1d7c31a8086805700cc00387970f321ea439b858918ae169401883ea802b003c0198044802708b412384108017004c0158013001a003c000800b0686029c0d5834306fe00bc010804a8017002c009c013000e161c007801504c6215c017804b034606cc0548383049a0d6c0aa8294805f098c222821d0d9a0954024824f04b2080403c881105f6112200ac02f001a003c00081d7110e01640d788af002a13b4079402f806600e4426402b801601f2009c00f00561b4401d869b009a08dc01786e902a2004c73f404d8d36003c0d78109035201347188a8f09921a3406c404d8d3613e40cf8159030900ee01d803312a500ae015800f04c6215c142804b034606cc054838301fd012e05d804b02b500ae000800f0056003201cc039000100ae015803b0355012e06b8e7e8083003435a8001001e001c36e8b7706ca0da42ff87990f2a1cdc29880c2806712bc019800080231a0433d829d02090006008800100be254c38882388033021400c4011801a0044000806711420034020813f001e00740bb871107860db457f852d0afe12340254041809a00460078149067e0144000800f001a019c00381bd13f2075446c80110bee058402088dc8023027c127824d03420042028c117003901360a288b880970e0c14540498d9a020201ac1090176006668a80a0802304240ad807f00c5000600e85d701a60002004c165115e0dcc08c4001803a175c0248001003a004407e80090076003411a8007095e003c2c38035007e011c0264009807613a40078113001a00f425084e90d6a228444f8c770a5a266c07c85530cf238c44da8019001100d646e88e3117a101465180f5009500460248001001e00740ff80110076003411a84af001e00d40e5804d915e001c006858700861ad445088a3114e05a46998405194618cc0938b770dba17fc02686f30a76018439b819514fa02bc5218761024a03bc0418792809b00340038587194618cc20286b51a662bfc4a28071074e126c24c805514861cdc09283e5127900d601a800d007a13a4708852d0a8a2bfc1b6800f04f602ec0804035807a15dc2b98e1100a20e440d04011803a0004024803b001a08d400781ff0d6a12bc01e804d0022072c003800d0b0e010c35a88af1142228c4538d33080a328c3188633024e2ddc2fb85ff0cd211cc211805500c201c2008c00d001e13a425086b10e6600d427184dd0a5a151437a81010c6208740db848d14d2346c33e867b002101360068007007a161c00781ff0d6a0134028836d07260e4404386f9015218c4296848d018206042518b9306aa0a52028c00f039622bc0038587001e229c6aa8ca3042218c40d0824d056d0136007800d09d21284358803509ba14b42b885450dea18c433481b702f1012e26b86f319b9012600e8711001e02e2000c01d001a01740de800f03ae000445c4039806600e2022c1d7115900e602f834f001e06bc06f81028067003c01c8521001a1ad4003806700660f847138c3b008900ce00680390066012429086b5003a001c007804b0bae229c40788f1118614140ea803b182200f433c867f143217e42ff80e30a5a14d426e891e8097007400781770a42003418581c5114e07541a48b770bee01b401d4049806600e4290800d0d6a0074003800f02360d3c00585d700920f847518a190322167c2fc85ff0ffa228c44f8167166a2ac425c808902fe00b433a808d03fa04c43bc87470f5a030c0e68e8d063e3b7c2054049801e0b1445340338072148400686b5003a001c033800f11b200cc1f08e29008b02240fe879d06d100e60068067003a003c01c8045001e0a02022c1d7117100e600789f9003a23b4450820903aa1a7401bc24100fe02ca019c00d00ce2c7200ac34f0029006e3af8afe802b06bc39f400f803a006c01985d7007600540038601001e00dc542827700bd00de003800d095e019c0ab4015802a0072019c117001d006e00e800f0036001c00a8df10eb600ea00dc01b002a003c02f803b0d46001c132875a8037003400a86b51b9e001a00ac00f002a006c23a871b0472293c373819f0139006e01d800f002a37c400d80071aee3b8a00dc00f002a1a7438d8df1000e190c5424015801e003402e88ed00761a741328007150a17dc03a400f801e00340198007116e34ac450813f061a22dc38881e0801f00cc45b8037007220f400a8333001e357a00ac033006e00e445b80150035008608580228037001c0198601001a00e441e81c916ee148c28d86b5143222b445187fd113e016407888af008a0084453801b03d607b4135827104d2012402685890bd218d402587e8809b065c06d404b9bee03b410c83cd03e9012600680071d3601243ec401b801a001c2d2801b0b56162c74d87930093081c07683cc808b001c300800d03922ddc291851b0d6a28642c3875b016e168c0f5826907fa1cdc09880950fb21db46fb80ed027a08541e68770807300cc01b800d000e180445b86b5143222b40d7800b113e016445784ed0162029201bc00d0d6a001c30081dd114100ce006805d114222dc45c871b000e00ec07b88ad0fbe340c55d4021894203440f984eb019a0a3c20640158686003e1bf810b00463682006c00d0042098c00e814b0222003c00a868903660192015c2630495008e0d1808a8043)) (q (ReplayFast.packedGroup 5 0x34cc021803f0066017c00780470012007c37a85690c6611e43e2401f882a00f4003800d000200cc02f852d0a6a1bcc4578ad509421ac427384191c7d002600680ad00221ad4019805f0002003c5308de315fe22bc296853909421ac427380090f7d006e003800d000200cc04a80270c661e9456a801f0f56101a00ac30b0029006600180050066017c78480bc802f00cc001805f001e072c45040138026000c002830b0066017c007801500060044003801d037e161c00985f9001a1ad40008005061600cc02f80ad0332010c69980170ace15ac5e78f090fbd005e003833b000200340cc85ff0bf2146c36b874319d2326c3cd8767016a20ac6c9401583960592004c0e907990016019800300be0004007800d000a1b4434d805d118206c410488a10dd21a3c0234005802a001c0df8587001a000c00886b50066017c0078017000a08d4162800909da32f42614005837e005400b800300220034019805f001e00fc5bb8047113e1ff41b980050c66021a00bc007000600cc02f88a10d46005a00ac00d0006005411a8011000e17fc2fc81bf0d6a00040078013058a05a444f87fd06e62bfc7668d33178a04c411883af0dae3d6a00ac007000600442fc81bf0b0e003435a80010066017c007811b00b6010c0098d33007e011c44f8373000a03c46f18f5b0f7d004e00185f70066017c00788a113f21a8c0ea80368023003402e88ec8007000c005c03311f2003c0a988a28007000c00782810039000e001800f0016046c1a1837f0042039a001c007000600442c3800f04c6001c00c8295049a008c01a4011802a000c0078019006a057c0d181b3028e02a400880128007003c00d8003110d006e0eb87fc8007002c1d0800300360014020401b800e161c00686b5001e17e4685863307fa2a1405b85bb03a607bc1b487770f31001600085230a36001c2c3800d0672016435a80330e6e1d0c09887a90f5e001400d867705ca0b9c398802507ca014c01489e4804b001c0068001067201640198407004e0c4c4f280250245000e1d080030015006e08680d5023d0016000800d032e158400d40038002010428d8523001a001c19c80590d6a00cc01585f90dae3a6c3a1855f0ac21ea43d7840b0006009c309820680071d443c787850ef61d0c00686b5000e3a6c19c8005000619cc2d38025005300b40924003801a0ce400183791e4e021a001c003001a0004003833901e2003c3cd8219057e013c18d80bf00520492002c00d0002001c35a8033001e00bc0f78005039e245a017c00d000e0ce42d387c70ce6162c0768df704320de418c402b801a000419c80f100b2003c0e483690f2e) (q (ReplayFast.packedGroup 1 0xa9c450400180060014019805f001e005c00a8019000600440068005002e02b400081990676004c5bb851b0a46001c05b85870b46006c20a803d0d6a) (ReplayFast.packedGroup 0 0x1d0ba6002c001800f001a001400086d100ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h14 h26 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h110 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z902 84),Z1762,Z2771⟩,⟨⟨Z291,Z4000,Z291,Z291⟩,Z1103,Z2051,(R u121 Z2934 121)⟩,⟨⟨Z519,Z4089,Z519,Z519⟩,(R Z1336 u94 94),(R Z2273 u124 124),Z3258⟩,⟨⟨(R u71 Z745 71),Z4167,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u93 Z1581 93),Z2486,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3925,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z947 84),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2796⟩,⟨⟨(R u71 Z327 71),(R Z4019 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨⟨(R (R Z570 u44 44) u140 140),Z4107,(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1374,Z2341,(R Z3312 u124 124)⟩,⟨Z785,Z1606,Z2560,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u116 (R u84 Z1014 84) 116),(R u101 Z1898 101),Z2836⟩,⟨⟨(R u71 Z362 71),Z4037,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1205 u20 20) u56 56),(R Z2164 u110 110),(R u121 Z3136 121)⟩,⟨⟨Z626,(R Z4125 u56 56),Z626,Z626⟩,Z1423,Z2406,Z3352⟩,⟨Z806,(R Z1655 u94 94),(R (R Z2620 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z182,(R Z3963 u14 14),Z182,Z182⟩,Z1076,Z1958,(R u116 Z2897 116)⟩,⟨⟨Z444,Z4070,Z444,Z444⟩,Z1228,Z2219,(R Z3205 u110 110)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4145,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R (R u93 Z1497 93) u94 94),Z2439,Z3417⟩,⟨(R u65 Z845 65),Z1726,(R u37 Z2710 37),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z907,Z1788,(R Z2777 u56 56)⟩,⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1112,Z2055,(R u121 Z2938 121)⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,(R (R Z1340 u74 74) u94 94),(R u37 Z2278 37),Z3262⟩,⟨(R u71 Z751 71),Z1585,(R u57 Z2493 57),Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3929,(R u1 Z40 1),(R u1 Z40 1)⟩,Z958,(R u116 Z1852 116),Z2801⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4023 u26 26),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨Z578,Z4112,Z578,Z578⟩,Z1389,(R Z2353 u14 14),Z3317⟩,⟨Z791,Z1614,(R (R Z2566 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,Z1905,Z2843⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1213 84),(R (R Z2168 u74 74) u110 110),(R u121 Z3143 121)⟩,⟨⟨Z632,Z4131,Z632,Z632⟩,(R u84 Z1431 84),Z2412,Z3372⟩,⟨Z810,Z1659,(R u116 (R u84 Z2677 84) 116),Z3701⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3968 u14 14),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1081,(R u37 (R u7 Z1974 7) 37),Z2909⟩,⟨⟨Z493,Z4074,Z493,Z493⟩,(R (R Z1256 u26 26) u29 29),Z2250,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u7 Z714 7),(R Z4149 u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1521 u14 14) u26 26) u29 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨Z864,Z1732,(R Z2722 u181 181),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z1814,Z2784⟩,⟨⟨(R u7 Z305 7),Z4009,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1126 u94 94),Z2064,(R u121 Z2942 121)⟩,⟨⟨Z538,Z4099,Z538,Z538⟩,Z1353,(R u37 Z2290 37),Z3294⟩,⟨Z765,(R u93 Z1590 93),(R u121 Z2519 121),Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 (R u84 Z1000 84) 116),(R u37 Z1885 37),Z2806⟩,⟨⟨(R u7 Z338 7),(R Z4027 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),Z2122,(R u121 Z3041 121)⟩,⟨⟨(R Z594 u74 74),Z4116,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1393,Z2385,Z3321⟩,⟨Z797,(R (R Z1630 u64 64) u160 160),Z2592,Z3647⟩⟩,⟨⟨⟨Z154,Z3953,Z154,Z154⟩,Z1053,(R u37 Z1910 37),Z2856⟩,⟨⟨(R u1 Z389 1),Z4045,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1220 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨⟨(R u93 Z644 93),Z4135,(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1443 u124 124),Z2420,Z3382⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1678 1) 37),(R u116 Z2685 116),Z3743⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3972 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1093,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,(R u121 Z1271 121),Z2256,Z3226⟩,⟨⟨(R u7 Z723 7),(R Z4154 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1559,Z2470,Z3469⟩,⟨(R Z887 u20 20),Z1751,(R u101 Z2742 101),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z940 u20 20),Z1822,Z2792⟩,⟨⟨(R u71 Z319 71),(R Z4013 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,(R (R Z1364 u59 59) u155 155),Z2330,Z3304⟩,⟨Z777,(R u93 Z1595 93),Z2537,Z3602⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3939 u14 14),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z1008 84),(R u101 Z1891 101),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z342 7),(R Z4032 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨(R Z598 u74 74),Z4121,(R Z598 u74 74),(R Z598 u74 74)⟩,(R u60 Z1404 60),Z2392,Z3325⟩,⟨Z801,Z1642,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3958,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1062,(R u101 Z1937 101),(R u116 Z2890 116)⟩,⟨⟨(R u1 Z402 1),Z4065,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1224,Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4140,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,(R u93 Z1493 93),Z2433,Z3388⟩,⟨(R u1 Z828 1),(R u101 (R u65 Z1704 65) 101),(R (R u116 Z2694 116) u124 124),Z3754⟩⟩,⟨⟨⟨Z287,(R (R Z3976 u14 14) u56 56),Z287,Z287⟩,(R Z1099 u150 150),Z2029,(R u121 Z2930 121)⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,(R u121 (R u93 Z1279 93) 121),Z2264,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z736 71),Z4160,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1571,(R Z2482 u110 110),Z3495⟩,⟨(R u84 Z894 84),Z1756,Z2758,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3906,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z904 84),Z1763,Z2772⟩,⟨⟨Z292,Z4002,Z292,Z292⟩,Z1105,Z2052,(R u121 Z2935 121)⟩,⟨⟨Z520,Z4090,Z520,Z520⟩,(R (R Z1337 u74 74) u94 94),(R Z2274 u124 124),Z3259⟩,⟨(R u71 Z746 71),(R u93 Z1582 93),(R Z2487 u110 110),Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z948 84),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2797⟩,⟨⟨(R u71 Z328 71),(R Z4020 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z4108,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1384,Z2343,(R Z3313 u124 124)⟩,⟨Z787,Z1607,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1016 84) 116),(R u101 Z1899 101),Z2837⟩,⟨⟨(R u71 Z363 71),Z4038,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1209 84),(R (R Z2165 u74 74) u110 110),(R u121 Z3137 121)⟩,⟨⟨(R u93 Z628 93),Z4128,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u84 Z1425 84),Z2408,Z3353⟩,⟨Z807,(R Z1656 u94 94),Z2632,Z3690⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3965 u14 14),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),Z2901⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1235,Z2220,(R Z3206 u94 94)⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,(R (R u93 Z1498 93) u94 94),Z2450,Z3420⟩,⟨(R u65 Z849 65),Z1727,(R u37 Z2712 37),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z1791,Z2780⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1121,Z2056,(R u121 Z2939 121)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,Z1341,(R u37 Z2281 37),Z3263⟩,⟨Z754,Z1586,(R u57 Z2497 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3930,(R u1 Z41 1),(R u1 Z41 1)⟩,Z961,Z1853,Z2802⟩,⟨⟨Z334,(R Z4024 u26 26),Z334,Z334⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨Z579,Z4113,Z579,Z579⟩,Z1390,(R Z2354 u14 14),Z3318⟩,⟨Z794,Z1623,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1047 u5 5) u29 29),(R u37 Z1906 37),Z2847⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1215 84),(R (R Z2169 u74 74) u110 110),(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨(R u93 Z635 93),Z4132,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1432,Z2414,Z3373⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),(R u116 Z2679 116),Z3703⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3969 u14 14),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1087,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z494,(R Z4075 u56 56),Z494,Z494⟩,(R u121 Z1265 121),Z2251,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨(R u7 Z716 7),Z4151,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1525 u14 14) u26 26) u29 29),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3430⟩,⟨Z871,Z1734,(R u101 Z2729 101),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,Z1817,Z2788⟩,⟨⟨(R u7 Z311 7),Z4010,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1127 u94 94),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z540,Z4100,Z540,Z540⟩,Z1355,(R u101 Z2313 101),Z3298⟩,⟨Z768,(R u93 Z1591 93),(R u121 Z2525 121),Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3936,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1003 84) 116),(R u37 (R Z1888 u5 5) 37),Z2817⟩,⟨⟨(R u7 Z339 7),(R Z4028 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2124,Z3105⟩,⟨⟨(R Z595 u74 74),Z4118,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1394,Z2386,Z3322⟩,⟨Z798,(R (R Z1631 u64 64) u160 160),Z2594,Z3651⟩⟩,⟨⟨⟨Z156,Z3954,Z156,Z156⟩,(R u93 Z1054 93),(R u37 Z1911 37),(R u116 Z2886 116)⟩,⟨⟨(R u1 Z395 1),(R Z4046 u56 56),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1221 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨⟨(R Z647 u69 69),(R Z4136 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u93 Z1485 93),Z2427,Z3384⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),(R u116 (R u84 Z2686 84) 116),Z3745⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z3973 u14 14),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1094,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,(R u121 (R u93 Z1274 93) 121),Z2258,Z3231⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1560,Z2471,Z3472⟩,⟨(R (R Z890 u20 20) u26 26),Z1752,(R u101 Z2745 101),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z942 u20 20),Z1825,Z2793⟩,⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u121 Z2978 121)⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,(R (R Z1365 u59 59) u155 155),Z2332,Z3305⟩,⟨Z778,Z1597,Z2541,Z3603⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z343 7),(R Z4033 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,(R u60 Z1413 60),Z2394,Z3327⟩,⟨Z802,Z1652,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,(R u93 Z1064 93),(R u101 Z1938 101),(R u116 Z2892 116)⟩,⟨⟨(R Z410 u137 137),Z4066,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u84 Z1225 84),Z2203,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4141,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R (R u93 Z1494 93) u94 94),Z2434,Z3390⟩,⟨(R Z833 u145 145),Z1712,Z2700,Z3756⟩⟩,⟨⟨⟨Z288,(R Z3978 u14 14),Z288,Z288⟩,(R Z1100 u150 150),(R Z2034 u56 56),(R u121 Z2931 121)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u121 (R u93 Z1280 93) 121),Z2267,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z739 71),Z4161,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1572,(R Z2483 u110 110),Z3496⟩,⟨Z895,Z1758,Z2760,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z905 84),Z1773,Z2773⟩,⟨⟨Z293,Z4003,Z293,Z293⟩,Z1108,Z2053,(R u121 Z2936 121)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R Z1338 u74 74),(R Z2275 u124 124),Z3260⟩,⟨(R u71 Z748 71),(R u93 Z1583 93),Z2488,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z950 84),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2799⟩,⟨⟨(R u71 Z330 71),(R Z4021 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R u121 Z2100 121),(R Z2998 u124 124)⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4109,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,Z1386,Z2346,(R Z3315 u124 124)⟩,⟨Z788,Z1608,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1017 84),(R u101 Z1901 101),Z2839⟩,⟨⟨(R u71 Z364 71),Z4039,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,(R (R Z2166 u74 74) u110 110),(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨Z629,Z4129,Z629,Z629⟩,Z1426,Z2409,Z3357⟩,⟨Z808,Z1657,Z2646,Z3696⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3966 u14 14),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1078,(R u37 (R u7 Z1971 7) 37),(R u116 Z2902 116)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4072,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u57 Z1250 57),Z2221,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u7 Z710 7),Z4147,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u93 Z1499 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u65 Z856 65),Z1728,(R u37 Z2714 37),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,Z1799,Z2781⟩,⟨⟨(R u7 Z303 7),Z4007,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1123 u94 94),Z2057,(R u121 Z2940 121)⟩,⟨⟨Z531,(R Z4095 u56 56),Z531,Z531⟩,Z1347,(R u37 Z2284 37),Z3292⟩,⟨Z758,Z1588,(R u57 Z2499 57),Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3931 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z1866,Z2804⟩,⟨⟨(R u7 Z335 7),(R Z4025 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),Z2112,(R u121 Z3039 121)⟩,⟨⟨Z591,Z4114,Z591,Z591⟩,Z1391,Z2382,Z3319⟩,⟨Z795,(R (R Z1628 u64 64) u160 160),(R u116 Z2579 116),Z3644⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,(R (R Z1049 u5 5) u29 29),(R u37 Z1907 37),Z2853⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,Z1217,Z2170,(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨(R u93 Z637 93),Z4133,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u84 Z1434 84),Z2415,Z3376⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u116 (R u84 Z2680 84) 116),Z3704⟩⟩,⟨⟨⟨Z189,(R Z3970 u14 14),Z189,Z189⟩,Z1089,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u121 (R u93 Z1268 93) 121),Z2253,Z3211⟩,⟨⟨(R u7 Z720 7),Z4152,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1553,Z2467,Z3446⟩,⟨Z883,Z1735,(R u101 Z2736 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1818,Z2790⟩,⟨⟨(R u7 Z314 7),Z4011,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1128 u94 94),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z541,Z4101,Z541,Z541⟩,Z1358,(R u101 Z2317 101),Z3299⟩,⟨Z775,(R u93 Z1592 93),(R u121 Z2529 121),Z3599⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3937,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1889 101),Z2821⟩,⟨⟨(R u7 Z340 7),(R Z4029 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2126,(R u57 Z3106 57)⟩,⟨⟨(R Z596 u74 74),Z4119,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1400,Z2388,Z3323⟩,⟨Z799,(R (R Z1632 u64 64) u160 160),Z2606,Z3661⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u93 Z1058 93),(R u37 Z1913 37),Z2887⟩,⟨⟨(R u1 Z396 1),Z4048,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1222,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3168⟩,⟨⟨Z680,Z4138,Z680,Z680⟩,(R u93 Z1487 93),Z2430,Z3385⟩,⟨(R u1 Z825 1),(R u101 (R u65 Z1698 65) 101),(R u116 (R u84 Z2689 84) 116),Z3746⟩⟩,⟨⟨⟨Z284,(R Z3974 u14 14),Z284,Z284⟩,(R Z1097 u150 150),Z2022,(R u57 Z2928 57)⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,(R u121 Z1276 121),Z2260,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z728 u143 143),Z4157,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1562,Z2479,Z3488⟩,⟨(R u84 Z891 84),Z1753,Z2748,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z944 84),Z1831,Z2794⟩,⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R u57 Z2083 57),(R u121 Z2979 121)⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R (R Z1366 u59 59) u155 155),Z2335,Z3310⟩,⟨(R Z779 u14 14),Z1598,Z2547,Z3604⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3942 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1011 84) 116),(R u101 Z1895 101),Z2833⟩,⟨⟨(R u7 Z344 7),Z4035,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4123,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,Z1421,Z2401,Z3328⟩,⟨Z803,(R Z1653 u94 94),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3961 u14 14),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u93 Z1067 93),(R u101 Z1941 101),Z2894⟩,⟨⟨(R u65 Z424 65),Z4067,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1226 84),Z2217,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4142,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R u93 Z1495 93) u94 94),Z2435,Z3413⟩,⟨(R u65 Z840 65),Z1723,(R u37 Z2703 37),Z3757⟩⟩,⟨⟨⟨Z289,(R Z3979 u14 14),Z289,Z289⟩,(R Z1101 u150 150),(R Z2035 u56 56),(R u121 Z2932 121)⟩,⟨⟨Z514,Z4087,Z514,Z514⟩,Z1316,(R Z2270 u124 124),Z3245⟩,⟨⟨(R u71 Z740 71),(R Z4163 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1579 u29 29),(R Z2484 u110 110),Z3500⟩,⟨Z899,Z1759,Z2762,(R Z3903 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z906 84),Z1787,(R Z2776 u56 56)⟩,⟨⟨(R Z295 u69 69),Z4004,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1109,Z2054,(R u121 Z2937 121)⟩,⟨⟨Z523,Z4092,Z523,Z523⟩,(R (R Z1339 u74 74) u94 94),Z2276,Z3261⟩,⟨(R u71 Z749 71),Z1584,(R u57 Z2490 57),Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3928,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z952 84),Z1846,Z2800⟩,⟨⟨(R u71 Z331 71),(R Z4022 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨Z577,(R Z4110 u56 56),Z577,Z577⟩,Z1388,(R Z2351 u14 14),(R Z3316 u124 124)⟩,⟨Z790,Z1609,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨(R u71 Z365 71),Z4040,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,(R Z2167 u74 74),(R u121 Z3142 121)⟩,⟨⟨(R u93 Z631 93),Z4130,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u84 Z1428 84),Z2411,Z3359⟩,⟨Z809,(R Z1658 u94 94),(R u116 Z2674 116),Z3699⟩⟩,⟨⟨⟨Z185,(R Z3967 u14 14),Z185,Z185⟩,Z1080,(R u37 (R u7 Z1973 7) 37),(R u116 Z2903 116)⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4073,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R u57 Z1251 57),Z2222,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u7 Z713 7),Z4148,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1515,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩,⟨Z859,Z1729,(R u37 Z2716 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,Z1813,Z2783⟩,⟨⟨(R u7 Z304 7),Z4008,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1124 u94 94),Z2061,(R u121 Z2941 121)⟩,⟨⟨Z535,(R Z4096 u56 56),Z535,Z535⟩,Z1352,(R u37 Z2287 37),Z3293⟩,⟨Z764,Z1589,(R u57 Z2506 57),Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3932 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z999 84),(R u37 Z1876 37),Z2805⟩,⟨⟨(R u7 Z336 7),(R Z4026 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1169 71),Z2117,(R u121 Z3040 121)⟩,⟨⟨(R Z593 u74 74),Z4115,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1392,Z2383,Z3320⟩,⟨Z796,(R (R Z1629 u64 64) u160 160),Z2586,Z3645⟩⟩,⟨⟨⟨Z152,Z3952,Z152,Z152⟩,(R u93 Z1051 93),(R u37 Z1908 37),Z2855⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,(R u84 Z1219 84),Z2185,(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨(R u93 Z641 93),Z4134,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u84 Z1437 84),Z2418,Z3380⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1677 1) 37),(R u116 (R u84 Z2683 84) 116),Z3742⟩⟩,⟨⟨⟨Z247,(R Z3971 u14 14),Z247,Z247⟩,Z1091,(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,(R u121 Z1270 121),Z2254,Z3225⟩,⟨⟨(R u7 Z722 7),Z4153,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1558,Z2468,Z3449⟩,⟨(R (R Z885 u20 20) u26 26),Z1749,(R u101 Z2738 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z938 u20 20),Z1819,Z2791⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4012,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R u57 Z2074 57),(R u121 Z2945 121)⟩,⟨⟨Z544,Z4102,Z544,Z544⟩,(R (R Z1363 u59 59) u155 155),(R Z2325 u110 110),Z3300⟩,⟨Z776,(R u93 Z1594 93),(R u121 Z2532 121),Z3601⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1890 101),Z2824⟩,⟨⟨(R u7 Z341 7),(R (R Z4030 u26 26) u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,Z2135,(R u57 Z3110 57)⟩,⟨⟨Z597,Z4120,Z597,Z597⟩,(R u60 Z1401 60),Z2389,Z3324⟩,⟨Z800,Z1641,Z2613,Z3663⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3956 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u93 Z1060 93),(R u101 Z1934 101),Z2888⟩,⟨⟨(R u1 Z401 1),Z4049,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1223,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4139,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u93 Z1490 93),Z2432,Z3386⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1703 65) 101),(R u116 (R u84 Z2692 84) 116),Z3752⟩⟩,⟨⟨⟨Z285,(R Z3975 u14 14),Z285,Z285⟩,(R Z1098 u150 150),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z505,Z4084,Z505,Z505⟩,(R u121 Z1277 121),Z2262,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z733 71),(R Z4158 u56 56),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1563,Z2480,Z3493⟩,⟨(R u84 Z892 84),Z1755,Z2753,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,(R u84 Z945 84),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2795⟩,⟨⟨(R u71 Z322 71),(R Z4017 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1143 7),Z2086,(R u121 Z2980 121)⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4106,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,(R (R Z1367 u59 59) u155 155),Z2340,(R Z3311 u124 124)⟩,⟨(R Z780 u14 14),Z1604,Z2548,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1896 101),Z2834⟩,⟨⟨(R Z360 u136 136),Z4036,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1204 u20 20) u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z624 u5 5) u14 14) u29 29),(R Z4124 u56 56),(R (R (R Z624 u5 5) u14 14) u29 29),(R (R (R Z624 u5 5) u14 14) u29 29)⟩,(R u84 Z1422 84),Z2404,Z3351⟩,⟨Z804,(R Z1654 u94 94),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z3962 u14 14) u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1072 u69 69),(R Z1957 u110 110),(R u116 Z2896 116)⟩,⟨⟨(R Z436 u74 74),Z4069,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u84 Z1227 84),Z2218,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z4143 u56 56),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R (R u93 Z1496 93) u94 94),Z2437,Z3415⟩,⟨(R u65 Z843 65),Z1724,(R u37 Z2706 37),Z3816⟩⟩,⟨⟨⟨Z290,(R Z3999 u26 26),Z290,Z290⟩,(R Z1102 u150 150),Z2048,(R u121 Z2933 121)⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,(R (R Z1335 u74 74) u94 94),(R Z2272 u124 124),Z3247⟩,⟨⟨(R u71 Z742 71),(R Z4164 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u93 Z1580 93),(R Z2485 u110 110),Z3501⟩,⟨(R u84 Z901 84),Z1761,Z2770,(R Z3904 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
