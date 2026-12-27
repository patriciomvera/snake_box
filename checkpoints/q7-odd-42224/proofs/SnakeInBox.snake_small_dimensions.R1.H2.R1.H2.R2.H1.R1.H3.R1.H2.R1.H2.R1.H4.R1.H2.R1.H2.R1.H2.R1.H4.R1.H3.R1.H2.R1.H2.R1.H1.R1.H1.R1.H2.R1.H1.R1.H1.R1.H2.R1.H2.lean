import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1936521 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15302516836) (lf 548869) (lf 548869)) (lf 8560118009301034123400) (lf 6376104027) (lf 3408169)) (node (lf 647185) (lf 105015777091735) (lf 15772475619) (lf 3277149)) (node (lf 1261025489527685140) (lf 8412670172896167502018) (lf 139104127639781) (lf 1523719)) (node (lf 6644080675) (lf 909391) (lf 141304224653533) (lf 1523884))) (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 130303739125901) (lf 121510733455517) (lf 3506487)) (node (lf 5435957257) (lf 136351858360472) (lf 130307766132901) (lf 3408231)) (node (lf 155037179559963) (lf 1477224663142154308) (lf 131407411994799) (lf 16644104312)) (node (lf 55528088969221) (lf 123709085524113) (lf 17249042656) (lf 12214460470))) (node (node (lf 1122313) (lf 11745452199) (lf 6510338139) (lf 3408201)) (node (lf 82814444134824463330082835) (lf 516129) (lf 8781695141208057757862) (lf 3506545)) (node (lf 2214846487) (lf 745549) (lf 811091) (lf 136349643374616)) (node (lf 56627600613411) (lf 1531274456545771588) (lf 3211529) (lf 15436562534))) (node (node (lf 110511187370117) (lf 450611) (lf 1585320401323032608) (lf 3391829)) (node (lf 1677910035) (lf 42336097181701) (lf 1049465172316979368) (lf 3383707)) (node (lf 2214797329) (lf 6241755205) (lf 3080313) (lf 2064540)) (node (lf 6715398561535624495238) (lf 188022797254678) (lf 3408153) (lf 16644595832)))) (node (node (node (node (lf 1335429) (lf 16644694136) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 14832853147) (lf 3522857)) (node (lf 1302673) (lf 135801968320663) (lf 1876069) (lf 3440993)) (node (lf 119307817394327) (lf 8412670172895966150788) (lf 139104127590573) (lf 13422362631)) (node (lf 11476967587) (lf 1958095) (lf 140754468831452) (lf 1409103))) (node (node (node (lf 11074117765) (lf 16913317990) (lf 11074117765) (lf 11074117765)) (lf 1062946280693907620) (lf 123709890928797) (lf 3408193)) (node (lf 10805715085) (lf 12752216218) (lf 1062975421309026468) (lf 3539303)) (node (lf 102815008776339) (lf 119310502125765) (lf 7449976913) (lf 92369177608216)) (node (lf 125905424130211) (lf 696403) (lf 3195139) (lf 125356540198966))) (node (node (lf 22541666164741) (lf 16040452263) (lf 778331) (lf 3539273)) (node (lf 115459056910483) (lf 1597507) (lf 136904835916005) (lf 3252619)) (node (lf 6375596055) (lf 1794253) (lf 2023651) (lf 12215091254)) (node (lf 56628540137507) (lf 1531274456545656852) (lf 3211535) (lf 13423370312))) (node (node (lf 110512261177481) (lf 3691405331) (lf 141302345441441) (lf 3539285)) (node (lf 3691175955) (lf 97926090784102505085681668) (lf 7449960547) (lf 3506559)) (node (lf 10625756950164884619280) (lf 14832771277) (lf 136905775456473) (lf 11274838056)) (node (lf 26940786663461) (lf 136904298930389) (lf 3522841) (lf 13893173320)))) (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 53332555817045) (lf 3424565)) (node (lf 1433735) (lf 1107986675685179542) (lf 59930162274341) (lf 3539297)) (node (lf 828750302635278472) (lf 927851487757353094) (lf 1067481769849749676) (lf 14227767303)) (node (lf 15235113123) (lf 6510223437) (lf 7449862207) (lf 15302230116))) (node (node (lf 73735) (lf 1433647) (lf 139103053717709) (lf 3522881)) (node (lf 14026940553) (lf 4228309023) (lf 61029808136231) (lf 3195245)) (node (lf 121506572230797) (lf 128107132035269) (lf 202317522370640) (lf 10201096216)) (node (lf 125905424130181) (lf 679955) (lf 3326211) (lf 1523779))) (node (node (lf 40134926016521) (lf 401455) (lf 1843297) (lf 3260747)) (node (lf 1677893637) (lf 811075) (lf 136904835915945) (lf 3449251)) (node (lf 14966595743) (lf 1794243) (lf 16712130791) (lf 13423050824)) (node (lf 88859811120685952352403462) (lf 121510599237829) (lf 3326223) (lf 14228676692))) (node (node (lf 86321394720901) (lf 169328146415636) (lf 1859683) (lf 3473751)) (node (lf 100615582834835) (lf 112713432342661) (lf 15906726059) (lf 1277959)) (node (lf 88521223381137) (lf 15906611405) (lf 141303956054201) (lf 13892911144)) (node (lf 1333091880732508168) (lf 136903762026649) (lf 3244321) (lf 126457259802696)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 123709890978005) (lf 3359031)) (node (lf 927837191354318982) (lf 136901614297241) (lf 13134568224772871192612) (lf 3457381)) (node (lf 7969822190145161576584) (lf 44535120453701) (lf 909359) (lf 15301927012)) (node (lf 55528088969251) (lf 6510223377) (lf 210014103650366) (lf 12483739702))) (node (node (lf 1122439) (lf 11879702699) (lf 9298167940976811344076) (lf 3211591)) (node (lf 7674638256168252833928) (lf 105015911309487) (lf 1612349146650951718) (lf 3408241)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 202317387923504) (lf 13892780056)) (node (lf 1026915284114751620) (lf 981901281160872082) (lf 3482023) (lf 1695930))) (node (node (lf 79791760605864921497911300) (lf 97318524526761) (lf 1585320401457348688) (lf 3211601)) (node (lf 10182981044251920580612) (lf 1859779) (lf 128108474212521) (lf 3187075)) (node (lf 14966841503) (lf 1679437) (lf 3080313) (lf 15033663584)) (node (lf 100617059377319) (lf 120960574963908) (lf 3227927) (lf 15302418532))) (node (node (lf 112710479093893) (lf 1396149973036711958) (lf 7181492323) (lf 3490139)) (node (lf 1253401) (lf 125908377247941) (lf 1941613) (lf 1409031)) (node (lf 1008894837821505680) (lf 1695823) (lf 1121531562716496056) (lf 126455112319016)) (node (lf 6789194545579406164104) (lf 136903761928345) (lf 3211559) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 6241869907) (lf 3424553)) (node (lf 385055) (lf 135802505339063) (lf 15504007331) (lf 3318163)) (node (lf 1261021641035644936) (lf 7822338331541218279556) (lf 130307900350637) (lf 1523847)) (node (lf 2886000675) (lf 1712335) (lf 17181941996) (lf 1409091))) (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (lf 130304007577765) (lf 139103053766813) (lf 3522871)) (node (lf 5436088337) (lf 105015911211163) (lf 1062977070778040516) (lf 3424615)) (node (lf 102815008792731) (lf 1477220814650114056) (lf 131407344877774) (lf 2064391)) (node (lf 6778298373) (lf 1008921229322191048) (lf 17249009888) (lf 13893025846))) (node (node (lf 13745036271621) (lf 12819226795) (lf 794719) (lf 3424585)) (node (lf 10403111059) (lf 4228259873) (lf 9076843046387410583718) (lf 3539313)) (node (lf 4228128799) (lf 12175328519692063703106) (lf 811059) (lf 16912678936)) (node (lf 30239724216359) (lf 1531274456545771540) (lf 3227913) (lf 16644522104))) (node (node (lf 110512261111941) (lf 417827) (lf 141302345490649) (lf 3424597)) (node (lf 30238650343447) (lf 55531042054213) (lf 1117020815994978472) (lf 3408255)) (node (lf 53328528744465) (lf 7315497029) (lf 141303956300009) (lf 11544100904)) (node (lf 8486285992611741450374) (lf 188021991850006) (lf 3424537) (lf 2064451)))) (node (node (node (node (lf 1597573) (lf 2064463) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 14698569883) (lf 3195179)) (node (lf 1433745) (lf 855785096552431766) (lf 59930162520133) (lf 3473761)) (node (lf 119307280507017) (lf 1630279) (lf 130307497500845) (lf 13422878792)) (node (lf 15235063971) (lf 1712209) (lf 8255299679) (lf 1695916))) (node (node (node (lf 13221601413) (lf 16913465464) (lf 13221601413) (lf 13221601413)) (lf 1062946280693907596) (lf 139103322218701) (lf 3440961)) (node (lf 11879456909) (lf 12550750362) (lf 1062977070777794724) (lf 3391851)) (node (lf 981871590655615122) (lf 110514274869385) (lf 7449976881) (lf 11543969816)) (node (lf 125905692565667) (lf 6107603027) (lf 3227907) (lf 126456051843126))) (node (node (lf 40133852209157) (lf 16040583343) (lf 778271) (lf 3162443)) (node (lf 1677893651) (lf 565315) (lf 128108608659657) (lf 3375481)) (node (lf 10805829787) (lf 1925325) (lf 2023635) (lf 1523868)) (node (lf 56628540203047) (lf 121510599237843) (lf 3244303) (lf 1695811))) (node (node (lf 110512261243017) (lf 417829) (lf 141302345375905) (lf 3359063)) (node (lf 3691241495) (lf 97926681079912863791333380) (lf 109412288176133265261609002) (lf 3539327)) (node (lf 88521357631641) (lf 15906513101) (lf 136905775325369) (lf 13087604776)) (node (lf 26940786647049) (lf 123709622493337) (lf 3195163) (lf 116561655005256)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 53332555767885) (lf 3473717)) (node (lf 1433759) (lf 1107989974220062870) (lf 1603340847750594628) (lf 3375461)) (node (lf 972865490711134344) (lf 8486430125394151096454) (lf 1957999) (lf 14228185172)) (node (lf 1017906985415508131) (lf 6510223433) (lf 210014909087838) (lf 15436447846))) (node (node (lf 188423) (lf 3288719399) (lf 121510330736797) (lf 3547567)) (node (lf 11879587985) (lf 516151) (lf 1612349146651181126) (lf 3309933)) (node (lf 87971467575436) (lf 128107668971721) (lf 202317522370608) (lf 13087473688)) (node (lf 125905692565637) (lf 14698586323) (lf 3350935) (lf 1597626))) (node (node (lf 40134926082057) (lf 3288670225) (lf 53332690051153) (lf 3293515)) (node (lf 46730922074117) (lf 1614019) (lf 128108608430249) (lf 3473785)) (node (lf 10671579287) (lf 1925315) (lf 16712130743) (lf 1278031)) (node (lf 96218610196643) (lf 990910679573217476) (lf 3522835) (lf 15033172035))) (node (node (lf 95117487743109) (lf 1499191) (lf 6913040483) (lf 3490135)) (node (lf 100615985504407) (lf 125908377215173) (lf 16040943787) (lf 1278087)) (node (lf 123705863938201) (lf 14832738445) (lf 1153058410315186392) (lf 116559507521576)) (node (lf 1333091880732491784) (lf 136904298930377) (lf 3326241) (lf 136352864600136)))) (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 97318390292645) (lf 139103322218715) (lf 3408183)) (node (lf 1187857) (lf 136901614182553) (lf 1603340847750348836) (lf 3506533)) (node (lf 972878685320454280) (lf 40136939708425) (lf 7449960551) (lf 15435874311)) (node (lf 6778298403) (lf 101553310987325458780586000) (lf 141304224751841) (lf 12214362166))) (node (node (lf 1237127) (lf 11879702695) (lf 8265136760400524181660) (lf 3227975)) (node (lf 1543675923) (lf 105015911309471) (lf 128108608643239) (lf 3441009)) (node (lf 120956816408716) (lf 8560262138234951729288) (lf 1007715) (lf 116558433779736)) (node (lf 1368103) (lf 1744981) (lf 3514795) (lf 14228602964))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 1585320401457348640) (lf 3244369)) (node (lf 1237015) (lf 1613893) (lf 136904835670185) (lf 3219847)) (node (lf 1318945) (lf 5436448837) (lf 3080313) (lf 15302099044)) (node (lf 127005875314855) (lf 120960776315076) (lf 3277079) (lf 15435874371))) (node (node (lf 112711552966797) (lf 1396146124410372118) (lf 15504023779) (lf 3178845)) (node (lf 13745439023113) (lf 117111747289221) (lf 7315742821) (lf 1409159)) (node (lf 1008894837821472912) (lf 663631) (lf 1153058409375531192) (lf 136350717116456)) (node (lf 8560118009301034123428) (lf 1117015867454554312) (lf 3227943) (lf 15033172047))))) (node (node (node (node (node (lf 1106053) (lf 15436734566) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 9961593105864873607174) (lf 105015642742935) (lf 15772442787) (lf 3375457)) (node (lf 1261025489527685128) (lf 8412634141899923931268) (lf 139104127639725) (lf 1105987)) (node (lf 6644097059) (lf 1695943) (lf 17181941980) (lf 1597612))) (node (node (node (lf 11074084997) (lf 16913301604) (lf 11074084997) (lf 11074084997)) (lf 130303739076749) (lf 123709890928845) (lf 3350935)) (node (lf 5436219409) (lf 104466155389082) (lf 1062977070778040484) (lf 3457383)) (node (lf 102814874558611) (lf 1477224663142154248) (lf 131407344681134) (lf 2064519)) (node (lf 10773348921001831055364) (lf 1008921229322190992) (lf 3162371) (lf 116560447045686))) (node (node (lf 22541129293829) (lf 16040452267) (lf 6510338079) (lf 3457353)) (node (lf 14161207443) (lf 401441) (lf 9076870068535266164902) (lf 3359091)) (node (lf 6375612447) (lf 1695949) (lf 679987) (lf 11275567144)) (node (lf 56628003282983) (lf 1531270608053633044) (lf 3326217) (lf 2064570))) (node (node (lf 92919001391241) (lf 417811) (lf 141302345490593) (lf 3473749)) (node (lf 2080579607) (lf 55531042086981) (lf 1925227) (lf 3441023)) (node (lf 6509830169) (lf 7315628109) (lf 141303956299993) (lf 100066832859176)) (node (lf 8486322024707295297670) (lf 188022797156374) (lf 3473689) (lf 2064579)))) (node (node (node (node (lf 1204359) (lf 2064591) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 999920078253867162) (lf 3375413)) (node (lf 1695889) (lf 1107989974287311014) (lf 59930162520101) (lf 3490145)) (node (lf 119307817394313) (lf 6912811079) (lf 139104127393965) (lf 1695751)) (node (lf 11476983971) (lf 53331750395977) (lf 8255299647) (lf 14228488276))) (node (node (lf 13221798021) (lf 1062944631225090188) (lf 123709890863261) (lf 3473729)) (node (lf 10805715081) (lf 104466155389082) (lf 1892455) (lf 3457387)) (node (lf 88521223397517) (lf 128107132035271) (lf 7449747505) (lf 100065759117336)) (node (lf 95119098552453) (lf 5704933395) (lf 3252619) (lf 136351656640566))) (node (node (lf 40134925950981) (lf 1450033) (lf 123160269275294) (lf 3195211)) (node (lf 46730922074131) (lf 581699) (lf 128108608659625) (lf 3408249)) (node (lf 10805829783) (lf 1794255) (lf 1859795) (lf 1278019)) (node (lf 88858040197222780681601030) (lf 119311307530437) (lf 3260687) (lf 1695939))) (node (node (lf 6198790635083801870468) (lf 417813) (lf 9445746397716005191888) (lf 3408215)) (node (lf 84022336846697872777953286) (lf 117111747322053) (lf 16040960235) (lf 10200743943)) (node (lf 123705863954589) (lf 14832738501) (lf 141303956185305) (lf 109962437656616)) (node (lf 1333091880732508196) (lf 136903762026697) (lf 3178785) (lf 123158724870216)))) (node (node (node (node (lf 1597603) (lf 136353669906516) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 1567305453124927564) (lf 3506485)) (node (lf 1695903) (lf 101717107875993) (lf 1603340847750594596) (lf 3391845)) (node (lf 972878685320454294) (lf 1035941177349128326) (lf 909419) (lf 15033171975)) (node (lf 1351717) (lf 53331750363153) (lf 210014909087806) (lf 16644407416))) (node (node (lf 319495) (lf 7449485359) (lf 139103053717661) (lf 3178821)) (node (lf 14027071633) (lf 516143) (lf 1612349146651181094) (lf 3285391)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 1657385143260282928) (lf 109961363914776)) (node (lf 774711505958748292) (lf 14295916691) (lf 3416479) (lf 13423296584))) (node (node (lf 79790579942186610048679940) (lf 401449) (lf 53332690051105) (lf 3342667)) (node (lf 5704458261) (lf 1630403) (lf 136904835899593) (lf 3506553)) (node (lf 12819095707) (lf 1925339) (lf 16577781943) (lf 1695900)) (node (lf 100616656707747) (lf 120960776315090) (lf 3178773) (lf 15033983072))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 7181475939) (lf 3539287)) (node (lf 711652314142883974) (lf 117111478853765) (lf 15772442795) (lf 11274616839)) (node (lf 123705863938193) (lf 15906480269) (lf 1153058410315186360) (lf 123156577386536)) (node (lf 101716705222823) (lf 123709622395033) (lf 3178789) (lf 16913072200)))) (node (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (lf 95119232770189) (lf 123709890977949) (lf 3424567)) (node (lf 2214731785) (lf 101717040758936) (lf 128108474425541) (lf 3539301)) (node (lf 1269787) (lf 44535120453641) (lf 7449960495) (lf 15436144742)) (node (lf 2751766533) (lf 123709085556937) (lf 17249042680) (lf 13087719478))) (node (node (lf 1368199) (lf 12819243183) (lf 1826911) (lf 3342663)) (node (lf 1812127763) (lf 105015575691422) (lf 9076870068535266394310) (lf 3457393)) (node (lf 120957017759884) (lf 8560262142083443769480) (lf 1007699) (lf 123155503644696)) (node (lf 25841275035683) (lf 46734814781461) (lf 3547567) (lf 15033909344))) (node (node (lf 92918464454789) (lf 97318457409680) (lf 12986944728738600452128) (lf 3342673)) (node (lf 17044108140563) (lf 46734412161093) (lf 1117020816129425608) (lf 3416479)) (node (lf 2214846489) (lf 6241787981) (lf 3080313) (lf 15436316774)) (node (lf 127005875298467) (lf 6375923735) (lf 3326231) (lf 15436636262))) (node (node (lf 918828891648401540) (lf 1396149973036613654) (lf 15772459235) (lf 3195229)) (node (lf 18143619768329) (lf 125907840311429) (lf 7315693645) (lf 12214255623)) (node (lf 1335331) (lf 647239) (lf 1007723) (lf 16912810024)) (node (lf 8560081976655523119240) (lf 1117012018828214424) (lf 3309863) (lf 15034081376))))) (node (node (node (node (node (lf 1204357) (lf 16643981391) (lf 1204357) (lf 1204357)) (lf 163830319898658) (lf 14832853203) (lf 3506473)) (node (lf 1187975) (lf 135802505322647) (lf 8634112179769926238370) (lf 3408225)) (node (lf 1261025489527668744) (lf 8412670170696942895236) (lf 139104127590605) (lf 1597575)) (node (lf 11208532131) (lf 1827023) (lf 16980476124) (lf 13423181896))) (node (node (node (lf 13221568645) (lf 136354877866086) (lf 13221568645) (lf 13221568645)) (lf 792728653582860428) (lf 139103322218709) (lf 3375425)) (node (lf 9731940489) (lf 12752216234) (lf 1044961022799544484) (lf 3506535)) (node (lf 120409073885339) (lf 1477224663142137864) (lf 131407076245678) (lf 10470227992)) (node (lf 95119098552483) (lf 1728595) (lf 3187075) (lf 123157516910646))) (node (node (lf 40133315338245) (lf 12819226791) (lf 6510338079) (lf 3490121)) (node (lf 14161240211) (lf 175926021586976) (lf 9076870067985174806694) (lf 3391859)) (node (lf 4228112407) (lf 1679555) (lf 1666398938913718322) (lf 1409180)) (node (lf 56628540153895) (lf 12544200348022960848916) (lf 3162383) (lf 13422362691))) (node (node (lf 110511187435657) (lf 3691405347) (lf 141302345474257) (lf 3490133)) (node (lf 3691192343) (lf 55531042021381) (lf 7449976939) (lf 3473791)) (node (lf 6509830161) (lf 14027432133) (lf 141303956299961) (lf 12483625000)) (node (lf 1384489) (lf 123709622493385) (lf 3490073) (lf 13422420040)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 1810525) (lf 3391797)) (node (lf 1302663) (lf 1107989974287310998) (lf 55531981545509) (lf 3514795)) (node (lf 119309428072601) (lf 98531217785703672605851654) (lf 1135037413930598604) (lf 1695879)) (node (lf 15235080355) (lf 5436448841) (lf 8255168575) (lf 15033794656))) (node (node (lf 882795696314450053) (lf 1062946280693858444) (lf 139103322218653) (lf 3506497)) (node (lf 11879456905) (lf 1564735) (lf 56631493189671) (lf 3178861)) (node (lf 121506840682651) (lf 119310502125705) (lf 7315529777) (lf 12483493912)) (node (lf 125905692598437) (lf 745555) (lf 3285391) (lf 16912924726))) (node (node (lf 22541666230281) (lf 3288719401) (lf 122610177917086) (lf 3244363)) (node (lf 5704425491) (lf 680003) (lf 136904835915977) (lf 3424633)) (node (lf 12819112095) (lf 1925327) (lf 16510632146) (lf 1597596)) (node (lf 88859811084653856798556166) (lf 121510330785989) (lf 3293455) (lf 14227767363))) (node (node (lf 7379382255801213173892) (lf 303125) (lf 8302034753247350751392) (lf 3424599)) (node (lf 87421443301523) (lf 125907840344261) (lf 15906726115) (lf 10201653272)) (node (lf 123705863954585) (lf 15906480325) (lf 141303956185273) (lf 11274936360)) (node (lf 1333088032240467976) (lf 119311307448473) (lf 3211553) (lf 125357748158536)))) (node (node (node (node (lf 873787397950718084) (lf 16913170516) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 1567303803656110156) (lf 3522869)) (node (lf 1695919) (lf 136901614297257) (lf 1603336999258325028) (lf 3424613)) (node (lf 972878684850667656) (lf 1646665) (lf 909415) (lf 15033491552)) (node (lf 2751766563) (lf 5436416017) (lf 210014908956734) (lf 2064556))) (node (node (lf 581639) (lf 7449468967) (lf 139103053652125) (lf 3227973)) (node (lf 14027202705) (lf 516127) (lf 1612345298024710182) (lf 3375473)) (node (lf 120957017759898) (lf 7969930299079227113608) (lf 202317522141232) (lf 10201194520)) (node (lf 1026913085091496068) (lf 14698569875) (lf 3449251) (lf 1523791))) (node (node (lf 79791760533807327459983364) (lf 401425) (lf 53332689952801) (lf 3178833)) (node (lf 5704425477) (lf 1728707) (lf 136904835899561) (lf 3539321)) (node (lf 12819095703) (lf 1053962173398220994) (lf 2039929) (lf 14228357204)) (node (lf 127004935774371) (lf 118761551708356) (lf 3211543) (lf 15301640259))) (node (node (lf 95118293049477) (lf 1396149973036711974) (lf 6778806307) (lf 3359067)) (node (lf 819742003734659206) (lf 125907571875973) (lf 1071986469458690218) (lf 11275395112)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 1153058410315055288) (lf 125355600674856)) (node (lf 128104447402121) (lf 136904298930329) (lf 3227941) (lf 14227767375)))) (node (node (node (node (lf 4630585349) (lf 16913268832) (lf 4630585349) (lf 4630585349)) (lf 130303739125925) (lf 139103053766869) (lf 3473719)) (node (lf 3288473609) (lf 136351858475176) (lf 130307766132933) (lf 3359079)) (node (lf 155033153003538) (lf 44535120437257) (lf 7449927727) (lf 16643981319)) (node (lf 6778331173) (lf 123709085556881) (lf 141304157634784) (lf 109963377180726))) (node (node (lf 1630343) (lf 16040468655) (lf 6510338139) (lf 3375433)) (node (lf 3422740499) (lf 516145) (lf 9076870068535266394278) (lf 3482023)) (node (lf 1302559) (lf 8560262142083443753096) (lf 1007667) (lf 125354526933016)) (node (lf 30239321546787) (lf 51132995510293) (lf 3178761) (lf 15302344804))) (node (node (lf 92919001325701) (lf 97318457376912) (lf 1585320401457250336) (lf 3375445)) (node (lf 30238247673875) (lf 55530505183301) (lf 1117020816129425576) (lf 3359103)) (node (lf 6509830175) (lf 7315529805) (lf 3080313) (lf 16644276344)) (node (lf 127005875364007) (lf 188022797254726) (lf 3375385) (lf 16643981379))) (node (node (lf 385041) (lf 105015777091751) (lf 15369789603) (lf 3244381)) (node (lf 18143619751945) (lf 125908377182341) (lf 1639370194860933196) (lf 12214919222)) (node (lf 2617548835) (lf 778319) (lf 1007707) (lf 12215222326)) (node (lf 8560118005452542083208) (lf 1794139) (lf 3375401) (lf 15301640271))))))
set_option maxRecDepth 524288 in
private def p1936521 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc26584a6924f06c417f84a68c970ecc1e945a78b4e192c1a149218a2e247e2218598923b11cc24a41c984f209dc07481cb039216b248bc6db0b51244612b83990a71242618a84d30621091627685250496091415349078566145c41848f5813e027416348e187520f8242bc473096920e629f85968cc7067c41145b58da2198a023c14d11c101161fa8910808716d442b804500861ca4023876d01b6026c00e801b003e010441c87450aae1bdc3b8829f0ece22ac3b148398e8a1bdc3b887670ec6045c41c88ab914a026434ac20911e916d602288570032010400f801b003a026c04e809f0142011c3b680430e521df43bd86f70ee21a5414c876504c21d14138860f0b6a1d9c3b18629058e0abc15382a90412241a34ac3f90ee21dac45584cf09aa1de43bb8473092e1a542da86b9122d22de28b8530915f049445148578086215c00c80410036007404d809d013e011c39a801f014222bc45b874091fb231c29c464d8c9a0d0a45bc7390dde1c9c397872b116e048c04c820911f21cb447ac2b9054d22de377873905560aa447a82090c5202642da82bb0c1e236439648af8e721bbc39987270e861cbc39588af0e7610d42c385050a1a0d5c09382ab1202088409c48af89b622bc14b8908915f0eec39c8733115e0fcc45d891d0e7922be47288fd1181215e45b80db008e026c00e801b0082006442b8751115e0a5447c879e915f1ed43e4870b0fd21e1c48f811090af215c45b80db013e027404d801d0036007c02088ae923f05ac04c825904122404092812d1241241e091809891e3168c2c248af915e0a5441c88f1120e1bfa478c8af052a247c47888f90f4523c64938099120e23c43bf492782d6044a492c20b055524864908016923f22bc14a89070f3124460b98112915f045c1f7891f1072246445288af114d229609182bb055120e648883ef11761e9441c88a4923f22bc3dd4857916e036c04f809d0136007400d801f0082006442b45b38b66195248bc5170a6d242e221859690af242c14a874f0de61d543a488d90c1e16d4314874b0e8e247c04c8917054e0aa410588569247052c480491f84120a9c48bc2af058d23c610488f1054d242e08b83ef115e1d5a480c2a90556053c480490384b2026245bc0db01420274023801b003e010445b87f30536242c3f5811707ee247c3f648b781b6027c04e801d0036010445b8903052a241c3d6490381b601044508041003e006c04e80db122e22dc481881d0142247c40a4921834e089a48fc8bb123b19842da86871237110c22f4917808e245c3a8491983b20ae4145457b8536136c2bd491781b601043af88b7853622da48ac3ef0225244e2a683d491eb23d4163491191e61982487c0db121b010408b48998402061c101469f91321a7a485c3f1022d219643283c492131cb4483c261056609c4458c8b1058d22ae45588fd11ca236a482c5530af115ee1fc857a92070fd40b981189203090c04c48ff835207fa47ec8c911a622ac47588e5807e239247dc47b094523e62ad88399072236247bc509094923d615782a90e5d23ce2da86cd0ab923c6157885491df076c0ff48ed87ee22aa475c8c906760cf417783a491d316e436948af8aba0ea445748e79076156a472c57911c7154418a48db91b62302470c46b02f1237e0d3825903a607f246ec1d50521236e19e833b05da0e9246cc26104e1235e239849691ab005c469c2d305aa0cea34cc6990d7e1992468c1d50515233e11e88cd829e0262465c5b90c2523261c18385067920ee41d8694918f1ae4462c6dd0d29230e1d983d491830cf419d8367061122fe23085b78b6e1a2245ec54d07ad22ee1d483c4917316dc367855a90ab0b1c318c8550c6117ae36d85ea916f0fe408b4887910e198245ac6950b6a18a416348b38a12160a458c8370c51182e36d860a915f0f14456c8410d991f463e880169157166c2bd48a987f20fbc40a48a78e261fe404c48a587f20fbc2ae881491470ed406446978da21a5a3d9c7b30e06005a450c3ef022d227e2a884c90ae5227636f86849137212c2ff48998dc21ada44bc1010c33186437085de912b02141a185c90db61932449c28d0522055c07a489188520f52447c4350b09223621383d4911718bc346c68f0d1922261f88578910f1b7434348858a66164c441c6df0d6d1a8e36886a28c4716f4311488189ae129243fc6930dbf1b8436f487d8d461b44372487b8da21b3a43cc47b099a12fa43bc5170a6521d6221845a90e710d42c348718dca1876368861c90df0f84436c6e510d71b4433748698766153a433c165058d185e2de861690cb16ec30a4863876a0f52430c17701311b16362854690bf021402c85c70db216fa42ec075045d216e31e85d1810a16cc2e8485980ea026242bc129002d21562af85bd0dad210e16d83c48ccf210c1e145bb8b76199a10cc22f0456062410c485385320fc42bb485190961b2a427c6e10d3d2136313884b8dc21862424c6d10c5516b600180850b521b6c2e445ab800616b42d548478d7e1a62422c5bd0c61210e31488418dba198241fc003068616ac364864e8c2316dc308483d824e0aaa41dc6dd0d9920e636688378dba183a41ac2a3045520ce0ba816d01310d4e1a980169063071c25a84458a8609da158c0eb088a0ac4417c3e10a8a09e2416c2f307a5) (q (ReplayFast.packedGroup 6 0xaa23e8c3a101711f3641b861a8f9311f42a7479d8442087c017478584c609942d5476b86e20dbc1ec474f82460aec1524733876a03bc09480c88e3303dc08847138e8a067c3ad470784c209e2382c26104ed1306260854909891bee3fc820b041e002c37bc0130db11bce16983d88ddf0824105862501311b8647588d28dbb023c49146db870a239200bc717002d1afe39286be8d7b1bbc35e46b18e421ac2356c6ff0d591b6638987d08d571c7435546a58de61a92347c7190d1d1a0e37b86828cfb1bec33e46798e1619e2368c38512110d5e387835685ab00fc16a42c98e0a0b22364c24b11b51b1e1c288e2862b0e1418a4311870a0c42189c385062518963878624861f0df4166830e86af1c1c1ab4015802a0d5a005c00b06ad004e0098356802f1f5400b46bf8fca005a35ec733002d1ac63f080168d5b1e7400b46ab8fba005a352c74f002d1a3e3ec80168d071dac00b467d8f0a005a33cc7c9002d18963e6801686a30d4400b42d585aa005a164c2c9002d0b5e16b8016868f0d1c00b42d385a6005a16cc2d9002d000e31280028be718942f945dd8c4a17722e2c6250b890d0e3418342810b1a0c04245fb8d9217ea2fbc6c90bed176636485d88c771b2431d464d8db619322d4c6db0b5119de36d86b08c671b6c33e45c78db2171a060c6330181182631986088c871b4432145478dba151a2e7c6dd0b9d172e34785ca8ce71a3c33946478d1e191a275c6bf09d5194e35f86bc8c8b1afc35245d38d7e1912202c6e10809151e363854689d71ab427545cf8d5613aa202c6770809172e33c84048687194c1a140c18ba60302042c5cf0109171e2e380848b63172c04240038b62000a46dc4ed0a49234e46988da931300cc4c4493f801624fa122c3890489248e04a89229183234c460485f8062217a472c2d511c926561d98994928314144a0490985aa2422023c0b5008d074601a81d0839b00d40e640ed806603b20e7c035039d0bae16582ea85d30b2c17440598062016202bc03100ad01560188054861f00dc187439b86f60e6a471c2d511c50c0e169830280db00e4036406f807201ba1d2c38307490e8e1c183a281eb00ec07a40f7807603da0f1c03d03c5078601e81e083cb00f40f243b985ae0ee2180c2d306010c161698304860f0b4c18345238712148a292c3890a49149e1c48526890f0b64243444f870e113a226c38708990c5616a831486230b54188431385aa0c4a4fbc51710ad27d61d480e707c117362e68084922f000c48b85d68b5316a400149f380ba07e24f8c5550a9d08361068228919f02cc46749ef892a150c13849ed84b60262362c6e10d8927ae06785ac93d3082c15349e785b60f024f2c6df0d95278e151822686e70dc41b9822a93c300ec01c811092b309bc4ac811a93bf00ec01e828a93631ee44d849dd841e0a9a479c729033e1cfa307c0d511e6183a4edc44b089222524ecc3bd078116ce1a185b30be517b62f6808493af116418c83de8bdb171c36c85ec93ab06bc25549d38a2e1f024e8c5a70c691ad606d80410225173635a85cc939f067c3c849cd84c224ea204c4090551272e22187bc939301d4099430985a60c224e3c03b00721bcc02286ee915b0ea4456855c8c0b09c430281ec938b01dc0d6822c877b15041de849693870ea41e149c187120e1426249bf887203224dec0db07c126ee01e803f098926e633586ca936f0ea41f149b5872614e24d9c47b0979175603185d493631c0c04c49af834e082c11349ad8416064a4d5c3af087e0f7a4d4c07502e204f22d2c6d90b4a000a31bc6c90c6d269e11982768d9f14dc36786d10d75269626584bc8b871b242e149a387f2136c035833e915b22b41e0466f86420f7c335863e8b6f16dc3374439826e04cc20383730871268642785fe8cab19541a1499f8b4215da4cec19f03e5266e239893512c612524ccc4f90b0d265e21a83d4932b107c206499388520f9c1ed4325872a0c92466c291051e091c46648bf8726158445f86ce93230354083498f87520b8c1e28699092526361fc84db00d60cea4c0c0411301262e29e83c29313038c06f85ac930f067c46c498583760a424c1c2e312c1198627c84a88c1f183c33088cb84e215141e14605919618124c0c1bb03e125fe0ea889292fb039c13c45e9861a12da2f1c6d10bc516f62de85e88b931724042497b861a25e623984b292ef133c2b9497580f608b2474c8e90c0916e62dc860492e7021432b86d90b8d25c6286894692df076c146496d8752157c45683c28c071b44301484983e60b1c424860292d70e4c230464f8c9e0d0a4b4c16504aa014c0f98967820e259630286bf0bc9258e462860092c311cc249495f87f215e24aec2e30935256e14b828e92b301040f9495782ca04024aac4970a820f124a9c2e307912546157828c929f13542b9494d80f604f24a5c0d5078925261ba813c8ca3075414645af868616bc328494780f608ba2f3c68f0bcd251642485e29287144c18584c69283083c116493f924e06c40ff84a5094e0dbc013830290c305bc430493d87260c9249dc1c704ed24e626681fa926f00cc01a827a926b071c0f649338a9e0ab41d98153025524c60e381ee9257107c495466b8dc219aa497c409025524b626b85d5836207fa06cc00301b2169436c85d492570ecc1ec492988f6) (ReplayFast.packedGroup 6 0xb1c42687069117222c1634b27872614da592c1650e5e0fc41ea49778aa20fb44bb4b158f7216142868b1486e30dc42c24b23881e1612590c4f90b052c7e34f84b2963b12cc35386a30ce61b941ef8b1b8a7a2b3a58cc19f09292c5e3df8195146614243c04b158846280a589c2e314a12c4621785848d331a641e04afd95fa2c2c3dc842b085e106c5018b0f8a0a1d1a586c60914252c2e2cd858294a303545284b09861a28aa583c16504aa014c1c981070bca178c329862b0d1214dc163859108bd2ade2898517156e1f0251cc3e114720402582c549031e15e40fd81ff07da02bc0374ad7861a2b5a581c6730d4d2c06159897c95ff109c57ec59b0b092bee0298af983e625940824a37946e14e257bc25514252bd60d581b306a52bce23d84c295e311ec5654aef8ca618b2572c24115c92bb60688865020e178441b884104e2008c4a54aeb834609c2432c01d003e2192574c7d513d21afa573c97d159227d2572c18d042d2b4e569845e95c709841598278931f0b8c239830d131e22ec32f8665109e174c259852906412b8616d833694a3067c52885430a822196432827095bf06ec4a84add8c76193a528c19f14a12b6e0e3893b09722b66322861e907f14fc2ca43b1875e0ec441f4269842a064a070c0e501c216b2133c26704d216a256bcad70a86150449d8ac907bd2b5e0e384b70d521a9c3118673127615141ef48bd85e622f42534ad5910614c2569c5e30d112b463298538959f110c2c94acd8792297c16e88949597154426184bd049309240f04ac98ce61882563c8830a6d21c6438897c958b01d409e49e593ca165a561c237046a07b2560c541096d2afe0dd828c957b193c23b85aa95771bc43a688949573112c44a4ab78aaa120c0ee84be92ab231442082e70342255255ac37b06fe1162559c2cf05960f0232bc6570735066623b8198899711ec26584a495631e2437c878311291816302876693fb09dc4fe82788c0b18143e24aaf82c216c2556c049034207ca555c1f302fe07c2554c23703e129c65308a71154f13f43264aa589fa13ec248865500060eb406683c4954714cc29c823712e725cc1cd4aa18a2613da54fc80d002a002c00986be8c0b18143dd4a9b887a165a37bc7f90ded181630285849523036c4c24605952218120ccc19909292a4639780d50aba1b5c2de8a7d0da6194c36688410d961b7c3db87b10e02155c12a85a308a22a6c547815d133214e42998a910a2a14642e48a810c9a2a762bf85969537157436b85bd14fa1b4c32986cd108218243db870113320ad412a85390a662a4428b82b70566095452285d10bf619741cd8053142607c40bf81d0944714e451183990b912a6653c83c315072a145414a9783da00740f84a958822116a549c37b070214da548c35d06b60f22547c25510a92a3616b82d90a9d2a2e1bd837f08bd2a2617588ba950f0e442098458950b0f0c1b083c4950716bc3408414950329e42e3867b075222ec1e18361082929fe16782cb078929f60278161020d29ee0ae8149020129e61d58401078529de22885a2880b0eac2088441080929d62e385c90c6a16a41d683c3078a0d841754143828605142cb4a7387020dfc2c94a238a7214cc1c88a2294e3298424d82e50c991816302876694df1dc4005801500261a0a302c6050f8929b651b853694d70fcc50f4a698bf60742302c6050f85299e28b859294cb117c531c52d0b31298627d84750929297e1d584110785297629b84570b31296e28a84fb0a65296617784cb0945221628b888494af12540f68471037612fa52ac8830a65294e28085868c0b18143dd46f780161bda4e8c9d105d11816302872e94a3125c34e869b0c2e16ec13885451295293e06d82929403002c5004a4d806600c408146058c0a16124b4c2db07160ce2302c59b01aa1c043d887b70f7a1e044e58a3b075203840728a4702ca09540cf896712d201240278605148a16c416385191497189c36f85988c0b18ec3c285ab04e2181430681c10cd6292618783de948f290c3df4a45856a0adc2d8496792ce2672521c5090b0d290627e8538947f05943ac4a3d8f46005400580130d5928ee1d4895707c228e633585de946f1a343604a35848e078a519c47b09921292518c4bd098609242924a2f83da07cc0dd804109860cec23882db092d28b606780d7107d28ae2c9886d07bd28a620884130ca9289e27c85130a65289646286b910ed288e28a864c944311ec2e986530a7214dc27c8513094612f416d830b0641287e2678578943b145c2ca4a1b8b6218ec1874a1985c62552014c0290279280e0058a02942f133c25f49ff801627fa50ac441088e22520b1c04f02c6041a509c05303e5281e0058a0694230eb41e146498c121922507c41308c128360e1851904ee21c42ca4a0b80ee04f2504c3911129281e00980150cf9281627c85389407005400987b29403005400986a4927b014c49e46f7802a1bda4fec1c313f927fe00a80130d6127f60df898893f714e430186ba93f3132423d8923894e12941b783029213054c06180f691cb01d411348e39032066c46dc7d30ff61c542d648d38416069c0ea81930a920a4414680f305720264032825b03f11f9607887330222246403280988fc30bfc016850f045d1f76145828f0aaa0a9c10581e28fb3277400947d5824a))) (q (ReplayFast.packedGroup 6 0x1561638aef0a69006e58a82c30ada2bf413a87bd0e021ec43db88850b1a057c0b281670e5e0fe41f887b50f760e4c1d4811f10b616c42e485c30bd6006c02a864c90b70ad428c8251158e166208fc41305ba2a1c05ec887078101562bf841108b21a14335840511c202f408f401b87520e4c2be8515159e1b8c37486e71082191c329853714da095419383c5003601522c6c7010f621edc2c6839307320e443da83f907da1cbc3dd83a915c2189c342840308b610444c2885b10d61b9454e82b714c60b1a54ec607112a0c3c2be85151455216e3da83ed0f760fe439787010f6e2a74470830f01ca216a4c2c7010f621edc28b8b190dd21b9c339864513ea23843cc80db01ca225423c898509692c6628b8921159e0adc2be889495c30e4c3da83ed0f760fe4397839107321c043d887b70cd61b7c54e88e101ca181c187851712422b3c15a8abf8afa2d32303c63d0c76174452285190b31163622f86850d221a2c425866b0dbe1824329858d0a26145c3e08abf0376181c3b3825503da14e40ca84f91466067c3df4abf8e0613041858311153b0fb43dd864387520f7a303c1bb03b61e64159883904ed163622f8691108a100c34586530d12190c2de86850dbe213c2c685990a6e0acc15b824d04aa1e643b38781153a010430387b507f20fb439789910f75181e29b82550ece14c438087b10f6e0c9c16d83630c0e1efc27d88950afe2b3a54ec201040606ec0ed81af0f82215c3df4a6d8a6e09543b382db05c6181c3df488595fa272a303c53109f227543c04403856a094416342c395fa1ef42218b1515fa09d42bc84030f6a136c3b38255099e1f0428b84d50f7e11cc54e82b5056e0abc5a087990f7a1c043d887b70586181c504857d09f62212303c57f0b261b9c3228abf09690b0e57e87bd0b1a095415a82b70e021ec43db853705861ae42c988c50afa15fc5a78b188b1b0e645364403962a2bf413a85790f7a0e4c57087c1099213443df876704aa110c201816700a2117c34886890d161824321865303e60c9c248853888072c5457e87bd04ea15e457087c109a21d9c22182550726100c34386b908b2123629c848b881e2662201cb150e022a743db8a4515fa1ef413a857915c21f0426487bf09a21d9c5a08443163e145412a8393056a0adc3d888c5080614e427e88950916123422f86850d2219ac304819f092e07cc18d89aa891b0b0454e448b8bf6150423b848b091a07440f685ff0c0e19ac323868d064e117c020805302b60f8439780db0231100e58a8701153a1edc52285fb0bb22bf43de82750af22b843e084c90f7e13443b38b4108862c7c28a858d04aa0e4c15a82b70d6e1b0c360866b0c121a3422f845902b6059439784030a8211dc1f081d101b607c402081188807231438087b10f6e2c6427e88950806151c1f080bf817e03b258fc25507260ad415b87010f621edc59382c314da1ae44628acf0a7615f42bf889509fa2cda570cb15153a2bf413a85790f7a272c28b8393056a0adc38087b10f6e0b0c2c9857d0afe29b429d8895168a1efc26b876704aa0c3458f4a6d82ce095c536845e85871ba4373868d0ca6117c1618536953b2c5457e82750af22a743b384d109b62b825a3c517143a16642be8a14968b0e4c23984fd05be22dc4638492953b2c5457e82750af22a743df84c909aa2b865a287c0953b2c5412a8afd04ea15e43de8ae1168e145c3e084cf0f6a0e4c54e891b858e18bc346891a969b15fc44a4a9d8f6e2bf43de815f162a09d42bc8ae1168e146438081670a2e1f0426787b50726145412a87b1169a14e427e8a9c96a315fc4854b4d95fa1ef40af87010f6e059c1c987b10d721b04462868d08861164207890b0a7615fc2c3889509f22cde16f849295c3095437586e30dce211430b8609118a19143298867058e1cbc0ad815f02ce2d3429b8b2707161ed426787c108e62cdc0cf899d092e01045704b4d8e021ec43db85170a321f042d884cf0f6a067c4ce8959009a2d263c2827096832c5457e82750af21ef41598b410992133c268876704aa2d243758623169a036c3834b4984aa1ef43da83930f7e0acc38087b10f6e2d2428c851516a2187c42586530c4e14e416384fd02be059c54eca15153a22525a8c3930566242c28a851904aa0acc38087b10f6e14fc2c5857f04f2036c5a686910d86117c29c815f02ce2d3e27e8894969b211443382c70e5e2d2e0ad811496930acc5a3c9cb0b312d0658a82b315fa09d42bc87c10a2e2d045a384db0ece071c25a86a90d46188c372893b0a7e28725a3c7c105662bf45a2cb3b0f692d0e020824d03f12d06159853b08e628743df86eb0dce135c3118645120e1d9a59dc5170f7a272c490830d0dd21b9c339864516752cfe240854e967b107c1ea4b378f821c0c18583130966135423987be94130e6450442758f7a1c0c2a985510d8e158c2b287990f82272c15989210dd61b9c3118645120e1d9c3de89210dd6188c3748673166a1cbc37386530c8a145c417827504ee2cdc59dc3df167315042594b3783760c343da806b067a08041c5824d0a6d09d628b854304ea12d259ac0e712fa15141f044998a821262599c4350e952cc60cf891c965f0f8429e890a965b10442098a2c965700b41814b298aa213442ba4b158f021d2c2c1850516292c7e58f8536909b) (q (ReplayFast.packedGroup 6 0x36c5a5490f861a0ea423982e3092e1a4c34d866b0c8e0f8c48783229247152449141e580be24b4101823b03c92e4e34984969723083c155404780d6046c19e8047022d1b8614d84db00d6046c37080b5067925164a281009667071c5994b8f8a96224210dcb830fdd01ce31582c6800f01cc003802d004a086c10f82a901720ddc097812a971b110c5734b8b861a2ce6335884f16720f8a5c4c5490949054e26c82f702a62dd42554af383b615545794b878a1208ba56acad50b3127ce0d689f28bab13642ea4af3899a2bca421c4710a82210c2534b5b83362d6a062c0c511272dec44942c388f612f4518834b09da0b0a188c03f06212e160ec82b905192b4627c8ad09707145c515497f802225fa1cac39502ce11825c0c125027517a623985e896ff110c4858b7d8a7a0f7a0abc29102ae0a321b6c3d707aa0db41824b7b807600f4148425d83f60cbc12e4b798a7614f425b8b0307c5017612d805d035a080a560cac107c51a7e34f853282a7018c17b83388187030c0a94183830607325bbc2b50a3e165229ac4f90a692dd61b583a4918f231c24a430986de0c225b9c51309812dc61d486a788861a9c28b81bb0b191a9e28b88570d4e1a8c06d86e5051e2dbe157892096db19ac4704b1b91320792353c4430a2e215c35386a30ce61b9458d83e093770d141c1838513760cd21e3c2cf05960f1a0a9c15301e92dae1f783da9383034402581069377009c184432f83f602bc0ff41b983b606e414684d10af226ec0ed824b145e130c01f832e9377076c26884c513760cbe18883f9112506e6268857903b62704003800d00220a44146815716d6131425f832f08f607fc10081b913db08f44f64b6b83b60316146824b05220314517854e96d311ec0d881a905aa130a197c32f062128063aa8a00817b02f422c42ad8aa211ec26484c3146212f40ee84ed09e6153c51984a3055a031c01682d696cf15442688578963b1a8c37286a70ce60f7c29e859294570c342218b1d0a76150451549e58aba0acc4f24b6583c215540f14a9b874e14f454d840c96c7090c123819296c30054009800b16bf0d5c5464b5d833e0994065827096b7124455283ab078920ee2a1883b0abd2d661c98458957b11d455e4b5783da23a42af4b558b4a18d4174483b90761252477c29511dd2d4e08d814d022d2d3e2fd85b0969b067c24d4b458f72108c21b8a029683028404e845e96770c341f245ad838606fc2d64b3785b6010419d4b3381ce0c3459983e30a8a150413d8ad9096d2cce33a86710c46191413d8543096d2cae2de86ea965315141f1489d8b2e227422d4b25819a034c2d44a55943a145c52a4b1f8ca614ca58cc4d70af1289e5198a27097d24c60e38931063612da58bc551099215e258ac04102b604422dbc5b708b12c2606d829090a7154c4294afd8aa60a5c26b857495c30a5c59443af875e112428b8b08958f0ad415b8894956f0b6c1ec4a9d89b629b61f6857894c7146428a8894945f120429248b7872622da262c4d1098903b605d80ec930b1a344eb83c08b6f16dc1ef497b833e07b24bcc51712f1241e28b897a8037006c3e2489781b6056c08c47038606141c1b68586836f0e4c22f401b95fa2c5400d856f0e0606da443c8970e0d1c0e3de83931396221c3b382550e061e6414c872f02ca014c22f886f90de1a22381c7bd0726272c443876704aa0c5c38183110e021ec43db82b30b862cec30e87c10e0a06ec2608513110716644418b26910f0a6c14b872f0f32059407382b308be1c1c31186908cf7115c29b45c7943a14ec259452d8a5a28242be85948a5319ac43586850dca29920dbc7b500362bf44e581b7061614a412a876705360a5c397879901ce0acc3838ac907c914a638187b5036e0c54256830b15fa272c00d87bd0e021ec43db85290f760ea41ef86750cda19ac435860910821a1437285c3150e0acc15b82b50f320a5c14c89850ece1cbc0f980d5009e297c54e452995fa2c544e58703036e0c54185801b0ace15c42b787bd0e021ec43db83bb110e0acc15b82b50f320a5c14c87670e5e0594483868908be116c1c583990722171c33d84170afe26ac1d78a2b0cea19b428985290c1223144c281f314ae01043df82f3067d261600d82970ece067c58b490782ca184443583e507be1514437804f009203ec070819704e1221e57e87bd0e021ec43db85c310d60f7c1d3853d0b2e1bac42282c716662c92442c435133106de58a8afd1396006c2b385710ade1ef438087b10f6e06dc14d82990ece1e6412a82b30b860acc12a86030c3a1a5c3518705120e06ec3e084c308f61efc0cf8a2e8b8718ac34486bb0dca0b1c2cc890b02be059c28c85150afe22545118a0906ca11620dbc7bd0e5e06dc12a8767052e1e6413082b301ce25f410cc6210c3a19cc3728b2e836f1ef439781650f02170c16382b30f320a5c3b3874b036e0104437868908be116c1c5840f066a009c03680ad014e04f20dbc7bd067a0cec1c5836708be0e94345808b016e01d432985370a72144c28b8ab709f21f041178219097a00b423e81b690df180c2f181070c0b09bc0f945c38e5e18ac31785e30c061a3422f845b0716103c19e8041020a039c3cc82970ece07cc4ce81950c0a22f43df458d851a0a4415780db10de1662161ca331656128a13ac2db0945) (ReplayFast.packedGroup 6 0x13e443f832d025e0f6c16d856b0ae60cc4227846d0fa22f022b5c20d00de003c5c4820b07da04c4153854d044a07d442c818705560554057822b10fe0cb4586812f07b60b6c5d988df09f2065415785a102e615ac5df4b0d8b4205cc41982b9053921fe26786c9097d0cb65c4806f07da04c410582a7044a08342a681f50efa01bc1f6800f17662e24098820b054e0aac0aa822511be08342a681f510b20654057822b065a2c342278bc309f221fa5e1c42908dd2c360588b0c90ff0abc3e8c81f104a20a4490887f16610cb603783ed0262082c1538225122a003c1558155015e08ac27c8859030e0654106854d03ea2ecc46f82af17122c141c5836b002a13b419684c7161a1f445e1881e933709544cd4bc39052110c28b8ad4961b13e44558bce865b0cb425f8314815f0fb4467823d013202bc05b8915160b0cfc19b84cf06292166106806f07da04c42a6820b054e08940fa82ab02aa003c1138b630326233c04c80af016e216453684cf062a0cdc48ac3cf0279216613f8909122a0a720fac20b153a069c4d781f5032501be105800f00de0fa442c854d054e0aac1128155160a069c4d7825b16c60262582cbb3041601bc1f48859054e089446f854d08522e241068b0d1609237e0d588df04592c3610582a705560554007844f161a233c11e846f016e0262586c20b0456089c0c3874e960b0fa427085790efa20a412a87f5104a0c340cf8907160a1aa4586874280df2e24106820b001e2ecc03783f110b2153415382ab044a05545e18bc70456089c46f818717992f3e4cd82550ef9266e3be87af104a266c4144bcd87e21d3c27085a10ae52f1e0aa88cf047a0264057811302360a044844bc3844a26bc4698bc280df01bc4f449b584aa1dd2037c225041626d4116818b00de003c467824d17122ecc157881f094218b4329813d0866005427b85130a6e0e4c3fa49b589f201bc12682af1712207c250862d0ca626d43fa44a189420b1a46fc503178d15a6130897c894305943a1406f844a0834105806f0ad208ac11384a1030e062c270874f848a0c4426342258416003c5d9807b00ea005424282ab02aa22ac15e8b630496089427b45698416003c5d981a7135e239403d8015090a0aac5b1874e80df082c00780090ad2069c472806f11be0aac3a7c155013115a65c4820d0416003c2b4874f05720264472818703160c442618bbd103d2f2e5c1882897931b7c490456997120a742b44b89976610d42c389318a1a141400a456b8416003c008874f11260ae40c388e5013115a610685a10ae908361058bb30a96154c09882a705560fa41f883ed0ad615a42b28155111e2f0c1068b890aa224c45dc4b89801222644d780a700dd08360d5820d17122f1e2858014926315442a98bc70fda206439e87a71036039c4984bc78aa22ef64148bbb97061fd25dcc7750eda2e0c3bc413184162ecc42c8bb9002a27a424282ab055e05542a7855317762f0c0988bbd0456065428289af026208ac27c83d705b615442a98bbf977e1df25e2c90b0f4d04c609883d4978708f415e4bc18eea1ddc3bc849b10fe24825dfc8250f5e20a424d826116aa24ea5decb6305792eee1798bbc90b3082c0078bb313d22eec0d5847f16c62ef417c80150a060aac116815510b12ef623f81ab07a612a4219850300292eee004836c97730bb421983d2976f0fe4188437186e2160a192c05106492ed609b813b015201f25d9c127124920b61f6882c907720ec1384b5b81aa2bac5ad8270942303541e1495581a62552066c0cd14212ec652985870a0e28f2474c56111d2284a5d7c12702712eb603b822e9757185c5d4c84111952e9e1048226974b049c1544ba389e20a9a248c071027903ee1d489c311c20f0407d849103e52e8615987a8973f06740cb85aa8b8b0c3c02b85c50c792e6e0a081c30bdb17b40b442fd85fa2c4c41242fd9736207c4ee8b9f101a0aa4574812705fa002a5cfc9dd0e4a203445582a915d201d4093800b085a142c1cf8376973b165428a8a989737035458349ad8906069c4d64619820a186413e4931833e11cc13081c704f6186c30f88c50b721914498849683fb02b40fe4b558c461a72582c47305360a643be87af033e09840e384b70d52188c304893b057e24d2566c12702751036093840c8d9f1b3c2ad452d86f614b2551c03515452a6653f8a988fc30b343f042c38aa20b0a381c0090e0500ae17d802a8fcb00343f248d3801e234a0dcc555037109a6242826895730e141c484c08b87110c2e14a7594fe29d21e3c3c715992a8e5498aa295030dfc5404a9986fe2a623f0c37f15711c0e0c58b04805700ac3f043078e060c1a531c38114c528261bd8a088b5b00d42d640e180660382432c0d710c9276e1bf89da8fcb0a543f24a1586fe28520a9c1b102a52aee1658b54875f15fc1d743b1859e0ec249fc7531575234e14a88d2919b2dec46645d58baa24fa5b4c4cd16d125fe007897e841b140c10649f384b627ca4ddc9bb11912e3e14b8b6683730a5c0dc44c58aa21312202c57f0809296623d8a5894d7154453546dd81121b72503c3eb171d280e3c58a0693ff1ee450146d1901227fa01fc03f0da11b1e01f86c6862b00fc18a4313807e0c4a5ccc01b0f8508360d5820c8fa301d43e84b97831a078a5cac25503d92d2e2e88a28925b)))) (q (q (ReplayFast.packedGroup 6 0x62e0ea829710b21442096c59b162101f6125852680d3062c44084850a9e0d5400883b90316220428082150556048c15384850a9e0d5409880090022223c034807d014e04b404582bd052e075444983f1023501a618a818f16ea0e8c03480b509b60fb448a833a831f0c54098800911ce0c1448a83cd09b60cf4370806902f5062e098834906e210dc2cd858709f2141c1ba836f06d6239c2a7818f0316064415382ab024607f41e985710ada0fc438141fd916e003c26d89a3027a05ec46781fc91cf004447388df153a0ee245bc7910f261e343c389830d2e1aec45b878e91fb25741c988fc91cf15bc2b88315066a237e3c988b58f1e226e5c187868ad30acc2b4421b9042086c40c48818262002400a812708462ed243bc80d02621e5a42cc1a909ae09723ffc1a91101195e241844f0aa2075c2688ab9097e195c14b87970a43154424185210a9d195e2a8848303ae134426184bf1572004432b86db0a9e2edc4498521848a1482367c157170a0262359c3f30621195e22787968b7f257434b86bb072614c2290c4830b0e101c21b8015042a0aac27b8521054e048c15e4377944a24721b9c81101aa1cfa196c19f104108fe02981f112ca040a112c3f3099e0cfa111c551142d082e371859482632ecc11f89310416089411189af0efa237c41284f904aa04c419888288263082c19682a7176608fc49882250446089c0c58187032a26bc46f806f026220ac40b84f9048a15440ad82af0efa095441284bf099e1fd445a895c865b082c5d9823f1262089411189af044e062c0c38131105613e446f832d06e60054276877d04aa209419888290aa212fc26384cf06210cc65128b30865b089409e42239766082c11288df047e24c427c8223065a0934412820b033e195c1bb81ed066206ec34b81930d76120c43b882886ef067c2ff8601109623145988495105211c40c981bb03ba1c143d7423f8416089411586b30b7e20a411f86571766082c112822d03161ffc0ca822b049a237c41281a70efa0d0c3d7851708e604c4415806f102e1b3c2ff860d0c4e197c34986b7092e14dc16d82e306ee1fd23ffc4f700290dde1c582c702b60ddc207842d103e12841fc829912b2232a367c225041608b40ca822b049a003c5d988df104a069c3be83430f5e145c3f187230316213c36f8857143a16640e2857d115613dc04d801506b2276a1a1c2b3068508fe11f85268b7f1acc112820b045a2ecc03781311056062c00885510b7d1ace2c3820b044a08ac11682a7047a0aac0aa818b00de2ecc008842f0b060af42d185530b7f0ee42a7459d8b4a16fa2b9c62b0d7629741634343926a226c4e6433183da12540dd8471032504c65d9820b044a237c0be8131135e08ac11384f912620654391880b104a1df42ae82550d961b5c36686d30dbe211430488c50ca607cc0f6820d123a2d3429c85330a7616740508519056629a45224131801e2ecc105822511be0934198818b044604c441287ff0fae157415386cb0da60abc46786df0ca61b3c27284f70a26165429985370afe0d7c1a186b309fd04c6037800f1766082c112824d0662088c0c58573102e157436586d70da60a9c36f88450ca60abc46782c70262005427b851314ba203c217813c8fa3245c07645738ae6195e15789e88ae715cc1268331032a157436b860903e600c43698653152607b436688c5108a1b2c36f884b0446062c0be885511ea056c32b85130a32145c3e887e310b2074447c870701ae033c0a085ac90b317e42fe8a71010a15fc0a147d1844a082c5d984f70d9f04c400a46578aba1b4c3298a930d9a231453086cb0dbe14cc367859514ba13f429d857f092e0b2c17185a70cad15ce037800f1766082c11288df049a0cc411181a7031606540be876f0ed21bd43be87770ee6156c15386cb0dae1b3436982af119e1b7c30b88c50ca62984098801509ee144c299859509fa14fc2bf8a2d04e115ae067800286632ecc1058225045a13e44988331065b1df4196812305550cc63f1880b0e46156c36586d70da6212c30486530a7214cc28c85171052120c0c981bb03ba07c454b87af01420acc13b827d10aa099c0a085c8826310dc09e406f9766082c11288df00de2e240988483089e0cc44f482af0ad6064c0ca8573045613e4412882b0aba1b2c36b86cd0da61b7c4228609118a194c1068b4d0a7616762cb8255058e25ec0f985390146050c18f835b08ae2a8a2b9c00f13d20894467820b0262120c2b58193044609341578b8900de2ecc415855d10aa1b2c36986df0ca604f42148433103e00545508a5c8ad727a41578131089e08941988b891766082c46f81bb030e0774113824d104a1ebc4bd889b0e0911b60cf88f8844b08944f4444f83ae26b2198cb890ef90cb600789af04b6240a098c13113d10836115822709f2065424a413182622e24037859c82630894007892502aa04c44f689ae826308944478bb30416237c098877d033e2092098c225111e2ecc10588df00de04c45d9820b044a237c412806f001e2ecc1058225124a20ac27c822b02aa08f404c80b7045a062c414855f08e61b34462849705b6149c27b801503eb10cc1bb4131911e20ac4128829015f239c48e406f8416003c5d9820d171201bc1f681310a9a0a9c15582af044a055446f81f510b206540c380af0456) (q (ReplayFast.packedGroup 6 0x145c28c8b4f03a106661c3838301f620240f787a3101a0e8c547815b0ae20d141a6834f140210bc23785610da6194c1c48255070a0eec1fe81991002161c27c85330a2e20142aa847b1349066607d8809101a07bc3d18571068a0d341a783a30e722a3c500842f02c205744cc80fb1012158436689550da6194c46288410d9619ac406857108a209543e5870d06f214cc0cc851901c217244708b2515010e8e07d8809071215c40f383850ac22a3c36586cd109e23143c583a307d60fd43fc87e9079a290c40084e3120e0b8c4028555097a11c448a84928747056c1a6834f07060e1c1a283a308dd15c607d880904aa15842b8887b0ffa1f2c38683790b8515c61a7834d068a0abc4ff82a9023a0adc15a80fb0b4620242b086d30ca61b2c3fe82550f961c341bc8a01111e1fe42028b2114450f361a6834f068a0e8e2178a0083df20340f787fd01f620242ad86d7108a09cc12a834d012e02541a7834505660af416389ff02b61e2c50089e90faa10bc505862483df03ec404855b10f609543e5870d06f20acc2e140fb83ce1f2c3868379012e02542ab87ff118203ec3d189030ffa0af412a8703056620141b583cd100215bc2b68b990faa03dc22188810b861ce4301890d133903ee2df869b01f6103c2a987ff03ce07bc2b887e90d8e20041d1819f0ade133c442880507b611cc22182db092e1a4c35386df10ef14f453346c788a20e14046838311921b1c47543a3874626ea2b8c69b088616fc437873883df1a6c07d85bf0e72154c3ff81e7070a0e242b8856d10ee22141d187e900a62e0c402836b157212f440081bb08e2067c24a896303dd221634d84430b7e1ce407d85530f961c343fc80d50822104c12a8a3b01b6039414782af10ce189c31586df0bc6166453e8a6290ef103c48a486f82ca0954029886f036d1a6e49287fe81f71ffc49285bf03ce0e14046838301f620041b588c9100a1a6c5c1887681f720340cf85bf0e72110c07d85530ffe0e2412a81650662116c40286910d0e18244628a570ade239a07dc5bf0e7223043ff8931100220342cd87fd04aa0594221845b0d0a1a44343866b0c12210407d8884926316fc0f38385011a0e0c1b588050d36240c3fe8b83119221de43b87e89207240c3ff469b8ffe1a6c492c7fd1207166c406469b8b7e1ce45c184430fd20fb43fc83a9142216d4344816508b516fe2a987ff120615b41fc83f107ee1fa43fc87fd07520e4c3e5870d070a0de41c48b830886201408f836b097a2004238819f05c6125c05e86930d36103c20889150cd6191c34685bf07c20c9c22f85190a2a050448bcb411129245627c85871019240e14c8553101a15e4473c7ff0b361ff4464880104aa154c46088e716e20cc4442c8850ff1239e3ff859b0ffa23244008255088609cc3e5870d06f2201426787e90726216c473845f08b20b040b3815f081e170c2d885870c061a5c2fd84f912f623f60cc81d091cf1ffc2cd87fd072609542a988c10d0a1a44345866b0c12194c4bd8539037613e4148858701b610d447087f891930dac26a880517061fa2460c345069a0d3c50048b78dca15ca440c8670c4e212c3358b3490ef0cd446482f700d91ffe3ff851704aa203443b8b210a6521de3ff880d0d7223143c5858309f21424598880090b32bbc29b47ff900a155c40687ff055e0ad415b8b9904aa1f2c387870d06f20d3404a808d069e0d1415482a70b0616143c58a01023a049437784f9086a04b43fc87fd10b217fc30184050d76288a42cc36b100209541a2899d12f601040dd879d1572133c18047ff901a20141a6834f068a1ffc3fe812d14010dae264836a90a313f432a47ff901a1ffc3d1855304aa0d341a7834507121e2c500888f0b061fe427c85091002067c42886030d2e295c4ae84cf0fd121462a982550c561aec43385390e720e4c14c87e9099e15d23ffc25503ce0d341a7834504e61c0c40283cd0992133c40087e9033e2034500888f025a160c3fc87fd09f223f2381c2b304aa0d341a783450a2e2734406861d140204b437285730ff91b8606d83e48d8f0cd4013806c8caf0c343f4456781e20a421dfc443121620e429d8271077e125a2b2c19f0c1d158e0b385d0890b0874155447f835a2eb21e6c385012e0e242a884bd1572120c0f043a3870a02341c183ed066a232417a806c86eb01ac464436b870a0e242a889b286130984159827683f70bcc19a4191852e07ea0c7c383070e11bc0b980e70e71062e428855a831310dc211801482b321dc32b80690aa6056404a8097031d056603485530a9615240c4818b035206445b185070a020af400a815903fb108c206418982620aa415381270312063410a8211002a0dc42b3856304b9062e09880690d8e154c2a58549025a002415781fd0b0e161427c85630aca0c241e9836f0a220854155812303150c2627c88b706120cd446080b116e907f603e82af026201a42a98549025a10dc2118015042a0aac27b812309f2062e15e8b63032a1e443c98517123a1a4c36f859908861e3a034c12d00d2161c21a84370322062c4408485042a13dc03e82a68317025404b88050ffa1fe4400818b031d064623f87fe83170a5c5b84069825a01a4402812d0ffa025c04a818b031f0af44f4878a83170d141a78097052e062c284880117062dc43f48a9d0ff1) (ReplayFast.packedGroup 6 0x2c35547ff886618923fec7a914861dfa3fcc8251626205a3f4c80f011a20623f2c80f085e1d5a3ecc5850a0a108c37b47cb8846141453747b988f606bc25347a383761e2e157828a8ee30ecc537445d939e1d8a1e7c40f08b906262a683cf0951018e03181888a43018c29046cf80c61b3a3aac063178d04c6031813080df018c037473980c62d82005c0630015004e03180128e1f018c3f2470d80c6234a00ac06300291c0e03188ce8ddf018c46646c780c62182353c06312011a6e03188aa8133018c04c465780c620ca17ec77d102e0bf43fa462585f60f6a2dfc58506e2160c096841b161e28022bbc06313ba1f640058a8c8aeb10d404b820f0e8d15c65b4893889d703544ab448b8b462c8a1e6c41f08621b421c4c84709250e1e27d8894870b02c405b82008707141c2c3437989a2133c3b64375807a130a161c4c905850dae17b82d286bb290c3ca434f8f5e1e9421a8748869b168c04a434588b60d7422f418f902e1d842198421153d025e21a841f0862280204ac82b111e1d7a046c2e31295018e046880900c61572046c08d0ffa20340968754811b20341e68385012e02541a783450712110c046880506d60d342628801057a075c0c7873906ea08643f483010ff20e4c17183a9017a103c3dc87550faa161c15386250a22017c3ce418f811a20141a687a301ce063a10cc4d10aa20a6c444418f811a20141a687a305660f341c28389098a06ec0c7818388860862046c3cd070a0e0c5c187e909b60dd439c8165011a1fe41f6833d087e01043d180e7056604145958920811b2e0c3f483750e72059428b8443011a1f2c38683790752122c2b88921070e1bac37486e709f22114339868d0c8a0b1c20183e108be116c05280e5082216c450485fb0afa11e42758183096915c65c187e906ea1ce424587a30aa60f3414b83a902ca110c157828f01b6035451c438797061fa41ba873902ca110c40689210dd21a341c3845a8917110c15989f510da248221fc29712090dd61e684db07f20dd20a3c859058d018e1e6838507121b2c42580631012051c402834d098a06ec0c7c3090f45051e03188090d96212c1e68147052e0a6c3d185690e71051e0c787fd028e1e8c36586df056624820c7c80d00c620240a387a30a2e1b2c36f884b0566165429f853b031e23b44be8738831f018c40485170d96213c1e684db0cae12ca0a3c80d00c620242a98147031e0fdc1d1c59b0aed063e1e687fd17061fa426d895e828f018c40485530a2e203436986530daa1a3436b88450d961b7c33583cd0f961c3439c818f0b361ff40b283a30fd22a743fc840308862b3c49088e108be15f42bf814714110e8e40683930a62122c2304387881e161a0fdc4fd1429063e03188090aa61b2c42783cd15fa15d440084db0cae25e2031c80d00c6063c21a8754839b168c2c1418f901a161c27c818f0aae23c4406418f870e063c03186d30ca61b2c427808d0e1a0de41f381fb10020acc15a87a30746201405785170336215c29981cd04ae17ec52243878eaa1e2c0c78063056615c43d1418f901a018c1dd86cd118a1b2c425878b0eaa10d42c38a4309f220041c387a304c209e407380eb0e7216fc3f4843f0ffa0fac0c745bf901a10d41e683ef16d60dd416d84d30b7d10fe369865312221b5434686470e1a0de41c98539058a094445f81b70b9210fc1ee863306420b7c20b4387901a1b5c422878b00c61d5421a8a431002161c27c888f0aae1b4c32986cd118a1b2c36f884f0e1a0e0c1c385a30ae20f9c5e1815b10aa100c12b83a3100a287428b897908e615f42bf85990a62124c1ad87e087470f3426983a28ae30e244068435148620042c384f90d9a2314365884f079a0e143f48907100a076c2aa84c708e2153455b8492866f168c44740638ff21b3446288410d961b7c40687cb0e1a0de41d480630ae2035c06783370782103c3c58a43100209bc5308497093614ec23b83650b56193c200c4010b2d16fe4b08804866f15c416d875501aa1ce42ab86cb0dbe0f341c283830f1616fc40082e30fd201ac19c833709a60fd440289210ff916fe4068a43116610bc2d1457187521b34420880d07860f14207878b1486200417186cd10820ea454283c30d961b7c2b8859712162e722b8c6df0cd61f2c1bc857d0afe19342d786390d021054490830f16fd018e3fc83a90f721b34420857107860f1420782af0eaa1e2c3ea82db0ff220341e689e9148618944008077035a0b8c3f48063005d15c615783a90f721b344628841101a0f343e5870d06f2035406b80cf0e721d543ea826f0f1627a4312805f00ee06b401782db0782103c09e8a4302e620043fe8a61092e28a423b800289c706ec06d828a87fb000c31e41fb879a0e141c184d903f50f360468770874702343b881db15710d36046877103b6134455c41ef80ee04ea0ccc2db093503ee061828a811b20341a6834f068a07bc3d18199055e27fc154808d01f603e40f3809705421e2c06187dc811b0abc1a7834d068a27fc2b88739054e0d341a783450f1628043878095011a10bc0b987d514161bba0ccc80d03de1e8c2b880fb101209541a6834f07060e1c1a283a30e722a3c0ad815d02c22804217846f079a06643fc43cd81f620242b086d30ca61b5c304870d06f20f9c2c387e909f2014c29981f11556))) (q (q (ReplayFast.packedGroup 6 0x15544a8890a83db02ac2ab81ed0c76203c16cc55505b2207a31dc3bb0eb2207c3de878f02622ae40068005002d115622d83450822193205fc6df017d07b60f683ef062e02ac256827301f2157436586cd0daa19ac36f8841118a1a3422a83cb8ec21d5c3a687530e8e110c32188e1061e18e431e863b0bba0f2c22d8345081e10443268a430afa1d6c3898acf08ea139c24a44558156157436a868d0d9a210436586df0cd607b41f7831708aa1554256827301f21f1440b879702621f8c40584430c862adc470830f0d7e036c31e863b00ee295c2ee813d0796273a591ca1b0c87110c3214a1b86fa286a22ac1ed0156157436a868d0d9a210436586df0cd60fbc18b84ad04e603e422a876f0ed21dcc3b3876308860ea447083df061e18e431e863b0bba0f2c591845b068a0abc208864d12bf15f448544558156157436a868d10f60fbc22a87bb0fee1f3c388878d0886229434a88a71352103c12a845b0582170a22ac0ab0aba1b5434686cd10821b2c36f866b062e12b413980f908aa1ec43db89cb12bd115607c8273095a02ac18b855d0d961b3442086d50d1a2a8422a8b23164b0abc5474b238d9619ac1f785550886238406d8293007a2ae2589c50d0b0d11562ae86cb0cd61b7c1608aef08aa0df45bf4aef8dbe19ac1668b7e949300cc01b89b688ab0b042ae86cb0dbe19ac18b84ad15de104c20884550b2e14f42be864d0c722922577c2c10aba0c5c2568aa98daa1a3436586df0cd6110c4858b7f115a11642be857f061e0d6c56e4aa18dbe19ac3c187890886257e1d488e107be13a618786390c7a18ec2ee83cb08b60d14208864d017f15f4567890b09d20adc05f86c487970ea40af82c101da242c52f8a850afa193a0f6c1ed0ec207b41c680aa872b16c4522824f058d0e361c6855c85b323c420f843107962cfc2a783570016005400982d8871b155c3a887450e9a1bc43a9831d8916110c36a868d0dae182436586df0cd60e5422c845b071a0b140af82c112162dfc2cc8abf063a2aa20f6c95f03da1f124ecc7970582273c51641ed92be07b4055855d0daa1a344ec4a2d93521c9434d4a1980ee1b624ecc555102e1e5c45781310fea1afc221807713b226a409e8109145927662078b5892bf02ac2ab8953866e0fea497c7eb114e1e344d48423086e1bdc37d84810a0a257c27b432187260c8223bc2e3118a21040cf84768b13168c2c44079886e01e409e4477892e24bc50c847508ee2cb2497c2e3118a21044ec8952921b14040e6479d82be116a0f6c0ab0aae07461dd83fa814f0aec04c805b014e2a8454640ab83a207b41a680aa8b8b0abc59740ab83da1d7c0f68815103a0a540ed83fb00d6134c10081ed0752110c390829503b615544158b990d9e28e42c680ab0a2604f401f8481115507b614a81db0aaa2edc268890c83a31714577875907e22edc1fc82c30eae0fe43a8876104e61d1400d875b033e12b43a382e30f3a0abc3a686f10ea6110c1d482550726220c2e1811f10b602f428a86030d2e104432781ed092e17ec0c281d08f3b0a642aa8b7b07e20fe44f4828f054e0aa407880f3021604ac4978a8d0692161c180879c95df0fc4577881f16230a642aa801b16f62ae43c7498587521b8c37488410ce62612577c3f115de1df4587c299003615545bd8ab90ec52c3628a8a2895df006c14c855516f60fc41fc844315de2ae43c3878d0f061be43c48aab04aa0ea415785c30c0616d443588e107be036c14881bb03e207b418d826f07892bbe2aa829914720fc41fc87f5102e1e5c0988ab70d7e01dc09e840f11ce016c08880db11c219ac1c9868508b1239e2aa88e69473042451c4ab98aaa1a6c03a8171026226a40998423086e04941dc8a8d167e002a555c5550faa0aa414682a7024e2aac5724ab781e204940648a57087117163af882b066e2e641fd8317102a0ea440e877b1056110c390871f0fbe201c25680f91546006447f85a30f2a22ac12a89030d362774411809b055e170c301886b133a17141ef4aab87722cfa551c7950e4204c434d86b102e201d4550c125026522be07888ae952f04f40178437060129a62aa81df05720a4a52ec5a31165295e0878a3982e21bba516c10f0ddd28964558a178a0a073219cc025005a0ce24b2c00b002a25924fac437135127b624184c6939f103c22d49bb80b626ce0b88112935f0d5c2bb49a585fe0f5a4d1c2f10da123de0d788f692cb004c35e496382e20262492c653124925860058013002a1a3a11dc5050e7107860f082410476091c57480770366089a3e5c7450f961d8a404c75b0f22108c09885051011257e289892492b329c42e44955886a0f6a47fc7210f2a23ac5cc45b38b6605a20eac1d511fd24e60d88071005d019e0338930926b019c04c493182e2046a492c255164d245645f85868627134426d8312921b130c260828d049628ba482c1bb06162dca481c8b30f2924060b8869a91d726a434d48e796f61a6a469c50d119f10dc2c3403f898e00fc25f48cd801a001435548c98a1a085a460c2a90d561a6c09381ad04b625c400548bf884610dc51e48ab884610dc3684885886220ca440c3bb012e063a430c1d90131216609b813b029a02a40bd48338026002c00a8016901b142c52c48098026002c347480585fe0be41ab8013002a0b4a400c013002a) (ReplayFast.packedGroup 6 0x110c468c55d0d9619ac5a783e48dbb110c3e0855d0d9619ac59d87b482f3074403c817907de1eec3ab82951232229410988a682f3110c0e880ab02f2204c19b875c82f301e44a983fb0e960a5448c81790aba1b2c335838d0daa1a3436f800d0e1e1ccc0ad80991516026c1a28b2d056e0ad459589b882f30a542ae86cb0daa19ac36f868d071a2d8c15782b7056a2344352805f0222056c545834516562b1c36e8178958f026c4dccabf14cd1bce16b86f2842701945bc41d1842620ac10981d10ec2110c56380db13712b1e03c87c50e4a01ac14a8919022208e60b58962842701e414a80ab03a201ac5b980db007603c407981091712209c22188e10ebe19ac43586850dca2e64563809903b20ae415382110472084c35881f9115600a2563c4430e3e1f7c403809b1242299c5438ac697132dcc06d8214937323844dc855c842b157c2218214958f15f42bf8ac696e701e40e8806b052a2dcc3af81110e420a540b8816b013224645cc4b7982e204425b9c07903a201ac5b6c2950222056c45cc4431172122c22d486193be21841454b638dbe2d8628b8598965b2c9c2ae4a398a76162c25a451f861a190a03cc0790156147c51c420b88f2146c2a3820a947320745cc881b07f21fb418683f1101e154c14c87170eb21e3c51c81310d3628d403a80db01e2145c09989b7024e19c41dc86450a9e11c4259451f80f202ac28f8b2c946b0a4451a828e965b20ac1fc8bbc8a3f01e4055851f0ef60fe45dc451f80f202ac28f8b2c96bf1d7c1f88756965b1d7c590c75d16130fe44e9cb830ea1147e03c851e8ceb0a9c1468241172d147e0558b9911ae2c2428f89d3006600dc0188035149219d443586090dca2de40f882bf12152c261f888a91457204c481cb830fd5235e48188268a3f2e6405589d31206147c1fc838111ad274e1dd88a5104e1e4c14c855307f204c434a844307522dec3f881e301320a4406d80f111c22a344d4866d081e108c21b88410772002c1e0854f05c611f4410451f81562e6448183f90a3e2e0c3e349038b460954481882316420cc24d5c20f09ed147e1dd83fb0532154c44d83a908862dec09886950d36078c04d828d0522163415780db0a3e23844d4866d0cd621ac20788410d0a1b9422c845b0782242c1ad815f157d25a623b8790867326a404c407980f2207c03c83390ec1137e160845a867301e43be855d0d9619ac19c844316550ce605580790672205c1f784df0702200c46bca2b0fcd137e0558339102e0fbc414855d0d9619ac36a868d0c8e1b7c192c38d0fea110c1868a2b16fe26ac192851b0a3e0adc44a82c106890e3616682cf08860f7a19cc55d0d9619ac524827301f220a43e28725164e1e5c2ec840f11d507b60b5813280f302ac03c803b01e204240f68759062a155c3de878f0d3604c403a89a9002e04cc21a8423086e002c1fd8505128227740d9883509be02dc19c41ed80f207b406d838d0aba1b2c335844311c21d5a10acb6d0d9507b62ae86cb0cd601e401d80db03da085446b8a490e21235e365866b0156235c4e588e10f75235e13980f90d3626a42078423086e235c15789dd0bb21bda46bc6cb0dbe19ac22188e1165907b610a855d0d9619ac0f6878c80f302ac03c87590aba1b4c32986cd118a1dd440d85570f7a229418a878f0d2a0cdc1fd82830b4626d445985171032137c29b819f12d2235a04ec09d0bd926b658489ac80f301e407c89d3071b0fbc1c647cb8d961b7c335887b0f952d3e3ae8b31861a1d42595c033006e0f924e9c55707f60c5c3ab821784e6157436586d50d1a1b3446288410dbe19ac52483cb0aae09cc10b8b2680f3155c19b8078842b155c19b407980f2155c055827301f2157410a8701042e1eea10ac55d0d961b7c22189d30b3101e62ab80790262085415787630aba1e34365887b16550856153821500c623c2595c66b14921b7c3e5caef16562dfa2edcabf0b9a2a142ed80ec80f322942ab80ab00f21de42ae86cb0dbe1d8c34a87cb16de1f72597c00d000a1a0a3e5c763021e27243418077027a073621b87cb039901e6055855d0d9621ec33586df00f224d40f18b2f051524d615c828b04820a9a141c039126901e6055855d0da6194c087828300f12cbe1578aef16fe00dc595c37d12db09542e14283914a1a544e4855705060aa44ee8127039a13e4286800b04aa14cc28b86aa8507229434a89c905062cac4b649c9801a04944e48098965b24844094b2b8546083c09b8133084610dc03b8b5e92db0aac09383b90a9e25b42828509090d25b62ab81cc80f3043c055827301f22cb403c8b2a842f122c2ec40798aba1e3415382a9024e1f54365866b149201e4109821680f319f403c8a02842f0a9c10b8ba30b0e103c2ecc6d50d1a2ad415b86cb0cd6110c4b688e108b603b40b385d914892cb61578b2b8aba1e4c593cbc90d952c26149818d054d2ade3a686f10ea61d5c3a884770eb526f62118136935b0a4c153824103c50b66125803e83db110c47040ab83da295c05589bd03da155c38b829503b6155416c87bd0f1e0fec14889ad0d36134c078805d002d22e645c868894af0a540ed85550e961d1c14889ad16f61b3c07889f30d4926f605581ed0c770a540ed855508861564365866b0dbe18ec29e89bd0521273e365855c92a32c24470463b83b6)) (q (ReplayFast.packedGroup 6 0x20ac01d875f00761f0c01d806915461c8447f88ab0f2a2774107850500ee0aac3aa88348213144c2cc403b80761df401d821700761d9c2ae86d50d1a1b2c33584430ed21dbc084877900d209cc07c87730e8a190c1d488e101b6229453481ed0eda0c3c14186390c7a044c2ee815b017d07b6221855d0d9619ac36a868d039b122c01ec3a913ae22b201dc55b00761d2c3e2803b021203e419b82730f761b2c3358a49071a1b5434686cd10821b7c3db89cb11c2190c1d4803d062e13a205fc0bf08a900f63db831d0f6900ee2ad810900d203e436586cd0daa21ec33586df0d1a00ec3b087470eba0e342218b2b04e600f43a385550ea60eec0e683b3076a07b4095808f057627a44ee85770d4a0c9431241ed85520abc4b641cd8776080201ec8c5108207b418b83ca80771b2c33586d50d1a1b7c0848069007620a42218797007a036c1f0853d13b2242a01ec03d115e0732140c09b0d3500f60e68725024a03244808438807704242c981090d9619ac19b8491114a110c369865300d21a5401e80db0076238434d892f00ce0a04199403d8aaa2ae401c803d02260a4c0ad8b248b270cdc13980f90f1a1b2c335864306fa0e342218b2b0daa1a343668841063a2a82248c8a500d2204c10a80db0f2604c434a88cd0d3605c44dd89c90d55080659f832507a907b652e8ab6839b29a43cb81310e4a1afc03b89bb0132048c0f6410980d204243de87170eb21e3c098881f02161a6c34a88a502f305c44e4811b00b6005a085c7170d361a544528171135227242118437002e20cc02d89b305022772084c1090f8a0804084c10910561764084c10902f207343be876100d2110c1dd84ad0216036c01d8b3b00ce1a6c3cb41cd82f2073410bc3370e890736084806902f20cdc1dd85610d9619ac2218b2b0dbe1d1c34a81cd01b6171424841cd8ac2085c3ee417982f209cc07c882b102e02ac3be417982f22e643dd827301f202ac3b3417980d204240e687570f1a229434a8131114e05c40bc811a839b01a408484ad039a164a2edc117022a24d40568098839b1574365866b039a1d1445284430c86238418680db0eda045c49a8282839b09cc07c80aa821304240e688150bb6167c04a45db839a1766256859286c70d8c55d459391ae1dea0e6c1cd0f8a0734100c1090f760cdc3a541cd839a1d1408481cd0ee60cdc3be41cd821201a40e6803b050208043b0849181b6157c365866b08860f841d382a70eae15d41ea4201866608043cb433385520a9c09383370f1a1bec4fa869a839b07343b081cd0abe1d1c365866b0212110c595821713ba23c4192c0970ead085e15787ca839b04240e6810b80d21e5c085820193ba063c516410b8abe1b5434686470d961b7c33582af123e0e04392872302160c920e6c8a500d20cdc3c681310d2a229c0b8811302f3272402d86d882170aec15c8099050626ca084c0f902121d7c1dd855d0ec21b2c3358643061a085a084c4ad02121dec46b882a821309cc07c80ab0efa073447840ab8aba1b2c335864306fa110c4708b2b071a1b5434686cd10821b5c30486df07522c9c15b82b50bb20afc209841101562d042ed8953112902ae2088413061a0df422181f303e2067c0ce84b10b2615f4514864f0bba18dc0768a8880f3110454a40718aba2e62034c17900d201e4055881b021201c43ac410987f21fb418683f1101e1c543e9829501b603c408589b70ce221ac32286530dca0424100824d0a2e12cc29b853b08f20e5c1c78b7713b6299a100c8990402080c00b81bb036217a440c410989ae241c40c407182f201a438b855300f20a541098291051e076404c82bb0f7901a60bc80ab16420ccc08480f301e200ec06d817907e20fe42a9855700f20a54055807110261fc41d4882908860f84335868517322e1404c8b5900d2103c24886aa80e30ccc0bc83f107f201e44818443021203cc078803b01b60fe42a98557052a0ea4470866d0cd621ac42086850dca2e645c2809901361e8c328892117061c243f38679148a00640388637027a103c5b88a8705d60f023d1c0db0886238443586e516dd0cce0bc807901560ccc3d1875d16121e8e14a8553051e0a440ec800d0426026415d801a866701e414a81790aa6237405583330d4a017c3ae8079052a044419981790aa623745bd828f0dde1c0c05486a507e20fe43d1802f0406135c180836f045e22d23d1c3f9035a22d2199c079052a05e42a988dd06661e8a430cb830cf11e8e14a87b30f02001402f88a904b206b40ec81f886670a54109891910c20aec5bd809882f305e4055881b00f21e8c06d80f10212042c59c875906661ef20a9c2f71272054a199c717052a1e3c386869b00ea096c00b80b90666017259cc81d0aba1b2c3f6830d0a2e2ce20e8c21303a11e8e3d18758896f1b7c25b47a38e2e2b3c3de44b78cd6213c1ef853d0a82165c3d184b69153017c109811103a305ac04c417983a205e44544acf852a084c48c886105760262454c0ab104e22a4563cb830fe5254e28d8ace82f307440558179158e254c06d8b6388862cee414855d0d9619ac1f2830d0fe92b1e1f7881692a705e403c87c50ec20a54109891910c20aec392809890c30a5410988a510c105e60e880ab02f2036c4a983ef1026110c2af86cb137319ac36f887790ee0f824a9c3fb066e) (ReplayFast.packedGroup 6 0x18fc320866b108226dc1ef83c5029202ec3e8406380d200ec01c8b8f008e154c0538758808f018c01d8295007201a418a81530af6136c0234153863a018e01d815300ca01a401d82950072154c5bd81c101e6018a0e0c553052a1bbc08a406380c602620a9c069007600e414a855316f6054c07981c1126202620e0c55300c72e1400d4039807601a401c80630382295c2aa80a68383076c2aa8717052a017c03281c101e203cc00b809903da19420e0c5550521029e38b829516a6046c0b88099170a1ef2031c039103e00e43ac833700d200ec01c881b052a018c38b87bd0f1e019c34d406380d200ec01c881d101e0ea42ae86d50c8e1b2c33587ed061a0f8c06d815300820c8c17188190b46029a01cc063105600ec31d80630ec2018c01d80690382152c14283d507ae1084143803900be01ac1b6880505b2036c07882890dba0b4c0d4826885b32b3c3e242878a960f5414a811702360a1c09782a90f890a16031803b052a01a4142803900ca01ac3e28b6301b6246404c816b02290a16031828501b6110c2ae86cb0cd6238440b428580760a5403481168383018c01d829500d22dec0e080db01e60a14032806b01322e1436e4285838203cc14a811b02e202645c287c483830a5408a82130ddd054e14a811680c7054c0e08062842b076c2aa84cd16d223ba0f6c48305b1070652b803a82a701a401d8063052a15545bd863b03b6155414a8b9909221b3a031c0630ebe018c01d81530eba110c2ae86cb0cd61b7c14a81c1061a1d4421c806b052a22820a9c0630eae018c2ac86cb0cd600ec14a815300d6110c03488b9112e23820e6c06b05e6136419d406380c6152c01d8069132e0a140e6821517321c84035829503da0a1c2d185850b062e8c455421580760734035829500d20dac40982150f82036c38e81ec86d7157436583e5039b00ec14a81cd104e1fcc40a8443061a0b8c1d481c10cbe122c1e04285862a00ec14a8069079e01ac142849f08aa1c8441184d9067607541b5449f9042136419d81d505ee1aaa22ac55d0d960f9636f866b088600ec03583e50873036c43b43cf80d2018c2a5899708aa07362ae86cb0cd61b5434683cf10261fc422181cc879f1574365866b007610e41e787bb0a3e1ed21e7c06500720a5445280991232036c22183ce88731574365866b00760a540348443093e0f3a1f2cb6d00750f3e47083e5061a1faa0f6c8a5023224d44b140638076018c1e7875f0eba157c365829503d90f3e01d83cf00c60a545bd8069066e10e44138815052a2dc221cc29500d61574365866b088610e43dd88e1093f036c08b4439852a10e21e7c03b079e00ec14a806916f6115414a855d0d96127c22187c10f6a0c340e0449f852a2e14452809909230194498406380760a545bd806900c6124418a875b00d60a5426c81d5067a0cec17b88d501e2046405a86ee892300ec1e7c295079e11565638826879f110c468855d01b61b2c147866b0dbe0abc5a78b7e82a71574365866b079d018e01d829516f601a403181530f7e10e65c288a500ce02620a9c29500d60a1426c81d511aa0c540a9428581e2045a031c03b052a018c41188210fde110c2ae830d03821b2a031ca5d0f26168c47883710b06108c28080630016004c430410b91361e4a053c8b30b0a0dc42c184230a02280a01dc0a70076154c14c8069133d029e053803b00d2042c3de8439050a1d6221ccb110eb1042e2a982990eb21ef4085878e879f1d5c5a78642838319ac37084b6814f00ec053885303821682199c69b00b62a320e0c0a703820ccc3b3806900760a143a2433383821d9c01d8553053201a45dc83330e890f2e27c852f079e161a1d8c4811355070601d801b0076029c03481c100d200ec14c8b170aa622242678311050a1d6c37887530e9a1d441d882af051a0a3c15484bb01e203cc434812a8763095422188830b86144c301897b0376131c2a68481012e0f52142c55305322dec44484cf162e10d44aa88a507aa244c2c385db07660dbc3a78305050a2e8c00541ed8a2e213c36f885715be24820e0c01b0aa60a6444481ed09aa0ccc14c8553088619d43ad86f10ea61d7438982af08e6095428b892106621bac37184fb09fa1824462897b133a125c0dd81c1003e0ec42c6433396f622940338675057202620f6c5530532222427081ed063b274c3ae41ed886a255424f8586814f01a401d80a70532154c4cf40a7807601a405381ed161e1d120f6c55305321dcc2bc8779177213545b88776814f01a401d81ed0036154c14c8579099e2c5c05387570403110c3ad875107520b8c55b82550726047c32086870d7202f4193885b08be296c2088b4102be24fa053c55305322dec55c8aab0f1a154c14c8579099e0c4458b8255014e1b8c37486e70ce6194c1c68a49152625a43c340a788860abc2cc85130aa60a645bd88a5057202640b8811502360a144f680a683db154c14c81ed0e361f6c401881304aa110c00d875d16f6229433a82af0572170c04c860310d605c447080db0522260408c41ed8aa60a642bc801b03da1d5c2a989d309aa2dc43ad41ed8aa60a645bd88a50cea0ae404c810b00ce226a0bcc13116f62a32085c131114a1a545bd8675013205c4053811a807700ec40f803b00d21c5c3ac87bd114a1e3c34a81310d36042c0bc403b8076))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4076840f174a2ec2076c3a900c60abc3ea82b70f361bf426f86850d0e19ac42088e10786033c06b80ed0bae16a40be86ad0efe07dc52142758f5e1dfc284801b0b0e103c45f83a908fa083c12a84f70a26166444186e30f3e210426a8275078107de45f81b300ee2502028c83f04ed00f601e8761007a1d5c3af855d0daa1a3436688410d961b7c425874d03ee01421f2c55d0daa1a34366884105661b2c57786df109607de22182b3078a16641c082b30b2e20e42cc853d0afa15fc13b88f1046e103c22c845b07820d6c1fe8654834306840fb40a78c3a1b945b0403d80a20acc01c83e50ede1da437a87730ef6157422180a7050e1b2c36a89e5109619ac36f868d0afa1c1401e8599046e28a41fe81b687cb0f942e2425384c20acc57180db01d60454191815b04a60b1a22ac443109619ac36f87050c8611542cc43e580a200e414f804d0aba1b2c33584770886238449683e488ef0acc2ae86cb10960f14577887b0fee25b222ac1bb1285014601c87490f5e1e6402882af0faa1152028c0f900721e943d687650a3e164c02844558072018c15787650dfe013414f85d90efe27a4356806116a6046c033809904120a9409788f080a31d943d685770f49013602680510eb1070620f888480a301441dd804d00720702100c255111606da0e0c74916be1d1437887530e9a0702028c051009a1d62028c04d0e8a013401c8051176e0fe42ab874916be1d44159844315ae1d74144820087fb057c2b14051809a1d7c026805105660fec18b852f0ead0f961598a8e878b00cc01a827c86872acc3e7405180721d22026c04d00a2207a026c04d07e200e4028859f0efa1ebc1f88095017f0acc13083df0aba1b2c43d8aef101625b2055c123026d014602683f1066d013601c804d00a2207c1fc8bb701f2203c1d487ed0f4e1dd415987150ff612ec40d878f051226d440c819f05c61ef409884e90ada2b2c23884970d261a7442588450c121c1c38282c7133a03ac0e1809c80a3013440f804d103a00e43d38775101e157436b86090c2e2114365884b05661f4c3fd82610e0e03ac2488819033e261c06b832304a623d40f9404d81562edc1fc8039009a1d945dc876d0ee60acc3be82c30eee0b8c2a8839308860ea405e840f0b0e13e456a851300a215b42c24051897a130423881bb09262d54382404d815600e45db83f9017e013440b83a908860acc13083df0fc6202c3fa845510520a2441284770c3619b430086e30e0a0ac44858255023e26740e18051157d0a262a884c90789013605f8bb707f20acc14487110f9e1fdc3f5826108862b5c40982c3102209542e1819f0c06187443581f305620144026832285130ea415982610ab20f7c14487c70fce1fbc0cf82550b860d0c301861110d626744bd89870c8621940df80cf07f90a26159826107be0ea422183bf07120a221efc033030624da1dfc38104aa220a1c4c2cd05960e4c33742898566110c56b83bf07120acc2218ad7077e0f7c2b682550b86220c30e851305121c121dfc3a908862084196847705c609541c985c30dc602f43088697077d0e261f2856d0711156615982c3079e1c243e387e70fe2273430e896c879f0acc1d4844315ae1c6c3ed88030f26290c20782550726170c2db80bd0c0616d418d860507850a1615989cd0a2e249430f40bf8f4a110c1fc879f176e02fc15b82b5079e2e843d0879b0dfa11dc30086870d7209544ce8a5b050a2d621e7c79f05862e0c3d540bf976e0fe4221879f0f421e6c37e8b8304aa1eac2e188830586180c28987a9079e25ec2b68288815700e405583fb0eca0acc3bd8773062e029c14340ab8ab200e415987ad0f4a157436a868d0d9619ac3d0879b0dfa0ad415b80f90bb20c5c22183a9015602fa2ecc2b30f5a1e943d7855d0d9a1e843cd86fd0f3e11dc3d488f1121a22fa2acc55907f6176438887cf0fee054c40a45d98b26171641585c50f290ff61fe830e8b8b28944784593862e12b4143458d829e0af22bbc55d0d9a1bf43cd87a10f3e11dc3d7877f14ba1ea22acc03901f20fec18b8559102a2cb440945598a3e14bc41389cd0c3a1b94490452f965a0a1a28fc7ad01561eaa274c5830b0a13e42078699169912ee13082b3061a145c56d44b785ca22b41b2849a892323c421b84230921127e09389bc8493130c25e8187049112464868832890b028c2f64455861a273456486428873160c28687d887cb11dc30d86e30e0a0b642cc438985c60ea422185850b06103c27c89850782242c332853b07110f7e412801b0b0a0dc44048582879f1ebc2c28583117e14143bf43c588f62b2c2618009030e27e21b6c7ab17061e7a05fc8e10c860c3c50d86390c7a059c2ee80be86d704942428132864709dc13c80e90b590b662898289837613020a9c1530ab10a1e2ae86cb0cd61b7c577864312160df4187857d0afe2aa431c84130c990a160288b4a84d301dc54b41f785ce125a0f6c79105c61e1a0e0c55d0566054e43d896c814f110c3b287730ef60acc2ae89e50d9614fc425866b0dbe09dc321806989621662031c2b30f31011e2e080568077213c36f84b50a76299a01cc069007600e45c782950aa62dec58c8273008e1f4c38a88191036018c020806500d61fb4053880f111207dc36787bc814f0c3407c83a905c6243c191819b0346) (q (ReplayFast.packedGroup 6 0xf5422c8b3f012d11661d983b501da15d410785870a1a2802076c2a701da0aaa11dc2b3132e255421a83b305b6161c27c836f042e08ea1bcca0314a61e4210bc955086a161c1b789970766085c185c50506ad08ee37c87830f12280c12a8a5308ba1e44118c49b0d2e170a106c011014e013401c877f041a1eac2a88749132e21cc1d9850d0475085e4cb887300de0efc1d982d70a1a1414005420d80361bfc5c1879f0e92265c4aa806f077e0bd416b4153886610841e740bf88860acc2ae89e50d961b5429f857d0afe212c33586df0d1a09dc158859908be08dc50440a78072029c3be87af017e20aa053c011042e004405383370ebd029e00880a70566083437887530e9a054a106c3370021029e01c83370e9100ee28b803a805300a4053413f83061c1a01ec84b0cd61b7c23b401180221df4221803c80c3298c55f8594807b00f4008874500721d943b98061027e057c0b382b30dea1da410682310c42187434686e5150e1152118c77906f2154415986f50ed21dbc18481bb08b21a1454384550dd219cc321830b143613042618231145d116633586df0c86181c18744558b32165c2bf8a62841b0acc37a87690ede0e4c0e586e90d1a2a1c5ac8763081e10441c3820c879706ec184438794c6216c1c38ad4841b290c3bb41cb8b32165c28c853d023e2afa09fc011009a00f4030877300721de43b282b3027e0de40e5841308220834310884b0c3a1a3431386e505ab2994163420d85661bd43b48ae301d60834313862f0dbe1a342cc845f0732298a106c2c7080614a412b8b2283971d94159889d08b614ec29e86850d221a1c00d884b0dbe211442088c50612166416383c30376144c3b1852b04de13041df849505aa1dda09fc76505661bd43b481b70d0a1a44343884b0dbe21144628ae30b32165c16380db0a7614f42bf87630ece093412b811f02620efc5318683027e00141fe8077137602643bb820904190186008877300721d9413082b30dea1da43b785170b321bac37186e9108a188c46286730d1a0c240e5806102be059c1d48643150e12bc142cabf0a8d01863b182c70ece0f2c09883bf0d060ff403b877708e6260c48e84930eda065416d8061005d04ae37586230e0d03b60aa812a81b3095428b8a4b058d004622180108053124406c853f1275004600880ed007a1d5c3a687530de20acc3b0874702fa1d74014875b0e260a12014c3a90aa2132423d850914861154251840f0cbe279a008c011102e110c01440d98a2e2874248887d106100a600880ed007a01342d0817d1052227c412819f0fc61c8c4058284802300f400d844301da004401e82610fee1f3c38882b3009a00e412a80a7102600a4408878d02620efc36c801908b2018406c861d0b85036615980f915c61c1406d80e9037e044c06c815b1162261a22cc2550fee1f3c38882b30fd6170c100861d02be1162014c551051211ec2648029097612f43c683bf05a912ee29086d9077e1e32248c61d0dca187c32281c714722872008c443002104be0ad86a7058e04bc3168ad10b0d0b5609883fd05a90ee63c9813107fa1aaa008c03d003600440764029899211ec44f82f700c223ec58284a70b022dd405a802885130c44144417d8566029a008c03d009a00e4008826105660ee41ef8389077e05f223bc7050c8624142cc43bf824a1f54155820f04121634099813700f6108c009438986fa0e04321886d0b3105f61c483bf04aa0984159817d033e0a1416582d115de2e4a0bec1310fae1a3c00c817d0d0a1a44425866b108a0ac4163845982ce0c8a1dfc7ef0fce1c243e3819f05090e2612a826105660efc100839311060ea41ef83890b86057c0b3885b0a2a047c30e85b50646225406b8a5e877311743c186f90f121e44142c3a904c20acc12a82750b86180c308861d10d625ec4ce89870562070c0df8865168227aa008c039009a00f415980110262290c1fe843708460a141e78679014e13541dc43cf824a2e4400943b985aa2bc43554285862e0c4416183ce80230acc13087830f12095405387930aa2227c23d828508aa1e1c31382c702b6057c0b384590772004409281b5026e160451943b98aa219f4290854f04460ee40c6883c88b3006403083230226036c0c1417d82fa103c2c381ef0a1a1414093800a82fb018403b845b08b2056c1c5813d023610dc211817d0015029e05389cc87fb290c211843700ee06cc4a0800a850b095415987890df21e0c142820111060e4c3c9815f02ce146428a84c90ba22884514868b16b103b601e80390f4a1d2422180ec83ef1dfc37f82a70552083c1048123117e0ce2076c04d007203b43d481f70f5e095415a82b70f421e6c37e819f07fa103c20984110b0e13e451186c30d721b0430488c50d1a2674530891687fb067c0318255055e1f5426f86910d0e185c3048841118a232c4ce877f077a010409883c10d5a0b6c03b802f054e083c10f891483ef1ebc3d0879b0dfa067c3bf801b0262095413a81f7081e161c2868505147a049c0f786ad0faa0aac09b82430b1907de098845b03ee056c3568125055604dc10788be84eb1a1434886870dbe211446285970b320b1c2bf851902ce29c40af85c883ef01dc22d845916b2056c1c5879f027a018445f811b02fb14144a08583005a15bc19f40ed807209d43d78063055e) (ReplayFast.packedGroup 6 0xb1c382815f02ce16b2008c03d0022207a004c00901290046008803d0072029c1f8817c816f145c42786df0b8d029e01e8011002f0cdc3ac4011807a1ef401e80a70eb200f401c80110f1e01ac1df8131002e06b403b8941005e0bc44198127084604ea053c039007a00443ac878f0f7a0efc098801700be06b41fe8077005e0c041b788ce812b135c14d81e480cf0ecc59e403d807a02540088067014e0acc14d83f10ec21e5c3e280f701b604fa053c06701d10256033803d0072167c3d780690129019e01e8011007202dc1f8829b0432019c05383f10216006c10b831c814f0a6c1f8806b09b6263419e82ed014d02de01e83370e8e23c450b809680d30acc13083df0aba1b2c43d86df15de08c405f82c50b8500f6034803d102d01a601e80690072004405b80e905660a6c3b0801b027e036c3cb80f78e4a04c408b811500be074435f8209024a0aaa074c0390f5d02f634b85b509320f0205bc7610f5e0acc1fc829b0e4a1fd409f87970036036c0988213016e02f408881d104b22e0c10184d1105102f6086805f0d7e04944df40b782621c940d686bf024a1a9c1b54069807a00e43d782471055019e18986da807b00f40088069053600e409780b716ce204c1598757062a04fc5c180db0fd601ac26d898d00ce0cf205bc2b3027e036c3ab83f90fd62edc5c1881305861e3400d83f902b20efc08786d8814f0e9404580b716360e12033c367074a05c408c403d825e00440348039007a0044034829b16ce04bc05380670035029e18a82b305361d7409f89d301b601ac26d898d02320cf405a83670749019e008806905362d9c18a812f0072029c03584db131a0cf41b380670749029e14d83110566029c310868d088604fc05e80db02620efc07480f6814f0c441598ae30612036c0dd80bd02620efc05380f781ee19e2053c4430536029c34280e9822a056c0db40a7888619ac36f86430b320c3428984c501ee1aaa01ec01b176e0fe4159829b088604fc06d80a70ea2274c3ae839309a20b0c01e875b0c7e1a14171845f162a0c9a053c2b3027e03ac06d844307120ea413083df176e0fe405e8131077e03a4342816b021e0b2433c868f0726047c05381b70822059c1c3416b89ae14240d783fd060e12aa074c131056604fc06d8443176e0fe4425866b0dbe0c2432185990376144c25884c50772043c35540bd856604fc074844307120ea413083df0f0e05ac3c881ed0512212c1e580bc85131e0c306865f0d26094c1e0840f082610442c38abd09f2124a0b5c2c3021502f6221866b0dbe190c2cc830d0a2613143c94069802204bc03480bd102a0acc01c855d027e1b5c06d88450f761d5c3c683bf02621b64002805f035a01dc4dd811302b605ac1638099049a2e9a143c47d0a0212920f7c2c70512118205ec12f056601a40088039050e1d7c22183a9027e03ac06d879514ba208c05e865f0d0a0e041e0845b05c6056c3f9806b022502f60088a5d10460ea4221871f0fbe04bc159803910961b7c18485970b3215f42bf8237173228240f783230fe6103c17180bc8703103c5cc832394ba07bc09883bf0d62017c0d68077005e2c4c18042b1888e1e7211ac2c708c208d42964289846614b2143c12f048f0acc2ae86cb15de072e159855d0d961b7c118884b078a19ac22180bf048e0ac40b381ca814b059c16380a508c1094e06b8aea848f157436586df0cd6212c1598443050e190c2cc8839096209da034c12f002200e403482470e221f3c40a855d0d96212c3dd8ae301b61d5c09883bf0db2017c0d6807707fa00bc4a0810f05e202fc37b815b093d043e0d6805f00ee00bc002810f04d1091e034801100720fec123875f173207be0358131077e1ac40d68077128222ac0f78127134600ba123c3e5025d043e08781d1060209644b8423187020dfc2cc420d8a5a1182034c0690f19075e329853680d304bc3ca82b30aba1b2c42583090f2a157436586df0cd60fec18b84430c8601a414341ab83ae130a07bc29b00be2d4c07b8116825f00e437f80110e921dfc3cc8131077e1ab40d68077128222fc09e89a902d60264026c259174d0046008881f025e004401c804d02fb1e3c3de82170eb104be008812f103d00a61598028825f00443ba80390f4e0acc38b87d30ff60134130878f02fa20644da87bd0eb204c41df8017003206ac0ad8171058e2134313862b01d6212c3018323133a028409741ab80ee04cc09e8909024e10dc0898833004a25020bec0110eea00e43d382b30f1e05f428480291036154423d8289146629640d581b3002e1ef41df85870a9e101c21d417d8022207c00880390f4e1dd440e880f053e1f4c3fd804d02fa20640cf855b11f21b2c36b80d710962114129417d802229743c740a788862d62008c01102fa1df2008c17d0ec205f401c820d002101be03783b3076a0b5c15387ff041e002a008c01102fa029c02680390f8a1e5c03783bb0fc61c8c405872504760f541eb84330842063c16d820f079e0b4c4d28077005a2094113822d033e093427c823084771c94037854d0a960ecc1da82d70ffe01dc005820f054e0aac0aa8755106a0af411384f90a06091c0ca899b10fe1d3a106c2b30f5d05f601c817d002201343a28767042e1d8a0bec0a70022013401c820d003608ec3a3844302fa1d742a8847788b2))) (q (q (ReplayFast.packedGroup 6 0x4e408bc221055502f6162816702be1bb439881810d0e1ae437180bd022e1154531867a807300e400f40a58022007c00d80a5007104660988a4307fa10dc21183cf0d790296162816702be056c393872b02621bb4398873701ae033c02b849f081e10dc07b8965079e1ca427286bd07fa01dc39f8133023a0464342868b04ea101432984571482029208cc6ed0e621cdc05e80a50afe110408b83ab0b961ba2052c8950caa029400186eb037a18244bd40bd82320e4427e8539017a1aea052c44308a900e6008801b0dda1cc439b80a50e5a098401c88d90c1a1854308884b0dbe16ec346862b04ee297c20182c704ae29940b584470177104c03040398e561c9c37687310e6e015c20780f700721ca202bc5870a1a14144b28127093e04ec03a822102f6053c1524039819e035c12a805700720e643488460814b0044395801b0e4e02ec20780a483a309541638629106e23144f740bb8dda1cc405d81810c521a1c3718403058e01e4158820c830320dc5d440bb8e4e1cac09886ed0e621cdc06b80a5086e108c07b83cf0e521af402b80050501029634a88a50262161c086850d0a0a05ec4b280751599015e12a82c70c4e18a4315862f0dbe2104301868d022e0ac4230896b0722298c2ca853d0afa0f04326864f0b8218dc02b899d05d5007e0528817014a00443a187610f2e1f1406a881f0fc61c8c405882b02ca157436586d7109621142de8957020e007c135801d01760acc13b84a111ea084a05dc16501aa157436b85bd020e1f8c391880b003e007413586cd1082297c36587250f5e02ec15b82b5012a104c0be81d105020ad415b8a45157e17dc0d2818107521b120bec01d01aa067c027805301d3065c53a40bb8f5e065406a855d0d9a210452f81650dae16f408386d50d1a211436586df0e461f8c25088f5049a07ac3be802108260744412872510161c8c3f1869b10ba09142018b47105215540ed88788043035452f816514220ac429e80ba803f03542ae86cd1082297c0b286d70b7a041c36a868d118a185c36586df0cd6183c13884130a7e007c0be8021009e01243c28a4501d1091e2be884b0dbe09dc2ca851b039d08d62be82b30a3a165437588450c46269c163423394c61652052c48b0149072e2ef85e30dbe18ac34482d48347068c06a8165020e08cc31386df1536072a119c16501aa041c4ab81a303360b1c20182330dd21a340db885f00b203742ce423383462a6c53281cb0d09029605280110e82207440a8165012a16d43448874817708d42ca40a5814a203c24580ba8457166410cc53d0afa2a620f6c10716860b1a05fc7590f7a035438b87150fa61fec46c82710f4e14fc2a2869b150a252c04d82e70f0a19fc5228401082902ee00880bf0e79029e0be801e814b00442ae86cd108204bc36b85bd023e1b5434680a501761c9c3ab874702ca01e4053840f082607b40e8875a842705fc1198988814f157405387568177122c05d41ef96a2105c34085af0afa165c2ca84470a3a17320f6c5090b1107960bf8988803f151413182651296007c2d2863505d60c6c32141d18aba1b5434681651516035436b85bd13221b3442086170d9605f4129827103a20ea44a581cb091e2d042c786c483a3157436b861701aa09c412986d50d1a059454585bd13221b3442088450d9623d41d481cb811a252c02c848f0b821b140d5c57d0c9905f62a2826304ca02344a582e70b52170402c8443168102ee008855d0d9a210409786d70b7a047c36a868d108a1b2c36f884b022e02ec159830902d605940e5873a82d70ac40f740bb802202ec39780bf0f7502ee008855d0d9a210405d872d012a1e9205dc0a5114a02ec3b9878d0d2a229c12d807511e2043e21b84230dee1bec282822a817715743668841002202ec04a80110e5203dc478410d939204f403b86bc81ef04c421b8423079e259435e8505041e271205dc0950e550296008855d0d9a210409786d70b7a047c36a868d108a029439387570ea605944c8804f091602ea074c59509ce193a05dc1650562033407440a58022157436b8845021e122c3668841025e1b5c2de811f0daa1a3430b88450d96212c55a82b101761cbc03187bb02ca033405280e98c1e2e7c1ca40bb85622ad4097811f01d20acc1848ae3014a070c2d880f714ba04344c380bb0b5a034406b873a821b04bc39f8373102203345cf88d881ef04bc395878d019a2e7c30740e981d203dc086872d0aca1e92087c48b021d04be16782cb0f9e252c398410f802203a40878741102a0354097866302b21a445d5868682b3059443a412f973204c41ae83fd086e108c1e786b0821f00442ae86cb0dae1b3436a86df0b7a21043468117023e04bc55a8343021d04be36688410e5e02543dd411f80661c4427586ec822f15fc22084df0b2d043e00880e90aba1b3436a8841118a1a3407b810d033e043c08c8497093615041af83c1022d0466172835b022f1cec0b28460821f067c2ae86d50d1a0ac436b86090d961b7c43d8695114a00440f382a111e210dc21183cf01ea1f7415780a512be225412782b5158615ca010c19f1076126c24a8021157a2d74067873a821b1cfc04a881081ef04c41fe88f1086e108c1e786bd012a1b62074c72b0f1a1e5405fc55d014f1b3442080958752284201ec4d1090606aa01cc8450c46) (ReplayFast.packedGroup 6 0x2ac45048a0e8007000415f82b5056e0acc157801f0072059406a8011108204bc001874900860e6404a85e50bc6194c344846108be027e20785910a6a161a04ac55312ae058c06d895b0e8902063a986f1108220dc06a818104e2027c20785451486252c173875a8087006c15485530ea61bc442080d5008600843a2829701860a3a001c00105660abc00f801b00061bf402c86f88007007c01c801b00020abc3ea8011108204bc15980d50006020404d8399012a04c446980590d5a006403b809f032a25045d28a3c813f210452f8837030209c420784130a7e150c3c28587054e193c27c82050a2a173a04ac84101aa1dfc2a988a505520a9c0bd8127012a027c20785871746280c5728507051a0a5c22e409f82ca0f0c23083a70d22153c2de84f512ae2b9452740958552049c06a8181081e161c5d189491405000e00d82af0faa03544208a5f056a0adc15980030262010c02c86ad00320ff45d0819b0f42210415a82b7148a17243058aa5040e16ac05284130199016646981310aa627741548127135d010e4208a5f106e0604138840f082614fc2a1858714c60a9c53984f9040a173c44a400380361f5442080d50f121dfc2e88553054e2294102800300421d8c14b80f5051d008606a8b07033e067407440039082297c41b818104e2103c2098a290a7e150c2c38a6309f2173a000c01f0072059406a80010de21d4c3a680030dd61b8c37388450b7a188c3228403058e255c083825504ae029c0ca826b003a008404a874880430b1c12a8745020e01041268297037207b4101875d0376135c28b88570eb5000e0b2874d0ea61bc400186290d0e0b1c03c82570419000e0b2874d0ea61bc406a88371082297c04f874904c2221c06f88d9000601fc12b8399058e189c315862f1096178c3468277020e058c230817f0086104c2d585a90c9e17e4123400381aa059444380e301be098452f80bd0042189c315884b0bc609dc083817f003a16ac00189890b4a08d42fa864f145201640d2409f82ca027c12b83991235027e06a8841106e1d3437880f7017a1d140dc89210eb9016617283c88067136c1014001803e00e40b2816701aa004406e803300021bac37186e9108a16f431188410d1a100c1638957020e04bc5458255013e029c135801d00b202560f2827680b3059406a8107003a2a2c4ab8095081e290c13a87a8800300e40b280dd003e006c0b388d30002095c1cc82c70c5a18bc329868d091a118202aca050b0d000611880d502ca00cc0008054806700cc44386fc8003059406a82cd00020b2c3cd8a7f04c2221c071865f0cd2199442588450c2e16f42e9827708060b1c46c810703d20c8442f4055846205940b5823102ca035441b884101ee09ac05e8055110e037c07180210c4e18ac317884b0bc61a3413b810702fe00742d480031312170411a8059145225aa010c0d514be08c40b284030176008202ac0bd01aa297c1188165034618ac2f18095081e104c52185870f5213e42828055147a111c07241a3817a035452f823102ca100c010840f0826290c2c380610f52141422381eb1479039609381a280430594201823101aa00841e183c90d2214f401185bd0b2a165c0838515088e0f1c42f40dd803e00e40b2801b02ce035400880e504ba037437586e30dd221142de88410d1a100c1638957020e04bc545824d04aa01040538195003a02542078a4305120a5c0c8820309b609d410d428982ca0354083801d12ae1ddc13ac19b01c109762a9813102ca026c12b869b058e00340028b7b0c560a5c2f181630d05037606a80dd059a29fc32f866b0c850376118816501ba05ae314868702d5083610684130722118206ec83710820372072c11f0bbe19ac52440dd81aa297c11881650036154c0b3813101ee065413580bd01ba0a5c5bd869b00ea096c42e894109f214240c884870a9e0e9c5088a8500aa111c0e580e512ad064626881db0321037606a8a5f0462234c0b280dd081e104c52185870eee13e4282805514de111c0f5c1270396068a06ec3c307920e9c29e854f143a16542cb87790a32145423d8a1505ca1dda05ec0d514be08c40b28255033a065c433862b0c5a178c32989571386103c209858709f2015429980dd0179059e0b381eb0efe093e1308b8c80ab298c030805508a907ae3b186f90f06059400d80d50aa60a5c4528b7b170a026404d81eb1082029c0ca824f0f26145c12e86eb0dce21142de8645058e041c0f6824d008206ec101885709ae1e4212ec7890df21e0c0b289c3081e104c2c384f90425093e14b84d103b60972109c517168e166402ac25108a60152106c403058e01842238a6483d71e2437c87830c521a1c371816b88060b1c03c8a65088e01842968a0e814f059406a88371082060413880f708261bac37485bd0ce61a34053810682cf1be43c1816501aa095443386270c5218ac31686df106e21042f1865312ae041c0b1804901ee065c3c487831386103c2c384f90a66053e28c80e081ef297c13888cb0a7e20e42098595088e298a05ec003161900e600f80110e4e1cac00d813111a600e415787d50d7a27745d2800a8073007c00887270e56006c08c803911e603dc02b40a5957e225453184750b9d00e605280110e4e1cac00f801b02321cfc01c815b023a103c05e411d8b0e14342828965024e)) (q (ReplayFast.packedGroup 6 0x52405d41eb827e12d427f869e8347145c12a80cd08a2287452a86eb0dce21143048653058e14dc0ae81610346067c0ce819704d607ac32c85c90736071402981f083d719dc2d484ff075a082a0f2c1570efa20a401487af0e461f8c40582990e86006c3b087970e4a0eec15782b5056e277417e81e906b207941408abe83d32e9454f41e5862e1c8c40580290f5e006c3b080d50e4a0a0415b82b50a2e095406684510b921744319865d073614dc35b86b90dbe21045338449082a270a0d1c255172a07cc0e281a2834b082412f41a3809e014c4b9419b824a06045c08191826e01d43534181883a10b41e741578efa055c0b5c82902cf00a43d741578efa20a408a8553019a114412a8517003603540ab81630fea014c3b08797026228d406d823f020606ec2ef85e1051a1b7c42082af045628720abc2550036145c07c855316f620943cb8761027e06ec0ab828d0572195c4e4889282c70fcc26a8578822b154c5bd80cd0e860fdc00d87970ec205cc0988115023603c4199414f885a04f209fc857134225ea06fc28d01b606ec06f411f9352239a08bc4e10af1043e20582aa81ef0fd43638115023603cc14140e98aa60fdc1d18b171051039616682d1096503160ed8553171e1acc06284c481c70c3428b83af0a6e14cc259835f072e11e444a40df8a2e0c344db8b03097103762aa896e8193049442c8b81019201ec069c3b7079d03361dd8002817f21b441c404381a6010a05ec437070502ee4a282c6814f151454c40a59506262a04fc5e300e502562a98297051e030c154407989ae14244ea401f89ae0a1a001c01f0006205a024c6270c521b7c41b883904e1010e0248106803f000c3e28003103e010c1598003003e0abc15b82b500f21ebc2a987250b421d843cb82bf012a2bf414b8ae1104a0a3c146882901b606ec28b84eb10ae19142f2409590161f8c0b280d50efa0bf404a8197033a110c51d80e107322b4c0b1409590161c8c3f1816501aa025441289670092013c2e485b10f0a09c430a86130b76211c52f8a70812b154c26a894f088628ec06d829303760254414847b055a0ca447d84a7043e0a9a04acb95007617fa03cc0110e85010e001881f0ec2004400f80030e86010c12787ae808700442d0874300861df43cb872501aa154c57e8297104a2b84414851708e601e437586e70b7a19144ab8a91096901e6412880b0e461f8c0b280d5143a14f412e869b04b601e40ca88e510ba083c27c850f06b22d1c1098667080501e650e853f0a2e09c4308807904a215ca021c80b0e461f8c0b280d504aa128431386290c561b7c41b88410bc6255c0838163009203dc0cb814f123d000e00087570002007c0018043055e0acc3d280590035010e00087bb0002203c008873b00861e94040c0e7027d01e628b8a1d168e0e442be853b0b3207ec46385308087007c00188d30002203c34a88a5114e01d40218773052e096c08785870a0a1bdc0938033055602b410f82030322136c515404380060004008873b04aa203c43388a50d2a229c04d81650fee1f3c3888443004318bc34686270dbe0d140f7845a803314ec2bf8497092a13f44e840038f1a0006000801f00060abc15987a700361d6402c878e80070044000873d003e1e3c00d80030c52186c35085e10dc61d6446980210f4e098457180df01c601e40ad81610032108c0938033022e161a00cc1310e2e1f4c3fd8833079e010c1a98775003227f203cc26101aa1c543e987fb08060b1c4da825700860ffc2118127153601845218a8515da238c334861711b1010e098871710660f3c02181ad06a500863ac88d30262035438b87150fa61a6c04d80750042056c0ae803310660f3c02184e506a606540d98019035a20643ba8a5105ca115403c86150b762a6453c853d046501e61388b5d0a7e098c2ca851911b5010e098871710660f3c4a0807706a500e6282820f0451007626d843e8007007c000878f0036004439e80030f4e098443880d5106e2364420875911a61c543e987fb01ce221c571815b02c2057431085e70206007420785870a0a20cc09381170065007600e80d507860f2429e83ab0b2a1464531817d05ba217a001c01f00021e3c3ac801b11a6004439e80d50e2e1a6c03a80030dd61b9c42285bd0c8a00840ad8033106614144a08587032a103c0c0403388462eba010c553058e040412689b501b60a5c14881bb03b6206c28b8857103206bc5c340038f1e1d6438b801b0d3601d402c8841106e234c06a8003081e161c5218505103220cc05f8127032a067c54d81390eea1fa438180ad052e00cc3f64003908206041e18195074e14f44a08597106610f40fe40018002007c01c816501aa004400186eb0dc61ba437385bd10821a34329811f12ae041c09780db02ca2a2c06a884114be0ad415b82b3055e006c15f8043012a027c040874900421d142a9895a8007000415f82b5056e0acc157801f0072059400d80d50022000c33685e10c021a1c35c811f12ae041c03c80db014a010c04a87490aa60a3c149829703761d144d68b0712f61d443ad850914862964204843a814b0b343214095855e1f540b2809f151601e415a82b70566010c09880590d5a0ff404a8ba0813f0e645a0809f08c102562e88a2314b62142021c77f0aa60a3c14982a7052e2b943b184e5009e) (ReplayFast.packedGroup 6 0x21142de884101aa010408680d78206165c53d80d680830024415855d0dae1f142de8725019a0abc15987af0ec21e5c16089dd132207a4020807b0d2a1a6c32b825b073e02e20a3c0d50aba1b5c2de82c1020104ae133827880c30024415808d019a1d0c3cb87610f8a05cc09881210d7e017c0d68077005e04f416d8060822b166405b853f07ba09e2089c517055e14ec2c784b509c621da086c16104ae0b1a055c1310e422e9415387d50412083c35886570da201dc0a7409d81560432046c009019a11443be87230fc6202c41582550ab61b2c36b86cd0dbe211442087c5013a0b1c04680d502ba058406b81038afa15fc05240d78b2a165c28c8a80811b1df4391880b0fc60024415855b0dae21143e280cd0d9a210404e8255058e1824365866b08a202342be857f014a035c067826f16ae07cc47a80df01c305140a088e081bf009c0b481bd0b5617c2052c53d01490236004882b0ab61b5c42280cd0d9a21043e2809d04aa0b1c40586090d961b7c2288a1d0b2a050c4148519004e26740468824813b1c8c40587e30b7a185c15a82b7013a0354062ca7d0582291402189910f0a05f4138409d855e1d843a181730f2e27740f4842d1299023623d80091056156c36b884504aa0b1c36986530daa191c30486cb0dbe202c39180cd08a216540a18519090a009c29c81f309f2065425484cb05b60c9c3fa4061881e22b2013c0310139007609e80770d61002606680d30012009c04684d7019a007407c8829018a1ebc3cb87b905b60acc06a80cd08a2044c0708156803b00240468027019a0eec3a188290536051a004c0cd01a601840048027011a135c06684ad062a035422887f507e600743d782b30206044c50e4061804e04ac00480cd004e023425684d7062a1d0c0b187f48013002406f80d501f2009c04684d70776145c1d4830d075e02dc2ef865f0d6e29344a5812f150a0b6c4058797035e12ac42184f9096614cc3518b1d04ae0944372844b00c1037e15980df0f5d0026013812b022a09cc066808d004e135c18b84ad07761d0c1fb80090f2d045608a87ae80132c640d780091245040e37585bd01ce038459b810281c30384371416387ee15ec035833d08d6046a06fc027052e154c15780df051d023606680d301190526277848682270984159816315cd02363e28825004e033408980f9011a052441480c50f5e09840c0826110e2055e13080d5019a11442ca85970a2a0ea44be861b10822a62062c297018905260468027019a05243d7826102ae060657380cd08a2058e13080d512fa186c420821882af09844388a1c82930354096898f0fe9023640587e30e46009c06682af05661ebc2a98297051a06ec0ed882913ee1aa435086171082231409687f5011a260c2a28b5a825b0fcc00e4113804e044c095c29b0e85044e01380cd0e860fdc3cb8761021f04c40b9811b00be048435f40ef8a0e280a013c0cd004e034e2cd85be8183166c09685830b0a0dc4280841b140102ee5c0807b079d009e06683bb017615443be8725004e03bc3cb80c1099211ec3b087c50226034c47d84a7043e142c2818a9f021e153a069c13105de0bdc35f80d30a9d044e3e2876101f2051c14e847b0992154417e827f057212fc29286c906960d5451983cf15e9030606a879704aa1c9440587e30e4603341dd88250ff21fd400d876100e626745568041009e030408987af04c2261c3e689fc80e7067c06a82550bfe180430186df106e23145ae82710a7e150c1318595034216ac28c807302ba2aba089c3a10d3503be013877d01760eec15782b300361ebc07787970ec2277417e880d03d103be00d82af01aa095406683bb104a1fe43fa87970ec20b044ee81e9073a030402089668183089416d8a50804f1df412a880b0fc61c8c05d8551019a0eec3a183f701821e5c3b087c502e604c402d87af02562094264847b1596078425f8513004e036c383814909f228cc0d986bf15d203bc12589c8804f04c4089802703660dac35f402788f6132451984a70a16009c195830282932c7c30f412b84c20954066845102ae052427e84fb025615fc32a816312f626740df80410226036c383861b106e261c129856a82c709842ff8601109620dc382898704a606fc2b5412b819a11440a484fd04aa0b1c0cf8261025623d44ce85ff0c021b7c41b88c50b2e261c12983bd019e1b142248abc82af189c315884b0c061c1c35a899c8293067c12a82c7029204ac29d84950d26212c3828b9b0e0d04ae1308a0d0bda050c0a0812a8293095416388f5014627ec4ce405b826205cc1fb87250532047c08d81810d7e016c34d40c187ee1c942a882af05661ebc14c828d051e077c0ee80f301e21b1c35f80c10131051e2a88b1702c61acc1614121824a060409b40c180b6046a05dc0cd08a2055c3be87230fc6202c392882904aa00a428b87af05321d0c00d80d50f2e1d840f280bb0d36026c0a4853b0a7a04840e280c102ba0b1c0a3862d06be2c7a090c4b50d42210454240c184aa052429e853f0682035428b85c90b6217ac09081a304e206740cb8b9f01820d941b085330d72038642088ba818303544e180e1018219a20d1c60d0c2a1b7c2dd822a8293145c50e8a550dce0d7c0eb40bb81aa145c12a81a30a7615f42bf869b0b4e193404d86af03d607142e4815d01b2)))) (q (q (ReplayFast.packedGroup 6 0x15604285fd00aa0ea40e7817f030a12dc142409d819a0104030872701be1caa046c07f0a3205a42ca85330bde01c62bf8aa680a3157436586d31096194c044819d0a71011e0668041006a1d243968173085e1dfc1df813101c5009e066845100c2010412a802700e2011c2ae86cb0dae1b4c42586df00a2211432983c5058e02240ce85390e9610bc4cc4047813a009e12a81e7006a03342288061008200240388029003a157436586d70d9a1b4c42586df00a2211430b8609118a194c1e28231058e056c044819d004e14dc29c81f30a2613e4023808d018e10bc1df81311486282c34740c7811a1d740c087130856106c23d89ab140102360b18746811305040a1853f04f100763a0875f02e610bc3ca83bf02620072038c041006a018400480cd0e921eb437e855d085e1b2c36b86cd0dbe211430b8609118a011c3fe40518dbe212c28c81c300a101564258517022a287201ac08d006a00de315887b00e100d60468089006a0a5402080cd08a201843a58781085e1c043db8b990f62156c36586cd0cd62104462805504ae094401b87c1018e112c22485c9150209bc53887bf014b133406e40378f622e643db8037148d015603082c7011a2e642ad86d30ca61b2c36f884f0cd61ec43db8701008203343a5842f011200d414a845101461f04063844b0892015403f851902d214dc29985950bde0d7c0d54055814a0152063c1db0aaa2542052c1450b16067429b40558286067402a408d8112010400480cd029e18c40668009008201840448035029e0a542ad86cb0d9a19ac36f88c50462023412b8251014a031c34a80e5085e229407040e594ae1d72063c24d052a1e4c37c87830aaa076c148815701b603c4032857103f21e44470844b032a11244ac40a58ab61b2c36f8231109e114428b80e5006e031c3c88747017a05cc217849f06f102360668041011200d40048061029e0b1c0ad829508a2156c36586cd0da619ac42786df1082231432982310146023421788a5014a1a54070c11f0e3a0ce2052c2950f261e0c2aa81db0522055c06d80f10136019410a8791075223842258a5b08922a640b4826f14e217ba051c2310a2e287429b853301ca16642be857f06be028c0a285b2811b0a543a3808d13c21d742278695057602642aa81db13e60a4407886a4806b029431880a5006a033403080410e961e043b3842f0e02156c36586d70d9a1b7c30b8609118a011c52340a5806a027600487c281131cbc0208727019a10bc004874108a201842ae80e10d961b3412b82510dbe2104462872b0d2a290c39f809d0a7615f42bf80a504de022424b865705c6271c38540a58e621cdc052409d8e4e11442ca85970a560274137808912ba195c4e38734813b1bb42258a80806f157436688c510821b2c36f851708e6287405b85990afa15fc052826f092a13f401b40078692001a044c131013900c6018817c800f022400341a1878a072201bc0370fc106761bd848482af2dec367411d806e286a01ec551007903b621381c081c31c9c00487410ab61b5c422872b019a037e21782c702b6047201ac04100c2002406680e1029e156c36586d70d9a1b7c42286170c12231401a80df018e011c3a2842f02622cbc47540c7818e10bc0988a4311d600340e240c78d2a06043ad842b08361424500820f08fa0aac07684f7018e27c42934047833e011c16582d1092d037e066800900820184070814f0ab61b5c42286cb0dbe1b344628609006a185c3a387630f0610bc0b98047019f127c0cb404784aa0b1c11880cd08a2067c4bd899d11ea055c1388253019e037c0a1853b0afe125c53882e3008d055e29f854304ca050c0d080de829f1d7c217879502271c8447540e18012033422887410e4e1ca421782550ab61b2c36b86d30cd6211432982c70e6e1bb42c384f90a6614e428c80e10909037623d88f680c3010415782b300c203743cc40e394161ab206ec74903ee1cb2030c0610082053c0ab872f0e96156c36986530d961b7c427866b019a05cc21782b7056a0afc14a87010f621edc15780dd0f82145c29b811301c60e2c53387b5087a0fd42374157829e018402082af019a11442ad86cb0d9a1b4c42788410ca60afc0ce8157052a277c04688eb055e2e940ab829501ba1b7c427866b032e1e4c52d83a908e6044c53386c504da2a62046c29501ba277c0ce87470eba06044bc808d169d055e393872b0faa2e944f489dd0d7a259400281ad0a1a055c34d4163885e161a0abc25b128d053e0308041019a053c2ad874b0dae1b34369842f0c12231432987810ece095452187bf133a068c12a897b0e021edc15a82b3148a17ec0ab414f80c20abc02081630e8a1d8c5d2814e82c70334157855b0dae18243698653006a06740b1809b037a06045d287d5032e27a4521869b038b001434741bd857e26740d1c0a100a9058e06682af033a156c3698653057e2a4c52285fb02c50676217842b08361d1c4ee8a0082c70abc0b18181174a065c4ee8a4311a625820cbc379017a1e420c0c75b14861d1a0b1c55b057e1b3446286d70c120ad4159897b02af266419888fc829f27744698a6e806b00c401a86f504aa07c2030c0610081023614a869501ed0186004874105661eb4066875f085e23fa020c009019a114404687230fc6202c41580610aba1b2c36b86cd0dbe) (q (ReplayFast.packedGroup 6 0x207c04187af010b0acc0404083903e1fd42d08ae1179501fe02180730efa018e5cc804987d21d8421487250f2e018c0988891076a1afc0d68077009204f203ec79700fa1d82039c8250fea00a4021807300e2207a039c3e90052067c39287610f2e01cc5cc807d0f5e09844be861f0b722bda03ec4290e4a018c15d82b90cae2b1404c4073855e018c5cc4071888621ba031c06f1121018604f810480af2ca44be404982761c0c4f140438012205a01cc0e71096009c16c827c806f143428288c30da100a60148043006e00e43a0801107d62e643ca82170ebd010e5cc8039005200dc3a08011084e1e54089875e807300a4415402d805a0b4a01bc029006b000440a4029806a00dc01c802900860a6c26b8b19002223b45038760808700a401c80350086012400880d3002200dc02b84d505e620a42a8889f08f624a447d8b6b083210942338a9f067e140c2768025036a061c25f405790521544264847b0622015a02dc551099211ec02bca31097a09242768a328093004414c80e8808700d400880d3006a00e401480370efa059c39284ad0022154c14c888917321e5c0218419084a2a7c3e48503076a2bd40c4404390c6015c021852300fa13cc024828e80af010c2a680570a0626aa02bc3b3100a0f6a021c3d3093a153a014c029006a00440698824805300d401c8011006e00a414d804300221e5c3b0829b021e2e62021c42700860e8a014c03500720044014805b00ae004401b8b9901a61e5c3b0823b1121016e00888530b3620a43e2879700b61d8202ac3b3147900a601a803900aa0044014805781a61df2014c19f04aa00a41bb87af09f22c2a02ac4ad002200dc2a9885305322dec2cd81170efa095428b813f0f8a06ec14682b901ed01262a6806f1265010e2a583d4807300d4004801101a6205a01bc3f7002100d63a180090e7600d439780d30e56015c3934035886a1c9a018c3750559000600e800101aa00d401b8b98800300dc020801d07760abc15b82b500c62e643d887010f6e0354000855d028e114415f82c10d961b5c36686d301b61b7c2de88410ca6264408180490f8200c40288766806300dc5cc82b7056a0b0400e855d0dae16f44c886cd1082185c42280d50f6e1c043d88a7d0062010c5a48394806f007401b803901aa00d201cc037003a157436986530d9a210436b85bd0d961b7c066804101f20eec15782b3056e0ad406a812f149a00e415f82c10202264406d80550efe1d243ea89e90d5a01dc21786ff054e082432b813c80ab1144028805513d22774549810300921d7438e87d5118101563c4879302060122028c55503b60a4a024c51714ce14dc0508a808073007401b855d0dae16f406a8a4d01f20eec3668841025e0ad415b82b30c2e155c15080390f4203143b2403981f20abc15382a901f609040c68b65051e036c0a3403780820334004875f006e1e5421787210262011435880770072096c12c80990cae011e0918138808b1c840cd40398e4206b403b8039044e08bc104850d0cae00cc368403780820334004875f085e007406a8451006e1dec12a87951486208c3318045058e0744314804909f620dc42080a704e10116004877b04aa0104066875f085e007406a80370f2a290c411871f0fbe201c039899d01fa01143d687070f9a261a022c009008203343af842f0f2a056c3908ac50d3500de15780cd00121d7c0558794806b00742ae86cd10821b5c2de8a4d14fe00742ae86d7108a043436586df04621b3442085bd019a114406b402790961b7c41f897c803b007401b8041001201840668451003a1d2c3e1842f0aba1b2c36986df0ca608c43c08a43004e01fc0418251080614640b487b10f7e165429985ef14b601c2013c0cd00c2007401a80090082009c3e1855d0d96098442587070e961e042178a4306121b7c11883c50d9a1ec43df804504ae0272022c0cd00c2007401a8009008211443e1855d0d96212c36f83c50e9610bc0224035806a00743cc404580a20b1a00ec03500820024066801d0c62010404680cd085e02140b980470012018401a8027003a0eec2ae86cb0d9a212c36f83c50462022412b825104c21c1c18480db014601541df813114860114164809d0d1d01562ae86cb10961c1c07587830aba1b2c42582610dbe08c41e286cd00aa033a051c763077e04c450586828113010403080cd08a2002401a801d008e02342ae86cb0dbe08c436986530d9a210442582c70112028c03f851902d2165429985370bde17cc2be857f06be18cc32a84151565028e03080cd08a200240208035003a157436586df008e212c1e2842f00a32664028404582e6017c0d6804504d1023602380cd001201040308035004e00742ae86cb10961d14184870704c21d1c046824d04ae094405181810eb610ac20d81af00722802051c55d0d9a1b2c3a686f10ea602760758055918a1b7c02a408d808e0334004804100c200d4013801d0aba1b2c42587450e8e1b4c32986df109e1d343a98451058e0224051875d014a1d6c52d808d08a2157436986530d96213c36f80a30eba212c04486f100a2067427c85370a26161c215841b07622802042c0cd0012010401a801d0c621c9c0138047019a00240208061006a007439581190e7e157436586cd109609843838309013a095c12880eb118a1b7c39887370dda) (ReplayFast.packedGroup 6 0x39c0cf846d0abe032c06886cb0d9a212c33588c504f606fc0e385a90c720c3c1f18541092a0d8c24b40598c6e196a004c5570011015606181348097053407a404982ee0042022c04b05c20c9a021c421159900ae03b802f0056083c113403d827602a409b40399292161a01bc8d30e7100d60e981928053064409d40218006000439d875702e6007c217878d0f7604c409e81211431007e0008816803300240148019003e0f342138a170f29007e014800911e2002400c801f0ebe1e540108b988053002441540218e4204c44c982f5008a0b4a00cc0350013007c004801915fe0fb40148037056602040104037803e002400c83ed006e1d2421a877f0b0e234c1ea850500a900660148019001200e40428063103d00e601b87ae80431d6421a878f0b0e234c28280671065002601b800900521e9415980e70086034c0418443004100de00f80190aa60a5c54e812d0005006600f805907da00a407c8049053a00642a88a1e8033007c01b8059005203e4024803900b60eec18a803d00320acc5d087ab033e0d3c2c3825509f20dda024c05d0ece00a401b801f00b201bc07c8745086a154c2678a6d07da012202ec059003e01bc4bb84cf006e017424482f311f616042838509105a0ecc1bc405d805201cc0b2807100de12b400f831704aa219c313862f0cd61b7c346823100ba1f5c221806c80bb01c400f80730052095443386270dbe08c4317868d0c5a194c335816500de12b418b8a5b08862dfc4858aef068a0174187407380b2154c00f806f099e29b401c803707da00a407c8759086a2e64024c0490b0e1b2413f8913044501c6014801f00b200dc2a9806f01f20abc5cc804907da11dc3a3406f8072007c01b80590aa600a41f680f9062a00f403780190ec61d1421a858707aa234c282877080330eec038801f062e00a412a88670c4e18a4315866b0dbe231430182311242242c1c6832d104215f4556801880e326d440d8819066213e4439875880df00a407c82af17320aa406189ac80db2dfc2cc890b068a0c3c28a805d8afe2b7202dc775010a1d9201ec3ed09aa00f202cc0030073034c01bc01f006e000c01c8797006e207c3be8029003e000c5cc87610886059439283ed1052016415780d880b32774037888107a900f6179833b066a02c40368025117900de014801f01f201f414e8a6b006d00e62d08976806f05ac3be403180021e3200fc01f00620d3400140319732007c0188001102a109c2c385850f2a00dc282850d08c61b444ca81270ebd00860c1897d017e2cd200fc05b004201640188029007201cc02e84d70622007c23d80a5124e00f4040878e803f0234040878f035e290c00f809680bb135c1888af3087e237c03c83d1148500e602d802100b200c4014807317320c4402e81b9007201fc3cf4039837213442a8807102ca0e4c22181b703961a1434886870cd61b7c01c8aef108a231442d8231178a16643d4810d058e14ec29e89c1011101c63ac84350f1e161c4698505146220cc2a6840d093e0544226405d84360174046807100ff02043f6407181ce020440d870715b2241a02ec0f904e6154c14b8b7b12fe01740388435111e161c2b6814907aa21a41da82d70ffe002c28288de80bb154c07c829712fe2dec5c2807f063a10d4452810b0b0e0264469850502920174434801302f101fe3c78759086a1a6c02e80c90de501ce02d8aff0061016e02d803080c300043f5402180b200c4014802100c2034c3ba816501021d942a9877508861db41888bb9036e132423d84bd00fe1a12030c31100e6030403087ed0102110c3cf855302ca095406c88670fe2189c264847b097a01fe36f810880c303040308165147e10d4521878e80c30954029884900c20b1c0ca80e70c5618b4301865300fe02342a988df0a12290c0c487c9012d02361b687a68043016401880210051020e004880e8043016c57f83bb01061db43f387c70e121fbc3f68255033e110c0b288671092013c010408381061ddc3b787690eea110c0b28393039606dc42d89c10d0a1a44343866b0dbe2114462890b0b320b1c086853b0a7a0226295849504ea0f82041c25500a6022421a858709f2020c0ae816102ca206438a87d3033e26742ff86010c061b7c46286bb169a298429982df0a32276c22a408380a60954041408980a6095451f8083858e212431585e304de041a02cc029006201645cc40738012000c2cd88b30f19016602c82b3055e03e403980950f3d01ce02c82b3055e03e402d82bf0582034c03884350092161c3d3839309f2110c51b845e80e31d243ac81b90639016e069800280b30acc15780f9001201643f5879f00921d4202cc0f901a6000c02c80d30006016c038874480b301243d380710ec901262a980590091016e3a3875908b20fa44464049886a0aa42c382a701862e8c5728292806320ac014804901061df4014804900e62e6440f844306221fd40298165177620a42a884c908f6130c0dd80310f5e0acc07386188063207c01882af0401012602d8b990002012440b405b80e600a403e87af0efa1fd41888b3300b620a203ecb990002205c1f4807c807b154401e80890d5900c623d84c90aa600c2044c3b50a9d015e073805680ff095423d84c90aa2014c57b81f1032a06ec5134057909619ac02b4073805201cc3be807f0107))) (q (q (ReplayFast.packedGroup 6 0x1ca00ec00f0f220064002877f05f20de403480f6801f006418b8311000a1dfc034855f015e1b2c366884b109e231448382b3000a1dfc48983db00ce0f542c382db06de152c27c849314061114276807c800b00143c880310f2e00363a380bd0f02003c21a80dd1405001600280190ab61b5c30482550f2e2674006872b0da6194c36688c50e8e008400bc873086a13e45a6853905b60c7c5b58786801b00043c68019000a156c36b86090da6067c12a80d10f2e2674556804f0e8e21cc05884f901c500163cb800d0f22006400287870abe1b4c32986cd118a1b2c42780010f1a1e043b1874710e613e4122801708e6145c4bc8493063214c200bc081010e00dc288803f0a9a1daa002c797000a00043c687810e5600343c880190e8e223c2ae86d7108a1d8c369865310e60c5c27c801d021a1b34462855714ee0914053803508e6145c2498023002e14c201ac081010e020c037807e803b13e445282af057e1f5429980f50a2e0142006c0010f1a00341d987470f2e01cc439400d80021e340068747001f1e5c2808872801b006424480010f1a1e043b1800d055e0ae4292808d0ab6145c36587970dbe166421e8747110210340cb400d80021e343c082a9054e12243cb8747017a15d40938378800b00d40dd87630f0200143c88039001e03e400c855b0d96213c00e851700761e3425c83dd00f2003201ac7630f0200143c88039052a006401a84d90ab61e1c03186ca806b00143c88763052a1e0403585490baa012402b80f301e2026433e81a90069015e48c8057051501263b18295000a1e443c0806b0a92175407c80650092075433e801d0e1e1e32035c2950ace055c032832f03aa06c433e4039852a020404280870ace055c044832e800b00143c38763052a1d1c3cb80f90032155c010888f018201aa002c7630f0200642af86cb109e1e5c3a38907052a03e40408087170a0014010843510e600dc06e8038816300642ab8a770143223c3a3407f81020f54218841f011e280a039c50101dd018620f864a80bf0a2c147807f01010036039800c80af0aec04c400d801a018407888a3052a1ed438780490252246404c400d8aae0a5428b80010fd602c433c805f0aba1b2c36986530f6a0314024805702ae152400681ad0f0d00360fc81ff049a003429982ff0cc1015e0dd81d90142015a062c1110236036c0578443137102c63da870d0f0d0286221803a80e70c3405089ce806f00dc276803e80df15340394059815624ac0678305018a282a02bc0c9013100e639c8437007100be17f8077005e010c02c800b0a1601bc4ba894701620692022c26100e1009e076872701ce1574365884b0daa191c36b88450cd61bc43a682b300ae009c13e882f096208dc2258449021a035c531811d008a04aa07bc0af00cd03b603480f90ec21d2c3a3802101561164076406b80d60fbc08d40ed815e0f52074c8b31486039653b80aa81c7194c423849b002e14e2052c4fd0149038605f809881bf156c00c4029824e1e343dd8817172200a421184370ded0236040808c81bb049c01e40d99426192449e40c194ee0302052c0a51445035e05285c881ab02940d0407f830e01fa046c0870119034e009801500160042068c25511d1033e0558584819b02ac3f240cb88a205ea001c16d000503260b78002818f106400140c588d2000a061c429000503060b98002817f05d400140b7885e000a057c3eb000502ae213800281530fa400140a787ce000a052c009100e157c36586df0cd60dfc1be8b7d14e5028e12d8259013100f601e809f026d016610785030459005e1ad82e900b20e6a001c0030012005c40f407d837601f2050c66b109e2b0201ac211006900160028238805b00140164029800a00a204fc0050d4d0276002869a8133001404c406f85f607d202ec00506a622043794011800a025435e834706a20d4c008805d00dd025600c855d0d7e02742078094813b001400086f30db1025600280010db21b54346835302b203b202ec45107d603b402e4063861a145c5c580db0f1602da022c38f00890146028806281230294031408f967e018a046c87900c500fe01f806281132da4031408783b6018a042c4cd00c5020e269806281031554031407f895a078a03ec4c700c501ce25f8062806f1204031400f895a0c52006c4ad09b9001603f80050e4a00dc1398091011e0af403e8072800b003c002800d0d4901fe0078005001a1eca011c0af0046124a01bc091011e021c4d8807f001e003400286a50e4a021c048808f0002229c44780190aae168c39280870122023c007800d000a000445384350b0e223c33e80370766049c20682ab08ca0884019407f8dfe023c0438091136215542a9807f055e1c94390800f001a0014031854b0d4a0204039842f10e6145c2b086cb0dbe166421e867d081a234c18540818122023c04380cd066e229a03fc08f010e02444d8800f001a001435280870122023c00088a70e4a01f6048800f10e60a9c5d28ba311920d5a039c00f000a0034037c0010db1018e3ae88290002204c3c987c100de206c21385870a1a1414400871d00c501be00c882900e6204c037875c806f00dc282887280f30fbc0e6407388a20332038c18b12f901be21a84510aae23c2036c4f90331018e093802880bb0d5c00a800b00260b4c16b83d280b7) (ReplayFast.packedGroup 5 0x1eec40b8039009e1dcc05b801100520114044804d0122000c02340298f76205c0148075009e1dcc03980d300a20152014c0290f7500e640b80190aae1d5c53b8084802300e401d8011000a0494155802300c2000c09c4055854e0aac0aa8091000a01fc0928010809f00642ab80550ab61b5c0028811033e18243698021102e0954068899d155a02140278a77019a266407140558032205c2ab800d0009014e00087230fc620943be87af033e0984073805b00e2014c15f82c115f1012e1d980af018e0f52018c04b00a9009e048803b0039005e01d804c802b008c1ed82a7005a0282007c087001d004e02c8066801b00c453b800c800b00243af855d0ec2005c00087570d9a2314365884f001200543ad801308e629dc0028979014e2cc2009c0150eb600243af855d00261d2c36688c500021d5c3b08079002e009c53b80cc804f161c03683d8802f00042c180ab0b09004e0138745002600243af855d0d9a2314000875700fa1d6c3b0874b00f2023c2a7809708e2161c05184f9002e2802009c081002501f603e8760804f079c38980158ec200043ab80090139004e3a48009004e1d7a005c0150026002c04a86bc8157014419240a1848608f400e400f81ba0282002c00f00090036006800481472c4c002405980b20012050c0bb000900be0178004813b03a4002409181460012046ca0b000902264b88004805700ac002404d809a0012043c1530009021621c800481072e44002407f88fe001203ec091000901ee469800480f311640024077879e001203ac1310009001e003800480e71bec002406f93ba0012035c9a9000901a604e800480c701d40024061843a001202bc20f000901462828004809301dc002404580f6001201fc50d000900ee0d680048073069c00240378366001201ac25b000900c6459800480470824002401d844e001200bc49305b624aa007c0ab001e2c4c27c850501a6124c16d8060801f02ac2c3400d816e290a001c00301c100163cb80010f1a00343c680a1000a1dfc00c855d0d96212c00e8581002e1444007836f0f0e09845b58b010e55005e3a380230ec6095400e84f1000a1dfc00c87910aba1b4c32986cd118a1b5c3048617108a1e0415382af058e261c4ce801701fe1caa011c783000a1dfc00c87910aba1e04050801d0e8e09842c084f90da6194c36688c50d96212c5d182af0e0e1c140dd8031006e11cc011849312fa03ac16d872b01aa255448880ae80630abc05080190aae152c53b83d5000a1dfc00c80af008a1caa00ec0190142155c0728586801f0064007872b0aba1b2c42580050ad21dfa007c797001e1e4400e85871256)) (q (ReplayFast.packedGroup 4 0x49c1b48a9e801f1df412a80030f8a001400780dd153e011409e815b00220b1a007c0030082063a004c0050082063c035806880071f14002800700ea1c8c3f1834b06aa015c041806f00ee048c15786bf0092009c3be82550012026c03580190ab6010436586d70da621ec00186df108a194c01780c3058e209445b8b5102be14640528a62801300143e2807506960d5403b86bf00ae001c04181230092009c3be825500de0abc04c8069014200240128019053e21540ad8718800f00143e28075003e0eec00786bf0092001c0c78057002a024c09188a5054a16340994015803e001c3a18005018605942078875000a1f1400f8075001e1afc1dd8007031e015c02480270efa095406187430d22211443382af00dd001e00287c500ea007c00786bf00921d0c046813b002a02b405a80b3002e01d400786bf0092010c02b82a3153e001c0154017800a1f1403a801f001e1afc0468743002a02cc024802d0039005603a801f001e1afc024813b011a052c04c8017005e00a400a402f806e00ba016c0050f8a01d400f800f005a0f6c35f803b0efa00dc0ca808d02b601240188743011602fc01c87f507da20ac1508053151e0abc02f403984aa21bc06c83dd15f500a600f80690196014c054882a8003000400140118c5621ec06f4003800a) (ReplayFast.packedGroup 3 0x32000c0038557000200140068011086a161453b807b0016019c0538012800f000c00280f9001e0014003817100c6000c00a8033001100560088b4500d5001e07c8003000a001c00d8011168a00842c28a77009621cc01f89fe802301444398000800f03e40018005000e003e02888730041001e0028003000e049c004c07b01a5001e002807501f20aac04f8023013200843998881011a0172001c0050f8a001c00180090f5e0acc0078011002a00f44408000802b01d409281230d7e02640248023004d0046031806500d605c401a81330172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1936521 : (runProg 6 (evenMask 217) (s1936521,get4 s1936521 0) p1936521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h89 h90 h122 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1936521 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4121,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1021,(R u37 Z2278 37),Z3509⟩,⟨(R u7 Z306 7),Z1373,(R u121 Z2525 121),Z3746⟩,⟨(R (R Z569 u28 28) u44 44),Z1759,Z2784,(R Z3907 u29 29)⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1974 7) 37),Z3198,(R (R Z4001 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4153,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1112,Z2362,Z3578⟩,⟨(R u7 Z341 7),(R (R Z1446 u90 90) u96 96),Z2580,Z3786⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R Z1839 u44 44) u52 52),Z2845,Z3934⟩,⟨Z880,Z2055,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4039⟩⟩,⟨⟨Z141,(R u71 Z1167 71),(R u63 Z2385 63),Z3653⟩,⟨Z410,(R u32 (R u30 Z1609 30) 32),Z2643,Z3831⟩,⟨(R u7 Z710 7),(R u37 Z1875 37),(R u57 Z2926 57),Z3957⟩,⟨Z921,(R (R Z2138 u44 44) u58 58),Z3352,(R Z4060 u29 29)⟩⟩,⟨⟨Z182,(R u57 (R u26 Z1239 26) 57),(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u43 Z497 43),Z1725,(R Z2696 u120 120),Z3881⟩,⟨(R u32 Z775 32),(R u37 Z1910 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z3978 u14 14) u62 62)⟩,⟨Z964,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3433,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4127,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,(R u101 Z2311 101),Z3515⟩,⟨(R u71 Z320 71),Z1387,Z2541,Z3760⟩,⟨Z579,Z1763,Z2797,Z3915⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R (R Z3210 u94 94) u122 122),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1124 u94 94),Z2368,Z3615⟩,⟨(R u71 Z362 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2592 u122 122),Z3792⟩,⟨Z637,Z1846,(R u56 Z2862 56),Z3940⟩,⟨Z894,(R u57 (R u43 Z2067 43) 57),Z3319,Z4044⟩⟩,⟨⟨Z155,(R u71 Z1174 71),(R u63 (R u43 Z2394 43) 63),Z3660⟩,⟨(R (R Z436 u74 74) u89 89),Z1659,Z2675,Z3854⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),(R u121 Z2936 121),(R Z3963 u14 14)⟩,⟨Z932,(R (R Z2143 u44 44) u58 58),Z3384,Z4080⟩⟩,⟨⟨Z186,(R u57 Z1251 57),Z2480,Z3715⟩,⟨(R u43 Z509 43),Z1734,(R u37 Z2712 37),Z3885⟩,⟨(R Z780 u14 14),(R u101 Z1933 101),Z3086,Z3985⟩,⟨Z971,Z2261,Z3439,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,Z2330,Z3566⟩,⟨(R u71 Z328 71),(R Z1391 u89 89),Z2560,Z3764⟩,⟨(R Z593 u74 74),(R Z1813 u107 107),(R Z2802 u120 120),Z3921⟩,⟨(R u65 Z856 65),(R u56 Z2025 56),(R u63 Z3231 63),(R Z4011 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1129,Z2372,Z3619⟩,⟨(R u71 Z367 71),(R u32 Z1559 32),Z2613,Z3811⟩,⟨Z687,Z1856,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3946⟩,⟨Z906,(R u57 (R u43 Z2080 43) 57),Z3327,(R Z4051 u29 29)⟩⟩,⟨⟨Z160,(R u56 (R u32 Z1191 32) 56),Z2435,Z3666⟩,⟨(R u26 Z454 26),(R u37 (R u1 Z1678 1) 37),Z2682,Z3861⟩,⟨(R u71 Z740 71),(R u101 Z1898 101),(R u121 Z3027 121),(R Z3968 u14 14)⟩,⟨Z943,Z2154,Z3390,Z4086⟩⟩,⟨⟨Z284,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2488,Z3721⟩,⟨Z522,Z1751,(R u101 Z2736 101),(R Z3897 u14 14)⟩,⟨Z795,(R u101 Z1939 101),Z3097,Z3989⟩,⟨(R (R Z995 u28 28) u52 52),Z2265,Z3471,Z4109⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,(R Z1075 u69 69),Z2356,Z3572⟩,⟨(R u71 (R Z333 u69 69) 71),Z1430,(R Z2566 u58 58),Z3780⟩,⟨Z597,Z1819,(R u63 (R u56 Z2815 56) 63),Z3928⟩,⟨Z868,(R u56 Z2031 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4034 u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1158 71),Z2376,Z3644⟩,⟨Z386,Z1590,(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨(R Z702 u94 94),Z1867,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3950⟩,⟨(R Z915 u90 90),(R Z2112 u107 107),Z3335,(R Z4055 u29 29)⟩⟩,⟨⟨Z164,Z1209,(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨(R Z462 u14 14),(R u101 (R u65 Z1704 65) 101),Z2689,Z3866⟩,⟨(R u71 Z751 71),Z1905,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3973 u14 14)⟩,⟨Z948,(R (R Z2168 u74 74) u122 122),Z3425,Z4092⟩⟩,⟨⟨Z291,(R (R Z1364 u28 28) u59 59),(R u57 Z2499 57),Z3739⟩,⟨Z546,Z1755,Z2753,(R Z3901 u22 22)⟩,⟨(R Z808 u96 96),Z1958,(R Z3102 u122 122),Z3994⟩,⟨Z1017,Z2269,Z3500,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u37 Z2281 37),Z3510⟩,⟨(R u7 Z314 7),Z1374,(R u121 Z2529 121),Z3756⟩,⟨(R (R Z570 u28 28) u44 44),Z1760,Z2786,(R Z3908 u29 29)⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1115,Z2365,Z3579⟩,⟨(R u7 Z343 7),Z1487,(R Z2588 u122 122),Z3787⟩,⟨Z628,(R (R Z1842 u44 44) u52 52),(R (R Z2853 u120 120) u127 127),(R Z3935 u62 62)⟩,⟨(R u26 Z884 26),(R Z2058 u120 120),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4040⟩⟩,⟨⟨Z152,(R u71 Z1169 71),(R u63 (R u43 Z2388 43) 63),Z3654⟩,⟨(R u65 Z424 65),(R u32 Z1614 32),Z2644,Z3832⟩,⟨(R u7 Z713 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),(R Z3958 u62 62)⟩,⟨Z922,(R (R Z2140 u44 44) u58 58),Z3353,(R Z4062 u29 29)⟩⟩,⟨⟨Z183,(R u57 (R u26 Z1244 26) 57),Z2467,Z3710⟩,⟨Z499,Z1726,(R Z2699 u120 120),Z3882⟩,⟨Z776,(R u37 Z1911 37),Z3083,(R Z3980 u22 22)⟩,⟨Z966,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3434,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4128 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,(R u101 Z2320 101),Z3519⟩,⟨(R u71 Z321 71),(R Z1388 u89 89),Z2547,Z3761⟩,⟨Z581,Z1765,Z2798,Z3916⟩,⟨(R u65 Z847 65),Z2011,(R u63 Z3225 63),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4165 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1126 u94 94),Z2369,Z3616⟩,⟨(R u71 Z363 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2593 u122 122),Z3803⟩,⟨(R Z647 u69 69),Z1848,(R u56 Z2863 56),(R Z3941 u22 22)⟩,⟨Z897,(R u57 Z2070 57),Z3321,Z4045⟩⟩,⟨⟨Z156,(R u71 Z1175 71),(R u63 (R u43 Z2401 43) 63),Z3661⟩,⟨(R u26 Z443 26),(R u37 (R u1 Z1666 1) 37),Z2676,Z3858⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),(R u121 Z2937 121),(R (R Z3964 u14 14) u29 29)⟩,⟨Z935,Z2144,Z3385,Z4082⟩⟩,⟨⟨Z187,(R u30 (R u26 Z1293 26) 30),Z2481,Z3716⟩,⟨(R u43 Z512 43),Z1735,Z2722,Z3886⟩,⟨Z785,(R u101 Z1934 101),Z3088,Z3986⟩,⟨Z982,Z2262,Z3443,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,Z2340,Z3568⟩,⟨(R u71 Z330 71),(R Z1393 u89 89),(R (R Z2562 u52 52) u58 58),Z3775⟩,⟨(R Z594 u74 74),Z1814,Z2806,Z3922⟩,⟨(R Z859 u89 89),(R u56 Z2028 56),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4012 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1135 7),Z2373,Z3620⟩,⟨(R u71 Z368 71),(R u63 (R u32 Z1560 32) 63),(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨(R (R Z699 u74 74) u94 94),Z1861,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3947⟩,⟨Z909,(R u121 Z2096 121),Z3328,(R Z4052 u29 29)⟩⟩,⟨⟨Z161,(R u32 Z1199 32),Z2437,Z3668⟩,⟨Z455,(R u101 (R u65 Z1692 65) 101),Z2683,Z3862⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),(R u121 Z3029 121),(R Z3969 u14 14)⟩,⟨Z944,(R Z2164 u122 122),Z3410,Z4089⟩⟩,⟨⟨Z285,Z1341,(R u57 Z2490 57),Z3722⟩,⟨Z525,Z1752,(R u101 Z2742 101),(R Z3898 u14 14)⟩,⟨Z797,(R u101 Z1940 101),(R Z3099 u122 122),Z3990⟩,⟨(R (R Z996 u28 28) u52 52),Z2266,Z3475,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1103,Z2358,Z3574⟩,⟨Z334,Z1440,(R (R Z2567 u52 52) u58 58),Z3782⟩,⟨(R Z598 u74 74),Z1822,(R u63 Z2817 63),Z3929⟩,⟨(R u26 Z873 26),Z2033,Z3302,Z4036⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),Z2377,Z3645⟩,⟨(R u1 Z389 1),Z1591,Z2624,Z3828⟩,⟨(R (R Z703 u74 74) u94 94),Z1868,(R u57 Z2923 57),Z3951⟩,⟨Z917,Z2117,Z3337,(R Z4056 u29 29)⟩⟩,⟨⟨Z178,Z1220,(R (R Z2458 u44 44) u64 64),Z3691⟩,⟨Z493,Z1712,Z2693,Z3868⟩,⟨Z758,(R u37 Z1906 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3974 u14 14)⟩,⟨Z952,(R (R Z2169 u74 74) u122 122),Z3427,Z4093⟩⟩,⟨⟨Z293,(R (R Z1365 u28 28) u59 59),(R u121 Z2516 121),Z3742⟩,⟨Z548,Z1756,(R u56 Z2754 56),(R Z3902 u22 22)⟩,⟨(R Z809 u96 96),(R u37 (R u7 Z1962 7) 37),(R Z3104 u122 122),Z3996⟩,⟨Z1018,(R Z2270 u107 107),Z3501,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,Z2299,Z3512⟩,⟨(R u7 (R Z317 u5 5) 7),Z1384,(R u121 Z2532 121),Z3758⟩,⟨(R (R Z571 u28 28) u44 44),Z1761,Z2788,Z3913⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1121,Z2366,Z3613⟩,⟨(R u7 Z344 7),(R (R Z1494 u89 89) u94 94),(R Z2589 u122 122),Z3789⟩,⟨Z631,(R (R Z1843 u44 44) u52 52),(R (R Z2856 u120 120) u127 127),(R Z3936 u62 62)⟩,⟨(R Z887 u22 22),(R Z2061 u120 120),Z3317,Z4041⟩⟩,⟨⟨Z153,(R u71 Z1171 71),(R u43 Z2389 43),Z3656⟩,⟨(R u65 Z428 65),(R u32 (R u30 Z1620 30) 32),Z2645,Z3833⟩,⟨(R u7 Z714 7),(R u101 Z1889 101),(R u57 Z2928 57),(R Z3960 u14 14)⟩,⟨Z924,(R (R Z2141 u44 44) u58 58),Z3359,(R (R Z4063 u29 29) u62 62)⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1245 26) 57),Z2471,Z3712⟩,⟨(R u43 Z500 43),Z1729,Z2700,Z3883⟩,⟨(R u32 Z777 32),(R u37 Z1913 37),Z3084,Z3982⟩,⟨Z969,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3436,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1056,(R Z2325 u125 125),Z3563⟩,⟨(R u71 Z322 71),(R Z1389 u89 89),Z2548,Z3762⟩,⟨Z590,(R u43 Z1773 43),Z2799,Z3918⟩,⟨(R u65 Z849 65),Z2022,(R u63 Z3226 63),(R Z4008 u22 22)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1127 u94 94),Z2370,Z3617⟩,⟨(R u71 Z365 71),(R (R Z1499 u89 89) u125 125),Z2594,Z3806⟩,⟨Z680,Z1850,(R u56 Z2869 56),Z3943⟩,⟨Z902,(R u57 Z2074 57),Z3322,Z4047⟩⟩,⟨⟨Z157,Z1182,(R (R Z2433 u107 107) u127 127),Z3663⟩,⟨Z444,(R u37 (R u1 Z1672 1) 37),Z2677,Z3859⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),(R u121 Z2942 121),(R Z3966 u14 14)⟩,⟨Z938,Z2145,Z3386,Z4084⟩⟩,⟨⟨Z188,(R u30 (R u26 Z1294 26) 30),Z2482,Z3718⟩,⟨Z514,Z1749,(R u101 Z2729 101),Z3895⟩,⟨Z788,(R u101 Z1936 101),Z3095,Z3987⟩,⟨(R (R Z992 u28 28) u52 52),Z2263,Z3469,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4137,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1067,(R (R Z2353 u14 14) u62 62),Z3569⟩,⟨(R u71 Z331 71),Z1428,(R (R Z2563 u52 52) u58 58),Z3776⟩,⟨(R Z595 u74 74),(R Z1817 u107 107),(R u63 (R u56 Z2808 56) 63),Z3925⟩,⟨Z864,Z2029,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4014 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1139 7),Z2374,Z3632⟩,⟨(R u71 Z369 71),(R u63 (R u32 Z1562 32) 63),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R Z700 u74 74),Z1865,(R (R u56 Z2883 56) u64 64),Z3948⟩,⟨(R Z911 u90 90),(R u121 Z2100 121),Z3331,(R Z4053 u29 29)⟩⟩,⟨⟨Z162,(R u56 (R u32 Z1200 32) 56),Z2439,Z3670⟩,⟨(R u26 Z456 26),(R u101 (R u65 Z1698 65) 101),Z2687,Z3863⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),(R u121 Z3040 121),(R Z3970 u14 14)⟩,⟨Z945,(R (R Z2166 u74 74) u122 122),Z3412,Z4090⟩⟩,⟨⟨Z287,Z1355,(R u57 Z2493 57),Z3724⟩,⟨(R Z541 u107 107),Z1753,(R u101 Z2745 101),Z3899⟩,⟨Z799,(R u101 Z1941 101),(R Z3100 u122 122),Z3992⟩,⟨Z1001,Z2267,Z3488,(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4150,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1108,Z2359,Z3575⟩,⟨(R u7 Z339 7),(R (R Z1441 u90 90) u96 96),Z2570,Z3783⟩,⟨Z599,Z1825,(R u63 Z2821 63),Z3930⟩,⟨(R u26 Z878 26),Z2048,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4037⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),Z2382,Z3651⟩,⟨(R u1 Z398 1),(R (R Z1604 u96 96) u127 127),Z2641,Z3829⟩,⟨(R (R Z704 u74 74) u94 94),Z1869,(R u57 Z2924 57),Z3953⟩,⟨Z918,Z2126,Z3339,(R Z4058 u29 29)⟩⟩,⟨⟨Z179,(R (R Z1232 u96 96) u120 120),(R Z2459 u64 64),Z3696⟩,⟨Z494,Z1723,(R Z2694 u120 120),Z3875⟩,⟨(R u32 Z764 32),(R u37 Z1907 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3975 u14 14)⟩,⟨Z958,(R u43 Z2188 43),Z3430,Z4094⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1366 u28 28) u59 59),(R u121 Z2519 121),Z3743⟩,⟨Z551,Z1757,(R u56 Z2765 56),Z3905⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3116 57) 63),(R Z3997 u62 62)⟩,⟨Z1019,(R Z2273 u107 107),Z3505,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 Z2307 101),Z3514⟩,⟨(R u71 Z319 71),Z1386,Z2537,Z3759⟩,⟨(R (R Z572 u28 28) u44 44),Z1762,Z2796,Z3914⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4159,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1123 u94 94),Z2367,Z3614⟩,⟨(R u71 Z361 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2591 u122 122),Z3791⟩,⟨Z635,(R (R Z1844 u44 44) u52 52),(R (R Z2857 u120 120) u127 127),(R Z3939 u14 14)⟩,⟨Z891,Z2064,Z3318,Z4043⟩⟩,⟨⟨Z154,(R u71 Z1172 71),(R u63 Z2392 63),Z3658⟩,⟨(R u65 Z431 65),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2646,Z3835⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3961 u14 14) u22 22)⟩,⟨Z926,(R Z2142 u58 58),Z3382,Z4079⟩⟩,⟨⟨Z185,(R u57 Z1250 57),Z2475,Z3713⟩,⟨(R u43 Z503 43),Z1732,(R u37 Z2703 37),Z3884⟩,⟨(R u32 Z778 32),(R u101 Z1932 101),Z3085,(R Z3983 u29 29)⟩,⟨Z970,Z2260,Z3437,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2329,Z3564⟩,⟨(R u71 Z327 71),(R Z1390 u89 89),Z2551,Z3763⟩,⟨Z591,Z1788,(R Z2800 u120 120),Z3920⟩,⟨(R u65 Z853 65),(R u56 Z2023 56),(R u63 Z3227 63),(R Z4010 u22 22)⟩⟩,⟨⟨(R Z87 u74 74),(R Z1128 u94 94),Z2371,Z3618⟩,⟨(R u71 Z366 71),Z1553,Z2610,Z3810⟩,⟨Z682,Z1853,(R u56 Z2875 56),(R Z3944 u29 29)⟩,⟨Z903,(R u57 (R u43 Z2076 43) 57),Z3324,(R Z4048 u62 62)⟩⟩,⟨⟨Z158,(R u32 Z1187 32),(R (R Z2434 u107 107) u127 127),Z3665⟩,⟨(R u26 Z450 26),(R u37 (R u1 Z1677 1) 37),Z2681,Z3860⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z3967 u14 14)⟩,⟨Z940,Z2148,Z3388,Z4085⟩⟩,⟨⟨Z189,(R u30 (R u26 Z1305 26) 30),Z2483,Z3719⟩,⟨Z520,Z1750,(R u101 Z2732 101),Z3896⟩,⟨Z791,(R u101 Z1937 101),Z3096,Z3988⟩,⟨(R (R Z994 u28 28) u52 52),Z2264,Z3470,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4138 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1072 u69 69),(R (R Z2354 u14 14) u62 62),Z3570⟩,⟨(R u71 Z332 71),Z1429,(R (R Z2565 u52 52) u58 58),Z3778⟩,⟨(R Z596 u74 74),Z1818,(R u63 (R u56 Z2811 56) 63),Z3926⟩,⟨(R u26 Z866 26),(R u56 Z2030 56),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1148 7),Z2375,Z3635⟩,⟨(R u71 Z370 71),(R u63 (R u32 Z1563 32) 63),(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨(R (R Z701 u74 74) u94 94),Z1866,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3949⟩,⟨(R Z914 u90 90),(R u121 Z2109 121),Z3333,(R Z4054 u29 29)⟩⟩,⟨⟨Z163,(R u56 (R u32 Z1202 32) 56),Z2444,Z3689⟩,⟨(R u26 Z460 26),(R u101 (R u65 Z1703 65) 101),Z2688,Z3864⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),Z3052,(R Z3971 u14 14)⟩,⟨Z947,(R (R Z2167 u74 74) u122 122),Z3424,Z4091⟩⟩,⟨⟨Z290,(R (R Z1363 u28 28) u59 59),(R u57 Z2497 57),Z3733⟩,⟨(R Z545 u107 107),Z1754,(R Z2748 u125 125),Z3900⟩,⟨Z802,Z1957,(R Z3101 u122 122),Z3993⟩,⟨Z1006,Z2268,Z3491,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4151 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1109,Z2361,Z3577⟩,⟨(R u7 Z340 7),(R (R Z1442 u90 90) u96 96),Z2579,Z3784⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1831,(R u63 Z2824 63),Z3933⟩,⟨(R u26 Z879 26),Z2052,(R (R Z3313 u96 96) u127 127),Z4038⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),(R u43 Z2383 43),Z3652⟩,⟨(R u1 Z401 1),(R u32 (R u30 Z1608 30) 32),Z2642,Z3830⟩,⟨Z705,Z1870,(R u57 Z2925 57),Z3954⟩,⟨Z919,Z2135,Z3351,(R Z4059 u29 29)⟩⟩,⟨⟨Z181,(R (R Z1233 u96 96) u120 120),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨Z496,Z1724,(R Z2695 u120 120),Z3880⟩,⟨(R u32 Z768 32),(R u37 Z1908 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3977 u14 14)⟩,⟨Z961,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3432,Z4097⟩⟩,⟨⟨(R u7 Z305 7),Z1372,(R u121 Z2523 121),Z3745⟩,⟨Z557,Z1758,(R (R Z2778 u22 22) u62 62),Z3906⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3117 57) 63),(R Z4000 u22 22)⟩,⟨Z1020,Z2276,Z3508,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1936521 ok1936521)
