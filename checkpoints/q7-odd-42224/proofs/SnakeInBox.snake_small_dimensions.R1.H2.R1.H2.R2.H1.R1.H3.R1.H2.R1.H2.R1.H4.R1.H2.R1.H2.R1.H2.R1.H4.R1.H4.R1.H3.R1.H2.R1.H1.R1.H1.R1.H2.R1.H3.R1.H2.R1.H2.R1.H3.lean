import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087719478) (lf 286725) (lf 286725)) (lf 468396903785332744) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 123159866572952) (lf 7986798647)) (node (lf 396334361072549908) (lf 12886311068) (lf 141302345441489) (lf 3293455)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 62129454227529) (lf 15301927012))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 14430134419) (lf 508967238012370992)) (node (lf 11879587985) (lf 8855234388183685070992) (lf 6510321741) (lf 2056411)) (node (lf 1270064574955216914) (lf 140200686117023) (lf 15772459235) (lf 3326251)) (node (lf 12013838499) (lf 8560262142083443769540) (lf 132506789388457) (lf 125354526933016))) (node (node (node (lf 40134925950981) (lf 15302418532) (lf 40134925950981) (lf 40134925950981)) (lf 486415151055273996) (lf 4353827965996922093590) (lf 1007699)) (node (lf 1946329107) (lf 3355738132) (lf 69825498701911) (lf 9445881521099734106302)) (node (lf 14832345229) (lf 17248559281) (lf 9003074085041039229124) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 9887797112474236461060) (lf 14362992726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 5973401625) (lf 2056403)) (node (lf 10256777031044749778962) (lf 9076653869361651925158) (lf 9371950412022486253726) (lf 3227907)) (node (lf 8191210140627843104918) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 3252619)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 130307900350637) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 132506252353737) (lf 140203773485231)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 14832853147) (lf 17114783927)) (node (lf 101715094462613) (lf 69823350956087) (lf 9445746397716005191840) (lf 3277079)) (node (lf 123705863938201) (lf 48933703852041) (lf 57731139051561) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 129204227498147) (lf 6241853509) (lf 141303419347121)) (node (lf 1204243) (lf 450611) (lf 6510321693) (lf 999516)) (node (lf 120407060603027) (lf 17114325167) (lf 15772442787) (lf 3277119)) (node (lf 1351717) (lf 8560262142083443769480) (lf 1049465172316979368) (lf 92369446043676))) (node (node (node (lf 9740205143287027277828) (lf 16107724912) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3288719399) (lf 8191327264458147414166) (lf 679987)) (node (lf 204821) (lf 279253416822489110) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 680003) (lf 9003074083391570215076) (lf 3211615)) (node (lf 95119098552453) (lf 7315529805) (lf 7315742765) (lf 100066832859176))) (node (node (node (lf 112711552966797) (lf 15302516836) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 729161) (lf 1728691)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 436900847076180048) (lf 3293443)) (node (lf 53330676293663) (lf 125907840311429) (lf 9076870068535266164902) (lf 10470088732)) (node (lf 127005875298467) (lf 778319) (lf 130307497500845) (lf 13087637548)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 8855378520966094717072) (lf 9372026984762365821102)) (node (node (lf 3288473609) (lf 139653412798566) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 14698569883) (lf 2056315)) (node (lf 119307280507017) (lf 12953575607) (lf 1859683) (lf 3211553)) (node (lf 123708011454617) (lf 3837319128084159971336) (lf 7047028777) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 1695811) (lf 13221798021) (lf 13221798021)) (lf 15771984035) (lf 50583441129540) (lf 8892402629997261095088)) (node (lf 10134659219) (lf 12282388643) (lf 6241755165) (lf 69827243532351)) (node (lf 1286173) (lf 1581121) (lf 486445941139456036) (lf 3342661)) (node (lf 3020234789) (lf 876623) (lf 7315742763) (lf 10469531676))) (node (node (node (lf 92919001325701) (lf 13893173320) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 9076798001593970114710) (lf 2007267)) (node (lf 86321931657363) (lf 531458844581478422) (lf 123710025195679) (lf 141303419248833)) (node (lf 12819112095) (lf 1728707) (lf 61029942616103) (lf 3342687)) (node (lf 1368103) (lf 6241755149) (lf 7584194637) (lf 109962437656616))) (node (node (node (lf 385041) (lf 16107823216) (lf 385041) (lf 385041)) (lf 62125695672361) (lf 6510288921) (lf 1040503)) (node (lf 100615985488019) (lf 106115288604825) (lf 123710025212121) (lf 3211529)) (node (lf 53330676293661) (lf 1630279) (lf 7047274597) (lf 12886007872)) (node (lf 8486322024707295297670) (lf 1827023) (lf 62129856897071) (lf 117659287601196)))) (node (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 745555) (lf 62129856946225)) (node (lf 5436219409) (lf 132504104607913) (lf 6510321755) (lf 17114816747)) (node (lf 7969822190145161576596) (lf 106115691372719) (lf 7181492323) (lf 3227941)) (node (lf 6644080675) (lf 110514274869385) (lf 132506789404873) (lf 10201194520))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 59926672416805) (lf 1761367) (lf 1007735)) (node (lf 14161240211) (lf 3422855189) (lf 121510666272924) (lf 572024230804963390)) (node (lf 10537361557) (lf 4362469408) (lf 125909316706469) (lf 3162443)) (node (lf 6778331173) (lf 1794253) (lf 15906726059) (lf 13892812828))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 729175) (lf 2023651)) (node (lf 47832447000599) (lf 105015642742935) (lf 140202699612375) (lf 141303352131776)) (node (lf 14966579355) (lf 6778593349) (lf 4353927054535982366758) (lf 3211631)) (node (lf 10847144912193109418018) (lf 14832738501) (lf 7315497005) (lf 123156577386536))) (node (node (node (lf 1216014783430770704) (lf 125358687682646) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 62126769446953) (lf 119311441666201) (lf 8523800679)) (node (lf 7896026202252887867526) (lf 1581229) (lf 141302345490641) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 12027736550504854511682) (lf 62129454243913) (lf 1105999)) (node (lf 26940786663433) (lf 53331750363153) (lf 110621361578709332567638062) (lf 131952938975276))))) (node (node (node (node (node (lf 1161964990027153412) (lf 109963377180726) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 468400752277372936) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 132503030849709) (lf 1794139) (lf 7986667575)) (node (lf 396330512580509704) (lf 1564735) (lf 123709622460577) (lf 3326223)) (node (lf 123708011454623) (lf 1646665) (lf 62129454227497) (lf 15436144742))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 1342130966160039970) (lf 981902380672499858) (lf 508966138500743216)) (node (lf 14027071633) (lf 8855301943827497320592) (lf 794717) (lf 8255283293)) (node (lf 87421711769747) (lf 12819292335) (lf 15369789603) (lf 3178801)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 128108474212521) (lf 126454038577176))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 4353854988144777674774) (lf 1007667)) (node (lf 172051) (lf 294932) (lf 53332690001951) (lf 9445881521099733975230)) (node (lf 8117288054694580748428) (lf 9445602264933327044768) (lf 9003074085041039229092) (lf 3342667)) (node (lf 95119098552483) (lf 1925315) (lf 62129722712165) (lf 131951865233436))) (node (node (node (lf 86321394720901) (lf 15033172047) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 6510288969) (lf 2056371)) (node (lf 10256777044239291965458) (lf 9076653869361651925142) (lf 1843297) (lf 3252619)) (node (lf 1318945) (lf 125907840344261) (lf 9076870068535266394278) (lf 3187075)) (node (lf 127005338443943) (lf 1695823) (lf 132507057823949) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 2214731789) (lf 131956697071716) (lf 2214731789) (lf 2214731789)) (lf 106114751766697) (lf 14967070931) (lf 16577781975)) (node (lf 119307280507029) (lf 69823350956079) (lf 9445746397716005126304) (lf 3326231)) (node (lf 123705863938193) (lf 3837319128084159971396) (lf 7584161865) (lf 92369177608216))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (lf 15772000427) (lf 6241853461) (lf 132507057660081)) (node (lf 1543675923) (lf 417827) (lf 761933) (lf 8188166236)) (node (lf 14698127515) (lf 17114325151) (lf 1876069) (lf 3350935)) (node (lf 2751766563) (lf 8560262142083443753096) (lf 1925227) (lf 94568469331996))) (node (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 9076798002144061571222) (lf 549504032302579762)) (node (lf 1946329093) (lf 531458844581576742) (lf 105785658228184424664121374) (lf 141304358904033)) (node (lf 4228112407) (lf 811075) (lf 9003074085041038983332) (lf 3244383)) (node (lf 125905692598437) (lf 6241755205) (lf 7584194661) (lf 105564391079976))) (node (node (node (lf 918820095555379332) (lf 15435874383) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622121) (lf 5973286937) (lf 9224480056518695862450)) (node (lf 100615985504407) (lf 106115288719529) (lf 436900847076180000) (lf 3326211)) (node (lf 35736342732825) (lf 1026932878649893058) (lf 9076870067985174806694) (lf 11275395112)) (node (lf 127005875364007) (lf 909391) (lf 1067481769849749676) (lf 109962706092076)))) (node (node (node (node (lf 1597603) (lf 139650191573046) (lf 1597603) (lf 1597603)) (lf 128104447402121) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 5435957257) (lf 139654083887216) (lf 5435957257) (lf 5435957257)) (lf 132504104607917) (lf 9224371956933029675162) (lf 1040507)) (node (lf 119307817394325) (lf 12953575599) (lf 6913040483) (lf 3244321)) (node (lf 123708011454609) (lf 3837319128084159954952) (lf 132506789404901) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 1597519) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 50583441129492) (lf 9445818464107209818288)) (node (lf 10403094675) (lf 12282388627) (lf 123709890977949) (lf 69826438225983)) (node (lf 51129505521685) (lf 35738356162593) (lf 468429893160960036) (lf 3211591)) (node (lf 24741763391493) (lf 876611) (lf 7449960547) (lf 13087506460))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 1777753) (lf 2007251)) (node (lf 86321931657349) (lf 101717107957927) (lf 140202833862871) (lf 141304291786976)) (node (lf 14966595743) (lf 1859779) (lf 4353927054535982596166) (lf 3309923)) (node (lf 56628003282983) (lf 14027432133) (lf 7584194605) (lf 11274936360))) (node (node (node (lf 647185) (lf 17046683727) (lf 647185) (lf 647185)) (lf 35737416605713) (lf 5973286937) (lf 974951)) (node (lf 118209782145171) (lf 105565532897448) (lf 123710025212113) (lf 3227913)) (node (lf 35736342700049) (lf 56630687899719) (lf 57731273498697) (lf 1105987)) (node (lf 1384489) (lf 1958095) (lf 69826438324327) (lf 123156845821996)))) (node (node (node (node (lf 2483101701) (lf 12885549120) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 679955) (lf 508967238281003088)) (node (lf 10805715081) (lf 132503030800529) (lf 761947) (lf 17114816731)) (node (lf 7969822186296669536392) (lf 106115691372703) (lf 6913024035) (lf 3309861)) (node (lf 3615787041520735256611) (lf 114912455614601) (lf 132506789404841) (lf 13892780056))) (node (node (node (lf 1630343) (lf 15033172035) (lf 1630343) (lf 1630343)) (lf 216197523944275980) (lf 52232641372183) (lf 974947)) (node (lf 7748434236364146507923) (lf 3355738132) (lf 123160135041180) (lf 141304358887647)) (node (lf 14832345243) (lf 12953575601) (lf 134705812644037) (lf 3195211)) (node (lf 3020201989) (lf 1925325) (lf 16846282987) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 131954818023496) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 5973401625) (lf 2023635)) (node (lf 47832446984211) (lf 135802505322647) (lf 140202699579551) (lf 3162371)) (node (lf 12819095703) (lf 4899512325) (lf 4353927053985891008550) (lf 3285391)) (node (lf 96218610196643) (lf 15906480325) (lf 110016382146554406048989228) (lf 125355600674856))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 123709622395033) (lf 8523800663)) (node (lf 7896026205551422750854) (lf 1581213) (lf 123709890961617) (lf 3211535)) (node (lf 88521357631641) (lf 127008023060679) (lf 7047274569) (lf 1695879)) (node (lf 26940786647049) (lf 62127843385361) (lf 110621361574202983892762670) (lf 139649520484396))))) (node (node (node (node (node (lf 1106053) (lf 12214460470) (lf 1106053) (lf 1106053)) (lf 468400752277356552) (lf 114912724066449) (lf 140203907735727)) (node (node (lf 1695919) (lf 131956428636256) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 6376104027) (lf 17114783975)) (node (lf 396334361072533512) (lf 35738356211759) (lf 9445746397716005191888) (lf 3211543)) (node (lf 88521223381137) (lf 44535120453701) (lf 7047258185) (lf 16107233392))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 6241804309) (lf 132507192107217)) (node (lf 14027202705) (lf 8855301943827497287824) (lf 6510321693) (lf 8188166236)) (node (lf 10671595675) (lf 12819292319) (lf 15772475619) (lf 3260721)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 132506789159081) (lf 131951596797976))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 8707655931444491223180) (lf 122609976533143) (lf 811091)) (node (lf 1677893637) (lf 1499191) (lf 69825364451415) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 565315) (lf 8707908163813707907236) (lf 3178833)) (node (lf 125905424130211) (lf 1925339) (lf 7584194667) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 15034081376) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715651750) (lf 794713) (lf 1859795)) (node (lf 87421443301523) (lf 9076626847213796245654) (lf 53332690051153) (lf 3260675)) (node (lf 35736342749213) (lf 112713432342661) (lf 8781695141208057757862) (lf 3219847)) (node (lf 127005875314855) (lf 663631) (lf 132507057823917) (lf 105564659515436)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 132505178546321) (lf 9372026984762366017742)) (node (node (lf 3288473613) (lf 139653278580836) (lf 3288473613) (lf 3288473613)) (lf 97318390276241) (lf 16846151899) (lf 16577781943)) (node (lf 88520954929289) (lf 69823350956063) (lf 9445746397715736690848) (lf 3244315)) (node (lf 106113677861009) (lf 3837283095438648967176) (lf 7584161833) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 11745452195) (lf 5973254165) (lf 9445818464107210014928)) (node (lf 5570207763) (lf 417811) (lf 6241755165) (lf 884828)) (node (lf 10671579283) (lf 140200551833775) (lf 59930162274341) (lf 3178821)) (node (lf 3020202019) (lf 647245) (lf 7449976939) (lf 100066027552796))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 9076770979996205891734) (lf 2023669)) (node (lf 237589) (lf 531458844581576726) (lf 123710025195735) (lf 141304358904001)) (node (lf 6375596055) (lf 1614019) (lf 1892455) (lf 3277151)) (node (lf 125905424130181) (lf 7315497029) (lf 62129722662989) (lf 11274838056))) (node (node (node (lf 918828891648401540) (lf 15436734566) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 729113) (lf 2007268)) (node (lf 118208171548823) (lf 106115288719513) (lf 436900846807679008) (lf 3350935)) (node (lf 53328528777241) (lf 918844288368394372) (lf 1908841) (lf 11543830572)) (node (lf 6715398561535624495238) (lf 1712335) (lf 1957999) (lf 11543371820)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 1728595) (lf 62129856946281)) (node (lf 3288604689) (lf 132503030833297) (lf 1810525) (lf 1007723)) (node (lf 6789122479188201341064) (lf 12953575583) (lf 7181475939) (lf 3277089)) (node (lf 1335331) (lf 114912455614661) (lf 128108608659657) (lf 13087473688))) (node (node (node (lf 1122439) (lf 1695939) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 48384015106068) (lf 9445818464106941382832)) (node (lf 10403111059) (lf 1466531) (lf 123709890863261) (lf 572024230805094494)) (node (lf 51129505521677) (lf 4362584112) (lf 486445941139210276) (lf 3227975)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 8255299691) (lf 109961632350236))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 6510288983) (lf 2007219)) (node (lf 85771907383428) (lf 105015642841255) (lf 123710025162911) (lf 141304291786944)) (node (lf 10671579287) (lf 1613893) (lf 4353927054535982596134) (lf 3342691)) (node (lf 56628540153895) (lf 14832771277) (lf 7315693645) (lf 13892911144))) (node (node (node (lf 647199) (lf 17047347326) (lf 647199) (lf 647199)) (lf 62126769446957) (lf 123709622509769) (lf 974935)) (node (lf 118209782210711) (lf 105565532782744) (lf 123710025212065) (lf 3326217)) (node (lf 53330676293657) (lf 12027664488512367419458) (lf 57731273498665) (lf 1597575)) (node (lf 26940786663461) (lf 1712209) (lf 69826438291503) (lf 125355869110316)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 5839151123) (lf 508967238281003056)) (node (lf 11879456905) (lf 132504104607889) (lf 6241869853) (lf 2089211)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 106993846205060452603936802) (lf 3211559)) (node (lf 11208532131) (lf 128107668906181) (lf 128108608430249) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 486415151055323172) (lf 4353854988144777773126) (lf 974899)) (node (lf 1220629) (lf 409636) (lf 1826911) (lf 140204578693311)) (node (lf 10537312397) (lf 17248559295) (lf 130307497435301) (lf 3244363)) (node (lf 6778363941) (lf 1794255) (lf 16040943787) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 6510288983) (lf 2023603)) (node (lf 47832447049751) (lf 135801968320663) (lf 8265145767599913156766) (lf 3187075)) (node (lf 14966579351) (lf 55530236715013) (lf 128108608413863) (lf 3309935)) (node (lf 100616656707747) (lf 15906611405) (lf 132507057873125) (lf 126455112319016))) (node (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 123159866687688) (lf 8523800631)) (node (lf 1253401) (lf 1417373) (lf 141302345474257) (lf 3244303)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 7047274537) (lf 14362402902)) (node (lf 216195324652584968) (lf 101553310987325458780586000) (lf 132507192090855) (lf 105565330604086))))) (node (node (node (node (node (lf 1335429) (lf 13893025846) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 14967087323) (lf 17114783959)) (node (lf 84122774184073) (lf 35738356211743) (lf 8302034753247350751392) (lf 3227927)) (node (lf 106113677893785) (lf 44535120437257) (lf 7047258153) (lf 17046757502))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 11611234467) (lf 5570600981) (lf 141303419347177)) (node (lf 7674638256168252833928) (lf 1466419) (lf 6510321741) (lf 999532)) (node (lf 10537361555) (lf 17114325175) (lf 15504007331) (lf 3211583)) (node (lf 8338730055520019054755) (lf 8560262138234951729288) (lf 1080992019110461640) (lf 139648178307096))) (node (node (node (lf 9740061028098951421956) (lf 16107044931) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1433647) (lf 9076798002144061571270) (lf 811059)) (node (lf 1677893637) (lf 34638307581975) (lf 69825364418591) (lf 9445881518900173848766)) (node (lf 4228128799) (lf 581699) (lf 9003056068993060733092) (lf 3211601)) (node (lf 125905692565667) (lf 1053962173398220994) (lf 7315742821) (lf 94569274638376))) (node (node (node (lf 95118293049477) (lf 15301640271) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 6510288921) (lf 1859763)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 53332555735073) (lf 3285391)) (node (lf 35736342749209) (lf 125907571875973) (lf 9076843046387410583718) (lf 10201653272)) (node (lf 100617059360931) (lf 647239) (lf 132507057627309) (lf 11543273516)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 132506252353681) (lf 8855513644349823500462)) (node (node (lf 2214731785) (lf 131956831289446) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 14967070875) (lf 16577650871)) (node (lf 119307817394327) (lf 11732696719070564040734) (lf 9445746396616225063072) (lf 3178785)) (node (lf 123705863905425) (lf 3837319124235667931144) (lf 62129453998121) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 647235) (lf 13221666949) (lf 13221666949)) (lf 15772016811) (lf 6241689621) (lf 9445818464107210014896)) (node (lf 3422740499) (lf 1499315) (lf 761885) (lf 2089087)) (node (lf 981871590655615122) (lf 140200551833759) (lf 486445941139456068) (lf 3227973)) (node (lf 6778298403) (lf 745551) (lf 7315742819) (lf 105563585773596))) (node (node (node (lf 110510650499205) (lf 13422420040) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 9076798002144061472918) (lf 2056437)) (node (lf 172037) (lf 531454995955236886) (lf 140202833862875) (lf 141304358772929)) (node (lf 10805829783) (lf 1630403) (lf 61029942616135) (lf 3318163)) (node (lf 125905692565637) (lf 7315628109) (lf 62129722662957) (lf 13087604776))) (node (node (node (lf 918828892453707908) (lf 16107044943) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 6510288969) (lf 2023543)) (node (lf 118209782161559) (lf 101717107875993) (lf 436899747296051232) (lf 3178761)) (node (lf 35736342732817) (lf 1026932878448541828) (lf 62129454243941) (lf 12214919222)) (node (lf 8486285992611741450374) (lf 1695943) (lf 69826572574823) (lf 13892943916)))) (node (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 712787) (lf 62129856946257)) (node (lf 5436088337) (lf 106114751733905) (lf 6510321755) (lf 1007707)) (node (lf 7969714099905612644488) (lf 17114341567) (lf 6778806307) (lf 3178789)) (node (lf 2617548835) (lf 128106595147973) (lf 128108608659625) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 26941055131685) (lf 50583441014804) (lf 9445818463007429755056)) (node (lf 14161207443) (lf 1466515) (lf 123160135155868) (lf 572024230805094462)) (node (lf 144131132739452940) (lf 4362584096) (lf 128108474425541) (lf 3342663)) (node (lf 2751766533) (lf 1695949) (lf 16040960235) (lf 10469629980))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 5973401673) (lf 2056439)) (node (lf 1237015) (lf 100617327796375) (lf 140202833862815) (lf 141304291655872)) (node (lf 12819095707) (lf 5167980613) (lf 4353900032388126785574) (lf 3309933)) (node (lf 10846928735012546469922) (lf 15906513101) (lf 7315693613) (lf 117659019165736))) (node (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 123709622509721) (lf 974903)) (node (lf 6715326495144419672198) (lf 1126004372394033306) (lf 141302345490649) (lf 3178765)) (node (lf 53330676293649) (lf 12027736546106405347394) (lf 7584161895) (lf 13422878792)) (node (lf 22542605918217) (lf 62128917192777) (lf 110620845065368920025317422) (lf 126455380754476)))) (node (node (node (node (lf 4630683653) (lf 117660629778496) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 14698602707) (lf 508967238280806448)) (node (lf 14026940553) (lf 7084346957107568115856) (lf 6241869853) (lf 2056427)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 15504023779) (lf 3309863)) (node (lf 11476967587) (lf 128107668971721) (lf 132506789388489) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 15301640259) (lf 22541666164741) (lf 22541666164741)) (lf 486415151055323148) (lf 4353854988144777773078) (lf 1007715)) (node (lf 1677893651) (lf 409620) (lf 53332690034719) (lf 9445881521099734106334)) (node (lf 14832345237) (lf 141300197744817) (lf 134705543946405) (lf 3260747)) (node (lf 6778298373) (lf 1925327) (lf 9224444023324234498218) (lf 125354795368476))) (node (node (node (lf 7379454313395251101828) (lf 14362001487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 5973401673) (lf 2056419)) (node (lf 10256632915856673923090) (lf 7010591510958326464662) (lf 9371954918371161129118) (lf 3195139)) (node (lf 14966841503) (lf 6778626117) (lf 131407143297191) (lf 3342703)) (node (lf 127004935774371) (lf 14832738445) (lf 132507057873069) (lf 131952670539816))) (node (node (node (lf 1695889) (lf 139652339056726) (lf 1695889) (lf 1695889)) (lf 97318524526761) (lf 119311374549144) (lf 7986798679)) (node (lf 18143619768341) (lf 12953428125) (lf 123709890896033) (lf 3260687)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 7584161893) (lf 15033491552)) (node (lf 468400752277372964) (lf 101553901350691461298487312) (lf 140203907735787) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169431b83dd001e0f1a4ffc2990d9612541f6840f081213fc20384f3139a1e543b38797114224dc36286c30bfe1a1c1e3879d09661e240668469135d27361788a1689771ff415484bb114a1eba456c3bb115912ee25b881d102e12d425983c70bfe228415486cb137e233c0d488230b421774290862d0a8613cc32686be896f12544ff84651402273425b84bb0f9616845018a0f03520d544e9854a94270fcc1f68634896f273424a89f3142a12dc50987a0896f1b3424a8a01096e061c35685d70fb60bc414c8a17862e0d0a50ac823142706f45014a1193fa209a505c9fd0f49273624a8a0b035a06ec35486ad13da17642e980c310de211c4e64a0f8d52283632084308a97152c3288544941712545014a09882e1102503c3f70c4528160f1860b0ac5280e4a382bc9403251c46849ff904212ee17d84b789760ee425b497980aa25e24fec5d30d5927ee31e82be93f31a4c35449f78a3e277a4fac495137927ce24a89f188da27be06489bc93db251c15f49eb8b7a08ca4f4c29b00b6087a4f3c6930d7127963b186db00051cbe3b0872e93c7047408f80b101f5278602e821e8de71d8437949df8d0a18042b049dd8af20dcc1c5490985d624224edc44d089e107c26f49d9819a26f64de82be93af12a435447438e860ed24eac1b90b0608124e9c5c10d59274615482ce92170b94171825f1215273e332856a939b1a5c34a88b29397190c35549c9882e115c1ac8434938f01741d349c58a32146c45949c3894610ca4e0c641086526fe15482bc93470d644d149bd8c9210ca4ddc0d90d060b324dcc3730aad0a061488281010d26de13a83388df71bec03c42bb83720aea4dac26f067123ce0de88f29367079417049b182e20ce24d7c417086526b613782049357164c2a149a987ee13ba4d3c0f305c9269633b88128e7b1cf41da49a38a2614ba4d0c0ef089916061ac85810a69267e2998645086910de2318436933b0d64481443786b210da4cdc0ef05c5266618182e0932f11ac0228104932b19cc448499381de0bbc1714991819210d24c7c1630671263608682168e7f077417046e7876a1b9c39f447383a2155a081c04508e6040a4c5c3670a8d26260e6821d0a86151c1ed802706d9235e0c088d6930f03bc17249858a3e1a2c1bd85950acd231634088c493071a34347845910f52606298863f0d4d25fe06482c28b730f742dc83c6816702cc244812e92fb063414b82f106851ca603c830f0dfe1d6c394497b8b961a9a4bcc1cd0439054e0a980a1010d060e30086851142158435f84d306f903e6076844a801f133c0c183210a161b0c244865d0d12058417b80f9001e08ca4bbc6010d0a18d4144832109ae1b1a4bac4cd12e7107c223497181d6021a4b7c6d10322143a4b6c163066d25ae15482cc92d30aa44674967850e021a4b2c0bd116d258e30081e50ac5258632f86c0853b11141d14289853a0a2404347398142096404346dd8dba1ce41da495f81de0dec226495d8a2614c24adc3810b3a0df24acc6930d4d16ce2d685b30a5d255e0ac848f09bd255620b843e81270e3c049838a92a703242358951857e253e3248434929b18f432186b8929718141438634862b11ec18a494985521f224a3c6430d51251639d83b492871a2417148bb824a0582194c3291175250626986870d85237e15888de862b062408b431386260c5249fc4c10d7124f609c82f684830c9c171423b83c20c8c16f4223847609042d882229277102423d850e9273169449a4937863e0c840434935843e0674110493386220b8a498c1e1010d24be14781cb044124b60e2821c92571a2419782e29253079410e492780320b0a48ac45308f611e448a49258d0a1b0a491c69d05ed24861bd868b089901ae0358244923f1a4c2eb86a6923b077400a455f8abe1b2248dc1dd05620b9248cc31d0d121b0248bc015069a0d3c1d34915920621da489c67712230aa41654315862a021a484c1e112120c64173c65d05cd243e0ee82b105bd243612b890b82a2021a484c31905bd241e1f683ef0751241614280869207105c21a49018bca0a4c47fc4090da218da47ec687089523ee1bd8566851723ec145828f104d23ee3f282990ff123e60e585a3043523de0e5821691eb10241d448f38a2615c429948f1882e116421a48ef88f6064408e48ed8fa2215c2d0885a91d71f2c0c887d891d3056409748e780f20ed437d87650e752396184833491c7147c2cb856291c312f435a48df8566005246ec4b509660f1a46dc4af0d51236615e81a90441235e0c7808691ab15f442c47038e6e1bb603c86ed0e05234e0d482bc91a306c415e48cf837a0af2466c1a503e1232e212864a9193060c0c98086918f128c35448c583aa0b2a461c3550869230614d8057043d22fe0dc82bc917b103c28548bb8656021a45cc00300f21b7c3b286fa8dc70aa419388028dc3000c37186e0916f0aa415f48b5837a14c2459c003076a1b843b0873c9163015c08a88af817a0afa456c3c5097122ae13383349153103c14d8634914f000c37686ea914b033415f48a3812a1c8e03c827d0df21d8c39148a18d321a6c1e3489f831605f4043489d8ae2161c42c81e50fa1226e2cd81e5043d0f0e0cf82330786005244cc0dd09860c1c21f86490599225e44b88890aee222a44bc57f0ae2223a44ac2750669) (ReplayFast.packedGroup 6 0x222a51bc4a3135d28d61ac838a94670d6429a490d81422432518c65f0ac528be07982e2945b032425789ec8db7000c0e086db0ec61c5a2afc55f05d128ae17e87af13ff12bc4ff4a2989a6102423a85048eab128c4fc4295852a0a0c04346eb80061474375872b0ea9287e25e86b88e77102c28345f7876a17dc39d87650eb1241623d84090a0d1c96392875b0e29003e0078a1f0fca0bec48287aa943f0be450f4a2788b211b43ce4a258d1e03d41714a238d12135c49586630d8513ee27d86c303c2198c1704a218cc60b8a482c0cd1209287e17e849513fe1eba50ec0ef0891286e157803700720b7a50cc05d023d285e2ff86c0942b1e2c0dc87a09423032415f4a0b8372222a4ffc0cd13d9109e213843093fb0bec3f2470f8e1e01e24fac46908ca2152387c6f90ec61c3a4f9c6070d81278e07684d5089127364fc8874889f0d5447044498892196c22749cb8d160dec22749a5819210ca4cac03d022d25de0e881d5130a1fda37fc75b0dfd2586300896113bd259633889a492931194236879e926306e43fa492588ca116443b491d8cea19dc404436f869a0dba482c49513d923be22c89d8919317fc2ef863289eb033445b419389ea064c46489370c0a195a475c2a9117d238620b84590861237e17e87e491b3172c35644278c8a109c29945bb81d2112a2a2c5c1092a1ab225bc1cb0a3e1512007c49513e6003c25b85bb13f220a22ddc49513f216ea363c49513f116ee2dd885d08d2125435486410866033436348d585c60b8407589308d8f0bec3e245bb892a251c35486ad0d26175c3d3888d0b3e23443f082f100ba0a6446c45b983c20b8225dc0e701a2045206ac02d01a912de0078495096e27e444944b7892a27f2244c5770b162162243c1e5130a1e820c1c671132904fe345837b0a3e158422785ed11c102c618d8319010d003e24a800f016204fc0c180b313fa1f7a0c1c9fd102104fe25b813f0d9e02c400789f3092a060c2048487057a0aa43c7819108f61434269880908b226bc06686c6890f102436784e3036213cc3ea878b0f9e23ac2cf847b0912143431a8637090e16e20c1c4950976060c27989bf101a175c4e582bc89e706f40d887da8307180434286cf0b26147c2b189df00720d3c1f78977080e060a25dc8d511be11a44fa80cd097616a427982a90d8d13ce36788d10faa1dac2dd85dd09e61aae18b865689e71b3c27984d7051218ca25dc6cf092a12ec32186ab0b820c5c31684f30cad12ee36788d1119e1f543b585bb0fb61774316840f09e612ea46fc7d10166200a46ec6610d7d23561f985ff11aa033416182bf0362252246ac5bb036222864df86c785f61eb22ddc7cf11ba1ea2278c4f10b2215ec3ee44f191aa1f4225dc9370cad12260c886cf08f6143426b8289006a00ec1d4413f8162003c3e587fd016706c44df40b1896e125424480b101661b2c50840b3864e12dc24480b10d3a1a2424a86c30d82134c243881f1422116440e8817092a17fc1e384b50f5e03344d740b1846a1a7418e82ed0d9e06441a186890d861b0427984f109ae0964363809d023e047409f80b1115a02cc06a82af05ee001c11944898d1212dc4f987910d9e0c7445086cf0f361e5424a84d3090e1e7422c89fd0f4a1a7436085ff078e12d44d780cd0f11003e25b89f3001e1a2424484bb0f221d9c3cd831d05d616ec450c69d0d8516ee27a84d7068613fe14b890489770bbc25d8191063a25f41a18299050a13ec27984f10d8d13ee34486570d860fcc33185bb05c2079430744bb89761dc440e82ef046a125450884fb09ea063c47744fb902e20743b888df05de1a2424a84ff09f613c4477829b04220f7c45086c30d7e17fc1e384b300de00a4015811505b2085a477c6890d8a195c36186050cc6021c07582e291bf0bbc344805700a2237c36282e305c2039c48e46c5865a0cbc04344ff823e047405e80ef135e207a25dc771103a0bbc344845308d2116440c881f00ba134c077811d0896063c334890a891312543658488882303bc08e400f896e1254007841109131b3c5084411801e12dc4f984950912282c24a8a1109e613ec27f84bb092a284417886c505e2104403d805713c5104617883d507da27342088937050a017408f813f124912ee25d831712f912ee17883d509fe0fb44e68411050a0174477803701da021a244c00f13e61254505800f096e1254508819105e2122414b828509761b1c23d84f108ee25944ff89fd10e127fe24a8937010e195c49284b5096604ec4ff860f0b761b0c3378a1501ae058250ac9fd10b621f4447841706e611024ffc6570c0e0f1c4fe8848924b195c456869d124a183a4b2c037006a1dbc4b281148d8f14341f884d7010e1b1601b8035023912ee22984590a1a0fc426984d70efa021a007c4b713e61b2c25d8299001e12260c889cc8423015c053400f93fe0a643c782a90d8a0c5c3c782a90f361d9c3ca82990d9608d4007807d0326195c28686010bfe084431b83dd11420f1c2f586c309121974343847f05ee016c11988cd038a086a362c79b0f2a1b2c24382110c6e18d42dcc3dd0bfe0f1a108c5a1057a06f43d0400f85321b2c00784f5090e135c1a180870c0a252c31982110b720992007c6cb001e195e36386570d89003e30285ff010e1a7436588c90a1a0a64361868708fe)) (q (ReplayFast.packedGroup 6 0x229c398458f87ee163c3104a4383aa290a57ac51f0acd2bce1838169066d2bc6329844695df096c0d2823292cf0a6c4b34933855e24ca576c409075525c617680b105c20b8c0f5897095d708c40d34ae985620acc1a64ae78d3e1b2c1938689142d29e633d843d14f21ad2572c26103d92b8e24d86a895c3174c3534adf8fe60bfc3de492181e61084490490388b6240a56ec4a313e12b6e329854095b319bc3388675030625943c3887510ba21fc28f840908ea26141bd81e90ac20ea44ba83a10bfa009c1a6836300212b5e25789f895ab21541bd887695a7106c21a4ad190b621f44c2888e959f19142ab4acd8bfe1a6435f4acb8e7a145c3704ac98f62239a563c26b06160cd2562c59915871a3429381e90ac51d5e0d586de8bb7176c1da8756886310642184ac1908e239a55fc27702e60ce24a1c31d12852af625585d10d492aee1f283e909d12ae61a4834508612ade1f283eb0c352ad628f85950a852ace54788e695631fb43f388e6955f02f44614aad90ce20fc4734aab82e61ba253ec06700651736102819704050f860ec820280d301a41f0453594fa14d42e686fc9553101c2854aa78cea2552552c4090a152a8e0ba833895430c0c360427184e209e43f24a9f905a1cf2080c14b02012a7615582ad036e1b8453a4a9b82ea2a6613c8338952f09e419a401b83fe006c1014a9587ca0fac310435386a20d4c3354a9387ca0fa427643cb88660f2c21a4a918dbe1c72545ca8b09912a3e1a4834508692a363a484c895171064242843295131be437d872d0dbe106c219843507960d82543c14702921ae2542c3eb07d21ad251dc349147514d653e853506be1bf2540c7d515012a0e2e6873c9503002400980110ea529fe2f786790d6929f62e185150a610a96040807b054929ee06b82e894cf2074533494580122512498c1b1126129e61b885ed0ac129de0d882c294eb0c2c18686e88aeb144c2ba853094e716dc3074a71900e004c00480110f0129be0618a6d819e22ca12cc2590c1d29ae1ac8532927f19ec49f4a3d8cf228f24cfc58906b2267a4e7c9cf08a1298e0048a6294cf004c00880090ee116062e785808d77112422686bb14cd29a625e850894cf19942b04a658892112c01d841f0842004c1a84a638022004c3a74a4f8cca111a4adc26f0669251600980110ec51c0e1f3870306f10db62a3854307b60db2150c07b0541248e34286070ac1055644085870fb102d60aa80b501f5233641d88631171213620786cb0a1d212613685c511cd211620786cb0c6d210634989e7066e0cd43548149090a132404a883d8dda1d42113c2af044e070c0ee81a70cb20b9417080eb0646021c02b828d042d117622e886490731a84249445d88ba218241ac44908961a2c1bf4833855e0c9c491429d853a141a416c2ab055a1b82400c04d014d1fa63ed85cb0fbd15a63d481b90f7d15962b286590ad11f3e4f286e10e2e1cf42ea81c08f0b11bc4d446838d06293a00ac78500291ece3bf88008f2b1d9c3ca47818ede1fa23b8c7710f9d1da63be87b28ecb1e0c3b247638ed21d8a3b0c7810ec11d6e3c3875a8ea71dac3a9474f8eda1d3a3a0c7770e81205e1f7895a878f1dec1e3472b8ef21caa1a7c03b069d1dd601c88cc87030fbc1c0437d87de0df21bfc3ef06fd1cd63bd873486f30f9c1bc437787ce0dda1bac3e706e90de61a3837886ef0d1c1bb4375868e0dd21e3c775078d004e00983c6801300241e3401180220f1a00ac8490029200641e80148f2b1e5400a47e9900200523e7c81700291ece41c80148ecb211400a47638f6600523b0c84100291d6e42680148ea71f3c00a474f8fd200523a0c82d00291cd641a80148e5720cc00a43c1878200521a7c34f00290d461a88014869b0d3400a435386a60052390c72b0e411c2e395870a8deb1cac37a43b58e9e0ed203cc74f00f1000e3a780028dcb1d6c37247198ec21c62383c7610e0d1c063b087348dfb1d944a246df8eca1b7a37cc7630df114763a9851c876b1d041da40798e0201e237cc6f900f11ba637e807880071ba400146e58dca000a09fc595027d235617788d4931300244c448998d0622620c9c6d1032517de1f585f6938b0d2c4e249af88b226ba527c45b149d288e1978a2293d316944f44a058d0a281225bc597096d25762b8895c92b70d3c4ad423b855e08ea497c5a1125d24062cf8900913b161444e451d869614722fcc3eb0bf10d861a283608bf70fac2fd44c987d21322265c3e909950ff61f283fc87ff0f941ff4a4b864e292a39cc3f30e71054e1f8815286db0d341b6405f806a017a209c3ed082503ee01b80fa81ef00dc07b48cd84b623320f7c03903dd183e1f9860e83db00e40f641f1807207c226fc3f109bd108e1a8842286d70d341b5460d87e61832308c3f30c2113861f884e089bb0fc426e4381869e0e021bec34f06f90dfe1a7837e93d709744f5495787e2255a530c31d0d9a0d0a52fc5ef14bb144c2aa4a5b8c721aa252cc31d14af1b3c1a14a558d9e134c2844a2b85f228aa529c2a914212946345837b0ac1293e20b80d9087d271e1bd89c68dff1bfc03c4a4d895e2762525c68914931a743644a47855a0aac0db86e0948b03244fd4a4381b20b3a520c6590c9a152236fc6df000528fe0268216947b17bc35b4a3b8696192a51cc5870b1a) (q (ReplayFast.packedGroup 6 0x8fc35688070116051c18281b3026a0f440304bf98b420a645094bf78b822fd63668bea97e72fac355c3f107e61aaa5f8c3f107e6292c5f54bef87e60fc45258bcd10e92e262298469171221424e7c68b139d2fb643284a905cd2fae4ac887497d3056c5db808697cf128c3564a3994721f7a5f2c0cf10590b461338bdc85930b4431e82c897c71c4c0bc4be189a60df25efc0c30dbd2c5e2c38b1697bb0c0c19a4a0b94161f7a5edca97105117a62f085e900252f6631c86a697af032c41641d98e3a07625eac41508652e363318b8c97a71a745c64bd18c6a0f5c3174bcf837620b25e6c5c112b12dae2c2835908d22daa5e5c4a313d92f2635c82530d6901e603c875c942f1a6450b45bb884216ea595c4a70d592bae0db81ab0dc120e634285650ac2197c2938919165607b2387c70f02f116fe302862e845708ac2ef85fd0b7d04ae095883895b7199456d468185e2015c08a40db8d02036a456c07d1159089e006822692bf1a3c4af45298a522baa5e3c039007615925dcc3ef07e61592588c27b16212a265478a88915b00ec4564b5d8b362d72581c3e9160519ee33d86b4853b11d414e45758cfe15d25c3c1cd177123ee17588fa9593002c5c3445588aa28da35dc6850d752b064378ac093131edc564422785de089a485cba9121525e64bc898892bf11e44af49458b2e25124b0c68512c12d1e2ca8b469617119c5854a3f8d2e2b8a4d1c28d147d15ce2b989a297132e244834b9f8b462e7a5cdc5a317352e363668b8c974f1a245d34b458d0e2d124d0c68f134126ae28f89aa95d70ad45754aa788b22a9a4d3c68f134d2ed63478bb4969316645a449238a4a248a531c7ef14c52df601c8b7c902f00ec40b438180760e021bfc03b06fd1bae351864b033227142d786ea978b1ab450785c106aa29025e1c47b15d906960d281ee8b6b192c2aa85b50bf129ae289857314d52f06326865906d92efe021804111710d761ae81bf0a6522b6307837f08161434282818b11592ef60af848b09bd15e62bc83730ae9187e04b80950c3d15d62ba84409777196432685429773168c1b38b9f172e152a5c7c1e50d1a230a57ac311055e0b8251fc1c9147d23ee2ce868d03ca0dec47d8567052e0a145dc48fb83ca167457a88fa92f3168c4bc4af58cce19640f2859d171d230e2cb8af48a23144432288c30a8d2ee63338a2486fb00ec1be4a25816228940434bb7855e078419182e08a63173c2984bb5884203cc22849b98ae6144c4dc4b2996e62ca20adc2e502b60b825d9c15f08a12ec606b8a08975f1a7419386c0975b173c0de853097571eec17f87f0975300dc01c82e4974f078419682e0974b0864012821e97470a340268ba18392088239fc2b10e7d2b3e5678440973f01541b383a4973b174c4ac4b8f971e0b8410f805b016117d633c830b0bea1ada5cdc055173307341104b9787ae104a5cac81f04ea1fc25c9c82504ea1fda5c8c37b074d2e3e01a8039043d2e3618f86050d8114c6289856f0a61297e33c8a5e970f0acc0588b87010d2e2e1f983f10d7d2e261db83ed07de009c1d04b8781e20b8a5c2c05d04412e0e2678b818d361b0a5bfc2b103d20b9202fc05f0239008e08c802302392df62ae837e804f009c1b74b7b85620d3a5bcc219013a08725bbc69313ad269e15989a6928b147c0e681c5069e159a173c7b912890b7e17382de91bb0fbc1f883f30d0e237422840f7878e00440098351069e1da4269868708a2111c23b80f696eb1f8c0d887c896e71a542e386a696e3175c0de898096df175c0de8b6d8afe26025b5c4350c8a14ba5b1c82d05792b2e28a8aca96571a145b1449f893e2caa58ec2c3057a030406586430556251c37086a7093e12c458e4b69837a175c5b3c2bd0c861a9a4b8c68d12e12d962e5895896c7182c18f86c093f703344fd4b6188ca12944ec492985de24a25afc2ef01d604720a7c11f029e046a5aec2ef03ca087c08f811b029e259a5adc35908d225425acc24d049215525abc1e50d1a0bbc1704b5585ca19a447e4b538c8e22fa5a8c0c1057d2d3e15e86470a652d360d786e0969703344e44b498bfa14945284b478a3e26145728a5093ef164c4fb4b4589a61b2c35f4b2f967a2d1435486ad0d2a17645974b458932129c5934b438c021a1435f815f0d81036e06d83730dc206642ab4a2381d6288a5a0c28f0c5d2cfe0cb82bc967b1a542e486a696770aa44dd4b39894e239a59bc1af0579212613d85d110912cd63a484ca8d770dec35d4b338c921102598c3090cfa24420fac2a903ea0cd2597cb2b164d2cb624c8b2b8d2e1aa2594c6a90d4e0f3c24c873c83eb0b2c0fa82bc964f0cd419c8af3060a05dc4734b2584ee2c8e0bb83389643058c08a4b1f8df61ba436f882d017e0afa58ec5c70e792c6e416864a963307442ad45838b062c5e0dc81fe962b02f41614b1386160c344734b0f8b8a2c3a588c26d1092239c587c6950d4d2c361618a47057d2c2e20b80c913852c26011802d04392c1e0e88558960b02ac06f4a5f8ade297a581c4c109861ca2580c6650cb2268257fc2b10d1a07a41744afd8732045a57dca3d0c7e154a541c1b104091bde224844d13b619a40af8a2480c31be437b806094df105c21e45c38b862a0a2bac6450aa512860dc8574892f125c2508a6e95f30dcc2a94af786c2) (ReplayFast.packedGroup 6 0xc2c2ec849b11cd08f6030887107da0fcc0208631051e1f5431686cb10ea1a4c368881d047a138c03f879b04ce20c41f189f906722b1c19a8959157e0f3c5438a750dda1bec3a8849b0dfa16bc2d686b50992105c32581b3948e25fa03fc3f307da018443880410c5a18c413385b50da208f4365881d10ea10ec36b847708f6218442881b313360fcc1f6806110e218b4368881d0faa10ec03f8631010a0a7c11a85910d9621d411e826707de1dec4368bb915861a342b081d10ca207fc0d484ea8ef727e424d841706e610f4349883107c627e4353833509561acc2a985af0a26176a0d9c85107e60fb403088710c62099c14787ef0d2620c41f189f9067212ac24d8a87066a239459e830b100e239c0478097036621b41b9857b072106ce0f281b28daf21d440e826707da0fc44fc8339092a058c283443b87e60fb403088710c5a1b44318877b07de021403f83f108a62e24234845910a2218448383a100a6292422480e9069a0a7c21d85230dae2bc42a1499b91ca201a3a5c1b904091b5e21d8bba8b6b0fcc1f6806110e2010431686310b6a201c36b874b103a0a643ea87ef10ca23762518a008e971fbc432826710620f8c59746d790e2010403083ed07e618c431685b5100e099c149828f103a1b5c3ea8335046e23ac4df886903522eea11bc3f107e608da2dac3f107e60d042da473581ce0b922daca4b0dad13ae3ea806110e202140e881ef13562c5c43444a78c7e155222ec68f133510ee0e781c70e690f461398b2280830f44438843b0fde1174432856d16d221a42d0859f0faa21440d8826f094e0104102445d8ada21c441883e309d62da443a88690b42167c3ea8851158e06c4468826f05560ab419a8205061a2efa21dc3d110e208d421d845d047a16d43a580cf05851d2e0df81b710d216843ea45b589d621d44ac83cf10e2138c41883bd077e0edc2da82bf105a1d2c24f82fd05cd1d2e3a5869310620f8c46e45b589d621d44ac83cf092a08d4438883107c60ef41df83ed07e20edc06680c30192126c173879b0312141c23b88610b6a1cf42ed882d166e1b8246ec73d0b5a16d435b86b5061a132222ec23507a22194251843b94b615b44e6886510e20fc41f989ed0d5a1aa44fc89470d22190434b8695167221d415e880715e6237418183050d921a14343886d10c2117421d82c703aa11043ea83730b4a214246ec01d10620f8c488896b11ba065c05587ce939b13ac4e6423d8ce208f436588748b6b15b42d785ad0b8e21a42cf859310a22be443644eb80c221c41f683f107e61b2c31982d10cad10ee1f186a9128e18fc32082cf0aae16d421d875f09d6273e0bb86ec91bb2bcc41883ef07c60cdc19a88c502ee09ac43688e713ee1754434462786b2283a1e8c56d00c221c41f683f3103a0f443ea85a10b36169414c886910da214431986cd0da221d443286930a26189c1ae883107c62ca441682be8c4f1a4c4fc84990a2619cc41883e316e20d745948b730d4e20b415e864b035e02b43e743d1903a018443883ed07e60f44403862710ca1b44319829301661fba313c4a3140217ae51587ee89430fbc1f883f3118a0b2c166886d03a2035c4e740c58362129c06282c287a320741e8879b09422b7443244a790620f8c50088d1167a12642538a9e894321c41f6806107e61b4431983d10f3615b436882930fde128443a826712b2175c434859f10a2011454143d190e20fb41f883d10da20644250850b0d8e21d21e8c8710bd6128443a8865077a0efc1db83d08bd721941de83bf076e1b3443a83d193f212a411fc2fb05cd07b6176868f01de24ca030c8710b8201840f68627047e17943f783d117e620721e8c26f07a108f61f783f107e619bc33886730cee19d443a886d100e218432b823d11ba197c16c856a847f170403081ed10d215b411f44a187e20fcc2f5423f837226020f6c061047e21a40f985c110e20fbc0428bcd10ea128443689df1772149c5f881ec847f01840f985c110e2021403f85e50fde08fc40e829f14262fac137883107c61b2c43286a716722cbc403423f92b22e2c43a406190e2018411f87d517de201c2f28869036621b42b885130b8214bc356842f116d2e2e36686aa96730fc41f98693149621d211fc7d50b822ce411f86a70d221a4c11e88748bd70c7432b423f87e617ac0e883f1100e08fc4884b398faa2ce42f5c6730cee17aa59cc1d110e201842f288690b822fac41883e307e20fcc36588650d4e1ab45b986430d2e129c15e82bf0e8606bc0df8a4b114e201c05582ce80c301843ea4a4980ba241a44cc27311cd17ae43681e5100d01860308870846f0c0c52440618fde0efc1db85eb1672207444c85c107e20fcc4ac86a710ea190c34886c9057a0c0c5258335100e08dc0304b398b822fd45fc4899967222645fb881c91332ce42e0883107c61ab44ac86a7167a21d434b86cb0d0e1a24432892510c2201c44c84a7165e1bf413482730df52ce62d085c117f2284c40e826707a30fc41f98335047f2564181865710e908f63448b8a8367166c5dc4135837a2572030c0610faa168441883e307da0fcc09a826704d209cc31a89590d5a1a9c59e88750d2e1b2c4328af3167104d6472887517ba20c41f183f107e6195c3658b2f10c901861f183f107e61a9c137869310ea292c19c8335047a)))) (q (q (ReplayFast.packedGroup 6 0x3bc3378b890fc20bbc0f2802316f72dec4614b898ce22f6a5bdc93705c92d963388a450f4e19d443f896501de27545b287e093ab0bbc0f282de857719c452287a70cea21fc4b280ef057602f408b803d13a92d963388873109618e431e88d7057e030c5758b368e071c0c1c84b5d8cc223f24f9c69913e50d5e57583570e7905fe0c6817f010d16260dc85889683166c5a04b398d36136435f46bb81a629f21f6c59708f20dec02e89850d760e9c0ef80e907d92cde354849b15912cbe182826d06692cae0c2808681ef002407b4b298c72231a35ec6630cc20b8c35e844a96471aac44d4b1783ca0bbc54180870cce15263058a12872f15241cb8542915f18f402c88af06291e6e077847709a611241bf844b0cc21e6c4328409031e1432584c62d014a18ba564c639161e2af439e4aa383d2159a541cba90b6a13aa496c1dd125929960e6806300651d5e31e82bf057a0074061875694b718ec2994a4f80b2021a2c7c2790b1d292640683bf1021291e02882ef03ca0b7c172899b161217ac08a4a438b2e25e2518c0510046046c2f5802d042d289631784f90c61162631d83590b1214ca4edc6010b36276a509c56b102e158a500c59b0c0215924edca311689273623a859d06f6293c2b349ad91a6085a4d2c6730cea21ea3bdc6390c7a0af43bd86a69337199c0f28567174a24da222c4451495264e19382af05d125c60f289371185259e0f08086926f0acc5bd49318d3a2502486c985081607ac043490b88ea1432483c0090022004c3b448fb892a269247cc6750c7a21a2472c6cd0c02246246bc63d05792356008801300121d9241cc6cd06f618042cc8838917318045a24241855e0902456c37d10f627dc43e489f8c02166431648758b32277a438c0130e8121b62c8858d10b521a645f887890cb16d436186c109b62186302808690a318f445f483186060cda3bdc1a90ef5207606b880783a21fbe18182de8fab06c44d647b98c02158a3cdc03b09a6250435f88ad0b6913ce27989310f8d1dee2e085428ea317045ec404180822fa237bc04111f513fe02084fe8bd301042f440f7808203da375c04115911b660208a248daf010437b46c780822d72362c04112e11aae020896680130104004401180820042140c0410501089e02082268cfb010453240138082004a058c041016117ae020890c8b6b0104362432980820ca2292c041126d064e020819289d7010446a429580820a52250c0411215126602089da85130104144448d8082235a189c0410625021e0208086890b010444f405580aa0d945c8443b92ae112a202c04f06ca10141d5409f813e029410f43f3891a19aa115c5250d3e08aa15dc63d05750fc6259841f02550fbe1b8838e87db0d9c1a643e38b3210241d043bf8c7225ea1dbc03b122d0b1e06b8237855e0b920f8c68f055e264a06dc177010b09ec19c407f83a2035c16f4041808221d403f881d09d6010443a807f103a1a1c430841708b21aac367886513860bec06687b880831a4c020807f0d4e174c2f5408386e610f203fc08310ea01fc184830d0616201c43a81f110da256443a80410ba217140428693008220c41f18a7f06721aa42428848810b21d4198883107c6058c042886502ee239c24c89f880ff020c43a8693008201fc3ea8a3d10da07c4403867d12b224442e581d101b621a20f8c04100fe1f541f781e50d1a230c5b2886881b7165c5dc408590ea010430983ed07e21b54363850a810701041f983f11496201c04182750fde09b413d8267055220c41f183b7137e22dc00e83bf060e08dc37d86e90d0a1a1c43688610aee0214167819717bd0216436801d100e01fc3ea8831010a0b1c05580d901b61b7c3cd8851032a06bc02e81f111f221a21dfc01d10620f8c19b896b122202ac0a283bd832e22e21dbc3f307e2292c33b8806847f1744595408385520104198861310620f8c1f883f3066a0ce41818305060e08dc32b866f0d0a1a1c36c886d10c2138c2bb89bf035222dc00e8083047e025c31185d10b9621a40618459082e2f1424d86ea847f0104587883107c61bb437f871502f2127c099874301ff17443564083916e0074154883107c605cc07f8b1f032e0b3a03fc041010607cc2c6843b047e201c1db881d04f20bcc54b8339116e23940b180bd10ea01fc11b879b0d0a1a1c43680fb03aa128408a43b7847e201c15488d10dad08fe020823f103a09e459c8613077a0efc1f683f1076e0fcc2da87ef14961b5419c86a902c6125428582fd17d91b5e17c87ee8b6b2b84020423f96720ef41df83b70d5212bc11f443b815201041de83bf076e2c3c21d87ef05fa0be4173881d093e09e454b8339028e05bc2da86518ba212c435645b58082163441883e30e7a239c575824f03fd13ae1f883f30d3a0c5c36444a1807a080a21dc0410ba610ea03fc69d07e20fcc52588070cee0aa403f83030d921a1c3428861148621b221dc3f107e606c44ac8875149626fc403429397ae0b0a11ec0c3057d0316575873c80ff12844dd886080c3035c221404180fe1e6c1f983ed00c221c40208631047a219414987ef0876207414c80c50fa90a4e432879b04ce0a4c551881c8877099c551423d80fe1e6c1f983ed00c221c4020862d0c62099c41883e30da21b2c40e8875047a1fbc4fc833902e6059c19a8959167a) (q (ReplayFast.packedGroup 6 0xba21cbc18509410e5621080f30176255c5da42bb85661084079843b017507662938aa28307009401883a48087010c3398b291106060c3378a450f46269423b8677101e03bc269844900760dfc3cd86cb111e112c33086530cd2199431e88a50f8222bc2da84eb0d920ba413083bf0c1e07bc44485b7033a0e5a094c2fd0fed010e33b8a450cde0aec021812903b224743c787c90ede03e41ca881081f311dc26986010b361b2c45c89db1152195c330825f01f2021a1cac67703b2184c524867703b219bc15d891d148a1e3c02187c9079e200c2c5812908ee134c3b786390c7a147c2cb8a05091a11a415f877b0ca61aa42238495085e0dc4222850683b304a415d866f072a07940ec84d3080a03bc177847716a9101633782bb02520e540ec81e513b629143d28a45080a0efc3d04481864e2502202ca450cde0e540f2812903b20aec26989cd0f2e162c3c98799008618e431e88c306e211a415f80cf0d5210bc24d838f01262b243798046872b04a402182bb0cea2914337878b0fae03bc269847707290e6609380ba825319dc3d3840503b204a4077839913a904a65228128880b010c31c88c70fb10fbe1c78093008d076615d8327148a19d43ce80430fae0bbc15d866f03b2275450d887d01d62c5c02b8b22879f11e41bd805d0b3a271c49183a907a629c426c897287330c9c15d4379837a1fca17ac6550cce0794521897085e711e420241d98cea010c3eb81e505de0aec31d866f13aa286c170873f01ce03ac33386550ed22c5c52189a310f21fc42bf85cf1169010e1798043057607641988677148a24743c784770322003c52a42f380860aec0ec86cf0cea2914337831d05e60bb417a80ef128211dc35e42f5808619d431e88a511a22eaa179c6cf063a24c43ce41d9808618e431e82bf019a23444638ade82532ca43cf404f805e151a021c6750ce6291431c863d009e114c021812909c611dc23a87990f260bcc3cb412982522ca441041298086013c0ec8b2902510766021804f08a619d433986390c7a076423c8b2910c620ec42a82f38b220afc06182bd0eae1a9c3548aeb0e661d1c1e7849b085e2b241bc838b01260ffa0ecc51f0086013c0f982bb148a0bd43cf848107de0dec43a87a4825329143cf888108f2162442a4043809e114c15d86750ce6291431e881f0f3a20dc38884e308f6214c2c8858910f2010c456404f857619dc33a866f009e1574094881f07321ff2094c55d009e19dc31e82f3117e0aec09484d303e603bc47e86611172235c0dc8a0b107e0762179c66f0cee0aec027855d025207cc33a86730c7218f424987ff05e6235c5ba81b7035617844018591114a11a43d682bf031202f4061811f114e1aa401e8737085e0de41c745e186f62d1c2f089750bd11786269837b0b2a25d4223892315b60d8c53844938cde0aec094839989a603bc1cac8fd089219a433083270abd04a633a863d10d219d431c863d114a1eec41b885f057619cc46b81a9036206dc0d587f1025222b415f80c30dc22cda094c91d0cea0e6409484b3096a241a094c91d0732165428f81890cea19bc3a88ab50a96194c1b18367120e133c28383950ace07a4327849302521da21ccc5950c0e248c2f08ac30a960d9c1cc834f01ce034418a455d8cee1e9c428855d009e07cc15d86750c722ca40aa888112f606e44428a5b06b2215456a85991602277a45fc8bf1019214647c855d8c72157446388208abb19dc2ae87a79652202a2aec7110a3e013c15d86390c7a19bc0778405165227d442a883b03b2164444282bf0c02164c4fb877b178e0dc432988d10d521a9c22587f3085e170426d82950ab91016077837b12be24842ca89851396248c20f803903d607a426d8351010e101400441d98cee19cc31e82790b1a2a6415f8163017a045c01e8a970eae1734101824f03b1012e069804b030a045a388c675165221da2aec631088b0fd41c5404f83e629140278a1511ad013e52286770f1e19d43ce81f305ea1e4415d866f0a3e1114269804f0f4a18042c986cb168a158c32b82d90d79013e22284e3148a19dc3c786750f3a1e4c339863d0b1a1574027879708d2010e15f8a99152e1d5c06681470e661c441bc8179012e010c1c8404f81ea03cc01b837b0b2a261448681eb03d20ea4043804f0f29157652286750f3a0aec22284d30a3e19dc3c7866f11fa1124334865305ca15743bd4445948a19dc3c786750f3a0aec337879f07de1e9430089f7088a09021f7ca450cee1e3c15d866f04f216344d88789064e0abc17081d103fe06c417e878c857719c452287a705760fbc0c489fa87df19c45b242bb8ce229143d3867510fe2594077866f05760bb449942bb8ce219d443f8a450f4e259433782bb112621443f08b8b07dd2146077878705de07942cd8a4717110fbe33883ef10a222321f7c6710576224c52287a70cea21fc4b280ef0f0e19bc28f859316f61f84594888715b216443388a450f4e19d443f896501de18e431e8469057e1dec05e8653022e1aa44d0803d085e0fba5bdc2ef03ca291c5bd42bb8ce219d443f8a450f4e0aec5c5c47716cb2ca444349fb93f61f1215dc671105229143d3867510fe2594077866f16ca0aec3f082ef03ca008c5c4c9a705ca0ac43ad42bb8ce2223413c82ba96cb2d941818671148a1e9c33a887f12ca) (ReplayFast.packedGroup 6 0x26820c1c513026f15c42ab4121883a02ac220408d811a20a4443845305260d5c09b887f0702224420b8b6108fa1f1409080bd1385048602e88290f0e0bbc09080e701d6060c16e82270eb6096c3fd8397126a24b43558394872f16942d1839591262eb4446425b8386085c13f828d010d089e3c38907111a096c10f821d0d5607244498bad0ff5060e414805d0242039c17781830eb61cfc18182270ff6225419a889304ce24e20c1c0eb00ba1e1c1778907111a096c0c18893175a1fec5d181c9010e078410e418381d6017417786ab043e088416c82d703061034275425b8b4a0e744498bad0ff6072453e412185de1e9c08a816302f6048209bc47906fe221c07782ef16c21f141cb82ef0d1e03bc48d8787072a1e9c3ad8051116a04540408163024320c4377411183c2085a046c755104220ec431829311060d5c177825b01ae03bc07380eb021604441c088770796105c55384c5098e235c3de80cd0c720afc16189150c860aac01085f50dc22334386866502420ce4046813691af0bbc358877f0ada15c4440892d120e1eca358c2af026220843bf886305de0b1407e86b10f66077411387f311ae0c0c185873f0cb2243410b81a704ce1aac116833905460224387490d838a2dc444048d7866e0cd404a82690e1d1ac6098877f107607cc00b88d706161acc35889071102144c325855505560ab420a490786ce29945c386ab1735235e4318337066a099c04a8b9b0e1e22042898b58879721dc229877f10aa15ec1b984410aea192432285ef0aae22140e886ab1359096e229883b10c6220c0f982c504b621dc46b80bd08fa0e0c48a841708660f2c47c88bf0f7a18e424e82bf0586190c32382ab004217d437088a70dbe1cf4398871d0be60d840eb85710aa922fe06988be91f30bbc11d877f03ba243c1138303064a1fcc043889513d2221246bc87708a61dfc41d886305de11f402e8115082e058c11d88af0f7a03344ec83370672245415f82c30796127418182670042191c41681a905be088439e81d10ada17cc2aa48af8f4e22ba428c3030d662c1c16f44158dbe1c740eb425b88a61dfc431888305de1a3c23c891b06fe21542bd8851017a0abc11d81f1064a021c1818089082a10cc21a83cb06b6096c3de8639093a0cdc19a82bf138a05945ac82ab1199096e12d88bf81a21eca428c2ef0d1e246c1ca87b300a20454403c16310a1190621e86410c8a1ae44038556916b014406987a7022a22be0bd8086915b0bf43f84869929a0afa428c337060607c23d3c057030a04523cdc17b1655096e069825a872b0acc1ca477b976e021a377ca1b12ce0b7a20ac4150c82287c228460792da04521cbc0d101a60abc3478ba905c60b940ee83510782114419284de84bf0014028811502c606140bd808703c220c416f425b81de1a3c1778ba905c60b941cb839503ba097c08a805100ae0d445d98086834b096c0d243578c0e0a4c1ab88871106218c41d87d90d2617d437788870fb2220c2be886301fa04c438185888a2f0cd419b82770e1d0d5e1ab87550fc10d5e1ab85168eaf1bf438280ae8a2f1d54425887310fe231c25189ed0c861a5434b88e10a2e1ab21abc47908a61d54425887310ba231c25189ed0c861a5434b8a0f01860d5c15e47518e12037a388c4a511dd19be31c863d158e19ba381c26f12b606c44da8ac7061a1606102855d811e1c3a0e9c57d04de256c0d889b503fe05a40bb81d30e5111163e0843b86e61ed201ac035149d0bd61318a12858f1304553429388a6157417782931052208421d87af05ea207c26081e50d1a1c0c32082c7087d0bd617781e50d1a03bc23c82e510320bd421bc4a5019a10dc411443b85262084414855d0876207c26082ef03ca1a3411b80d7154d10ee17781e50d1a03bc23c89a713aa0b9424988190ee20bd400280d300a2291c41181150b3617ac4138217035207242c087e48527157417781e50d1a1114431883b0efe1c443de86f30ea20df421d888505de0abc11b82e102220c0c19b833504ce09b410b866503520a4a3a8c0ef046d1c46222855d0de611f417781e501de269c4ea849306061ecc19b80d300a22c82222c55d0de611f4077844513aa05a4418470389820794346893f0d6a0c0c2f682e10cce284a379c2ef03ca1a3402e859d1252087c0d48267057a0cd41538998888b114c17781e50d1a153421c80ef08f2269c4ea82e509260c0c1538335066e0afc133816302ee02f44cd81150b3600f40288015088a1d02303c8210eaa20a22aec55d0c0d1bbe3de86390c7a19be3328339066e09dc53a466582ca05bc374463d95d60a4a31cc2ad16a1181e44384530c0e29343de46078fb220ec43189f90956126c2fbc5890bd306c44688b3d0586178615582ad14d916de06786e08b130bf43f9455d88a61d5442588730fc2128c46389ed141e251c35686950d2e145e06183cd018a0af228ac2fd0ff5136613781b111a20cd416182ab055a1ca406789e5049e1bbc02481fc815f2c1406f80af057d0a4e14982bc892f09bc0d889b5066a07fc0b48177049e1ca2249c68d16fd109e0dc83590a66109c4cf85150a2e125a213c359084e10da222c58b07ee09b4381443b85de0794346859b0ace199c172815b02222c8a202cbc90bee1ad21cbc10f072d0f3e06880d30ed10efe34681eb0646))) (q (ReplayFast.packedGroup 6 0xc2c349871d019225642368a850b8a17444f88abf09362aca38ec279061a0c2c1848693018e138c2c68959150a17142e885d30672236c4fc855d0936073c31085ef07c21c7437e87d58f620bf43f3414982921ae2352c4ab0baa1a923bfc68f130d1dee259812a8e3f1eec48f88ac8e1b17043164085905a2c7c36380848de7004400488708daf0cdc56381b30d8d19ee42f83eb07d219ea363c16715550f862e683e08c33186419a46bb868a0d2c29746b1808a080a0d9c1b314211906010882c8a2f2afc5088a9d12fd052656383370292145a308cb0f084d17d617e87ba8be710bc16141238ba61faa078c0f1024602ea299c38109b1139602b811e89b3169447a44c386fe2874429447386e211ca256c477143912761a3834b0aa5115e20b808388ae020a24cc0610af60dcc3598574892f01842bd83730d661562249c68d1365106e2058086818f1abc198841a807f031c01f40f3884203cc2254467849e155220dc41b1042128c04687911042119c4f7443d967a2262219cb3d084d00fe01f8104884f27b415f849b153d108e5088bcf12fd106e04687550f3e218c41d80c912920afc34989f10c920aac156849b09560b0c4c88959004214b441689e50e7a1c5c59e85ad03821adc55f8a7487331a340f288e2847b0d241a289910f2502ae00e896b0156106a04cc5af0d4d02361cc808d1026221c4148465094621cc42582a9047a26f44df88c7141e2bcc35680cf0d2a1a5c1e6841b0dfa2c9c182833301321bea1abc1ad06ad106e19a83371222025412483bc87f310ac4fc43d1950e1c3a1e5c5ef15f50ede45287bc873302343aa880b05522084184886301fa25ac5988335066e0afc1248095028a03343874099813213ba1c2c0c315a50d5e36f83d10df50c8e41681ad05790bd61b3854a857717bc17a4293882e106c070422986e2155a0e3c0d1038d08960b489ce83eb0c240fa41c7856e071a0ebc0cf15d62d8a0e3c0e9038d074e2b38561033a2b920e7c0970e1d071e210839882f729ac446408d82f6075c4438787011a071c34681e5084621fc0e7805d10ba0df4461888d06b2128c47041cf83ae02340bd8787038e108c43f8829110e11945b087c505de14cc2fb888d039e02f44ce86f310b9073e04681d710520bbc3c386c7023e224c0b182fd136e1fea0e3c1d7110e11945b087c502f60bbc3c38873011a0b1407e889106ae21fc20b81c7007a017442e857b06e610f450483910986035c27283f9086602f458281190e1222bc12386fe838f075c046817b110e2d843e2835710fe0bbc251841708ca238421980bd06aa046c08f80d702c611042778371070a0fd41d1885c82f7075c41488870fc221cc425808d058a03f45b087c503a60a4c0bd81cf0706071c0eb8323110d073e01e882910ba16443ea832282f721cc42582c501fa05ec1c18323038f26d4592816909b1061628a87c482f721fc5b087c508ca21cc42582c510ba0df42c88427092e223428f868d08ca1e1c3fd84a3135e238405e8355039e071c3ad80e7022e058c0bd81851352021c44981eb0b26159a0e3c51f0d1a0ac40f481c703b2069c2b58593044a08a430842938d1a03bc15d829313960dec4af8499177a05ec57f875b00a6034c08b429381de20a43f0885d0b2214540d88b150525074e0eb8887058a1f84448882910e6074c191c3230ff50de6156823c8577034415d432396c20bf43e241cf839e1aea17ac5550c7e29fa0ebc3cb011a1d540eb877f08460bd443b81e50d1a208419187bd0de621541be88c316962202191c1e50d1a1dfc177832306f203ac45f8b230e7e096c4428303112a1fca17ac1e50d1a1dfc177805100ae0edc07380eb0f66021c17a873e876f1a3424982e505661eca1bcc77f05de053c32041d78eaa20841e5808d06f21ef40eb82ef124a27d4077805d100e04720ebc883104220ec43183cb03e60b1431c80cd13b20afc16184ad093a190c3238649055617d421a802113ca229c001882d0e2e1d0c38f86650be6075c19c83370aaa29d42b8827303810de61e5808d06ae249404683cb06ae0e043aa8877110620843bf82ef082e1b5c263870d00ba0c8c075837911020edc2d182dd043e0ea41d386ab07a6027c209437980ba0c8c075877f05de15c435880bd117e0b0c0ee825b06f11ac602e832301d60bbc29986b08e1b02341e5875510421b5c263841702620bbc16280fd10aa15ec1b9844101ae2144191803d07220cdc05780970e0e2f8a191c77f05de046c08e88bf030a05ec4878323010d1b5e177806112aa215406b805d023623e445f43578d1e0d5a320c11f030a1dea0c1c183104517de0f2868d0b2e251449442f58a4e0bd2211c1e50d1a0bbc0778423134e275448d8a31069d0d5e177835701a217da248c5a5092118f602e82ef0b4624b41d483a706ce245c57480e7023a028c25045f785de03bc1ab84231236034c1a743b785de017429985a3125a245c1db80d30702053c483453381ce034408d43b786ae108c06980d1076d01862bd837300c21902248c40d0751108e07786d687971d543ec883b10c627e456b849b095617dc3de404b8096021a1cec49108450e5e5a98532872b18e431e43578d1e03bc36b809b02360dfc029893681371a3c077811b0232026c250429384de06c44da820502c62652113c669126e) (q (ReplayFast.packedGroup 6 0xec2228809038e1e0409d84cd0a0d04ee15a84b300261a7c118813b05ed13362d084bd099a135435a80130d5617b42ee863082930c2c1868309060619c4000834b0ffe0abc17781f10a661c7441b86b31055022e3cc87930932138c56b808b0291088e19180cf03760b0a045c7930f320c341858ad70f120bf43c6800193f2126c255843d06f2256459e83390b92239c39e872101160c8c00081bb04450c8e19186e089e725644fc85d908560b0c0dd843284fb19c413e4431893610c21f1c0cd05850e6640987c283b3257c32981d886cb169431a40df81be12642718ad7073220fc433814883b31a3c5a4895f12420dec3348661083e0f8c0ec835306ca00221cccad701be126427183990ce223d4349891f04fb1adc19a8337049a0254543827d0e4a05e21ccc58709e627e20a4c6930ce223d40a4839881bf037c24cc671018d037e18483030ce2037c24c87a1107e219c406804b055e14cc3ed866f0f7e17cc382c2fd0fe917ce3ed8867107e27e424d84ab0bd1126606f89650612126448f84c8893319c4025891f06060abc2998ad70932161c2d4c8070f8d126656b8303055e14cc34984e30ce21a9c2ea85c7150a27e424d849889e706e42f9839689330c2c18687d509e60bf44c4856909321ea2279c30b061a2ac43e384f3093309dc2c04445855e14ca06fc30d0612111442b8ad70f7e0bf43fa867108d20de44fc84ab0936256440682af10ce20fc3d083030b9217a438587db01be0bbc0f8849310f2126444444458612247c22284c98fc62b5c17e87ac888b247c2228964880b2a1437e8a8d08090e5e0dc8396888b19c4025867111ea138c18683090d262dcc4ac89f911b62a1435285c109361f5437e873d06f21ccc382874901be111420284c9082e116450483771392033c4668b1a888b19c43498a850faa1bf43a4830312ae15342898b13011216a422c8a091222111436bc2fd0fd516a62a6837f0d260abc271830d060619c438f84c90d1e07c436b80ef095a1ad42d482e90bda00e45128255010d259648f878d15ae0bf43c44957855e15c42c3858510b22d5c3e8494d899a19f24a4c5ad0bb524fe25585da92730cdc19a816708791d1647a885a8df303244a9835b086517262ec85c90e850ffe37c874507fd24c606c8b33137501a620385e700d124a613b8084806300c41a6458186160c343378581067114ce23d82ef00ba07c42498532924b167c02983671785245607588ba8d670c0c1b98a0908ae035c3598b1905bd1d46372875092230dcc22b86b30aa5243657582bc873b15ec2b88856817302e41ce49078012004c1a948f98ce2012a47ac6710c26012a470c1cf0c450d5e0dd8356887b09a421e48d78b0a28ca45ac68d11690106157804091471a2445148518b3a21422afc6890abd073e1f281ce857719e415d43cb8cf20f2a466c34b1595230e0028a3090cb1a2443240f98d0e03e245ac59716f501065d480408af319fc2bc48af800a22d212dc00d04b5228e1778a82913319744cd46bd8d121af2438c04d14c9214623c89c680ab167402a484180862742078c2b301e1115e33f84568923016c24847e18cfe26e2340c18d0d011d5e021896a8daf11dc4f140f38d1e03ca30ac1f309e10efe15783be898f1a1c59c44978d12264a120c689048110d634289f283b31a340ec442780ae085a1fec2ad057d0f262c6820284f7187431083c907f903d601b80f5010d02be13d808582de0ce203fc0c908da0afc4bf8649010a008421a404b809607cc057886f108e25644fc84ab00fe032423682bf0c920aac15682c3132214b401084330db501fe057884710de012c0f98399015e1a4c46d87c3018e1e940c489f9093612ac24a8959108e21bc02586af06621b541818309061a109c408887d055e0bbc22c8493111e121c35a84bd0a1211ec42d849900fe125a243c4590d6616b43ab8954884f0c0c18481f110210e6634986b7018e138c1cc8335049a21021ccc9f9093612ac34989e70d6e0cd419b84c7049a10f445140af890e1a4c05780fd019211b415f89f10c9212ac542897f047a10d45878021084d02be1848693009602bc46d8b9d03eb1eb417e87e2815f0c2c18683030dae27e424d89590b962c3c3498abd0612031c27182af03ea2a1438e87430dfa0e6438587330e92162c30a80af06ee1ad450484c88e3b1e4c5ab884287331a4c18189590b960c2c18686d703ea2a1415789f909362c3c55e83090e862c44589870b0672025c05786210bda1acc4aa839905de07c4249887a87331e8c1cc87a08e071e340f887f08daf27e424d8693157a17bc2bb849d150a2c443f040858556021230cc68d05c1121e34986b70c321a9a0fac459055e260c0fa82ef03e20b840f2887a83eb11a43d18a27090e1e5a025c71d0fbe21bc42381f50dae012a28bc4e3029107d638e884710de1f7c28b804b8d5e0cc436a871d10de211c3ef81f5102219bc3e18693018e138c3d281890e0615b451c857d10da1644447847b0a3e1a34025841708b227e424a8a6914f1012e23d888f10fa2b440e3837b01de00e40f481eb002a278c02547038f8621bc381881385fa1fe238ec71d152e1f343e9869313f22af424d8335066e2a1c588471d8e3a1a4c35385d30f8e236c403c2fd0f511f8634980c709c617bc2bb833911b6073c310471d861a) (ReplayFast.packedGroup 6 0x1fe136807e807f138c080803f0d9603dc1be830b077e27dc48e8337066a28fc0b3817301b2200c40680c916b503de07b83c794a61eb21dfc10101fa11fc185835302c60efc1e38b3b10050f1e22d841706e6076425e88fb0a110efe59d880e8617294c40440f78d96134c1a981630616134c21c86cb0d3a0fc44a08b45065603da1b4c14d0995092635f86c30c0a0ca42428248861b0c9c17042c98bc6167c3164249861a12cc45e40d988b60364498868305920f9c265824910790d4e0808336869728fc13a80ff167a09a4560430d8d7e17fc122830b896a2aa207bc5ff01ed0ae604a8a3f162109f63f889410fe509de07f8a3f0879097615382be849b16f412e860e848b0f1c008890680cb0194122417582ea2a4a080c101045700fc064884b10e611b44f684ab095e1f144bf8951004210cc28a41f9906605660ac848f09b9052656e883b10c6032423689ed095612bc3de897f12a200842198588820303240fc82c5007e03f423682bf13da190c15582ad095625fc080823d12a21a9c010852d0dbe000c4f287270e361cb4187836100ee093c12586f9029207020fec3e903d104060a3810083f728fc45941f983f207d652981f483f311b41818a53100a1ffc06482bf13da190c15582ad092a126c25584af0f5a25fc4a886a7035200841aa852d0b82184421988b3101a20443f185ab14821b2c0348b8314e107d656e880a827f217c09f41e987ce29bc42f41db8d961b0c36084d710c1076633a8a6e834f123c474419b8bda292a0a4c5910d6104fe41b88e681ff12ac07f413993d61b02082c5bd15dd03fe2ec86ac81e717543564095895603fa01fc67108da00fc19b8167066a0254025869313f2256435b849b095609342d68104807f0c2c186867108da012c4fc849b095600fc59e80f302e604160648ab281e7256419c823912fd00fe338846d12b227e4255849b0d260c2c186804b018e138c01f817301922a3c55986c70dfe16bc2d6874d0d6a2a2c20b89030c960246320897e807f19c402580c9007d012e3498a84807f11b44fc84ab12b20ce4082809106160c3447a86930e4629d401f899703f607e43978ae315662dcc2d785b115120d844a7819a8077076c0d3400195ae00ec0a480010272012c23481d880970c2401d800102721a4c338804b0116037c24c89f9092a126c2558959027e07d418186710d262a1447a852b055e0ae4077868f05d203cc5be84ad097a1f544a486b481e70abc077868f05d200e423b85c10a5609dc0798a1d106a07f41bf86530cc2107c56d87ab045607a41a9836905cd09de2e08a85097a135435a85ed0b5a28942ed82950fcd07f60c482af01de1a3c174803908ee245450e850706fe103c1df8086827f04fc0ecc6d70f6904fe3388a8506160c3447a849909c6164409f8347068a0e2c04983fe827f1644338841706f22a1447a80df0a56126427185db0b5e192c48882ab027e09dc53a85b7161904fe1bc830b061a0c2419c85810aba06dc54883e08077000401d85a880032b5c24c84e303fa126401d81390002138c09f81b106160c3413786930ce223d44fc8339093612ac5428b3d0aba08142c8857d1056101209fc1b106160c341378693087219ec4fc8339093612ac2ae82050bd21644415400189c61f4c3e683d1061a0c2c0004139893219c4045804b027204fa0a4c69302921a4c3388517093104fe33889f9092a279c19b84bd02c6241209ccad706120c0c0ec808b0932037c338804b007609f422c8139124a167c4ac89f9093612ac09f427d86120c0c0ec808b0932037c338804b124a167c349803b13f2125424d84ab12b209f409c813f86120c0c23d869311ea0ae40fa8671150a14ac15780ef0d1e04fc17481d107f2176c1a3834b108615f42ab43f98b8216ac2d686b5097a112c33e836315b50ae62fa87f0827304e43e4427d8ce20c34184803b0096022c24c82b907f20d1c3d88a6f031209f21fcc4170ce22a141868309011623d406f852b0932176c24385af0d6a192c25e890502c60ce413b8a7517ca2c3215cc671150a1f343d4848703121ad413ec4bd1209076624c84e303b207f63498671150a0f420ecc69302922b5c0fe830903b21ffc27941d983fa116418186710096037c01d808b093204e40d883f9058504e615789250b3e11ec3b587a90fae0624077868f03b2071c17487530a46067409c85e30bba25345404139855e1a3c07782e9034a150c2a5864f0ca60bdc4d0813915f907f63388693150a27e424a8ad706160c3401d804b000219c4542830b061a022c06f849909c60d1c3d88a3b0f9a2a3c0c482b904de26d4482855d097a07f41028a6f0d6a07442a88837130a210a01dc445007607cc24c84e30d2623d456b827c888b00ec3498671150a126427183d18d2619c456b8335066e09cc13483d0829319c4542403b8932022c338804b061200ec349830301be23d40a484c9060607c422284cd08b211a442944cd855e0c0c17784930a5619c44fc849b095625642e084d9099a1c0a26cc2ef143616840e5892f1776015c27544cd8fce1fac3fb85db0b5e1aca01dc69306120c0c338804b011600ec0a4c80503e219ea01dcad706120c0c045867101be12640a4845908d200ec3d681f10f7500ee01d880303e2214a01dc18908a61a4c2d08409124a01745e184d906c6))))) (q (q (q (ReplayFast.packedGroup 6 0x6b602e80ef082224240bf40c7835a223c063888906b7128c46c435789521ab2087c17f021e2422063cb610f82031c3ee88dd02510b3e17d87c0818f031c3d18003104a2d843e0846507261322063c04309c60d6c0468825018e2d843e084650f060de41c98357101e0bbc344844b059e014402b87650b6a1cfa167c2ef0086138c0468825035a223c3c182cf02c61e6c19c81e104ce23dc5c94357835a223c4358843137e2bcc5978356859f06b444784e310d6210c08a811f01ae0b3c407844b01de11f42d1843d125a1d92167c0db00860aa44df8af3165e0ef41674393819e254401082c286b7031c5b087c109c60bc41ad8481101e132406788b686b72d843e081ad111e119401e805d10b212241fb839306b61326435884305fe0de417a87f6890313240c38783022a047c075847d09fe168c24044c98f061a3c0778681123624240bf86eb022a01443b244bb80ba0bc411040c788ca02f425d82fd018d0ffe026873c818f06b444783ff017a132402181ad111e11943fb84e310d620945c98339018e036c44a89bd116e051c39484e7099b094c31044c9817a119417d84bb8f8212944de441188f2104224cc2f90fed121e1888342890b0bac14c86cd14c21a244be817f171a228a240c0f50442073425d876488ff01445cc40f583ba03d20d6c4650c2621ac42188c7094628fc32186951382283c35682bd003a0f3429681fb035a176a1abc357025111ae37a875e83670c5c34e86cf1281064e03f81930365116e34983171121113625789ae836b161c0da442785de0ac40ee84271145112e17780e705661e9c4514445916e203a21ec05d06ce034c0e6887105722e5c5c383ab08f20e021ffc58b0afe21ac4218b0f118e02541ff44338bba178c0044405866a07fc1028147049e15720dac5d7036a26021ffc4a308ca1a5c36e8a0f0e5a26f400f836087c306c41f040bf817e0ff2165c2cb0362237a0fdc37903f50fe622c81d887c3174c5b342cb85fa0b2a1e8c05d0b3a0872165c7e51036205416543c786f2033c17ac32301ff2cf407f8a3f0e790b2e15e8b3d058603fc51f85e08573168c17a40e9884203a4226405f8046017a070c2cf0596052c0704085965e1944042830705710216587849f0ca2239c5888084877f0afc15487e286a718045d7434b9616207a04ec09d07490d261578618861b1a24186430b828e1572182c61d0c4617c40e742b9893e0cd419b8165162109de34482e113d216d20d2c833034a125a136c5cb16d909ae34287b884b7077412d42698d12166c4b142498bae2602122c1e30a91074e34281d2847314e4335422b831e05fc04642198cea0dcc2bd855680f30fac03c85f8815b02b43254173868e0d24220416b860a09a419a41398d121a7409c883282cf08cc419414983ca124c333856682070acc517406583920192080c1e5140103d60e2821881c7035c3ab404d837e2d3201fc4cf0ef500ce02681c90065000e1158003007e010c236810101fa05ac19a835302ce05cc1a581fd047a0ae41cc406985fa1f0a01fc0e3019200fc236800300d2193c07e816b029227b4081866d06a61b2c24a847f06fa058c28489f7109a12f411c81d90f060dcc3bb40e3800620dc0b580f4807f05ac01f4003887201a408080fd08da05ac336803f0a560b1412280c914220cd44f8835305560ab4255816702e60d2c4bf8951047a008445386e500061cc4384871b01c60d82122c16b007e0524034864f0d96120211cc6890b6a076a034c06902d705ac1a941f588ea1cea07bc6050c4a1214285409180b60e92034c149007e040407e8069019211b450883350c860aac156833702ce05cc4bf8951047a1a9c1a58021012214b44f28717038209e4135886f0d8d01a603480c9020211b450883350c8625fc4a886a7035214b42e0823913561c143df406981fa01a41c180c908da28444f6864305560ab4255897f12a208f407b41b38d9628a2081c0c902020cdc0b1807f02060d1447888368207040419b816300fe03241c180f508b627c42558a110c860aac156897f12a203de35380210a5a2bda07ac1010192217c3dd89ed093612ac49c88ac80ff1b2c20484d3121501a6162806901ea010c0808337066a059c0b9807f08d603dc21c8a110c8e0aac4a981fd12fe0ae4010888f163e15ec5ac407f82020cdc0b38335109e01fc42d40f782020cdc0b98167066a03245088b5b05560ab44a9897f0696008437289e50e121c5c071c0e30206070207ac0f7105501a607e8069087211fc3658689020227c419b849502c6142428784cf080e2844153869d15ce0912034c043020201a443d885f106e214c50883350af6191c155833712a6059c0b98b5906b62c7a034c6890202134c03480f7066e059c07a40f7868a254a07ac4d30d96040419b89f102c6125445e80f50ef21a7443240698d961ed43bb8a11054e01a207ac101066e05cc0b1833509a61b2c309837f0d1227c424a849b095622f42858939080e03dc12380f508a219a4330841f168a17fc12240f78dd206cc39140d9947e18fc28985190d5224fc35340698d3a092201fc1f501b201a401f40d982020cdc0b380d880d30f1c08084090d9611b419b833502c6059c1338a530ffe201406489f112a209dc24a83550fc62a9403488c9099e29c206cc101066a294c3ff88051022) (q (ReplayFast.packedGroup 6 0xfb600283ec82ff00140bf4549800a152207cc00501f11426002850889e3001427844ff800a13fa2cac0050db1118600284608b2700143554281800a0a021a6c00506990f0600283c08b13001448b4351800a0d42058c0050161160600285ea8af300142da4329800a0ca2292c0050a4913ae00284ea852b001414a456b800a1ce2144c0050511054e0028152891b00142464087800a021a2a6c4af0d590a9627a87c2833b089c07782ed004501ae126826103ea159c0f783bb078a001c0ce812f00f60a9403540918b4a1034048434986e615ec2f7857901ae1fbc1e542598a9a0962126c54d0499003e1a4800e86a70d4c00741d383a6003a122c245001d06962a681a487a30f44007426984d2003a135c26b001d159e2a68a728293052400741018202003a249c493001d15965c7800e8987153426145638bee003a1f6c3ed001d0bce179800e8ac315344d2455f91c6003a2aec899001d15465a0800e8a932c8c007453993aa003a299c55f001d10d621a800e8a4f227c007452390ea003a07cc0f9001d148641c800e8a3f22e4007451991ca003a28bc851001d142645a800e80ab015400744f39396003a278c6f7001d139e4af800e89b3251400744c994a2003a25bc961001d12b65a3800e89532d2400744999686003a244c9f7001d1186362800e88b72b14007444f9586003a225c923001d11162a684f0887b2814007441b896e003a1fdc9df001d0fc64c2800e83d707ac00741e383c6003a0efc1df001d0dee1bd800e878f180c00743c38c16003a1c0c5fd001d0dfe293800e83cb079400743158d0a003a189c68b001d0bd62cd800e859f165c00742b78b3a003a14ec68d001d08c62ca800e845f166400741ef8a9a07ba0fac54d0c1d076e2b5800e82bb159400741458ac6003a0a1c567001d04ee2b0800e8253153430641278c02003a084c51f001d03ee2a6838081ef15342d340e58a9a0dfa01bc89b001d00362c9800e801717743164005806e0aa400282bf057a007417e876d0ee61de405b4005806e0034002800b09ea1d8a063c3fb0c41017e0a28336807f007c1c7403989a612b201bc76f007e00dc01c84970f0e00340058005055e0ba4188805e807f1dbc01b8039092e00fc1888787001a002c002805f8ee200060018000807f1dbc347877d001a0014005803f08c2017c526876280bf1dbc17d803f001a002c00280030ee100fe50d80370072125c3c3800d000a002c3b382ed00021dc2007c03f104a017c4478499018e220c01f8825059e0644072800f01ee03ec0848b9d1121042636784d70a1103ee01f88250f0613fc14087dd07c21fda07bc2cf007e209451587f70ba60f843ee82f1018e220c167803f104a0644353895908b6295c448405f807e003c07280c711060b3c41281910f0625bc368840f062628ac3fb805f06860bb4178843d101d017e063888301ca0b3c01f882503221b44284896f081e24ec3c18299051203dc0ae82a900be0bb440740f7807e209414c88d10fb9039622982cf018e220c1c9847710f600fc412848109921f0205bc37905e901b61e382be807f0b3c07e803f0002224201fc06d018e220c167844b03121e0c34e80b701f622242d08129046a00fc084808100f60cac26b812503b6058432e8bbb01ca0bdc0e683c2807f031c44186cb0d3a1e0c2ee85e311aa00fc25984cf0cb603dc35f41098d961aac42288610c5d03ee2258b69025102de3ee844b025206c4137806d018e220c36582cf0896062409880fd10d602d42b6861508f6102449d807f092a0e0443d844f074102d6202833880db223c25487f700da0c0c44a406d8662031c44182cf01fa112c098888f09521fdc5c984e7091215b42c687dd016a0004448869d00da250205ac2cf00ba031c441847b10d6210c1c0887b074e0d5422c838507260bd2036c88f018e0b3c07e8331089604c425487f71726139c2c687dd09120174441847b112e15b40c4812700da02f405a811d05de111205ac2cf01a2034c3b281c5056a1a7402e81090276087449680b50eea0bda036c2cf00ba031c441847b03120c5408f82ef016e04ec1c080b501f60ea41d3807b09fa1004036413b818e220c167818909a60fc446a84b508020d8c14e40b7818e220c167847b038e02dc1c0803f0752100446a41278d3a223c06382cf01fa0cc4225813109521fdc5c984e70b1a1f74244805d110611ec2b687830276034409381c7056e0c541c082f701ca0ea4117841a82770eec34e888f018e0b3c07e8331089604c425487f71726139c2c687dd09120174441847b112e15b40c481f5062a04ec03d812501da0e041d483a709fa01b61b3806d028507d616780d30eca0ad4118893c82770eec34e888f018e0b3c07e8331089604c425487f71726139c2c687dd09120174441847b03121e0c18a811f05de203c07d84d90d0e134c3b286c9027618240fa808689cf174c44a83390c3a188c0a38253039d13664478131059e03f406388830f0602cc3ee84d900a2021c123860909ce15b444b8489039a148423d83670a8e0eac32684f90d91139e2e988950672188c18381ce89b3223c09882cf01fa031c4358089112a05ac19c83070e1d12a617e844a890312bc477444b93fe1f0221ec0b30fb9038e18180e285070a0c2df42cf8f46000c412846d01920b3c1dec4af1379) (ReplayFast.packedGroup 6 0x20e03f858b024a1f4c01c8ab7152a170413a87ed07ce0f94234838b06aa0d6420d886680ff01fc02981250fa60e0c01c886f05ea058443981270d9622a40c985251036020c1be83fb02ba197c0f18499010d020e07c808283271b2c09384b717c2195a0bac58b156d05b62c28a34824b010c2c8846903fa0494180805282c3010c02541258072010c025887303661a7440d851f05a621ba03fc46f060100e601c839500a5011e23284a309d100e6092851310ce05b4439803910de011c0b087ed0c8e28443cc807f11a21f4a0b0c283120202ce0b08798808f049428d8647105e01cc1f583e707ca010c427857b08d20af42ac82bf14220de41c8801d0dbe07dc37880468073049428988670a36191c1f583e50aee02cc40d80390c4209d441782bd057e00740e0871701862792059c0b30f3204943238a1081c722dc15e801d038102ce2bb83eb07ce010c0ba880501660bc407140b382ea20140c8816d10e61b3c30981250a26219c32380b30102135c1908657068609642b386990d86250442f819311a60f945208bbb06aa168c427845f13b9064e2bb83eb07ce010c071c7d303aa1562059c1250c8e02cc1a184ff0502064c3e940b381c605b443981250c8e02cc1818525118a22c43e940b3868613fc14087d301661fb20bac19102da21cc3678613024a191c1768a5902ea1f4c5118281032723443f64175863a1a2436784fb09ae13fa0b6c043024a18fc542412580860494433857105990496021812510de15dc166412585ca1f4c1f583e700860b342ad857b03a2213c025812482c3000c40d4125808621cc092807f0f32000c23681fd0326206a092c87300a604943cc847102c2206c3cc805307d20f94276816d05f61eda0b0c47102e904962d080430736206c1db8267050e164c4d887b70b320cd4181846503fa049426d80ed02c10ede02e821b043e06a417789bf10090e6e14c85d880ff168423d805d08122bb41d480fb00fe21cc000881b053223fc29e84ba80ff1024365894b091a01fa172c0430afa0b3201cc57d00860b3401c808380061e6201cc2e510de191c46887ed0afa0f9c02183eb0ab20754402863f07d21ad44398645072a014c14180e5109e020c01c885e85071b2c2f2840908f6167c31b8283052a123426b850c872b1194180c4a315750b962be82d387d60f9413c8620859b0f9c1f58552853f0ffc2ed40c586f226fc51f8095161e03120ebc1d71619014e4ff805284d70a3413f8086849305fc0f0898d1211014e3de82fd00a508ce2e5857f009a26020f3c2ef02b1017e1548043137e0afc02f82cc831b26fc0d7801d16e61ab425581fa82b3039c12041558b4a2e1208dc2b30e6902de2d1898a811b063427240538846014c4438043011a2b5c17d87bc80a7108c2f4880b0fe6046c0f3815501ce03ac0ac87d903620f84442805310aa0df42c8848904922202029c0e701d605643ec81b10be6039c07581590fb20f84442812708b61ecc029822f04d60d9c0f58087081a02dc1d5415983ce056444085650466158a0acc5d7037a05644c0410185de04042a4823380ba0df20acc2ef0afe1614442885500ba15220aac5e91016108c3f9815902aa07e6177824082ab05540fc41598bd2202c34e832702361fcc2f4880b084614243ec83e1110a09ac0f381270912090416982e506fa02dc0f5800d089e1a24364815905ee0c041198599117e177408b805907360a7c31842e58d120bb418e8a210a31079e07781e711020bcc28488550fb216440fc41e781de079c42a858503f1079e077868906f611e42738b010cd2148c44283e10afe1f641ca81e505c9046e21185e910161fcc2f081e708f203bc34481f90afa1f64177805d0b5a246c08d88bf076d07e61ca824083cf1fcc05b81ef03ce22020f7c5d7026902de431883b08a60e4c05b41e783ce208407d88770bc217a44058689084603f43f988630b2e1f640d8857d04de120405a41e78bd2202c18e842305da1a243f985fd03f2174c44284850fb206c42be88d1054e0b845e981e703dd07e62f4880b063a108c17686890d4e1a4448c86c3055e0c3408281f88bfb1b3444285d30d5a0bec25787bc8bc3108c2f4880b0fe621542bd85e1072b03f4431883b05da0bbc41087d904de06c415a895b072a26d449481ff049e059437445e18bd2202c21187f30bc217d607782408bc321542bd8863107621dc1b985e100860af415386470bea155a2fbc2af061917d60e8830c8be722040aa824888471e7c3f988631076108c07f45eb87b20f541d545e98fe6218c41d89bf0bc306ec05b45d985e22782135c00d021209aa2e4c315024e1b022dfc37b01d116f609386be8b6f0bd40ae41e785da07440f381ff02fe099c1a145b580ae04722d8c17f023916be3448bae8b5b0aa440585a9864e07c22d3c6c116120ca22cec0b10685121618e848484f71d1c13d433f85e20cfc27f851181d60b7a160c647058206a4288459b8bde15dc1b98b070691124e14e8af4880b0bbc24942b5867206c4202422d915e05be07580868157010c13a8339112a051c2bb80cd09ea05bc15f87290c8e17c4233405f80be02aa0d6c385019e233201dc2b5045a00ea002c0050359043e002810e890b00142424193800a064a115c00504551666002879a84ef001413b4031800a00c22cbc0050c79))) (q (ReplayFast.packedGroup 6 0x112e10d839987320ca2224c2d3073215e410d4399831e101c029437f8652086a0efc4f5073102ce15482bd037e06bc47588b716e628fc1bc80b281f30dfc0ef80f8888f100423743b987720b3423a815f09c1108e20d8a18881b100431642cb85961eba142c28502fd02de0e680b6880706cc0c8834286130c2402f42eb85d60794249418d8802062420d846e816702cc0c643e580ba217200cc04303e6212c162829d0d1e15ec43f845f06e60af432382ab05860fac2ab8251003210521c5c68f016216e42ca409383660f9203cc3730a260d6422b8a090fc2154c2b980930716053412885b30c2e01e21ffc41101de08ac25042238c26128c232884b07d903c607380d10f4e03c404340218042007c16140ff81fe0de4111432390960de41c983ed095e1f1428a832301fd0fce06980d10eb50fb61bc8a3f0d52283c35689470d2a0f3415e806d004d0f2e2f78575079620742ac43eb8af62be20c5c18b010d0f4e2a083d30c590ed617283b480c3117c260806087b30f6425c4295852a18ca1f4c40107510f9e205805287cb102c206859c87b7169426d421b8d0e0b4c361405b80b6086a056c1e9075e14740564143883603bc1f8837b089207ac0a143c7831e12820cec0ef05da064408e819d00b202c422e4381891e1222005c38100150ed618a85bc853f1cbc09f4027804e0a7a062c0270189017e013805e831b009c0c6406d804e01b215ac027056902ae01380aa835b009c0d64085804e021205ac027016907ee01381fa81ff009c07f43b1804e170a185c0270615036601380d8875f009c45943ad804e2332112c02704490e860138664872b009c58e436b804e2c42180c02714e90bce01388e68543009c29a41e9804e0ed20e9c0270dcd05d601386fc82db009c3a14161804e1bb20a9c0270df504fe013873c8167009c3e7409d804e2122041c027138901fe013872880ef0b3423740758b161f4201fc0810541006600c803e80e7101c1d1404b89160fca023c78d0073000c3f240278072011c43384e5008e02cc1d883af075a01dc03a807300fe114c22c846508d204fc427837b045e100402583a9004e0f641ed847108de18b431b83ff0ad501fe023886707ce0f9403f816d109d01fe03f8301080101fe041809d00fe0584427409d82a6020c0238867016618ec338809d10e6213c093858506b21c3429740838602020c0a9c22f09ad020e02383e907ce054c1b58027099e0fa41f383a906f6020a0aec423088d054e023886701660f641ed862d0c6e049c1e388730d2619ec269884f084611bc0a98470813b08bc05983b1075e0eb403b807500e619c433a867710e604fc402812706f612a426384b702ba15e4201809d17a1012e11783b1075e0eb403b807500e61164232804b027d05861808401045e0fa40f4805586f6108c1d0404b86f6108c20083a0808f135c0b087d3008e1e64001881b04620ec41d783ad00ee01d403984d1027e0c4c1bd83f109e2077c40283950846012c439844b05a6111c20f842106a201540ae404b8cee012a0b0c17502c221ca0bac3b100e601dc03a83ad075e011c3cc84d1027e0dec18981f30006206c236823107d60f94290844b10de1634180861b08460b4c2e0844715b6107c1b1815c808f011c268885e808f08c41bd83f1021213241308047072a050e23c83ff010e00d420383a8808f11e41bd83e907ca13cc0768087006a0ea4023840681670ec41d783ad00ee01d4039814308a61164232846d08d204fc3cc884f01660b4c3438175155a00e41bd82f303a505d60a18465016607f427240b3816605d440d40b382861194234884f01660fb20a1c043072a050c1f6c19309bd050e1d8807300ee0eb41d7807500860e54273886f02862ab403f884f10361b54001879908361354268813f05a61a1c01c837b03a72bc4343837b07da08c4084844b088e074c25685430a8e107c1ed801289ab000c3cc83e907ce020c1d8807300ee0eb41d7807502862ab401c82f2816719cc1d8807300ee01d41d683af0cea04fc1bd8677100a19c4439842309aa064c50e80b289cf07f426f44e5828621ba271c587072d050e1f583e50b96050a26ac3b1075e0eb403b807500e619c433a84d510e5137e025887289bb1a1c1698acc89b7100431b44d780fe213a26ac2d3027d134e23483e707ca05b2268c3e907ce0fe2267c423010512d62e5854c80c319e403044b38cf2166a178c33114550926178824882730c9c09c439b8b4a0e6a046c2f10119126623c85be800b0bb400242c988060b22115c07d0455123627186d288fb138c23e441389c6104a244c4e309bd11ee27184dc80a7143402944778a0e014a23ac50b00a511c6282805288df143c029418f831e014a0bec17d00a506060c0805288b712cc02941918322014a227c47700a5108e23a8052883711ec029440f89fa014a206c50300a5102e20780528813140402944078816014a200c40900a50ffe26a805287f713e402943b789ae014a1c8c4d100a50b96267805285a7134c02942cd880e014a141c4b500a50966200805283fb1b2c02941898312014a0c5c18b00a507de27b805283671b4402941938d9e014a0bac00110e50576009801100121caa0a1c57f0c35049607e80de81f30c4c1bd81428107076442f407f810601fc07c8a2b0ba61fb207cc17500fd) (q (ReplayFast.packedGroup 6 0x84419d806f028219b423a804b09c100ae09181c5021e03c4177828509fe087c17580f708360c4439f83430d12123200ac10f01e20bbc14284ff043e0bac0918015039a00ac0588493068611f42d28213091900ae0e6802b073e11f420580f6802b1da4087845301e20bbc14284ff043e0bac339816701ae042c50483730e8216942d18423002a0d6c3b0416785de090a078c0f10246078411182eb01de03ec0ee80e70062035c10581d1074e0464016876907961d02078c123040e0bbc0f0817f04460b641a182eb01de03ec075808703ba039c01882dd05ae0b0417d8167032603c20b3c2ef0246081c0ee803103c2021c17580fb058205fc078812303c20774175816708f604bc17c8833020a292a0b3c3c50d360f040fa86c90392069c0b340f188a60bbc1a18123091a106c20480f10e8200ae01588008583100c048847c84470c4417782af1286077c0f0817f05de0474229822305de11740ee82c1063602f422a83ce86371d543e242c18246081c17781e102fe00b40ee82bb080603c43a080d10f69088e177812303c205fc1038343023a114c11182bb080603c456b885c844712345bb8222852f1fac42b891f10b90a1618d851083db0bbc0f6424981ce090e18882de84271a2457a420d805a1d020f6c9090b61077e177890902fe045209ec0b1052e048c484817f05de05bc08a802d0366024c1088243027a0d020b7c12305de082402b80b105bd048e1c582ef03be074415782eb0ce607b41de8123000a117442d83030aee0cfa091c1ed05d619cc1c5824904260a14177820d022a02f408e845303be0744091816f055e21f42bb85ef067e0c0c1a182e3041e193419e82c10aa90ef60f682eb0ce60e2c12482ef050a084c106811503be07440b78123055e0e0c2bd83bd10fa0cfc181834305c60cf4107804e877b084c14282ef041a045405e811d07732f2c22741ed849205bc0f6887e8717084c17781230532121a1a0c06f06770f7c1dc424985de084c14282490576083409182eb055e05bc0ef8115023a114c188833a867f17bc2538a3c867707441a182e30532083c027833b067e215c259888c867f1f8424b433b90b61f84445404f8c9a1964027420d83be084c09182ef00ae08342ce42bb80ba106c08e42498246084c0b782ef04920c441a182990eaa224a142c1df03c2048c14241df82460bbc0ef84ff06761442142c0eb05b225f40434249842605bc09182eb05de0a140ef834303a2077405882d904921a02142c21302de0bac17784ff067603ac48782df03a2083408a82498aee0d0426082ba84270a14124416f82460abc451831d12f9048e1578123067e07840bf838b023205bc109844d10fd0e2e17780ef0b6a0e2a109c16f02460cfc0f08119017a084c1de885d1796064a1dec123067e078408c82af02fe05bc10983e5020e0bbc07584ff010e039c17581dd02aa0ef4226c48f03250ef621c80fb077a1d6a1f2c2ef12860f9408e421382de0bac3398123067e07840bf81d1055e0bbc1c1857b08be0f2c06b8943023a008c02b8213016213ac5e0807911190f2e22f83730af619cc567416f85d619cc091833f03c204640e882ef02de113406b80eb020e13fc110856d07960dcc22f8ace8797048c19f81e10232113408382ef01d613fc110856d02fe021c175816f03ba074407380d70ce602f422c8acf12aa0b1c4d784bd092a11dc203874101a60f2a226c16f0d5e0bac091833f03c204640bf81dd03a20abc177811d0046017402b8213041a02c4275844d0e8203445e087b5092e1c44201444d867e07840bf82ef0246047402b80b102de1abc17582af095105be357816f02460cfc0f0811902fe077415782eb05de0db408e8b5f01ce03bc04380fb10a61da424883bd805e0e8c246840686db0bbc02e80570716214a0b7c123067e078408c80bd02fe0abc177838302de04740118057042602c41c584eb0cb219341b68b5b10f105be091833f03c2046405e81dd01de0f3c3dd8469077904660bf82ef011a05bc08c433f855e0bbc19f877f042e014402b80b109d60b7c32c80e701d6021c226803b0ed1113615782ef067e085c02e805100ae228c05884eb0cb20b7c07380eb010e1134256803b0e8112b617582ef0953117c03081b301e1113601d875a8797113421d404f809e2f021a0c3f309510cf643e83cb10fd048e15782ef06820cf422e8123083612ec0aa85a305f612b443e84b786b621e2256c7110f860d6c3df44a98e221f121e5ca5f10f1048e15782ef067a11741a082eb0ce6114c23e8193080603c442d885d10a615dc34986a9079612bc21d895905fe048a078c2ef08ba0bac33984a912b227e425780f110fa174c5d540f185d619cc1778373096628243e180d712120b8c48788af0cb603c400a44a9947e21fc449884b08ae0dcc04a8b0f02ea28243a48368892f216c42b8a5f10b9124e201841b01ed123e05e8bca83bf0bbc10b824900ae16720d2c18f0302021a007c1e5064e003a034c84701fe01a2035c46509460fb2034c7f900d601a447c889309022d84169887c80d71fe442381a500d6114c1f682fd095e1f0a0d2c1df10221fe400187a501de0692035c1df10221fe447c889300061e94198806b034b21f4240806880d70904177849714961a7415783270d1216ec50e8533034a0bf4035448b85a6) (ReplayFast.packedGroup 6 0xbbc11640d1802e1eea031c0930d12001440f82ef055e0c9c0f388a3080a1cfc07d876900c61eec00b80b9973602945cf40638126079c34482ef064e1cfc3b483cf055e228c438808d176e166408f8367061a20dc23e8063174603fc3f8406380c61a741578689041e14dc29d88010cd60bf420480b90271024e002881f000221fa00bc2ef0bea1abc00a800700560bbc4528093002e0902049c08d106e1a2433982ef054e190c323882d11460c9c186873f03a21da42aa869d064e1a2417785ed0d9216bc0498171074207f42f8806881270ce413389d7031e07dc1fd811f00522002046c05100ae02343b44025800a0bbc08f8163031e0ce4043806f1729005e0f982c501ae009400c82ef002e012c3b440258ce60dcc22f81730882192420e82bf019603c200cc673058a07cc425802501a221fc1b9845f0c72024c3ad801901ae1104078864901960afa00cc1dd032a117c31c837310960bbc07e82c503e6243c48d830300320cdc19a81a902ca099c10b803d071e00843a880f08127117c31c83730ce6212c17782c503e6005c02880d501e2035c08a80bd057e191c155809281e319cc56785750882094407840d588be18e41b9867310960b140f9816306720cdc181824b01aa035c567844101e310543248b3e81ab19cc11582ef0dde2d840c040d185de03bc347891b019a2d843ad82bf089e0a9c1e38022804b0bbc3e2802510fe03bc347891b0eb60fcc12f40258f8a19cc16281f306e606140128673109602f41f982bf0586065432382ad0376024e1f5821900cb094420a402588be024c177802500ca01443ad8bb1121e08ec055c325010d024e17782c502c616640c48339066e091c11d827301ae2c0c221406585de2ec408a402585de2ec43d34015800e0bbc0f982b301ce01944518093004a0052054c2190fc2146c36d401585660052012c84b015202f406887c508d20092049c2b300ca228c00380ab01a21f14234809281570acc03280e705de005611d8015010e02ec192865b05c5019607380070ce60bbc02b806502b219cc3fd822b022a047406884530f8a024e055832280cb015c07380a905de07cc11a81e7109608ac08a811d017a034422987c5004b0f8c15f839316b60aac36d4015825a08ec0434007804a0bbc00a885d000e1d04025c2b103ba0c32003c00701621faa003c00710b6012c00a885d01260bbc0378064816320ac07f406f84fe0442032c007002a21740fc85a901ae03ac4298aa7010e09ac25e806f00ca159c525406f849a292a025c1a900de1d040e681c9009501be0d4806e8127014402b8741011b0ac4451406f838a070c025c8570a621faa00ac00510321d14003c005103203f400385a1002a012c3a0806f00c30ac4213829b1145012e00a80051032184c0f9800711da168407e806f05de014402587eb051e085c339802b00c216a442981d10a2615542f6868903f2035c16c8955097a1b2432b8691118e07f2030c45308b2214c261846505a5012e0158b70802b001c2d081a90416012c42e8015054e0af2025c005024a206200ac2ef0d120b8437182bc800f001440c82ef002a001c05e804b00c2164c075800110ba09744954061844224d4106404b85de001440c8015000e041c025401580ae0a6c11089350e8207340e4885703de1faa003c00510320bbc07e800700c203ac0c0811500a20052030c00510320bbc07e8593010e078410f8ba5002b00540464007800a206417780fd000e01842c9808703c22e94046c7410562228c037c0df10b90186002881905de03ac025404f80a22e82025c24100022172003c00510320bbc003874108fe099c2c98287136203ac45787b480570014177856d0aee15ec2b8885b1032215c003801500561d040e6847f04ce0a6c2c9828701d622bc3da804b131e0452025c04f005e00042a58b6110ba10cc31483910af22e02015c57b004b0bbc00288190002056442e401580ae014400387410566228c42e800500022062003c2ef03ba03d42c980eb064a0b7a002c2eb0246001402e8007038a0e7417782eb000a01740b780d701de048c10a80570162001c0d081c3038a08241428087174e067c13285ed035200541b68a6b10f1005622c857506e60a5a003c123000a05bc07780e701ae009402e82eb0ce61da43a0837308be2822002c12305d60bbc0788285000e0014077868f0efe269c07281df03da0b7c48d866908a200b4227831d07821222003c123002a07b4073804b08ca001c01580bd005a28dc3b4402b800e012c00a81ed01ce0bbc091811f030e00ac0e687690e221d8a015c01505de047c0c3804b03da035c07882eb024606a4015839b090a0182015c01505de047c0b1812303da039c00380310096119417580fb01e20a1427f821f01ee0e8c1fa84a309dd001e025801505d603ec07882ef050a13fc10f8123000e067c0d081c500de16940158119011a0c645d3826502520eec1b78413074500ae0918015005501be07882ef050a13fc10f8123038a0bac07b8485009600540f680d70352123c08f818700c3018443f8b770f750186037806102f501be163885c80970bbc09180150322047c015c1ed01ce0bec06a401581e20bbc0158249002900ae08780f105de0a1427f821f02460bac00381a1038607140d1802b0736121423e8493012604f40d980b105b6)))) (q (q (ReplayFast.packedGroup 6 0x10e400e87f5005a03ec17782af02b2228c120874f01ae02e400c4033806207443e3801d0fea00b400782ef0b4616843f580190ff2117c06b824109661fea018c7c7003a1fd4016800f05de0abc18687fb0062168c2d087eb0ff2117c1a44031803a1fd43e382ef006219643268979006600d407580e7010e1d3c0e2803a806b08ec05582de80671f1c17782af061a1fec3f288c111ea1fe2018c2ef0236010402b8b79125a00be0e6874e805b0bbc14e82cf03ca046c02084d916f100763e382ef055e1f9400e87eb00ba00b40f282b7080a0b4410f402d8a5603f43f2802d01be1fea016c7c7001e144c2b882ef055e010c186824103a2035c55384bd0336155200ec0430f8e003c22f858505de0abc16287e7003a191c32482ab055a0d74370802f053a079401682370082056c18681a901ae015c2a487fb130210fc3fc84c5076100be3f0806507d5007602187c7001e117c16287e7057e0af400e81a9035e00b428987e106e60fac0908064805b1f1c17782af0fca0a740f2840500820c0c02b88ab042d00a615b80f8804b1164234878d0fe206743f540158b4a0052011c087006a063c039811d06e22ec200cc00f0796001a00bc1751669005602e841b07d1003e177800f01de1a3c48d802500520c0c0118479002a03940f289a70efe0d3c1538051057e02f43034015801e008c00c802905660bbc4d38017017a0794077868f005e114425e8479060600944348014803300a400780ef0d1e00bc228815f005a0bbc48d8019078209042444019801e03bc016802505de0064457803102e2000412087c48033003c3478051004611e4014802505de03f40f0832d04ae098c3bf821f042e199c2b681cd03b6037c00c8006806300944188028805f003c011866908420bbc077877f03ca11e401280070056000412080188047008c014816306060cdc01240238052003c07782ef023a008c02e8057044e1dfc0f081e50062021a016c029001e1a3c07782ef089e00b4113877f03c2079401784a1010e0aec018c15f01ca2872017c057031e0472016c00f089e00a434780ef05de008c461818f05aa1282014c1f1001d009600782ef0d1e03bc48d8005004a00cc3b880d30f5e00b440c802f089e00c401481f080630014018402986060014007802505de1a3c077891b00661dc406987af005e113c252811308a600b440c802900a202f402180e5006e114425e89c10d7213a441483f507ee15e4413829b014d00de002844f004a02f43d784a508a62f52017c005001e0bbc34780ef123600cc3b8802d1032009406987af00a202f408e802f118605440f081e5010e03940c789a108c612945ea402f81de0bbc22e85390cd203944d0402d804a00bc016805101de0014177841108f200dc4118b9b0b460ae42c080a107561bbc31583d70826060201bc2ef00a21044012802f0a2e11e4016804301de144c01b845d05be19a40e889a106e204da01bc05105de230c2c0815103a2078411080870ada028c11483a28067003c00280430d1e03bc17782b3134e108408181d103ca00cc02e841108f20ffc250858101d21af405183710306168c11083ab0a7e08e2019c00f004a0bbc4d381e5084202f407283b913410096177868f01de246c00280250ee20acc4d381030136079423c80e5002d00c62848436804b0abc07782ef00a20454021868f09420904115401785de026c22780ef084202ec5da815704820e02007c09305de012c04982ef0bee003c0f2801706aa018c4798878802f024c17781590fe2003c04982ef011a00c41a68017042e268c13585790a21005e03188790fe2024c046801710fa07942b78513001e0d542e5852e802f024c002881f05de0a3c01b815505fa0342007c0930d120bbc027800f10fa0bd42d280250fe2018400b820b0392046c3b440178126018404986af000a207c1778015002e02343b487bb00de0f3c033803301a901860e18060804b018c43c804f001e21f417a85a510a606f4535400f80c621e401287f10b9e04d404982ef001d0096049868905de00940f2811b0112199c15882450ed2268c2bc808701d614e2044c09305de1a2408d808d1146056c4d1825b0ed100960448063000a207c309804f01ee017440b809305de106c1d1840711460a9c15f82bd017a06a40a780248113018c25b404f81261abc002881f05de022402788a300f6015c048809f04b62e8c078409f8122024c45187f100ae01ec429806310f20bbc04f887d0b2608840d4806310f229ac429409f8b9e15ca048c0931146015c03d806310f20bbc0f28101043e027c43e404f85de0acc1588769009e2e8c04887f0809f0acc158876901120df40498689000a207c1778579029202443f8804f04fe0354068409180c621e415388ce8113018c43c809300ba024443e808911460acc1588769014a03ec1d3835b083502964518667000a0bbc0f2843d07a215740e482a28113024443e805d00c621e4002881f05de02240f2821f013f0a345b787f08113022402e8383106e03ec289856f074e0e942b0845308360fd4052809f044207440d485550aae17c41ba87330e6e0a840b08225097e13b2048c09305de03d44518277012203ec0f240f580ba024c1778667054e0acc15882690ed203ec1d3809108360af45b081a90f76088410e825501a903c600a876881ab) (q (ReplayFast.packedGroup 6 0xe4c1bc8083008a0bbc3d480b90f8607f450b804f0d86015c05640b98afa126c339837909560e4c04184a300062a5c2e28a9904f200cc0fd830b0b99011605587af0ce60e4c15780010f8a0c9c344869d00061e243d885f70482117406b87bb154e282420b843b097a192c20d86c90556011413081fb0b5607d2059c6a3093612ac339839305520de445b8083119502b617282e681571ec4037407783320eb436d4057859a01dc23a841b089e12f43da87bb0002115c02b87c4815301a43ef40a38026028a053c40b065102963fe80030f1d028e008800900061e5200cc295003100fe11a803e814309ac00c409f8aa2006204dc235020902661408018812728ac00c40918bbe0062047c5e700310236147801881130a4400c408585fe006203ec2fd003101ce234862680d301f43d28069104e00144088073054901f60398a2d0f8501ce17d806680df0bc407f801880cf01a4413406580da00e2031c41905261c2c0b640618802167c31b401d954e007453d405988d226f202bc68906a501562f183d280a30d7c50686a48063179400c401f947e1aa43568a0f137a1a541e6801f006100f6200803c809f058c0d283370c0a2a82025c013001200441a7404980061e72023c1cb0031011620081fd08e1010650388e0807b0694029403985f2006201bc3990d8500d60b4817702a500ce129846680470c5409385a6803705f40c5401980321f8c27a87ab13fa00643f187e700360c243fd401b808200cc34e802300361fd422c87f1043607f43fc85cb0afe1a9c31f86ad085214ba019c303006d00be34e81fd0915006e19880470082006c00c87e30fce00d401184590fd6114c3f8802f00661fe447c87fb007a298c01c868705a61a740c48477080e0ca43648609010e03b445d403d804611643f88041006623e43fd82d30ff200bc22980350fd600643f187e704b211dc0c480388067008c22c87f108a600d43f58041003600643f1859f080200cc53183630bc60eac2a58055007a01740d487c70afa25dc1004033804611643f88041006500be01184590fe2010400d80450506298c0178033806600043fd403383fa1372017c02308b21fc402281c7006a1fac02084530ff2006c1418a630d3e23e43fd804b092a013c02483670e9e00643f1867700661f1c02e802f01f21aa41d485290aee18fc239404f806a1fac00c87e30fce168c06287c68097103c203837e809300643f183ab00aa00f402e87c704f207541e44045804611643f88453006a1fac020801b00321f8c3f387ab09720f6400087fb008a0b4c1ea83dd0b3e07f456d85eb00a6043447e4045810a1fe200dc01b00831194011401b8046006c3fc84530d420cc401a8047000211643f587fb0fe207f4172844a8037120c02080190fc61f9c04283090f561fec22d82e50256107c00d8022808300643f18af3165e036c587823f156100ee00180de805f07140174039810a1eaa01bc0190fc61f9c02f403588d2008a019c7e7003203143f14031853e0d82011c0230192030c06780190fc60aa433b87e700661f1c01882bd03521aa41f68a0f0d5a28fc31f8695012a0d542e085cb075e04fc3fa81970e5e1c1c2a5836101c208641674031806a008c01980cd0f5603243c680c3019e1fe400c87e305520af425184950fce0bec3f2803101660c240c686db0ff61fac0cb869d12260c0c10d85c901521fc201ac49b094612ac0118425019a1eac06180cf019200643f182a90cee1f9c15e8b0f075e04fc0f48175032e0664383875d0e92244c42080e10c96052c34986a30996076417d87e506d62cbc19c82f3039e187c311854f0bf500ce0118033084a12ac24d80190fc623ac01180c3019e0aa43f38035121a009201ac0190fc60aa433b87e70c96020c15e81ab013202b2019c0190fc6008c06782a90fce0fb435482bd0d2a06ac04a81fa804b1a5434b813e804700641df4021882e106c03e805900462abc08f401980420064229846d08ca0092010c01905f629343d5401b88b21fc200cc0190ff2006c01080318fca128c00081fd0ff5008600d849500721e3400c87f90fca010c3f384af094600043d587fb0d1206343f583270b5e0d4c2f680d907d61a7413e401b8fca006400d87eb00721e343fc87e700020fb43fd845308ca11640fe87f101de0b4c5ae844880371f9c23483ec803300643f282710b1a006c10281b7152e080c12785cd058a2a5c54c81470fce00041bc86df0e4e0c3a00dc7e511ea00643f28a99011e2a5c0a382710b1a0b143f3807f049e094c0ff801b0356008405f8a9b008a1b7c13d40218fca0064138858d152e2a640478147058a01fc12781ff0356006c3f3802100921bc41bc86de804300643f282710b1a2a5c54c808f028e0b1403f824f03fe094c31087e7006200842c7838900661c4c0bc80cd12a100ce3f3837915d5008654c808f152e051c2c6807f0042093c12981ff0c3a18840d583cd070e0d84396873113ca1bd405f8048806300643f282c50fce06e42c3803104e21d2c2c1839715320af454b8021028e023c416824f060201fa018c0190b0e06e43f38397058610b421783ec803b074452e81e48033011c15787c705de00743fa803103ba00cc00c80350ff60564451874f053611fa01ac0010fc900663f287f9003223d43fd40198f8e00c40ee81d1001e) (ReplayFast.packedGroup 6 0x2b202bc0a301a2032402b8087020900f60598063095e005c066809b104e0a2c02c8819018610042d280210c6a024404780e314ce01ac516803d0f21026e25a80ac809f037c04f4035835e06fc5b981fa802f02b402780170f9a026c1ca81af037e127c5b983af006a0ff204dc4b101e5020606f89d30219013e00b804f0159014e06580c9019e037404d82f6808b020408c402f8836111a00bc017005e00663e580030f15005e0568017008a2dc200bc013010602b401780f50836002403387e902210026061840100a611bc07c806b002e151400480e1003104463e6826d035e06fc35686a709561a540fd40f5805e1f3405687d10b0a0d642348051086203d42e3813f0f9a2d3c1c2804c81eb11a41ac858502222daa017c0ad03720af4161802f09c5033e06480ce810f098c07a808681d71514238409785da025c0758932824309bc19c8a770266280a08cc0f9007902b64ff80ac814f032c15780dd02320b8406b81d1014d047e14c82f501df03dc07740ad815a018a08ec06b022903be06f863517a2102c077411981960374171409b81360b82081c0e50196040a077c0d901be03bc0898118823704ec02b837c8233037c06d810281ab039407b834280f7194c21080b706a1008e03d80228117000c04540d381aa034c37940578146034402b40cf8196033a078c46d08d21e5a077c0f101de021a025c0c30226021406c804a822b032c07281048227036432f80d501a6012e025813a822306b4297410f81be16da086c22f0819004e40a8012819f037408140a185860af406782ab075d016e04380a100b5042e2c98364820f04c409740178506005a02bc6bf00ad0416361805682071b0402b41018cae015a07cc3b700ad03de0c9805681eb0cac02b40f18642015a077c31f00ad03b6197805681d30f0c02b40e5863a015a071c60500ad03862ff805681bf049c02b40dd864e015a06dc6cd00ad036618a805681ab1a6c02b40d38d32015a068c68700ad032e344805680f319fc03c40c180060342053c67f014d01462558050808b161c022403d883600f204ec231028500ae015844480170034005401b8036005a035c2e500ad00d606580c1075d007e23284a315721aa45968be7141e251c34a83cd013a05d415e852d003e11942518ab900d6162c3c283f70666133401a409d894611945968be7141e0d1419b833502d2027403540d184de0ad2064c69d00ad030e0fe8056817f05cc41b40a385a6015a009c0ff012500460f581448013004c004801101462a041a780148177012440f40b98f2603fa05ac7cd00d902ce40a80fe815b20fc07f40ab85961f2a053c373159d025e1448402808b15fc2b880a9012e0a7448f804500ad025e4b487c8810b0ed402b40838312005a03ec085002d01ee1b38516804711e4189802280ef2f9c2e5806a80e30bec00b406f81fe018a02bc05700cb27fc031c07d002d015e42580fe809f06e41f140318ba609d451f8095161e0cd419c8be703a607a40a387150eba05e403885fb0c3d008e15b805d005212642c440178046184c3d880170f8a23e4037401780621e2456e80310f121a7400187af062e005c18a802303261b0c10d84bd0f761a0c3d682eb0f520f8404940318d5e00c43d7804f0f5200143d682a90f620192027c0230f6200de1bc8a3f012a2c3c0eb813e806303f401187b106f228fc04a8b0f027e05b40188a970b1a09e454c8aeb009e07fc12782248063008c3d88379147e2c3c04a813f04661efc0f4875d0e321c1c07f80fd0086005c3d4802d0f5a0aa445b89bf165e038c06780770bf6065c489884101c20c1c031845906d60bcc3258339012e187c31086a30b16007a011c0170f621f0c01187a905ea02ac3d7800100d603fc3e281fd011a00c409380a70c6900c60fe81270b9210d432b869b05ce0edc04782cd0031008e3e18017006e161c2c887bf0f6a015c018803900461ebc3488001118e1f1420081fd0a4d015e0d8805680df01bc3d740378f86005c01b8109001a015c0d481b10062150c32780238f8600c400b800d0f6200e43d7800100d61f140fe802280af0af400b82a90f5a0a7432187b1118e03fc01c87af00021f14022c1fd06a500de0f987bf0ad20af41618b4f005f10bc4a34021811a0f6a00bc0ab0f5e000c3c486730f6200bc0008be70f8a0de435686a70956190c01282bf057a10ac57587a9006e1eb4157868905de2edc00788a3034a005c03d8020806f02ac3d7802f0d4e190c15e87b101fe0de435684ab004a013438c8aeb057e033c0e081970f521efc3838a3f0ce62f9c00187891082038406e8439002e03ec20d805d0b4600541d487c307ea15dc1b58622802f02ac3d7800108b200bc33987b10f6a10ec22b8a090d5a1a9c51f814d09561a5400b402f81561ebc0018789008a11643dd80010f8a1a1c229846505a616ec23487b50b821ec4017869d0f7e00dc0fe87c30aee174c2e885c506f228fc0f4813f0e36013c3d48047001e0ae43d6876305520654071404f84f22bac05a402f80061e2429585cb00761f0c01787c4808b02ac3d780030f1219cc3d8804507da27b41bc86a90b9617442e280cf0c8618fc34b82bd003e00941d78aeb0e0e065c3d4821901c2003c3d6404581661eb405587af00021f1419386890d3a1a8c24d84ab0946125400187890f62))) (q (ReplayFast.packedGroup 5 0x30c02781128043017c0338023006209d42e980b10b1626dc0b580211129017e06c803b01be030c08d405d961e162c02f8175060e1d641b582f30bf6031a02cc07100c100fe03880630002008e3fe8815003b0aa4036401b80aa0164038803f00c2106c02e802300c6007403380430166006c018c7ff01fd006e00d82a90062116441b80fe806303f415f80bd022e00c406b80be80c302941548063142202e2004c0d90076028c1bd800902b9016603880010166018a02ac055003e015e3fe82a9102a01b4032403f81b203a401f405596c201c201fc1e3007d014e43680a910da01d2004c07b0011008e0118008808f011c004405180c20022016c02d0011013e02a8008809b0274004400b80160022024c0b7001101061678008807f157c004403d8aca002201dc109001100e61188008806b0fc4004400d801a0022012c2c90013002401d8093015a247c004c00900720092004c03d001200d4056403d815a06d40568b6f0192009405480db015a00f406f81bd0206228201ec1ef015900d62eb8356804b009400480ad102a01da012c01f0013009400480ad007a01a401c85d7006900f600480ad0afe2dc401c4035826a047a012c00901ee02b401a85d7004a01643e480e5037a09b4054803d0202257406f403d81f20a244c0856d0ae203ba012c025006b00e4004402788c203e43318114804b06d4056401781ee064417680e50686032c04b803f01920abc4998053023a039c0834009807a000c00480b9002e0022010c307008100760618086802f02b400b8b6f00d2030c2eb81bd026a235c06f80b1080201aa004c03d002e02b400480a30042009c034808d01860094229801d01e1009e04d80ac804302b400b803d00120084061809b00d1008622780a3013601a402b818f07cd007620080eb07b5002600480c300d212d40314009801201240108459003a0096001879307da126c255837907262dcc05081af075d007633a80cb0afe032406e82af019e04142f684bd00390086024845900061e4c3c78051006a26fa004c027001212bc03988d900d2274c0108007009d00260f9809b00d200241be80250ae222740874025801e026c0348459004a17040278079000d0026041841b0011009e02684af00e6236403480270ae202042408852804f2364013404d8106026c034804d0ae2161402785450122023c01780d3010a1bca026c09b004f01a41bc8b73147e00942e085d50042013c026845900f2200c4158026809b202441b8027804e26fa012c3790d76260435686a7009a12ac012409b8b9615fc35d8379130225ec04a804d0049021e20080df00d70114085405992d2) (q (ReplayFast.packedGroup 4 0x27fc00480030172018a004c9ff001900164ff8011003600240168005002e002c0338013001600b400c805300c6030400ec7cd01fd0066021802d0706013400c83e100c500663e687d708b22c3c51f809503a604fc3a6870106ee0fe41b48a08802f007c055401180420016004801b00e20044002801916c2005a00cc2ed019a2f2c07b819101aa0224013809880232b5c038400993fe0024078823d00dd0026011801d0036009400580670012006400980030f2600da004c0390022010c14e803b03ca00f400483710176289c504823d01fe035c023802905d203b402d40298caa012449b40258046006c00f80ab0f22079401a834a80230a7401d80e90021008e4ff8070803b2b5c045800d80e2004a004c0290011002e01d80df001a030c0118401004a002c025401b93fe015400d803f0062018c00980030172020c0208013000602e4017806707c20072017c0df018600bc2a2810c80830104033805300b2013c0098003152e031454c8b2f060e0d1c1a2882b0616073c1c640598f961f343e487d1165e025451f805c809f1ffc01b401d8f9a00743e44041801a008a01fc0210063006c03e80310552234405a40218002004a00dc0550082006c01f807100b203f401080628047008c02f402180421a440118ae100cd008e327803b01be) (ReplayFast.packedGroup 3 0x90002000c02188f500ca09d444a8339028e001c06684f5015e0afc03f86470009001e00480010006019444a82750672007c0a382750ba6001a002c0330009001e00583050009000e2bb80048003008c0338009003e003403280010022000c002800f05de004c22c802b014e001a006c065002a007c006801180220072006c0230002019c00680138006030c02280130b261514028400d800a07cc000867301fe0d1c1a283b310561ffc2bd8469093a05ac006846b0bf1005601180568027000c00280c30802106c00a8471014603ea008c005036215f409080c0801b002c1c783ef0376249a005c0fd0007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h58 h60 h62 h64 h90 h93 h94 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4037,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z994 u28 28) u148 148),Z2048,Z2837⟩,⟨⟨(R u71 Z330 71),Z4147,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,(R (R Z2275 u106 106) u124 124),(R u57 Z3014 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R u94 (R Z1552 u90 90) 94) u126 126),Z2478,Z3388⟩,⟨Z791,Z1817,Z2659,Z3928⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z368 71),Z1231,(R u42 Z2340 42),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R (R Z625 u5 5) u29 29),Z1589,(R u121 Z2519 121),Z3525⟩,⟨(R u65 Z845 65),Z1865,Z2686,Z3954⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,(R (R Z1102 u30 30) u150 150),(R Z2194 u171 171),(R u57 Z2924 57)⟩,⟨(R u26 Z446 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2388,Z3259⟩,⟨(R u94 Z698 94),(R u94 Z1647 94),Z2588,Z3668⟩,⟨Z887,(R u101 Z1898 101),Z2753,Z3975⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4117,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),(R u60 Z2233 60),(R u121 Z2940 121)⟩,⟨(R Z515 u3 3),Z1389,Z2434,Z3321⟩,⟨Z754,Z1735,Z2641,Z3854⟩,⟨Z948,Z1957,Z2786,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z2054,Z2847⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,Z1217,(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨Z575,Z1560,Z2484,Z3427⟩,⟨Z797,Z1836,Z2663,Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1056,(R u42 Z2128 42),Z2900⟩,⟨Z387,(R u57 (R u26 Z1239 26) 57),(R u62 Z2345 62),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z632,(R u93 Z1594 93),(R u121 Z2532 121),Z3610⟩,⟨Z864,Z1869,(R Z2697 u124 124),Z3960⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4096,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1135 7),Z2218,(R u57 Z2928 57)⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R Z1362 u28 28) u155 155),Z2404,Z3263⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),Z2592,Z3752⟩,⟨Z902,(R u37 Z1908 37),(R u62 Z2762 62),Z3982⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,Z1184,(R u60 (R u42 Z2237 42) 60),(R u121 Z2944 121)⟩,⟨Z523,Z1393,(R (R Z2456 u64 64) u176 176),Z3325⟩,⟨Z768,Z1757,Z2645,Z3898⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),Z2798,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1005,Z2060,Z2856⟩,⟨⟨(R u7 Z340 7),Z4161,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,(R u101 Z2320 101),Z3105⟩,⟨Z581,(R u93 Z1580 93),Z2488,Z3470⟩,⟨Z803,(R Z1843 u164 164),(R u60 Z2667 60),Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1067 93),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2908⟩,⟨(R u65 Z415 65),(R u121 Z1276 121),(R u62 Z2349 62),Z3227⟩,⟨Z652,Z1606,(R (R Z2563 u58 58) u178 178),Z3641⟩,⟨(R u26 Z875 26),(R u37 Z1880 37),(R u37 Z2710 37),Z3966⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,(R u7 Z1148 7),Z2222,(R u121 Z2932 121)⟩,⟨Z467,(R (R Z1366 u28 28) u155 155),Z2412,Z3310⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1703 65) 101),Z2601,Z3757⟩,⟨Z917,(R u37 Z1914 37),(R u62 Z2767 62),Z3987⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4125,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1195,(R u60 Z2242 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z531,Z1437,Z2462,Z3352⟩,⟨Z774,Z1765,(R u60 Z2649 60),Z3910⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),Z2813,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u57 (R u42 Z2070 42) 57),Z2863⟩,⟨(R u7 Z344 7),Z1226,(R u62 Z2332 62),(R u121 Z3142 121)⟩,⟨Z595,Z1584,(R u57 Z2499 57),Z3491⟩,⟨(R u1 Z821 1),Z1848,Z2679,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1089,Z2170,(R u57 Z2919 57)⟩,⟨(R u65 Z431 65),(R u26 Z1296 26),(R (R Z2380 u106 106) u126 126),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u94 Z684 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2577,Z3661⟩,⟨(R u26 Z879 26),(R u101 Z1891 101),(R u101 Z2736 101),Z3970⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,(R u71 Z1165 71),(R u60 (R u42 Z2226 42) 60),(R u121 Z2936 121)⟩,⟨Z503,Z1384,Z2420,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u71 Z746 71),(R u42 Z1726 42),(R Z2619 u179 179),Z3820⟩,⟨(R Z943 u3 3),(R u101 Z1936 101),(R u62 Z2773 62),Z3992⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4141,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1200,Z2258,(R u57 Z3010 57)⟩,⟨Z543,(R u94 (R u93 Z1528 93) 94),Z2469,Z3382⟩,⟨Z780,(R Z1791 u3 3),Z2653,Z3919⟩,⟨Z976,Z2029,Z2830,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4038,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z995 u28 28) u148 148),Z2049,Z2839⟩,⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1212,Z2276,(R u57 Z3015 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1553,Z2479,Z3390⟩,⟨Z794,Z1818,Z2660,Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1049 u5 5) u29 29),(R Z2112 u106 106),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z369 71),Z1232,(R u62 (R u42 Z2341 42) 62),(R u62 Z3166 62)⟩,⟨Z626,(R u93 Z1590 93),(R u121 Z2523 121),Z3545⟩,⟨(R u65 Z847 65),Z1866,Z2689,Z3955⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,(R u94 Z1119 94),(R Z2195 u171 171),(R u57 Z2925 57)⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2389,Z3260⟩,⟨Z700,Z1657,Z2589,Z3670⟩,⟨Z891,(R u101 Z1899 101),Z2754,Z3976⟩⟩,⟨⟨⟨Z284,Z4118,Z284,Z284⟩,(R u71 Z1175 71),(R u42 Z2234 42),(R u121 Z2941 121)⟩,⟨(R Z519 u3 3),Z1390,Z2435,Z3322⟩,⟨Z758,Z1750,Z2642,Z3866⟩,⟨Z950,Z1958,Z2791,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,Z2055,Z2850⟩,⟨⟨(R u7 Z336 7),Z4154,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1219,(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨Z576,Z1562,Z2485,Z3430⟩,⟨Z799,(R Z1839 u164 164),(R u60 Z2664 60),Z3940⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1058 93),(R u42 Z2130 42),Z2901⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1244 26) 57),(R u62 (R u42 Z2346 42) 62),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u93 Z635 93),(R u93 Z1595 93),Z2541,Z3613⟩,⟨(R u26 Z866 26),Z1870,Z2700,Z3961⟩⟩,⟨⟨⟨Z178,Z4101,Z178,Z178⟩,(R u7 Z1137 7),Z2219,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u26 Z457 26),(R (R Z1363 u28 28) u155 155),Z2406,Z3298⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),Z2593,Z3753⟩,⟨Z903,(R u37 Z1910 37),(R u62 Z2764 62),Z3984⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4122,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1187,(R u42 Z2238 42),(R u121 Z2945 121)⟩,⟨Z525,Z1425,(R (R Z2458 u64 64) u176 176),Z3327⟩,⟨Z770,(R Z1759 u106 106),Z2646,Z3900⟩,⟨Z961,(R u37 (R u7 Z1974 7) 37),(R Z2804 u126 126),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4049,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1006,Z2061,Z2859⟩,⟨⟨(R u7 Z341 7),Z4164,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1223,Z2325,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z585,(R u93 Z1581 93),(R u57 Z2490 57),Z3471⟩,⟨Z804,(R Z1844 u164 164),Z2674,Z3946⟩⟩,⟨⟨⟨Z87,Z4083,Z87,Z87⟩,(R Z1072 u69 69),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2909⟩,⟨(R u65 Z418 65),(R u121 Z1277 121),Z2359,Z3231⟩,⟨Z665,Z1614,(R (R Z2565 u58 58) u178 178),Z3644⟩,⟨Z876,(R u37 Z1883 37),(R u37 Z2712 37),Z3967⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,(R u7 Z1149 7),Z2223,(R u121 Z2933 121)⟩,⟨Z477,Z1369,Z2414,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1704 65) 101),(R Z2615 u179 179),Z3773⟩,⟨Z924,(R u101 Z1932 101),(R u62 Z2768 62),Z3988⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4130,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1196,(R u60 Z2243 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z535,(R (R Z1442 u90 90) u124 124),Z2463,Z3353⟩,⟨Z775,Z1773,Z2650,Z3913⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),Z2817,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u57 (R u42 Z2074 42) 57),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z365 71),Z1227,(R u62 (R u42 Z2335 42) 62),(R u121 Z3143 121)⟩,⟨Z596,Z1585,(R u57 Z2503 57),Z3495⟩,⟨(R Z833 u145 145),Z1851,Z2680,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1097 u30 30) u150 150),Z2188,(R u57 Z2920 57)⟩,⟨Z436,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R (R Z2381 u106 106) u126 126),Z3245⟩,⟨(R u94 Z688 94),(R u94 Z1634 94),Z2581,Z3663⟩,⟨(R u26 Z881 26),(R u101 Z1892 101),(R u101 Z2740 101),Z3972⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,(R u71 Z1167 71),(R u42 Z2227 42),(R u121 Z2937 121)⟩,⟨Z509,Z1386,Z2427,Z3317⟩,⟨(R u71 Z748 71),(R u42 Z1727 42),(R Z2620 u179 179),Z3823⟩,⟨Z944,(R u101 Z1937 101),Z2776,Z3993⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,Z2267,(R u57 Z3011 57)⟩,⟨Z545,(R u94 (R u93 Z1529 93) 94),Z2472,Z3384⟩,⟨Z785,Z1799,(R u60 Z2655 60),Z3920⟩,⟨Z982,Z2030,Z2832,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z996 u28 28) u148 148),Z2050,Z2841⟩,⟨⟨(R u71 Z332 71),Z4149,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1213,(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1558,Z2482,Z3424⟩,⟨Z795,Z1819,(R u60 Z2661 60),Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u42 Z2124 42),Z2888⟩,⟨(R u71 Z370 71),Z1233,(R u42 Z2342 42),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z628 93),(R u93 Z1591 93),(R u121 Z2525 121),Z3548⟩,⟨(R u65 Z849 65),Z1867,Z2692,Z3956⟩⟩,⟨⟨⟨Z161,Z4094,Z161,Z161⟩,Z1125,Z2214,(R u57 Z2926 57)⟩,⟨(R u26 Z454 26),Z1341,Z2394,Z3261⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2590,Z3689⟩,⟨Z894,(R u101 Z1901 101),(R u62 Z2755 62),Z3979⟩⟩,⟨⟨⟨Z285,Z4119,Z285,Z285⟩,Z1177,(R u60 (R u42 Z2235 42) 60),(R u121 Z2942 121)⟩,⟨Z520,Z1391,Z2437,Z3323⟩,⟨Z761,Z1751,Z2643,Z3868⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),Z2792,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z2056,Z2853⟩,⟨⟨(R u7 Z337 7),Z4157,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1220,(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨Z577,Z1563,Z2486,Z3445⟩,⟨Z801,(R Z1841 u164 164),(R u60 Z2665 60),Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1060 93),(R u42 Z2132 42),Z2906⟩,⟨(R u1 Z396 1),(R u57 (R u26 Z1245 26) 57),(R u42 Z2347 42),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z637 93),Z1597,Z2560,Z3632⟩,⟨(R u26 Z869 26),(R u37 Z1873 37),(R u37 Z2703 37),Z3963⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,(R u7 Z1139 7),Z2220,(R u121 Z2930 121)⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R Z1364 u28 28) u155 155),Z2409,Z3299⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2594,Z3754⟩,⟨Z906,(R u37 Z1911 37),Z2765,Z3985⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R u60 (R u42 Z2239 42) 60),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩,⟨Z526,Z1426,(R (R Z2460 u64 64) u176 176),Z3328⟩,⟨Z771,(R Z1760 u106 106),Z2647,Z3902⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),Z2806,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1008,Z2064,Z2860⟩,⟨(R u7 Z342 7),Z1224,Z2329,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z593,(R u93 Z1582 93),(R u57 Z2493 57),Z3472⟩,⟨Z811,Z1845,Z2676,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2910⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),Z2370,(R (R Z3232 u64 64) u191 191)⟩,⟨Z667,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨Z877,(R u37 (R Z1888 u5 5) 37),(R u37 Z2714 37),Z3968⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,(R u71 Z1161 71),(R u42 Z2224 42),(R u121 Z2934 121)⟩,⟨(R (R Z491 u90 90) u106 106),Z1378,Z2415,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u71 Z742 71),Z1712,(R Z2616 u179 179),Z3774⟩,⟨Z926,(R u101 Z1933 101),(R u62 Z2770 62),Z3989⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4131,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1197,Z2254,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z538,(R (R Z1446 u90 90) u124 124),Z2465,Z3359⟩,⟨Z777,(R Z1787 u3 3),Z2651,Z3914⟩,⟨Z971,Z2011,Z2824,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z366 71),Z1228,(R u42 Z2336 42),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z597,Z1586,Z2511,Z3500⟩,⟨(R u65 Z840 65),Z1858,Z2683,Z3952⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R (R Z1098 u30 30) u150 150),(R Z2191 u171 171),(R u57 Z2922 57)⟩,⟨Z440,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2382,Z3253⟩,⟨(R u94 Z695 94),(R u94 Z1636 94),Z2586,Z3665⟩,⟨(R u26 Z882 26),(R u101 Z1895 101),(R u101 Z2742 101),Z3973⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,(R u71 Z1171 71),(R u60 Z2229 60),(R u121 Z2938 121)⟩,⟨Z512,Z1387,Z2430,Z3318⟩,⟨(R u71 Z749 71),Z1728,Z2630,Z3824⟩,⟨Z945,(R u101 Z1939 101),Z2780,Z3994⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4143,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1205,(R (R Z2270 u106 106) u124 124),(R u57 Z3012 57)⟩,⟨Z546,(R u94 (R u93 Z1534 93) 94),Z2475,Z3385⟩,⟨Z788,Z1813,(R u60 Z2656 60),Z3924⟩,⟨(R (R Z991 u28 28) u148 148),Z2033,Z2833,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,Z997,Z2051,Z2843⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4152,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1215,(R u101 Z2304 101),(R u121 Z3037 121)⟩,⟨Z574,Z1559,Z2483,Z3425⟩,⟨Z796,Z1831,(R u60 Z2662 60),Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1054 93),(R u42 Z2126 42),Z2896⟩,⟨Z386,Z1235,(R u62 Z2343 62),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z631 93),(R u93 Z1592 93),(R u121 Z2529 121),Z3608⟩,⟨Z859,Z1868,(R Z2694 u124 124),Z3959⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4095,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1129,Z2217,(R u57 Z2927 57)⟩,⟨(R u42 Z455 42),Z1358,Z2401,Z3262⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2591,Z3690⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u62 Z2758 62),Z3980⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,Z1182,(R u42 Z2236 42),(R u121 Z2943 121)⟩,⟨Z522,Z1392,Z2450,Z3324⟩,⟨Z764,Z1754,Z2644,Z3896⟩,⟨Z954,(R u37 (R u7 Z1971 7) 37),Z2795,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,Z2057,Z2855⟩,⟨⟨(R u7 Z339 7),Z4158,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨Z579,(R Z1579 u29 29),Z2487,Z3469⟩,⟨Z802,(R Z1842 u164 164),Z2666,Z3943⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4081,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1064 93),(R u42 Z2135 42),Z2907⟩,⟨(R u1 Z401 1),(R u121 (R u93 Z1274 93) 121),(R u62 (R u42 Z2348 42) 62),Z3211⟩,⟨(R Z647 u69 69),Z1598,(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨(R u26 Z873 26),(R u37 Z1879 37),(R u37 Z2706 37),Z3965⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,(R u7 Z1146 7),Z2221,(R u121 Z2931 121)⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R Z1365 u28 28) u155 155),Z2411,Z3300⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2600,Z3756⟩,⟨Z909,(R u37 Z1913 37),Z2766,Z3986⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u60 Z2240 60),Z2999⟩,⟨Z529,Z1428,(R (R Z2461 u64 64) u176 176),Z3351⟩,⟨Z772,(R Z1763 u106 106),Z2648,Z3906⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z2811,Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,Z1017,(R u57 (R u42 Z2067 42) 57),Z2862⟩,⟨(R u7 Z343 7),Z1225,(R u42 Z2330 42),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z594,(R u93 Z1583 93),(R u57 Z2497 57),Z3488⟩,⟨(R u1 Z814 1),Z1847,Z2677,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1077,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2911⟩,⟨(R u65 Z428 65),(R u121 (R u93 Z1280 93) 121),(R (R Z2378 u106 106) u126 126),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2570,Z3651⟩,⟨(R u26 Z878 26),(R u101 Z1889 101),(R u101 Z2729 101),Z3969⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,(R u71 Z1163 71),(R u42 Z2225 42),(R u121 Z2935 121)⟩,⟨Z493,Z1381,Z2418,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u71 Z745 71),(R u42 Z1723 42),(R Z2618 u179 179),Z3816⟩,⟨(R Z938 u3 3),(R u101 Z1934 101),(R u62 Z2771 62),Z3991⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2256,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z540,(R u93 Z1499 93),Z2467,Z3372⟩,⟨Z778,(R Z1788 u3 3),(R u60 Z2652 60),Z3916⟩,⟨Z973,Z2028,Z2829,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R u121 Z2102 121),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z367 71),Z1229,(R u62 Z2339 62),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z598,Z1588,(R u121 Z2516 121),Z3505⟩,⟨(R u65 Z843 65),Z1861,Z2685,Z3953⟩⟩,⟨⟨⟨Z155,Z4091,Z155,Z155⟩,(R (R Z1100 u30 30) u150 150),(R Z2193 u171 171),(R u57 Z2923 57)⟩,⟨(R u26 Z443 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2386,Z3258⟩,⟨(R u94 Z697 94),Z1641,Z2587,Z3666⟩,⟨(R u26 Z884 26),(R u101 Z1896 101),Z2748,Z3974⟩⟩,⟨⟨⟨Z190,Z4116,Z190,Z190⟩,(R u71 Z1172 71),(R u60 Z2231 60),(R u121 Z2939 121)⟩,⟨(R Z514 u3 3),Z1388,Z2432,Z3319⟩,⟨(R u71 Z751 71),(R u42 Z1729 42),Z2639,Z3825⟩,⟨Z947,(R u101 Z1940 101),Z2783,Z3995⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4146,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1209,(R (R Z2273 u106 106) u124 124),(R u57 Z3013 57)⟩,⟨Z547,(R u94 Z1540 94),Z2476,Z3386⟩,⟨Z790,Z1814,(R u60 Z2658 60),Z3926⟩,⟨(R (R Z992 u28 28) u148 148),Z2035,Z2834,Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
