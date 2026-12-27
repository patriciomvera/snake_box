import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597596) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 15637979273) (lf 140203773485287)) (node (node (lf 1433759) (lf 12482797626) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 51133264076883) (lf 852056)) (node (lf 121506572230797) (lf 9076653868811560468630) (lf 1826911) (lf 3227943)) (node (lf 55528894275619) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3424615))) (node (node (node (lf 9463472261) (lf 11274936360) (lf 9463472261) (lf 9463472261)) (lf 1053944579064422562) (lf 1925327) (lf 974947)) (node (node (lf 14027202705) (lf 123158187999296) (lf 14027202705) (lf 14027202705)) (lf 1466419) (lf 103367511432038939215151174) (lf 1711434935858593852)) (node (lf 2080595991) (lf 94905178115550791936065562) (lf 9371950412022486253726) (lf 3424565)) (node (lf 99517145063557) (lf 140200551866527) (lf 7047274537) (lf 3416479))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 8707655931444491223180) (lf 15906611405) (lf 2023603)) (node (node (lf 10671546515) (lf 17046683715) (lf 10671546515) (lf 10671546515)) (lf 12282388627) (lf 1794139) (lf 3162371)) (node (lf 53330676293649) (lf 4362575931) (lf 123709823778976) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 869299194305052832) (lf 7449960491) (lf 11543085063))) (node (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 14027432081) (lf 974903)) (node (node (lf 12349259912) (lf 125358553464916) (lf 12349259912) (lf 12349259912)) (lf 11437512784544503578662) (lf 6510321749) (lf 3162383)) (node (lf 15101075617) (lf 106115557073053) (lf 13134568226422340206628) (lf 3490135)) (node (lf 26940786663461) (lf 15369674949) (lf 15906726061) (lf 14362402902)))) (node (node (node (node (lf 1204357) (lf 14362574934) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 127556637982856) (lf 9372022478413690945710)) (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (lf 12953460911) (lf 48933972254741) (lf 1007707)) (node (lf 121508719730829) (lf 106115288719529) (lf 105784551419033653416149022) (lf 3424553)) (node (lf 29140078338053) (lf 106115691405487) (lf 108203214782563297027211302) (lf 3285391))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 59926403964965) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 1812111379) (lf 1597519) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 135804116066455) (lf 14093884496544902529086)) (node (lf 10805829783) (lf 105015911211163) (lf 53332555800609) (lf 3359031)) (node (lf 125906229502117) (lf 9371810785588751483038) (lf 128108608659625) (lf 3539325))) (node (node (node (lf 11342520453) (lf 126455380754476) (lf 11342520453) (lf 11342520453)) (lf 1433647) (lf 663631) (lf 1859795)) (node (node (lf 14429708439) (lf 14362001487) (lf 14429708439) (lf 14429708439)) (lf 1387141674136125476) (lf 14967087323) (lf 3260675)) (node (lf 123705863954589) (lf 35738221977645) (lf 15772459235) (lf 3162443)) (node (lf 100617059377319) (lf 680003) (lf 15906726059) (lf 12214255623))) (node (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 1712273) (lf 7986798647)) (node (node (lf 1270064574955216914) (lf 125358687682646) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 101717107957927) (lf 123709890978005) (lf 3293455)) (node (lf 2886000675) (lf 864795044384964764) (lf 125909316706469) (lf 3318163)) (node (lf 10920688686960707141640) (lf 117111747289221) (lf 15906480301) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 17046929534) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 745551) (lf 16040730801)) (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 1098999269653364932) (lf 17114816731)) (node (lf 8117414157133615939724) (lf 12953526453) (lf 123710025195679) (lf 3309867)) (node (lf 99517145063587) (lf 106115691372703) (lf 9076870068535266394278) (lf 3391859))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (lf 103915728511147) (lf 7315628109) (lf 2023669)) (node (node (lf 945853788618670227) (lf 14362001475) (lf 945853788618670227) (lf 945853788618670227)) (lf 3959840803) (lf 1108003719927611542) (lf 140204578824415)) (node (lf 12819095707) (lf 9224227824150620029098) (lf 123710025212113) (lf 3522871)) (node (lf 8412526040113757855906) (lf 1441187619047702576) (lf 1908965) (lf 3441023))) (node (node (node (lf 1187977) (lf 105565196386356) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 1712335) (lf 16443547861)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 14967070931) (lf 3350935)) (node (lf 10805813393) (lf 106115557187765) (lf 15772442787) (lf 3342667)) (node (lf 127005338427555) (lf 1728707) (lf 1941613) (lf 12885426183))) (node (node (node (lf 647199) (lf 13893025846) (lf 647199) (lf 647199)) (lf 35737416622125) (lf 5704933395) (lf 16577781975)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 123709890928797) (lf 3162391)) (node (lf 12013838499) (lf 35738356244511) (lf 9003074085041039229092) (lf 3490145)) (node (lf 97318121824421) (lf 1630279) (lf 69826438291503) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 102265856147496) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 1679555) (lf 130857723101360)) (node (node (lf 11879456905) (lf 12885549120) (lf 11879456905) (lf 11879456905)) (lf 12953460905) (lf 1098999269653364932) (lf 1144052309766652090)) (node (lf 2214846491) (lf 1531963) (lf 140202699612375) (lf 3260721)) (node (lf 125906229436579) (lf 105015911309487) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 1122439) (lf 11543273516) (lf 1122439) (lf 1122439)) (lf 130303739125901) (lf 14027432077) (lf 2007219)) (node (node (lf 1243039678052057092) (lf 15301640259) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12148170915) (lf 5973401685) (lf 1148555360443547838)) (node (lf 14966841503) (lf 9224227823600260169882) (lf 1013431976714698912) (lf 3522875)) (node (lf 8412526040113757855876) (lf 106115691389105) (lf 1925227) (lf 1277959))) (node (node (node (lf 95117487743109) (lf 13893009460) (lf 95117487743109) (lf 95117487743109)) (lf 11879702699) (lf 1712209) (lf 2023543)) (node (node (lf 12416376969) (lf 17046683727) (lf 12416376969) (lf 12416376969)) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 3514795)) (node (lf 123705863938193) (lf 103916399665309) (lf 59930430971973) (lf 3490133)) (node (lf 8486285992611741450374) (lf 11953868503918561476612) (lf 7315693613) (lf 1695879))) (node (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 14698602707) (lf 7919698008)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925158) (lf 1008927827197329564) (lf 3326235)) (node (lf 15235080355) (lf 69823350956087) (lf 1892455) (lf 3457381)) (node (lf 101716168335497) (lf 15637995717) (lf 16040943791) (lf 12215091254))))) (node (node (node (node (node (lf 286739) (lf 1278031) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 127557309087940) (lf 131407411994799)) (node (node (lf 1695919) (lf 13087752250) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 48933972369429) (lf 2056315)) (node (lf 121508719730843) (lf 106115288719541) (lf 69825498701911) (lf 3309863)) (node (lf 29140078370853) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3457383))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 1794243) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 103367511432038939215151126) (lf 208914457788476)) (node (lf 6375596059) (lf 105016045559987) (lf 1843297) (lf 3473717)) (node (lf 125906229469349) (lf 140200551833775) (lf 7047258153) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 117659287601196) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8707709976289488486540) (lf 14832738445) (lf 2056419)) (node (node (lf 12282159251) (lf 17047249022) (lf 12282159251) (lf 12282159251)) (lf 12550824099) (lf 6376104027) (lf 3195139)) (node (lf 1297089471455674384) (lf 33539064504365) (lf 1859683) (lf 3522881)) (node (lf 96218610196643) (lf 869299194036617376) (lf 16040960235) (lf 11543830572))) (node (node (node (lf 112710479093893) (lf 126455917625396) (lf 112710479093893) (lf 112710479093893)) (lf 12819226795) (lf 14027432081) (lf 8523800679)) (node (node (lf 101165808402568) (lf 126458065109076) (lf 101165808402568) (lf 101165808402568)) (lf 11437512784544503578646) (lf 6510321741) (lf 3211535)) (node (lf 123708011454609) (lf 103915996946589) (lf 13134550210374361710628) (lf 3178841)) (node (lf 57727112241189) (lf 14295801989) (lf 130307900350637) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 15033663584) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 127557309087880) (lf 16040960233)) (node (node (lf 3288604689) (lf 117660227125306) (lf 3288604689) (lf 3288604689)) (lf 106114751766697) (lf 12544200349672429731908) (lf 1007675)) (node (lf 846764701413228684) (lf 12953526455) (lf 105785658223678075989245982) (lf 3457321)) (node (lf 55528894341157) (lf 106115691405471) (lf 131407143297191) (lf 3342703))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 59926672416805) (lf 1679437) (lf 811091)) (node (node (lf 1812127763) (lf 1695939) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 1108007568553951430) (lf 14093884496544902398014)) (node (lf 12819112095) (lf 138001528610971) (lf 12986944728738600517712) (lf 3408183)) (node (lf 125905692565637) (lf 9371810785588483047582) (lf 1908967) (lf 3359103))) (node (node (node (lf 1122437) (lf 139649520484396) (lf 1122437) (lf 1122437)) (lf 3288719403) (lf 647239) (lf 1859763)) (node (node (lf 14429905047) (lf 14362992726) (lf 14429905047) (lf 14429905047)) (lf 1387141674136125460) (lf 14832853203) (lf 3285391)) (node (lf 12953329823) (lf 4362575925) (lf 15369789603) (lf 3195211)) (node (lf 127005338443943) (lf 811075) (lf 16040943787) (lf 12214919222))) (node (node (node (lf 647185) (lf 12214362166) (lf 647185) (lf 647185)) (lf 16040583343) (lf 15101206673) (lf 17114783975)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 135802505339063) (lf 123709890977949) (lf 3326223)) (node (lf 6644097059) (lf 1564735) (lf 134706081079493) (lf 3342687)) (node (lf 10920940892388331929636) (lf 125907840311429) (lf 130307497500845) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 94569274638376) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 876623) (lf 130857723298000)) (node (node (lf 11879456909) (lf 139650460008506) (lf 11879456909) (lf 11879456909)) (lf 12953460909) (lf 120960574963908) (lf 17114816699)) (node (lf 990895282651873420) (lf 12416622761) (lf 140202833862871) (lf 3440941)) (node (lf 125905424130211) (lf 140200686117047) (lf 8781695141208057757862) (lf 3424627))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (lf 97318390292621) (lf 14027432133) (lf 2056437)) (node (node (lf 46732801122323) (lf 14362894422) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 1108007568553853078) (lf 140203773386943)) (node (lf 14966579355) (lf 9224227824150620029082) (lf 123710025212065) (lf 3359035)) (node (lf 8412490009117514285188) (lf 1441187619047702560) (lf 15638241449) (lf 3473791))) (node (node (node (lf 11342585993) (lf 12080144436) (lf 11342585993) (lf 11342585993)) (lf 4228243495) (lf 1695943) (lf 16443547829)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002857885867424759972) (lf 14967070875) (lf 3416479)) (node (lf 12953329821) (lf 106115557187757) (lf 1876069) (lf 3178833)) (node (lf 127005875298467) (lf 1859779) (lf 7315742821) (lf 12886007872))) (node (node (node (lf 647215) (lf 116560447045686) (lf 647215) (lf 647215)) (lf 35737416622121) (lf 14430150867) (lf 16577781943)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 123709890863261) (lf 3211543)) (node (lf 15235063971) (lf 69823350956091) (lf 8707908163813707907236) (lf 3514795)) (node (lf 92919941079177) (lf 15503909063) (lf 13503516619794991923246) (lf 11275567144)))) (node (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 129205167022243) (lf 1794253) (lf 130857454665904)) (node (node (lf 14026940553) (lf 13893107776) (lf 14026940553) (lf 14026940553)) (lf 11879653521) (lf 134155184283844) (lf 208915397443676)) (node (lf 2214846487) (lf 94902964506261946789871642) (lf 140202699579551) (lf 3309873)) (node (lf 99517413531813) (lf 105015911309471) (lf 1908841) (lf 3219847))) (node (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (lf 130303739076749) (lf 14832738501) (lf 2056439)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 6510288983) (lf 1148555359906676926)) (node (lf 8191210140627843104918) (lf 1548349) (lf 123709958095008) (lf 3350935)) (node (lf 1368103) (lf 7121298999747529801888) (lf 7449976939) (lf 1278087))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 1513254010252525584) (lf 1040503)) (node (node (lf 101165808402568) (lf 17047347326) (lf 101165808402568) (lf 101165808402568)) (lf 1098981675520925860) (lf 1810525) (lf 3547567)) (node (lf 123708011454621) (lf 103916399599773) (lf 59930430971941) (lf 3359063)) (node (lf 8486322024707362447494) (lf 14295867589) (lf 7315497005) (lf 14227767303))) (node (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 14430134419) (lf 966760)) (node (lf 981886983952621714) (lf 9076653869361651925142) (lf 1008927827197264028) (lf 3178785)) (node (lf 8338730055520019054755) (lf 69823350956079) (lf 61029942616163) (lf 3539301)) (node (lf 97318121808009) (lf 13356277897) (lf 17114718439) (lf 12483526714))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695900) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 114362498449544) (lf 140203773485231)) (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 51133264076869) (lf 1040507)) (node (lf 121506840682637) (lf 101717107974313) (lf 69825364451415) (lf 3326247)) (node (lf 55528357437477) (lf 69823216672799) (lf 108203214755541699262988326) (lf 3178861))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 26941055131685) (lf 1925315) (lf 974899)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 103367511405016791359471638) (lf 2089087)) (node (lf 4228112407) (lf 103916399648923) (lf 53332690051161) (lf 3506485)) (node (lf 125905424130181) (lf 140200551833759) (lf 15638257893) (lf 3473789))) (node (node (node (lf 9731907717) (lf 123156845821996) (lf 9731907717) (lf 9731907717)) (lf 8707709974640019669132) (lf 15906480269) (lf 2056403)) (node (node (lf 14429642899) (lf 14227767375) (lf 14429642899) (lf 14429642899)) (lf 12550824083) (lf 6241869851) (lf 3227907)) (node (lf 10805829789) (lf 4094124085) (lf 6913040483) (lf 3547567)) (node (lf 100616656707747) (lf 869298094524989600) (lf 15906726115) (lf 12080021511))) (node (node (node (lf 112711552966797) (lf 139650057355316) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 1843409) (lf 8523800663)) (node (node (lf 12349341832) (lf 139652204838996) (lf 12349341832) (lf 12349341832)) (lf 11437512780695877238806) (lf 6241820749) (lf 3244303)) (node (lf 2617548835) (lf 864795044787617948) (lf 13134568224772871192612) (lf 3277149)) (node (lf 57727649128487) (lf 15369543813) (lf 15906676941) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 15302099044) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 127557309071496) (lf 16040960177)) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 97318390276241) (lf 12544200349672429731860) (lf 8523833403)) (node (lf 990879889489084556) (lf 12416639145) (lf 123710025195735) (lf 3522857)) (node (lf 55528894275589) (lf 140200686117051) (lf 135805189808295) (lf 3482023))) (node (node (node (lf 882795696314450053) (lf 126455112319016) (lf 882795696314450053) (lf 882795696314450053)) (lf 90673421238059478307651620) (lf 5436448837) (lf 811059)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 999917328870719638) (lf 14093884496544365527102)) (node (lf 14966595743) (lf 102816351084699) (lf 12986944728738600517664) (lf 3424567)) (node (lf 125906229436549) (lf 1581121) (lf 15638257833) (lf 3383707))) (node (node (node (lf 11342520453) (lf 100067638165556) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 778319) (lf 1728691)) (node (node (lf 100615985488019) (lf 15033172047) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136010772) (lf 16846135515) (lf 3293443)) (node (lf 15100813471) (lf 4362575917) (lf 15772475619) (lf 3244363)) (node (lf 127005875314855) (lf 1614019) (lf 16846250155) (lf 12482723847))) (node (node (node (lf 385031) (lf 13087719478) (lf 385031) (lf 385031)) (lf 1450033) (lf 1728595) (lf 17114783959)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 121510733455517) (lf 3178773)) (node (lf 11208532131) (lf 35738356244535) (lf 130307497435301) (lf 3375457)) (node (lf 10920940888539839889416) (lf 125908377182341) (lf 1067481769849749676) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 12175328519692063703106) (lf 130857723297968)) (node (node (lf 14026940557) (lf 12885450816) (lf 14026940557) (lf 14026940557)) (lf 11879686289) (lf 134155184283858) (lf 16846250171)) (node (lf 990895282853224588) (lf 12953526441) (lf 123710025162911) (lf 3178801)) (node (lf 99517413499043) (lf 140200686117039) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (lf 95119232770189) (lf 14832771277) (lf 2007267)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 9076798001593970114710) (lf 1148555360443678942)) (node (lf 12819095703) (lf 9224227824150619963546) (lf 123709890896033) (lf 3391803)) (node (lf 8412526037914533249156) (lf 1441187618913386528) (lf 15638241449) (lf 3506559))) (node (node (node (lf 1384585) (lf 13087703092) (lf 1384585) (lf 1384585)) (lf 7449468967) (lf 1827023) (lf 16443416757)) (node (node (lf 10805764233) (lf 15435874383) (lf 10805764233) (lf 10805764233)) (lf 1098981675520925874) (lf 14698569883) (lf 3449251)) (node (lf 15100813469) (lf 106115557187741) (lf 59930430972003) (lf 3391829)) (node (lf 127005875364007) (lf 1613893) (lf 7315742765) (lf 1597575))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 14698586323) (lf 16577650871)) (node (node (lf 120407194820755) (lf 126459138850916) (lf 120407194820755) (lf 120407194820755)) (lf 135801968320663) (lf 121510330736797) (lf 3277079)) (node (lf 11476983971) (lf 35738356211759) (lf 9003056068993060733092) (lf 3391845)) (node (lf 101716705222823) (lf 8486466157489704943750) (lf 16040943847) (lf 11544002604)))) (node (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 1053937981860438178) (lf 1925325) (lf 129757943038128)) (node (node (lf 11879587985) (lf 116561118134336) (lf 11879587985) (lf 11879587985)) (lf 12953460881) (lf 1761367) (lf 208915397443644)) (node (lf 4228128799) (lf 94905178124558541550665770) (lf 8265145767599913156766) (lf 3375413)) (node (lf 95119098552453) (lf 140200551866551) (lf 7047274597) (lf 3375485))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 6936768500368374268044) (lf 15906480325) (lf 2023651)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 6510288981) (lf 1148553160883421374)) (node (lf 1318945) (lf 35738222026805) (lf 1013431976714698912) (lf 3375425)) (node (lf 30239724216359) (lf 869299194305118384) (lf 7315742819) (lf 11274616839))) (node (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 15101206733) (lf 974951)) (node (node (lf 10738647176) (lf 117661971955796) (lf 10738647176) (lf 10738647176)) (lf 1499191) (lf 6510321755) (lf 3383707)) (node (lf 12953329809) (lf 106115557138605) (lf 57731139018789) (lf 3408215)) (node (lf 8486322024707295297670) (lf 15369609413) (lf 13429720636300764741676) (lf 14228185172))) (node (node (node (lf 1302663) (lf 139650191573046) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 14698569875) (lf 966744)) (node (lf 88521223397517) (lf 9076626847213796245654) (lf 995415378645057692) (lf 3277089)) (node (lf 1351717) (lf 69823350956063) (lf 57731273482279) (lf 3359079)) (node (lf 6789194545579406164104) (lf 14027382921) (lf 16040911023) (lf 12886179904))))) (node (node (node (node (node (lf 1106053) (lf 14228357204) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 1044949476048404616) (lf 140203773452463)) (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 51133264076821) (lf 1007723)) (node (lf 121508719763613) (lf 12416639157) (lf 69825364418591) (lf 3408169)) (node (lf 55528894308389) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3211631))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 59926672416811) (lf 1925339) (lf 1007715)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 122609976533143) (lf 14093884496544902529118)) (node (lf 10805829787) (lf 105015911276699) (lf 53332690018337) (lf 3522869)) (node (lf 99517413499013) (lf 7084410014100092207262) (lf 15638257893) (lf 3506557))) (node (node (node (lf 9731907717) (lf 125355869110316) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 12282224791) (lf 14228774996) (lf 12282224791) (lf 12282224791)) (lf 1482805) (lf 6376087579) (lf 3252619)) (node (lf 106113677910173) (lf 4094124077) (lf 15504023779) (lf 3178821)) (node (lf 127004935774371) (lf 565315) (lf 16846266603) (lf 12080701492))) (node (node (node (lf 918820095555379332) (lf 102266795671606) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 15101206673) (lf 8523800631)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 11437512784544503480342) (lf 12839366271999406669900) (lf 3260687)) (node (lf 2885984291) (lf 851282596235411612) (lf 13134568226422339960868) (lf 3211615)) (node (lf 57727649128485) (lf 125908377247941) (lf 15906676909) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 15436316774) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 647245) (lf 16040927409)) (node (node (lf 9731940489) (lf 125356808634426) (lf 9731940489) (lf 9731940489)) (lf 11879686313) (lf 134705007206597) (lf 17114816747)) (node (lf 990895282853224602) (lf 106115288703145) (lf 140202833862875) (lf 3195179)) (node (lf 95119098552483) (lf 106115691372719) (lf 9076870068535266394310) (lf 3359091))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 97318390292645) (lf 6241755205) (lf 13651140118577370775602)) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 1108007568553951382) (lf 14093884494345342271550)) (node (lf 10671579287) (lf 7010609527555859234970) (lf 12986944728738600452128) (lf 3473719)) (node (lf 6641602578041397330052) (lf 35738356162593) (lf 15638257833) (lf 3408255))) (node (node (node (lf 11342585993) (lf 102266661453876) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 909391) (lf 9224480056518695862450)) (node (node (lf 118209782145171) (lf 15034081376) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447589) (lf 14832853147) (lf 3326211)) (node (lf 123708011454623) (lf 4094074925) (lf 15504007331) (lf 3260747)) (node (lf 100617059360931) (lf 1630403) (lf 9224444023324234498218) (lf 12483354682))) (node (node (node (lf 385055) (lf 12214460470) (lf 385055) (lf 385055)) (lf 26941189365801) (lf 5839167571) (lf 17114783927)) (node (node (lf 102814874558611) (lf 125359358771296) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841255) (lf 123709890928845) (lf 3277077)) (node (lf 11476967587) (lf 35738356244527) (lf 9003074085041039229124) (lf 3408225)) (node (lf 10920940892388331913224) (lf 8412670172895966150788) (lf 1957999) (lf 17046683655)))) (node (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 1695949) (lf 1071986469257216176)) (node (node (lf 10805715081) (lf 13087801408) (lf 10805715081) (lf 10805715081)) (lf 106114751733905) (lf 134154714497220) (lf 16846119099)) (node (lf 1302559) (lf 864792845495992488) (lf 140202833862815) (lf 3244337)) (node (lf 125905692565667) (lf 140200686117023) (lf 9076870068535266164902) (lf 3449251))) (node (node (node (lf 581639) (lf 105564659515436) (lf 581639) (lf 581639)) (lf 103915460059277) (lf 15906513101) (lf 2007251)) (node (node (lf 1243022085866012676) (lf 15033983072) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 12550840499) (lf 53332287348821) (lf 1148555360443678910)) (node (lf 14966579351) (lf 9224218816401005428890) (lf 123709958095056) (lf 3440955)) (node (lf 8412526040113556504708) (lf 106115691421873) (lf 1908905) (lf 3539327))) (node (node (node (lf 86321394720901) (lf 12080242740) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 1958095) (lf 134705476960436)) (node (node (lf 12416458903) (lf 15436734566) (lf 12416458903) (lf 12416458903)) (lf 1098979476296319140) (lf 16846119067) (lf 3482023)) (node (lf 106113677893777) (lf 103916399665325) (lf 57731139264581) (lf 3424597)) (node (lf 6715398561535624495238) (lf 55531042021381) (lf 7315693645) (lf 1105999))) (node (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 14295916691) (lf 7986815065)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 7010591510958326464662) (lf 1008927827197329612) (lf 3195163)) (node (lf 12013854883) (lf 35738356211743) (lf 9003074085041038983332) (lf 3424613)) (node (lf 97318121824393) (lf 14027382981) (lf 17114718443) (lf 12080873524)))) (node (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430763) (lf 1794255) (lf 1007735)) (node (node (lf 14027071633) (lf 117660629778496) (lf 14027071633) (lf 14027071633)) (lf 7084346957107568115856) (lf 52232775720983) (lf 208915397312572)) (node (lf 6375612447) (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3391797)) (node (lf 125905692598437) (lf 140200551866543) (lf 57731273498665) (lf 3391869))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 13758931085) (lf 2023635)) (node (node (lf 10256777031044682629126) (lf 15436636262) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282388643) (lf 1549291054346977364) (lf 9408965512754617893054)) (node (lf 53330676293663) (lf 35738222026797) (lf 123709957996704) (lf 3408193)) (node (lf 56628540153895) (lf 869299194305118368) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 1712333) (lf 974935)) (node (node (lf 12349341846) (lf 123159530176596) (lf 12349341846) (lf 12349341846)) (lf 11437260579116744491030) (lf 6241869909) (lf 3178761)) (node (lf 15100813457) (lf 106115557138589) (lf 13134568226422340206660) (lf 3424599)) (node (lf 1384489) (lf 13758931077) (lf 15906726117) (lf 14362001415))) (node (node (node (lf 1433735) (lf 105565599039546) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 1744981) (lf 7919698008)) (node (lf 121506840682651) (lf 9076653869361651826838) (lf 1008927826794610844) (lf 3293473)) (node (lf 29140078338083) (lf 34638576148527) (lf 61029942616103) (lf 3408231)) (node (lf 8560118009301034123428) (lf 14027366537) (lf 17114718383) (lf 1278019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ee43a84bb10ed 0x237447ec3e10921 0x12ec46f48ff8976 0x109400c490191ba) (w 0x240e0b7821d084b 0x24162d681cd0409 0x241e0c881a10031 0x242634786910851)) (q (w 0x242e1ad83290485 0x1c52486c59b0cfd 0x1d413e86e10f32 0x243e3d0871e8e2b) (w 0x19ea488c46b0109 0xa6c30d49138b3a 0x1a2c34e491588d6 0x246636a8720922f))) (q (q (w 0x19fa48dc42709f9 0x1e843aa491d8972 0x1d0e36d8742923f 0x1de2490c2a30595) (w 0x249639189238f1a 0x1b1600286c70d89 0x1d4361879b0dc5 0x4c0d946c7800a)) (q (w 0x12f433f49278012 0x24ae3d687289253 0x24be170892d8e7a 0x14f23bec7ad0ef9) (w 0x1e843cf493188d6 0xecc49ac73f1267 0x13a42778428926f 0x24ee15282ca9273)))) (q (q (q (w 0x1e8a36cc6d90eb1 0x13c10247599232 0x179c2b8493d8536 0x179c0d48570927f) (w 0x1a7411383b09283 0xc540ff4943863a 0x2124a3c299128b 0x7724a4c14f02c6)) (q (w 0x62c164494b82ea 0x28a4a7c34f129b 0x60c164495180b6 0x1d436886ea92a7) (w 0x255602d82468da3 0x19a42c1862d05c9 0x255e1ac82d88b07 0x2124acc78f0c5d))) (q (q (w 0x11dc24a495b82be 0x1b6636c872492bb 0x156c2ac82c90916 0x156634f86a30c52) (w 0x1d5c164855d0915 0x15643d186d50e42 0x257e3d6879c8ab3 0x1c9a4b0c4730955)) (q (w 0x13ac21449638db6 0x1eb439e496589e6 0x1d7e3cb875e92cf 0x1e5c39649698f62) (w 0x16424b6c7b112d7 0xb0400c496f8a8e 0x25ce28086a692e3 0x25d615d82b90031))))) (q (q (q (q (w 0x25de2a385a90b21 0x1cc24bcc7ad0f55 0x1e5c3c046db8db6 0x1e064b387aa8e63) (w 0xeca4b3c2bb05a9 0x11cc258497b86f2 0x25fe3d0876e92fb 0x260e29689818f3e)) (q (w 0xed23b8c7730ee1 0x15b424b4985926a 0x26262788494930f 0x1054371879b0e95) (w 0xe04355498b80ea 0x263e32082d4931b 0x1db24c8c5510c9d 0x1bc24c9c6a712f2))) (q (q (w 0xa6430d46f18f32 0xc4c0d18202932b 0xc4c40d49978b6a 0x58441449998622) (w 0x584071499b9036 0x228c0b088ee933b 0x220c3e78018933f 0x1dde3cb87769343)) (q (w 0x15024d1c4770161 0x231c04249a588ca 0x192424849a78fba 0x26ae25c867c9353) (w 0x624d6c4650815 0x66c42348af915e 0x26c6487873e935f 0x26ce0cf85b50401)))) (q (q (q (w 0x26d61478299106d 0x12ba3aac97f0ea9 0x119430e497f8cda 0x26e63248496936f) (w 0x10cc1f749bb8ca2 0x12524dec40b0812 0xf4c2ba49bf88ea 0x64416949c1879a)) (q (w 0x8140b681b69387 0x1e843ba49c5840e 0x271e14280848eeb 0x26ee1f089bb0ae9) (w 0x272622884530815 0x8124e5c6d70e45 0xbda4e6c2850392 0x4ac04249cf871e))) (q (q (w 0xbfa4e9c25d13a3 0x273c1c789d58c82 0x2124ebc1c9139f 0x24942b149d98716) (w 0xf341e7840893b7 0x1ada4efc01913bb 0x278e1c989e18cde 0x27962a2859d0ac5)) (q (w 0x279e0e282bf05f9 0x27a632883e10ae9 0x1afa4f5c78d0f49 0x1a2c34f49ed8b16) (w 0x27044ba82d693df 0x10324bac6530346 0x270623286170ada 0x26ea4f8c1c50031)))))) (q (q (q (q (q (w 0x11dc24b49bb8ca2 0x27d62ec869c93e7 0x19c425849f78d0a 0x1a4c19c49f987e6) (w 0x81c13489c093f7 0x114c0428287040a 0x80a4e0c4650816 0xe9417d49fd839a)) (q (w 0xa3c10349ff8cde 0x174430b4a018336 0x28164d882cc9407 0x197c41683f3104d) (w 0x65416c4a078cba 0x282e2a3856e9413 0x80a506c6610cf5 0x98c0424a0f8326))) (q (q (w 0xb1416180189423 0x28560aa80e29427 0x285e147819f040d 0x21250cc2870409) (w 0x5b41034a1b8392 0xe5c0424a1d840a 0x25e43ce4a1f872a 0xd2419e88349443)) (q (w 0x289632f867c9447 0x19f2513c1551349 0x11742a04a298976 0x28b632484949457) (w 0x28be1a685d90d45 0x28c60e4839905ed 0x1b7636e87ab0d55 0x212519c39d05f5)))) (q (q (q (w 0x4ac5084a3584fe 0x19ea508c333066e 0x140c3554a378b36 0x27661c489d89473) (w 0x125251dc15501b9 0x84419b4a3d88e6 0x290632284ae947f 0x212521c4bd0cf9)) (q (w 0xafc4b84a4581da 0x144c33686b892e3 0x29262328538948f 0x292e1cf83a10109) (w 0x812526c6610cf9 0x68c16b4a4f8b6e 0x294e1a6884494a3 0xcc211cc2390221))) (q (q (w 0xd5c1994a558732 0x29663a5841494af 0x268a52dc54b0ae1 0x179c2bb4a5d81de) (w 0x297e32883e1033e 0x2912530c3e10add 0x83452a4a45841a 0x3b41cd833294ab)) (q (w 0x21252aca55010a 0x18a434f4a638a2a 0x199c1c082e294cb 0x29a63cb875694cf) (w 0x29ae0a981551141 0x29b62ff82870c35 0x158c492c9250591 0x18cc02d8a548ac7))))) (q (q (q (q (w 0x18a43554a6f8c72 0x1a3418e4a718c4a 0x1abc30f86ac94e7 0x128e23784a28d5b) (w 0x1abe09984d30a3d 0xfcc4fc86490b29 0x29de3cb87a294eb 0xfd253cc6850d39)) (q (w 0x1e6c3614a7b8b5e 0x29f62a285608d87 0x29fe152833d0591 0x11cc06583f30961) (w 0x203c40487f9100e 0x197432f8661097a 0x2a0633d86810cb2 0x2a0e04e825f0109))) (q (q (w 0x32c542c3f30965 0x2a262348084950f 0x2a2e14e82890109 0x242427783db0921) (w 0x14da546c6330c8a 0x144c5434a8f88ca 0x203c32d88110cb2 0x1fe432f88090cba)) (q (w 0x202a543c67b0cc2 0x186a540ca871502 0x190c35b4a8788d2 0x7342c84a918b1e) (w 0x168c3f94a938bf6 0x165c2a381cd101a 0x1fe42fd83f30b1e 0x1984408880f1012)))) (q (q (q (w 0x196432d865d0cbe 0xf8c2044a958b36 0x168c4064a978096 0x71c0b687f31376) (w 0x2a5c00c854f0b2a 0xfcc33889f9018a 0x11cc2cd88010f76 0x2a6e1f084969533)) (q (w 0x16744068a9d8ca2 0x20242398a99101e 0x19f425e84bb100e 0x15ba54cca81152a) (w 0x2a862ef8a9f8a92 0x19441f084911272 0x19040584aa388e6 0x13242678aa5895e))) (q (q (w 0x64c00c80c509fa 0x201455187bb0ae2 0x10341f283dd1002 0x2a9e405846500aa) (w 0x1ff2552c0c51549 0x37409e816112f6 0x25d24bdc7f7069e 0x1b4c39f897b0626)) (q (w 0x2044342869b0f3e 0x12bc33a866d0ff2 0x15420683e50fea 0x14fa4bac7bb08ca) (w 0x193c0bb820301ae 0x2a9400c89750952 0x13f426484cd099e 0x2a9c2e885e70ada))))))) (q (q (q (q (q (q (w 0x201455187bb09b6 0xf941ee840b1002 0x202c2328055081a 0x10a428685368953) (w 0x25d60c985710bbe 0x2124bdc57f0d51 0x57c30e8aa5850e 0x10a42ef80dd154f)) (q (w 0x31454785150a1a 0x1eec25489750032 0xf941ee88051002 0x202c2328055081a) (w 0x143425744a98b36 0x152400c8429018a 0x27024bac63d0a96 0x270602a815f01ae))) (q (q (w 0x14fa554c92b0f39 0x1eec25780c91382 0x1eb438e49c188ca 0x13f42a04aab8f56) (w 0x270428a850d154e 0x25d425486310ad6 0x20044028aa30f76 0x15420683e507ba)) (q (w 0x12a62cd880b08ca 0x642ef81930ae1 0x192423c847b0852 0xf741f284a90c6e) (w 0x20043dd8055081a 0x16843f9859b100a 0x202c232859d101a 0x100c1f088068953)))) (q (q (q (w 0x12a440483f50972 0x203c2ce880d08ca 0x166c40288010f76 0x11d424844a99016) (w 0x17942ef89390852 0x151c32883e10ade 0x71c2fa85908ad7 0x11dc23a80190852)) (q (w 0x29e24bac63f0c92 0xa8c1a7894f0eb2 0x5ec3fa89070fee 0x1eec2e885c90bc2) (w 0x257c39949079002 0x1fe4483861292bf 0x190433586731022 0x1eec00c81c70b22))) (q (q (w 0x6da483c5f51002 0x270610282010626 0xd34551c3790761 0x270413682990ffa) (w 0x1fd43cf86d30e7e 0x184c2e885e10d36 0x20443fc84db0d0a 0x19ac339858d092a)) (q (w 0x163600985f50c62 0x7d4042814d01c9 0x72c0fac61b0536 0x17d4483858d0b22) (w 0x163640688050f76 0x1eec0e5858b03e9 0x18c424a41f5900a 0x1eac35485ef0b22))))) (q (q (q (q (w 0x150409e83b28da7 0x125432a87f70696 0x5842a0479f8e7a 0x1e7c3d686d2920f) (w 0x1ff40fa868506f2 0x25d42c68939120e 0x10341f187bb07b6 0x20042b580550816)) (q (w 0x119440284b9100e 0x143c35a46d39016 0x1e7e33585fb151a 0xa6c483c0c70109) (w 0x164410282fd0bfa 0x1fe4339830d12e2 0x7d43cf88110da6 0x102c2b5858d0852))) (q (q (w 0x10341ed83e312ea 0x201c405846500aa 0x1eec40088050972 0x153449c849483eb) (w 0xf8c4ba81f50c6a 0x1fcc02a840d07b6 0x11942b5880d0b46 0x166c40288010f76)) (q (w 0x201c25486771016 0x11e425541f58972 0x1fca2c6c50d0ad7 0xf7440685a300aa) (w 0x17d42a6858e8cef 0x163433b84290da7 0x19c423284030816 0x12a40fa880907e6)))) (q (q (q (w 0x202c2cd88051002 0x12a632d867c83eb 0x19f233bc65d0cf9 0x2a0454c81f5152a) (w 0xe5c28b86bc8f3f 0x17ec335861b1516 0x25d606484ae9273 0x15d24e0c5130d69)) (q (w 0x2a0632881a507da 0x151c1f085a70ae9 0x2a561f38490951b 0x2a660d581970031) (w 0x2e436087990dd9 0x27404240b9800a 0x69410146ed825a 0xa5c18a83c2954f))) (q (q (w 0x17242144aad82ba 0xd3c1644aaf8882 0x6c400581b89563 0x6e63d6875a8363) (w 0x1a723adc1bf03d5 0x2ad62b08ab38c4e 0x19d447184b911d5 0xd41724ab78ce6)) (q (w 0x24d41d84ab98066 0x2aee345836d0d3a 0xb46168863905b5 0xb6e33481bf05c1) (w 0x19c41f985a70b29 0x32c17e4abd8a8e 0x2b0606580de957f 0x254a4adc14d12b5)))))) (q (q (q (q (q (w 0x1582561c343054a 0x1de4562c6a10c4e 0x1c8c36a86d70f46 0xf942ba46d58e42) (w 0x179c54c8572958f 0x2b2e09780fa9593 0x1d3a566c065048d 0x1b2e3b284150d96)) (q (w 0xbe23a7c33f0761 0x32c4fc4765838a 0x198447c887d159f 0x16dc30e4ad18cba) (w 0x2b5606a81fc95a7 0x29fa56bc4b91449 0xc3417d49db93b6 0x16d42b84ad98196))) (q (q (w 0x23e256dc6430c66 0x32c17d4add8cba 0x2b2e0568aca95bf 0x18ec570c0cb0961) (w 0x198433f4ae38c8a 0x1d363a6841495cb 0xbf2573c66110f9 0x16942b84ae9819e)) (q (w 0x2bb60d482d895d7 0x2bbe0d1830f05a5 0x15ba384c7970e11 0x2bce1ee8af18b62) (w 0xbe257ac65f0cfd 0x167433f4af7839a 0x2bee06280b095f3 0x1d43a987990dc1)))) (q (q (q (w 0x1b5c385445b88b6 0x1d4e06580e08daf 0x1d257ec13301f5 0x27ac3bc4aff8dc6) (w 0xa44140808493d7 0x1c2e4e5870a9603 0x2aea49dc3451275 0xa8c55849cb8682)) (q (w 0x2bbe3298aee9577 0x16342c7854d0851 0x1542044b0387e6 0x2c1e4f58560960b) (w 0x2c26314862d0d42 0x2c2e02a815301c9 0x124e24986370935 0x125a24dc35f05a1))) (q (q (w 0x2c3632a82d70c9a 0xb62587c341122d 0x2c4632a84970c9a 0x27424f7c34513dd) (w 0x274617e82fb04ce 0xb92589c4f10925 0xcf41654b158546 0x6ec1804b17854a)) (q (w 0xadc1ab82d89633 0x24b649683b29637 0x229a58ec7510829 0xc3c1684b1f8696) (w 0xb2c36c848c9643 0x12cc23c851e8db3 0xc244eb4b238962 0x19ac2fd858e93af))))) (q (q (q (q (w 0x2c9e02a8204964b 0x1b063cc86c10009 0x2ca602d81510229 0x1642595c6850d55) (w 0x18c431a85fb0b56 0x36c1798204965b 0xa6c0a88b2f809e 0x2cc61d283a3010a)) (q (w 0x72c599c5fd0b21 0x5ea59ac6310c6a 0x84411e4b378422 0x172c10e4b39831e) (w 0x2ec28084ae9677 0x2cfe1ea840c967b 0x1a7a5a0c6250cf9 0x2125a1c72114ee))) (q (q (w 0xa641e147cf8f9e 0x2d1e2a38b24968b 0x1b6631286230db1 0x17ec41485a111e1) (w 0x166c30e86130532 0x2a9e0268aa69693 0x16a40e682f912e2 0x1ae4264851c9697)) (q (w 0xbfc32380cb018e 0x36a5a6c66f05f2 0x31c0a583c303ee 0x2ab45a681c9010a) (w 0x13e25a7c3150726 0x2d1227cc4ff0836 0xc5423f84f902a6 0x1a841148aba89ff)))) (q (q (q (w 0x1cdc3d1871d063a 0x1cb439487970f5a 0x13c06d80bb05c6 0xe5c44680850d16) (w 0x13fc1b5838d072a 0x2d3c43b86610546 0x1f941a784db062a 0x11fc27c8153119e)) (q (w 0x13fe2d2896e8453 0x19ac477872d8bf6 0x1a840dd88f10bb2 0x1ca43d182e105b6) (w 0x1c7439087ad0f2e 0xaac3458ac30cc2 0xe341c9888d10ee 0x1cb24b7c34f06d6))) (q (q (w 0x6ec396c8f10cd6 0x2bc25a8c2e105b6 0x190c31989090876 0x1d6c4784b538d6e) (w 0x9b430885fb1692 0x239c2d0891c8eb7 0x2d4c335866d11e2 0xf0c45b86610eb6)) (q (w 0x1040f4491d919e 0x2d3406381bb01b6 0x23bc545891d10ee 0x1e8c35085d10bb2) (w 0x1c843d087970e0e 0x22343458ac30e3e 0xf0c1df826d06aa 0x54c46787e5069e)))))))) (q (q (q (q (q (q (q (w 0x25bc0c1847f09f2 0x247626d82291052 0x3725a6c5470b1d 0xb940208b538176) (w 0x2d56136866103d2 0x6fc478866b09fd 0x13fe3ad8b550376 0x1cb60dd81bf0e59)) (q (w 0x10d425c8b490cfd 0x132428d84f711ce 0x13fc1e0475b88fe 0x54c3ad813b0206) (w 0xb9405d847f09f2 0x13fe33082a30e5a 0x2142ff85b10c29 0x2d2402081ec8eb7))) (q (q (w 0x130427b84350146 0x1bac39d8751082a 0xdfc3ad808700ea 0xf041aa8109111a) (w 0x176c2ea84ff1516 0x233445a87e30ba2 0x13e40a988cf0fca 0x1c1c26d896f08fe)) (q (w 0xb94092871f0f42 0x1ca43308b510e5a 0x60c55d871d0f5a 0x247418588770546) (w 0xcd21bfc2291052 0x2a2c11680ed0412 0x22341aa83c104da 0x1f9435086830d16)))) (q (q (q (w 0xdfc477422d919e 0x54c1a7822d0bb2 0x136c4b7847f09f2 0x1c843cb87130f46) (w 0x247418588771576 0x228411488290306 0x19f430f869e8453 0x8b639087970f46)) (q (w 0xdfe1a78b4112a6 0x8b65a0822d0591 0x13fe0e586070b21 0x1bae20c842309ed) (w 0x15ca252c46f0949 0x1a022bbc5770c6a 0x62c1164713897a 0x1cb61a788a30e3f))) (q (q (w 0x1c7e25e834f0e3d 0x234c5a78a4d10f1 0xdfc38f882b0fd2 0x12f439684db097a) (w 0x13e238fc4db0452 0x114430d472d82a6 0x13c072475188ae 0xe5c1ca80850eb7)) (q (w 0x16cc3a883150786 0xe406d491d8532 0xc5448e896f8076 0x2d065268816923b) (w 0xc2c5a04b498726 0x2d025a7c3c31683 0x25c25a0c4bd06fe 0x31c06d82fb0096))))) (q (q (q (q (w 0x2d0452688170cde 0x1efc5a48b4f1516 0xdfc396891d1046 0x11fc37584db097a) (w 0x2d2c33b88a48e5b 0x226c598830d0fa6 0x19bc18685b30fa6 0x29344344677897a)) (q (w 0x1c7c396881b0cee 0x8a425e837f0dd6 0x8a626d847f09f2 0x15c429886310d69) (w 0x16cc2ef85490c26 0x2aec4a7817d1146 0x10a42fb89090546 0x226c44b84f309d6))) (q (q (w 0x177c23286128cef 0x159238fc59b0bee 0x189c2328055167e 0x228c0c585d90d42) (w 0x1c7e1a7859b0e3e 0x1cb623285130a7d 0x1c7c33f84b9113e 0x1e5c3c687a30ef2)) (q (w 0x10a433b87210e46 0x136c27984eb02aa 0x198444d88970452 0x1c7e20e891a8cef) (w 0x19de43486770ff9 0xe5c3bcc96f0109 0x246e18a83c3072a 0xa64228846b0a6a)))) (q (q (q (w 0x242427983668a6b 0x18ec35d496f8d26 0x17dc21446bb8d7a 0x13c05146bd8882) (w 0x186448e85ec9663 0x2cc448d84570842 0xe341b384f30212 0x58418a83c3078a)) (q (w 0xb1c33b82990a6a 0x2121b3c2290446 0x115428985170fc2 0x1de229ac4b90a7e) (w 0x19de29f84550a2e 0x2123bcca1f0d71 0x32c071491b8192 0xe8c1d28084923b))) (q (q (w 0xbe406189f0967f 0x1244b88b3f05f6 0x25c6186866f009e 0x191c04280c705f5) (w 0x2cfc35d86b90bfe 0xc3407249f18cde 0x225c44d87d312e2 0x14cc0af89f092e3)) (q (w 0x1f4c44d830d12e2 0x5841c98b4492e3 0x271a4b8c30d12e2 0x25c41b349f1852e) (w 0x26407243678452 0x1adc298825f0cee 0x5841e1866f0d72 0x2a2a33bc3930616)))))) (q (q (q (q (q (w 0x88c163896f0faa 0x115c22a86ba92df 0x191c17d80c712de 0xe4c1e183bf0cee) (w 0x19de33781610616 0x1a842ec8af11145 0x2b0c39087970f46 0x242443f843b0882)) (q (w 0x190c31986830d26 0x226c44b834f09b6 0x1ff24b7c3671036 0x225c2fb842909e6) (w 0x1ae435b84c91136 0x8a433b896f0cde 0x184c2fd88a492e3 0x14fa578c59b0b42))) (q (q (w 0x16c43094b418d66 0x228c2358b411693 0x1e8c35085d10bb2 0x1a2c56187210f2e) (w 0xe7459f895b10fe 0xd3c26d89710746 0x19dc40d87d31136 0x256a33bc3670452)) (q (w 0x1ae429f86b504d6 0x227c232866d0a26 0x25c63e9889b0972 0x11042ef84c90851) (w 0x19ac2fd8af10d6a 0x168445188a508ca 0x19844b8867f0b46 0x226c40d886912de)))) (q (q (q (w 0x19dc1b38229112e 0xe401f840a92df 0x58429f85171516 0x287c28b86ba92e3) (w 0x25c430d4af19516 0x115429f4b418b36 0x1aea5a0c1611682 0x11945a04b4b943e)) (q (w 0xf341e784029683 0x13242208429169f 0x11944b8853f0c3a 0x5845a084570bee) (w 0x1a2c4414b418b36 0x10a41e086a106aa 0x1acc2e8844109fa 0x25c429f861d0992))) (q (q (w 0x115c0b084db08ca 0x25943f946a18bee 0x191435a4b51903e 0x2d5e151895296ab) (w 0x24e423585311695 0xfc2cb49398bf6 0x17b43094b4b807a 0x24e420b84510842)) (q (w 0x2d662fd866b1696 0x2d6e0c581831055 0xb225aec5d90da9 0x2c925afcb090daa) (w 0x2d6449c854708a6 0x19ac2fd85ab1696 0x1aec1b582da9273 0x1154438882311ae))))) (q (q (q (q (w 0x11944b84b4b88ae 0x2d64350861a96b3 0x23a2350cb4b08ca 0x1974289867f0972) (w 0x2d744cf88f50a7e 0x1ca43d186a10b62 0x1c7439087ad0f2e 0x148c26d847f0592)) (q (w 0x24e4232834f1682 0x8a44b783670cee 0x132435e46a18446 0x25c429f861b0c3a) (w 0x208c40f899b0b62 0x1194291818316b6 0xf041aa87f88d7b 0xe3429f85171516))) (q (q (w 0x21c43e5886702c2 0x1af435082a3054a 0x25bc33b836708ca 0x24243bc42298452) (w 0x144c29f843508ce 0xe3c04243678cda 0x4d44e346778722 0x25ca350c3bf078a)) (q (w 0x163c25986bd8bde 0x1de633883f30a8e 0x24e621d84350805 0x119c301891b0965) (w 0x102c58184290a62 0x19c41f9858d1272 0x25be02a80e29237 0x12aa4b8c65b15b9)))) (q (q (q (w 0x13dc4b9c4cb0992 0x266e33883f31272 0x267e1b585ef0d51 0x271e0a9816109f1) (w 0xa743df8a63104d 0x298e22a82990512 0x2b7627c8b0b1051 0x187422085c30851)) (q (w 0x14545454b038c36 0x115447587ed1617 0x2d0e3428b429683 0x7d625e84f303e9) (w 0x177c3f48b0b11d1 0x7d421485f50c26 0x12e42cd8b031682 0x1684264845508ca))) (q (q (w 0x2d3c5818a630b46 0x119429f84550992 0x20a20fac4b90b36 0x23c42d08add062a) (w 0x7d4473899b14c7 0x19f42cd84bd0972 0x7d623f89c70cf6 0x2b0256ec0c301b5)) (q (w 0x21f44e38b0b8616 0x196c32f866111da 0x7d623f81f51683 0xbec17c80c71435) (w 0x10ec22085729437 0x227c06584ae8ae7 0x15ec317846d08de 0x15ee35586a90a02))))))) (q (q (q (q (q (q (w 0x15425c8753113d 0x7d445384a9061a 0x32c3bc4b4b8452 0x168444f88a3114a) (w 0x19ec25c859b0b46 0x196c5a5881b0952 0x1a7c3ce87ad0f56 0x229c26d834f0d0a)) (q (w 0xb925a5c22903ea 0x246c05d88a50afa 0x15431787fd1476 0x206c24188a1113e) (w 0xb2c25e84b90b36 0xa8c254867b12a6 0x1e3c3938b4b10d2 0x1ea43d687450e52))) (q (q (w 0x1a1432d869f0f3a 0x225c44d87d3114e 0x136c1a7822903ea 0x8a62f3861c83eb) (w 0x16744da88a308ca 0x227c02a891b114a 0x225c25e84b91142 0x7d441b87d31136)) (q (w 0x21a4330867d0b36 0x15f606284ae8907 0x1840808a13066d 0x246e34a84288e53) (w 0x120e43484831419 0x2932385c70b03d5 0x84c2e74b4b897a 0xf942b880190c66)))) (q (q (q (w 0x84e2f38ac91532 0x18ec2b8822f0b9d 0x4c0eb85910c62 0x17d430b82830426) (w 0x179c27b842908ca 0xa0c0eb42138a8e 0x227a54cc6170b22 0x17f40eb8abd1356)) (q (w 0x15bc0cb86311532 0x1f4c21d84350ae6 0x20dc2f3859b0cc2 0x1684452854703ea) (w 0x21a450685a31146 0x12aa2b9c4831036 0x12e444f867107e6 0x84c26584c90cfa))) (q (q (w 0x226c44b847f0ae6 0x22942cd86610fa6 0x28342d188a30b42 0x20dc241881b10d2) (w 0x290435c421383ea 0x19fa241c66d0a26 0x290633085738b46 0x1aea54cc3150789)) (q (w 0x58c4a48a1f0bfe 0x178430c45338a66 0x24345814ac98bee 0x20140ad853e921b) (w 0x2022402c46508aa 0x2b244b2853306ce 0x14d25acc29308ca 0x11fc03b807f138e))))) (q (q (q (q (w 0x14fc28988b28a6b 0x14d4232853316b2 0x20ec48645358972 0xa74578490d907e) (w 0x13ac4b285f7121a 0x119441f87c31076 0xd9c42184b90fea 0x21b44b287f886cf)) (q (w 0x11941498ac9100a 0x16ac2fd861a921b 0x220c4b287fa95e3 0x2d661c683c09107) (w 0x14d433e4b5d86a6 0x1194402890d0cc2 0x14cc33083668a6b 0x20ec3e1883f1066))) (q (q (w 0x28dc58143678a6a 0x14fc26485151516 0x12a425c8843138e 0x20ec3e1883f0cb6) (w 0xd9c232847f1096 0xfbe1e683ee8a6b 0x13f2486c315040d 0x2d86051844300b6)) (q (w 0x28dc581cb4f1605 0x271c5a0853f0992 0x18625a7c29308ca 0x20145a74b638bd2) (w 0xd9e23f83670a6a 0x254229ac05b0215 0x198443a495188d2 0x107c27b4b4f8cbe)))) (q (q (q (w 0x133c199441f882e 0x1845094b65899a 0x2d9e2678b650216 0x42c522ca450485) (w 0x13e45b384f70886 0x27ba5b4c41f0dd6 0x12e44734a7794ee 0x2db633e8b6b897a)) (q (w 0x298a5b7c2a305b5 0x11fc33e867b097a 0x298c2d5899a94c7 0x107c50f8b4116da) (w 0x110427b499b88fe 0x1bac27c8b6716d2 0xd844cd83c094c7 0x13e44e3829312a2))) (q (q (w 0x2d2c3e54b4188fe 0x2d061b38b410fca 0x2d9e4198b4b1089 0xf025a0c3671682) (w 0x13e45b4c29306c2 0x1444cd847f138e 0x2d9c1b38b410072 0x196c573436786ce)) (q (w 0xcd4323832e9337 0x51c042820d065f 0xd8420f8a6301fe 0x17ec548433589f2) (w 0x298e526883289f3 0x372373c7890dcd 0x19c45424a918082 0x2b9e342869e950b)))))) (q (q (q (q (q (w 0x12b6256863f0965 0x12ce22a84510a7d 0x2d0606485150959 0x84a5b3c6010d6d) (w 0x15da109c1f506ce 0x1bea1b3c5e7033e 0x2db603a86e10f32 0x15da5b8c5fb0c29)) (q (w 0x2dd62cd8b738bce 0xcd61e081570669 0x1ada5bbc1bb0409 0xccc32082c31676) (w 0xa2454580ed065e 0x2de6349838d06aa 0x1a54121835b0e51 0x372394c965042a))) (q (q (w 0x11ac5644b7b9596 0xd545bc8b5896fb 0x2de6254884a96b3 0x6421a802316c1) (w 0x3fc07784f7048e 0xa5402d8211155e 0x2954198833316ca 0xaf41ad8693073a)) (q (w 0x2dca5b0c41f0dd6 0x122c4518b6587aa 0x188c0be859b0ab2 0x12f433e822d0d02) (w 0x1e5c3ab8345054a 0x21fc2acc9ef0f46 0x11fc10984db16c2 0x22823abc8a10fa6)))) (q (q (q (w 0x1d5c453865b1486 0x2d861f988a48eaf 0x11fc1b083870669 0xc2c17b43358526) (w 0xe1c19a803b007a 0x133c5574335857a 0x5f40858247047a 0x196c4498345045a)) (q (w 0x19dc0ab867d00b6 0x107c37584db0726 0x1862116c36108fe 0xf02375c4350882) (w 0xd84116847f138e 0x14433b422d866a 0x29ac18583bb01c6 0x8b425e8b6b0196))) (q (q (w 0x1d5c1b0847f083e 0x17ec2cb422d8426 0x1fc434087ed0b36 0x19f425486590cba) (w 0xf401f87e5097a 0xcd4149822c866b 0x2df459f422d8eae 0x8240be823e866b)) (q (w 0x1ccc393831d0592 0x1e743d487ad0e8a 0xa94345834513de 0x225c26d872910fe) (w 0x90220fc7d31136 0xc74164820902fa 0x1eb43a287330e4e 0x21fc3ce87a9054a))))) (q (q (q (q (w 0xcec1ad81090d3e 0xcd4453841f0d0a 0x25943e984db0bc2 0x84c1b5889b112e) (w 0x14c430c441f845a 0x172c04280c70276 0x55402d8101041e 0xb240be8247047e)) (q (w 0x1ca443f8345054a 0x225c4b285e10fa6 0x17dc35b413b9136 0x229c3378909041f) (w 0x242653b87208eaf 0x136c394813b10fe 0x225c4b285e10fa6 0x119430b413b9136))) (q (q (w 0x1ca632d867b0b36 0x173439489e1114d 0xb240be82410b96 0x27bc3d487450e4e) (w 0xd6c084887f054a 0x136c2f0813b0676 0x226c44b89650426 0xcc2084c41f045a)) (q (w 0xaf409dc695042a 0x17361ad813a883f 0x1540724729857a 0x19ec2bd8b6093c3) (w 0x1e3c3d58675095a 0x1e7425c87ad113e 0x21fc4f782a50cfa 0x4e409a86850cb6)))) (q (q (q (w 0x2cfc04288a70736 0x1f4c44d821309b6 0x42412e829506d6 0x227c3bc88a48af7) (w 0x19ec25c859b0b42 0x1d5c53bc65b0952 0xb240c388a3018e 0x1eb43a287ab0e4e)) (q (w 0x27bc042879d0f52 0x26d414a82831036 0x1f4c27981f509b6 0xd1434582a50212) (w 0x25942bd872910fe 0x84c116889b112e 0x15ee18583c48213 0x1f3a394c15b06c2))) (q (q (w 0x32c2564757910e 0x42414987288f9f 0x228a084c213045a 0x1eac53b867b0b46) (w 0x1e7444f87ad0196 0x196c254869f0972 0x191c17d422d8d0a 0x1fc433783008e53)) (q (w 0x1ae24b2c03b007a 0xbea53bc4cd0992 0x1e7a557c67501a2 0xc10541098212) (w 0x1e6c37b870f01d2 0x48c26380750dc6 0x1aa459585c104a2 0x1ccc3d58a73063e))))))))) (q (q (q (q (q (q (q (q (w 0xd144f7879d0f5a 0x21c342865b054a 0xe1c33b884b106a 0x20f43e0836b0726) (w 0x37a001c83f0f86 0xc2c54586e3818e 0x1f0c41f847f138e 0x11fc4e3830b0786)) (q (w 0x42441b84db0006 0x2692001c1f50426 0x1bf2084c8a114d6 0x4220fac7190f12) (w 0x1642084c0031696 0x1e1a109c4af0c92 0x10542f9874b0f36 0x42608488688def))) (q (q (w 0x2c237ec05112a1 0x3b4387c0c108fa 0x284c04280190852 0x1841068211042a) (w 0xd6c123823f159a 0x1d2e34a83308e33 0xd6c123805b0e31 0x3c411c832e8e33)) (q (w 0xd6c2f485e10852 0xcc4078891a8473 0x2ca23c3ca13065e 0x2914088491b86b6) (w 0x8d43c3495186b6 0x246c4a8806500c2 0xcc238cc35b0e32 0x8e438c49518422)))) (q (q (q (w 0x8862e582208473 0x1c6614a82830109 0x19411980610f0d 0x1eb44ac423386b6) (w 0x256607687188f0f 0x144c54749c78222 0x42608487fc9427 0xe641cd891b0109)) (q (w 0x225c00187fd0472 0x8e608487d31136 0x295434984a9114d 0xd6c5358151097a) (w 0x1ff415e87d31136 0x156211cc2390212 0x2d8c214455989c2 0xcd4498850f0d66))) (q (q (w 0x1ec03c846b0752 0x1c7428086dc866b 0x12a4243893b1492 0xcd459f88a70cb6) (w 0x1f4c44d88970006 0x1564450868b0212 0xcd61b5823910fe 0x12e426381230a11)) (q (w 0x229c32d84a91656 0x16c39d8b3f0ed6 0x2cc002810d0d9e 0xb240738167016a) (w 0x1c9c18f831d1276 0x1eb43a287330f56 0xcd44f7879d0f52 0x22543e8800306d6))))) (q (q (q (q (w 0x4243e9889b1132 0x15641a2868b054a 0xc02091c23910fe 0x12b4326864513da) (w 0x2294065851312fe 0x197c32e88a7113e 0x177219ac6590cb6 0x10543a487990f0a)) (q (w 0x1a742de8555082b 0x1e3c3d1862f0cf6 0x1c7439087ad0f2e 0x19f424384811276) (w 0x226444a84df09ca 0x131e1a2868b054a 0x206c1168483114d 0x227c06580df061a))) (q (q (w 0xcd4263867d0972 0xd1408482230246 0x8e443f85591142 0x29ac3fe41238ffa) (w 0x21fc091822d8ab2 0x33c17d41238472 0xcd62f482428473 0x1f4c44d839b0e31)) (q (w 0x21fa241c1230212 0x1c62263c4830ab2 0x4e429d45bd874a 0x16f412e80030752) (w 0x48c08487d31136 0x120e26388a10906 0x271a263c54b02f5 0xd6c3e981230466)))) (q (q (q (w 0x225c241889b0006 0x228400189a48467 0x1ff4119887f0ab2 0xbe406b83008467) (w 0x29541cc825b0c76 0x21fc04282bd06b6 0x1f4c44d822d028a 0x48c119809d0212)) (q (w 0x48e04e89d28213 0x2762084c1090ff9 0x1cca116c3611652 0xc7c38e82338f5a) (w 0x1a2c1a2893b0907 0x156643b888d0546 0x290a2dec3611651 0x168c33d45dd9336))) (q (q (w 0x1564073810e8c77 0x1b3e3a287388ab3 0x27bc07387a9063e 0x15641a28487021e) (w 0x223452682a30d0a 0xd842ee887711e6 0x16f450f822d06d6 0xc4d280030212)) (q (w 0x15662d18a0c845b 0x4241b0822d0781 0x8b608483610af6 0x2d2c2bdc539119d) (w 0x15ea2dec45108aa 0xe4c46d84a9097a 0x16f4438830b0776 0xc116845508a2)))))) (q (q (q (q (q (w 0x8fa084c10906c2 0x1b0c379422d8ba2 0x1d22bdc0bf000a 0xfcc58245bd8dce) (w 0x19c41f9858e8bbb 0x426084879e8d87 0x1aba36ec3930785 0x99459d46af88aa)) (q (w 0x182622b86088dcf 0x14721fac3cf07e9 0x1154290451d88aa 0x147e22a851e8a43) (w 0x772379cb6b1201 0xf40eb41dd807a 0x76601e81d883af 0x252a0edc03d03b5))) (q (q (w 0xec069472184c2 0x1c9e32a896681a7 0x2a32376c4550dd9 0x115c54147338ca2) (w 0x1d262d68b348e73 0x2fa3b5c6531281 0xc402140bf8066 0xf661e383d88087)) (q (w 0x142a284c44d0a11 0x113c2f9450b889a 0x70601a81c08be7 0x27323c2c055132d) (w 0x16cc50b478f8612 0x1eb61558a668f57 0x29ea480c2bd1461 0x167453e491b879e)))) (q (q (q (w 0x220e44388829263 0x13fa443c1611349 0x208c5a844ff8cd6 0x252e2db893c9283) (w 0x244a4cbc29316b9 0x19c453a49c78cba 0x274e25d8af4939b 0x26f247fc4bd11fd)) (q (w 0x196c56849bd93ba 0x27b61ad8a6e93bb 0x1bda50bc4b915e9 0xaf452a46f7889e) (w 0x1d463a88b029463 0x2d6250dc30d1435 0xec3504997932e 0x1de62d387788d43))) (q (q (w 0x12364c6c90009 0x1b9403a40058d9a 0x1b8637080748d9b 0x18ba03ac6e900e9) (w 0x1e4c31746e58f22 0x1ba63c687828c5f 0x1cd23b0c7730ec1 0x1e8437247358f42)) (q (w 0x18be3cb862e8dcb 0x1b82386c7450e19 0x1e6c52c46e18f32 0x1c063ca87008e8b) (w 0x1bfa364c7890d91 0x1da400246ff8ed2 0x1d63b48074800b 0x1c1237cc73b0df1))))) (q (q (q (q (w 0xf4c00c47058e76 0xf361e6801887a7 0x6220cc4190031 0xf3c00c43d187a2) (w 0x108e2118018879f 0x6239dc8a90031 0x20ec00c47699156 0x1e0e40f80188ee7)) (q (w 0x623c4c8c30031 0x200400c478d9176 0x1e4e45f80188f23 0x623cac8b30031) (w 0x225c00c479790aa 0x1e6e43680188f33 0x10a200cc8b70031 0x342144015802a))) (q (q (w 0x5e00b8428801b 0x1da2214c7d50851 0x114c1fa47698fb2 0x1c8601e872087eb) (w 0x1cea1e7c03f079d 0x1f64214473b8fae 0x1e86229891a8853 0x1e0a3b9c7c30ee5)) (q (w 0x1fc43c447838f7e 0x1e363f4878c8f13 0x1e4a3c8c7bb0f21 0x1f843ca47938fda) (w 0x1eee3ee88ae8f2b 0x1e623cbc7c70f2d 0x1f2c3cd47998fa6 0x663f280188f37)))) (q (q (q (w 0x6d23e1c35b1461 0x17842f38017001a 0x2120dac243047a 0x1da610682110ed2) (w 0x343eac0150f75 0x1f664638211042a 0x165a3eec0f70845 0xb822c9c5930c7a)) (q (w 0xa8c17148018546 0x18e43268498903f 0x18cc32284969077 0x21b6161833690ab) (w 0x276404280ed065d 0x30407980b0912f 0xcc2060c2c508ee 0xaf41ce80f38d26))) (q (q (w 0x1a5c3ee83329153 0x110421e84989157 0xa9c15486c4915f 0x22de32888fc9167) (w 0x22ee02884690145 0x22fe16282c30845 0x230e15e839d13f5 0x23f632885490c9d)) (q (w 0x23b248dc4bb1195 0x13624fdc8f30976 0x18cc1994a318d2e 0x233e48d88ce948b) (w 0x4ee162813b0029 0x5a48dc2930781 0x2123a5c2110e96 0x30406d8901009e))))))) (q (q (q (q (q (q (w 0x18d45164a558186 0x25561ad8954945b 0x2ec06e81f901bd 0x12520fcc1bb05ca) (w 0x8f252cc6330c8a 0x34a533c35b00b6 0x20a2537c12f015a 0x163a53ac8ef0b46)) (q (w 0xb8253dc66b0c02 0x5c3ea4a7d8cce 0x1d3e13a874e8fab 0x163c541c6490955) (w 0x5c3b94a8d87e6 0x1c441054a8f802a 0x82e2e08005800a 0x11e423d801707a1))) (q (q (w 0x1c4625684af007e 0x2b3639f890f12a5 0x1e62568c96d0d51 0x2bd600b8015001a) (w 0x5c00a800d0f2d 0x2a3e0068a8e9607 0x28e2582c1730c9d 0x25a42504a398cca)) (q (w 0x61442149698d4e 0x99c0ec4b3591d2 0x34428f84aa9677 0x3400a879a81a3) (w 0x15825a8c871002e 0x21645814b59830a 0x34606884b090b3 0x2bd2581c9b10761)))) (q (q (q (w 0x343ea4af59136 0x150c0dd85908fab 0x13622a1c56103d6 0x15ba26cc0e70a02) (w 0x2a2a5aec3dd0b4e 0x1e041d94b618722 0x5c00a878296fb 0xdcc3554b7f801a)) (q (w 0x2e0e0d382d09703 0x2dfa5c2c5ef0b21 0xf2c3c34b7f9046 0x11343534b878792) (w 0x47c3554b89889e 0x1d9c2844b8b823a 0x9cc1b783b08a13 0xf441e9864e971b))) (q (q (w 0x2e462d18680971f 0x2e4e15a830305a9 0x2c623a7c3730e9d 0x22cc3a64b1986d6) (w 0x2e5e330884c972b 0x1f525ccc65b0cf5 0x2d841df47d5918e 0x193a463c303078a)) (q (w 0x1f9c4c54b6188f2 0x2baa5cdc8d11172 0xf1c2454aeb8a8e 0xaec3cd4b9d8792) (w 0x1124226852a973f 0xd7c1ae87f49743 0x139e36584e69747 0x2142365c2ab05b5))))) (q (q (q (q (w 0x16425d2c341068a 0x2e9e339854f03a6 0xdec1d84ba98b56 0xa4c084427384e6) (w 0x1ee43ff898a9757 0x17dc34786b48f73 0x2eb608c831e8fff 0x201a5d7c363100d)) (q (w 0x2eb41d94bb186be 0x14045954bad86e2 0x2ed61af87fa9767 0x194c2f381a915d5) (w 0x2ee61f98b46976f 0x239a5ddc8e711e2 0x2ee443d4bbd87e6 0x525dcc661169e))) (q (q (w 0x17d401283cd07ba 0x163c205858d0806 0x119455e83f303a6 0x1fc446d88ed0a8e) (w 0x196c32f89711336 0xd7c3cf4bbf8cb2 0x2f0e31b856e9783 0xb625dfcbbf11e5)) (q (w 0x11ec4fc4bc586c6 0x6b43b94bc7819e 0xaec15c81a91793 0x20c25e5c2d505a2) (w 0x202a5e6c7f706c2 0x14aa5e7c84506c2 0x1be458e49939326 0xc7418f85bf01d2)))) (q (q (q (w 0x1be613481d681d3 0xf125acc5d916b1 0xb225e8c29306ba 0x2f5634e8bd38eb2) (w 0x2f5e33285030d4d 0x176449187a50d39 0x259c4d047a596b2 0x20d416881a7032a)) (q (w 0xcec1a5834d109e 0x181630286b697b3 0x26e24c2c9850d45 0x118c5b149b98c6a) (w 0xb041e64463852a 0x86c0bd4b63857e 0x19d4065897c97b7 0xad418382fc97bb))) (q (q (w 0xbec0ea890697bf 0x241e185867705f2 0x14ec2a085171221 0x28ae2778a2a9223) (w 0x2622397c6e90e5d 0x10325f0c64d0c72 0xd5c1694be388ca 0xb8a5f2c19b056e)) (q (w 0x2a925f3c2a306f2 0x5d410e4aa58536 0xb14077833297d3 0x2546161895097d7) (w 0x2f625f4c26117d1 0xd044274bd98682 0x4fc1d94bed8696 0x18bc3d14bef86ee)))))) (q (q (q (q (q (w 0x2fce345886697e3 0x12525fac1a31641 0x151c2ca4bf78c9a 0x6840c889a097f3) (w 0x55c14b83c497f7 0x18ae315856497fb 0x3825ffc3e3092d 0x193a600c497004a)) (q (w 0x2ec2564c038a9a 0x128623784a0980b 0x2aba3aac7550915 0x12c4591864d0272) (w 0xfec06e4aaf895a 0x302658083bc980f 0xafc33981d30601 0x30361a683b09817))) (q (q (w 0x303e53c8379126d 0x3046324863d15c1 0x80a609c6210cf1 0x1a7a60ac0250056) (w 0x5f45b249839306 0x51c33b8c0896cb 0x5044c54c0982ae 0xec41da8bef06ea)) (q (w 0xb840f082c8982f 0x1374344869e83c3 0x306e31f84969833 0x6ec2f78ad11001) (w 0x2b4633385950b1e 0x258c36d81e10761 0xb9a0f0c2a30e86 0x268260ec6a912da)))) (q (q (q (w 0xb4a4d0c2b90576 0x130c2734c1f8676 0x2dde5bb82e49843 0x1a1e34385d50d39) (w 0xb22611c28f0c29 0x168433d4c258546 0x1ada614c65d184f 0x17ec33586b50272)) (q (w 0x29863288a609857 0x2d1a616c3f317b9 0x54c54c4b478b4a 0x2bc46158a88985f) (w 0x2af437c86c29513 0x110c0344c318a8e 0x2242221c10f0216 0x51c0424c338b3a))) (q (q (w 0x30de55e888a986b 0x164261cc31305a1 0x1b0a61dc5f50a9a 0x30d261ec5f50a9a) (w 0x1c043664c3582ae 0x3840948aa4987f 0xc340e6820501ca 0x39409480e09883)) (q (w 0x311618689049887 0x311e18680c701c5 0x1ada4fec30d13f9 0xf62624c607072a) (w 0x222a1ecc6c10e8e 0x19cc48346c18976 0x241e3358c488e8f 0x382624cb0713ed))))) (q (q (q (q (w 0x31c17f4c4b8186 0xa5c1428677010a 0x19545e24297862a 0x20cc0c1881685ff) (w 0x313618882d4978b 0x2d5425a4c4f8576 0x114c22a84570cda 0x1a443368b6096ab)) (q (w 0x98c133817a96c3 0x16bc1f9859698a3 0x120c55845978ce2 0xbda241c2a50d16) (w 0x1d5429542f793aa 0x275615b8a568eab 0x6940c983cf0b29 0xb045744a578a8e))) (q (q (w 0x7fc04c820295d3 0x315615f83ce98a7 0x1a7a1f7c02507dd 0x74c17e4c5789c2) (w 0x2aa434f4c59857e 0x316e155834105b6 0x1b1a62ec0630219 0xebc18e81670496)) (q (w 0x14c10346c78282 0x318602a820698bf 0x1ad2631c5c30c11 0xb42632c45708aa) (w 0xaec3cc4c6786c6 0x31ae2ff86b698d3 0x98c10e4c6d872a 0x2e4e1af8b9298df)))) (q (q (q (w 0xb52638c34d13ed 0xae44e14c7386b2 0x6440d087889387 0x1340d2820698eb) (w 0xdec2f886a898ef 0x1af425545f18cc6 0x20c235ec3f30d86 0xbf263cc345068e)) (q (w 0xf942034c7b839a 0xafc3b2404d809a 0x31f60ce82068ecb 0x31fe0ff80230409) (w 0x32060e483a305f1 0x320e01d803d05f9 0x136c2af89eb0d45 0x27ae24b849507aa))) (q (q (w 0x32160c881a107a1 0x11dc642864d05ad 0x1ad409c851c990f 0x15c0854c898d6e) (w 0xef41ca8c349917 0xe7435b4c8d878a 0x1a143534c8f8d26 0xbf409a82f89923)) (q (w 0xd6c07781129927 0x153c0e38590992b 0x326632684aa992f 0xbe264dc54f07a5) (w 0x327615e81c90732 0x2a7a5fcc5a917f1 0x16d45534a9f8b6a 0x18f43188570954f)))))))) (q (q (q (q (q (q (q (w 0x22ac6378336993f 0xb140098009084e 0x134428f40f781ee 0x18c44c448ab8272) (w 0x543c44c6f8c7e 0x1a8a650c8db002e 0xdb462d4ca38eb2 0x24b44004c5b8d16)) (q (w 0x329610a8336925b 0x3004653cc4301a5 0x32a60d082d69803 0x32ae103825b03b9) (w 0x328646d800d1941 0x1e821fac03f07e9 0xadc4d047a1807e 0x2a3e41f8a8e9343))) (q (q (w 0x2f3253dc54d14f5 0x16ac61e4bcd9746 0x2ba633a8ae8987b 0x2bca57dc47b15f5) (w 0x151c5ae4af38bca 0x2f6e1618bda96bb 0x2b825e5c6531795 0x19b44e04ae18cea)) (q (w 0x32063378c809383 0x132656c5b518ed 0x1a5c07b404d8b6a 0x32be32f8a2881ef) (w 0x13e2618c5a71861 0x16a452b44f98cd6 0x274664189d094af 0x225a3a5c2c30e95)))) (q (q (q (w 0x19d4068489786aa 0x1ee640187b881a3 0xf625dccbb91335 0x195424a43d9878e) (w 0x29561868a549963 0x24424b4c66512d1 0xd8460444b38966 0x30262d68c409223)) (q (w 0x116a35ec6710d79 0x14b4295808d085a 0x128c092844f0066 0x1e9c3b88a3904ae) (w 0x140c3d18a690916 0x12dc0dc846f0cca 0x1a7c3ce897917ae 0x164a046c4e10d0a))) (q (q (w 0x164a216c45308ae 0x2f6a22dc03d007e 0x3c07b44a38aa2 0x14ae32e8bb881ef) (w 0x3132296c00f14a9 0x36a3d3c6310c82 0x26e252ac315009e 0x2f5e5308bb987c2)) (q (w 0x2f6e32889b90add 0x28c25e1c6491785 0x17d42e74a3181e2 0x42a620c2150bc2) (w 0x3c40894c4d8266 0x2e160dd8b849967 0x2cda5f3c66717cd 0x2cde161854f031e))))) (q (q (q (q (w 0xbea5b6cb6d0285 0x241c0eb4cb58616 0x163c321854f13c6 0x1a62483c66b0b26) (w 0x1a665c784250846 0x1a8a65bc05b0485 0xde443c4cb989c6 0x11ec2be4cbb91ee)) (q (w 0x1a5c07883328afb 0x32fe1d68002997b 0x330627a84ed16a1 0x15c2661cc3d10f5) (w 0x1a544364cc58bbe 0x32fe65f887290db 0x178410a8cb713b1 0x219c419829316d2))) (q (q (w 0x1f2c4388345069e 0x30f42d0887a996f 0x23ec617867b102e 0x330443e899b0952) (w 0x11a430c4cc789e2 0x330414e8cc70bee 0xf041cb8cc69993 0x30a443d4ccb82a6)) (q (w 0x23ec064847313f2 0xa4c40b883306fe 0x13c426d8ccb0532 0xa944b1894e9997) (w 0x20cc43c88670f52 0x17842ef89970d46 0x2a2c6648cc70ba2 0x1f2c4388ccb010a)))) (q (q (q (w 0x54c6608cb709b6 0x83e347820e996f 0xa241e08395198d 0x32de0a98cbf196e) (w 0x1a265fc3110789 0x4c4168810b004e 0xa4c14e8cc78772 0x1f2c4388cbf1516)) (q (w 0x332627a8cb7109a 0x3324665c311077d 0x287a664ccb7109a 0x33361e283bf053a) (w 0x12a2664c1531991 0x33464398ccf897a 0x1a9a669c8771992 0x2e7a12bc6ab04ae))) (q (q (w 0x1841234b9f8572 0x33340a38a8a99ab 0x17ec35d4cd7991a 0x19745a7887b0a36) (w 0x21c454583b91486 0x196452143b98f96 0x13dc26484cd0d6a 0x336643b88730dd6)) (q (w 0x21ec66dc65d1485 0x335c1dc8cd90bf6 0x21c443b8cd310fa 0xee666488730f96) (w 0x56c65b8cbf1099 0x331c6654cc98772 0x1f2c5458293053a 0x56c2798cc910e2)))))) (q (q (q (q (q (w 0xee665b884d0772 0x84087812f01b9 0x21ca097c3b9022a 0x266c65bca430926) (w 0x32dc29d8876998f 0x276407d84d31336 0x4bc54583c1143e 0x21c403480090052)) (q (w 0xee408781150f96 0xf041358618825f 0x1f2c4388a8b010a 0x332e0cc82d89993) (w 0x17ec43d865d196d 0x14f443b8cc70d76 0x43c66481330262 0x4bc21c8445087e))) (q (q (w 0x27da097c3b9022a 0x2f1221cc9190f46 0x168c4944445985e 0x19442d18878996f) (w 0x19ec18a8495102e 0x23ea663c6a51336 0x266c33e8cc708e6 0xee452188730d4a)) (q (w 0x394352899b10ee 0xee40978115011e 0xee408a80950a82 0x248c4984095825e) (w 0xd1c2228482998f 0xc4442644459066 0xdac66b80e7088a 0x265c433829d0782)))) (q (q (q (w 0xee408788710f96 0x25604a887d025e 0x4be04a831117a1 0xb2434e817d0459) (w 0x8cc13189190f3a 0x4c418f80850e6e 0x39c1a282a506d6 0xa4c3e5887116d2)) (q (w 0x219c097884d17e6 0x43c04a811500b6 0x17845a840e78772 0x44448580f10bd2) (w 0x1f2c43889d900b6 0x39c04a82930772 0x29e204ac0951236 0x10dc30a40e797a6))) (q (q (w 0xfb441d412f8c36 0x2560a98094845b 0x3c434b88bf147d 0xadc16a43b986b6) (w 0x24cc53282ca888b 0xe0453e4483921e 0x44c04880689217 0x187c34e491b821e)) (q (w 0xf6c27a8490947f 0x17ae2f5801694cb 0x6d217fc19505fd 0x2120dac2430bd2) (w 0x15444368c510262 0x2ce45338065002e 0xee41ad82c3031e 0x2da610880110016))))) (q (q (q (q (w 0x3144135823b0b9d 0x1a5409887c30756 0x2764525855110da 0xb0c032805b002e) (w 0x4400583b906b6 0x178c2f5423b8422 0x21b427a80168bd7 0x2c1dc835b0222)) (q (w 0x28e2664c2110022 0x2da40da4cd38d0a 0x2c1dc871916d3 0xcdc098823b0022) (w 0xb0c108835b0662 0xbfc0918b6899af 0xee4108823b0586 0x2da61ad80110016))) (q (q (w 0x2da4664832b19ad 0x2da616182ff0476 0x4459c828d1469 0xb0c17f81b4946b) (w 0x84419780ed146a 0xee45b4874b00ca 0x1c641ad80110016 0xd6c5b4832f01da)) (q (w 0x2cda17fc2110022 0x8ec3a54a35838e 0x2c1dc835b00ca 0xd2c434423b8022) (w 0x25664ac832e8e97 0xb8259bcb3d0d55 0x238259cc62d0c42 0x2ad259ec8250b46)))) (q (q (q (w 0x1c8c48c89230f46 0xb9c31282de96d3 0x23d40c3886285bf 0xee42f0801685cf) (w 0x90a664c0110016 0x21b40768cc90e32 0xee4108823b002e 0xee61ad80110016)) (q (w 0x42a0edc25b03b5 0x8ec0ca8cd70656 0xcae008812306b6 0x8ec19585e90489) (w 0xcae1dc835b0422 0xd6c108823b0669 0xcac4ac423b8772 0x8441ad80110476))) (q (q (w 0x21842d188148477 0x303449a89f68657 0x3b42214335869a 0x8ec008800b010a) (w 0x324c64e808490db 0x2a8c49a8a7892b3 0x335e02a82009993 0x244a66cc6a50755)) (q (w 0x24942b04cdd8cc6 0x337e4b18a7e924b 0x1c8a632c66f18c9 0x1544e44cc7998e) (w 0x108420b85ed0b66 0x10862a38ad0882f 0x2726151837914f9 0x262a53ec5b70c35))))))) (q (q (q (q (q (q (w 0x2d1c46b427984f2 0x114c32d865d11b6 0x105e20b882299c3 0x29f2671c0a705c9) (w 0x208c147845708a2 0xd2c53c4417882e 0x9d41a68cc89047 0x19f440288ce99cb)) (q (w 0x235c2a3858f0ce2 0x33842298457184e 0x2d1c61488d6900b 0x19cc5a648cf88a6) (w 0x3324614887111ae 0x9d41a688cf11b6 0x179c41f88051136 0x105c2e8845308ae))) (q (q (w 0x20fe2d18b98900b 0x226e20b880511a6 0x232c467c65f0cf5 0x1afc0eb82f3096a) (w 0x19ac32186490a9e 0x271c46b8b25085a 0x115422b889b11b6 0x168c0ef84530106)) (q (w 0x20e20b880511a6 0x166220bc2230bd9 0x31945aa864305e6 0x235c43888cb0d76) (w 0x1974330865f11b6 0x115422b86590cb6 0x20c216ca3708a6 0x114e1c383be8107)))) (q (q (q (w 0x28da22ac6551725 0xaac48544b58cc2 0x21c60cd8b20900b 0xb7a44dc19d19a9) (w 0x50436848cb837e 0x235e541859891a7 0x236e32981a91635 0xb52485c67515bd)) (q (w 0x184a51bc2b5060e 0x10b4041845108ae 0x10b606182fc8107 0xb5a228c5a11419) (w 0x2b7e15a8457860e 0x2caa5a6c65505a9 0x1d0c5514b5592f2 0x31960ba81d69727))) (q (q (w 0x6b466ac47707a1 0xaac1704ce18332 0x33a6239849699cf 0x33ae18581530775) (w 0x2bb2676c65505b1 0x1840894aed8ca6 0x33c60d082d099df 0x2b6633a82bd15b1)) (q (w 0xcfc679c36d0761 0x33de19e83b299eb 0x258406884c91459 0xbf2068c64907e6) (w 0xdcc67b4cf9857a 0x33ee1f0849299ef 0x33f62d584650805 0x13ac67fc4791461))))) (q (q (q (q (w 0x25f417685949a03 0x3102068c0d107e6 0xb22176c54d0d2a 0x2841024b439686) (w 0xd2c3fe4c418136 0x34161f484929a07 0x11c1ef84610819 0xd2c1a78836808f)) (q (w 0x45426780fa88c3 0x4d42574d078216 0xd2c4524d098272 0x151c2f38a609a17) (w 0x21604180849a1b 0x1f0a4ecc08313b1 0x20c50847c38106 0x252604189489423))) (q (q (w 0x27b24adc08312b5 0x20c54549ed8106 0x2c8e0418b229517 0x1c624e8c08313a1) (w 0x20c50d47198106 0x265e04189969437 0x14ca350c0830d41 0x20c50f45338106)) (q (w 0x292e0418a4a943f 0x48a59fc083167d 0x20c33b41238106 0x5e04180168cef) (w 0x1c4244bc083112d 0x20c58047118106 0x14b6041852c9603 0x5209dc0830275)))) (q (q (q (w 0x20c00640158106 0x231e04188c6801b 0x1d1a552c0831549 0x20c61a47478106) (w 0x30260418c08986b 0x2a22557c083155d 0x20c4884a898106 0xa5e04182969223)) (q (w 0x333217fc08305fd 0x20c6464ccd8106 0x6d604181b4991b 0x27c22f5c0830bd5) (w 0x20c1dc49f18106 0x8ee041823a8773 0x2562436c08310d9 0x11cc45b40838106))) (q (q (w 0x67c2a3893e92b3 0x343e2fd8590927f 0x344601d803d05ed 0x146c689c5ff0109) (w 0x345659f86b90d6e 0x345e01d803f0961 0x29840be85d117a9 0x18942d385470e66)) (q (w 0xf8c2494bd58c3e 0x2f561a58bd49a33 0x2c9268dc2bd0c9d 0x16ac5924d1d8b36) (w 0x23741f98b469a3f 0x16ac3094d2191c6 0x2da41644d238bf6 0x23ac2328d229a4b)))))) (q (q (q (q (q (w 0x28ce15e8a329a4f 0x34124e0c5fb1381 0x16ac4834d0589ea 0x1e4a483c3f30bf6) (w 0x34a600a8017001a 0xf324f1c5fb13c5 0x10a4695c015002e 0x2d3a1f3c3ed07ce)) (q (w 0x8c20343ed93c6 0xf945ae84370aea 0x11e423d83d10faa 0xf41f985a70a8e) (w 0x340d74437957a 0x3400b801896bb 0x5c3ca4d2d802a 0x212697c00d002a))) (q (q (w 0x117429b4d3183aa 0x31561608c549a67 0x28c2532c47314c9 0x17dc35f4a318a32) (w 0x73462a8bf89a6b 0xe7415e83009a6f 0x23f634788fc9a73 0x34ee17c864707d9)) (q (w 0x7342ca8c7f18a9 0x191c4f14c7f8c96 0x197432f88ea9a7b 0x227419e88889a7f) (w 0x165e2fd85969a83 0x21fa6a1c34b1139 0x1fe25d2c34b174a 0x1c3c94d45812a)))) (q (q (q (w 0xd2c44f4d47801e 0x2e961638ba49a93 0x16bc1f98a830b29 0x352e2fd85929507) (w 0x1e862cc87a10b21 0x2b9a541c5131505 0x2c640f44d4d9266 0x1240704b198762)) (q (w 0x31fc09180da9a9f 0xc340e682f705fa 0x199c4344d518092 0x147435f4d53914e) (w 0x355e0a880e49aab 0x1b1a6acc0510109 0x1446ab46c7827e 0x75406380849aaf))) (q (q (w 0x320c59f82f905f6 0x188431285629ab7 0x35762398a9a8ac7 0x286a507c1c5141d) (w 0x16526afcc83167e 0x1a441f34d6183a6 0x184c05086149ac7 0xa540a886fc9acb)) (q (w 0x11940af853e8dfb 0x12bc3228d151acf 0x1e8268ac0cb0a26 0x2143258d698c0e) (w 0x35ae0e6830d1abe 0x315a6b6caa51209 0x13b41f34c578c3e 0x5400b878c9adf))))) (q (q (q (q (w 0x2a405c4d71801a 0x35d60a880849ae7 0x38267fc51919fd 0x146435a4d77818a) (w 0x16b46114d798d22 0x35ee02880e49847 0x35f60ae814b0109 0x18941a28bd313dd)) (q (w 0x35fe3498bea97a7 0x360634885190d7d 0x812583cb070d39 0x2126c1c1cd052e) (w 0x1a3c5b34d858a36 0x27fe06389fe96cf 0xbda6c3c64512fd 0x315a6c4c30d039a))) (q (q (w 0xbf26c5c65b163e 0x363e5578d8d98aa 0x1e225fccd8d17f1 0x2ba657482fd057e) (w 0x23b46c6c6511ab9 0x122a6c8c65b0cbe 0x29a442582c916ca 0x1ea43d1837f12c6)) (q (w 0x239425e8d8b09c2 0x188c3128b1f1b22 0x2fe25b2c5a50cb6 0x2fe618681cd1aa2) (w 0x2fe44178b65177d 0x32c3f886590b4a 0x196c32f88ed1336 0x1f0e37e87c296cb)))) (q (q (q (w 0x363a5dfc4db0925 0x23926c5c5ad1aa2 0x1a0426d84850926 0xf5448c87a30d3e) (w 0x61c58f85630592 0x23dc30f86250b46 0x2ba25b2c65b16ca 0xc340e685ad1aa2)) (q (w 0x20ba574c0cb0fe2 0x266c32c8ae916ca 0x363e32d865f11da 0xc2c32f8ac111d9) (w 0x2b0632d899b1b1e 0xc2c6be81d5139d 0x32c5608b65139f 0x266c3f8865f11da))) (q (q (w 0x2ba44174ac18cb6 0x19644cd88ed1582 0x2372560c65f0cb6 0x10da574c65f17aa) (w 0x169c55e8a7b03a6 0x21cc56083f3159e 0x18dc5674b658cc2 0x2ba46c6887316ca)) (q (w 0x363444e4ae98cc2 0x2ba632f8ae9113e 0x1a040be83d516e9 0x258c53482c90916) (w 0x1ea43d1884316cb 0x35242708c5706fe 0x188c3128b6b11ce 0x54406e4b758cbe)))))))))) (q (q (q (w 0x326c7c04517ab 0x146c1e88085008e 0x11e401e81d503a6 0x169c55e8a8514f6) (w 0x32c1f98acf178e 0x2ba45ba8ac1008f 0x1a042cd852a96eb 0x19845ba8877097a)) (q (w 0x2efc34f452b95d2 0x158c48c83d50f46 0x18941a585638592 0x61c2d18ae98c3e) (w 0x2dd43798b9096eb 0x2dd6295865f11d2 0xfcc6c8cc111a3d 0x61c2b14d939582))) (q (w 0x364c43c88730b46 0x198430f86250696 0x1a022b1cb750a56 0x2b041f98c111a3a) (w 0xd95897a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,121501739647029),(2,2150098839976533167854894152990724),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(33,145136608681988),(35,1148544913942175927),(38,1031438677166071941),(58,14942214005766452543494),(65,4989935807690343668851409366941830),(66,95668115996806),(70,572010484829167676),(74,869298094390616118),(92,25389877335258875740340228),(95,1252047977422446610),(96,117110539018387),(104,5152341175953073637112926468251831),(105,963870386419851410),(115,4685959416470888136740),(116,28683330126454147512456834814838543505086860214290),(121,9408695264887715545258),(123,986391685037916307),(132,53199119357142800555049013),(145,105015240040582),(151,130857454641328),(157,65893984296366659362726035),(216,1026919682631073957),(218,539798683283568282616250826892),(220,3383639),(224,10847144907794660253730),(235,819750800968704162),(236,1035923583082487970),(237,1035927981732987047),(238,1035927981531652258),(240,1072091739731173935371474346025),(250,2498849),(252,93697986771819781488566322),(261,2251510887994791519974630409420804),(263,140204243247294),(265,609138438975003869461639118998),(272,1076462577201275042),(276,1044961021591421101),(278,1031445275242553477),(281,3383611),(284,74356870862036485904154771),(285,102815948365981),(299,14093884496544902397999),(313,11806488200064943906857),(316,144294678971646624732516993322805295824902),(331,74356059173768196061970566),(360,103366442524836),(365,11437445230550093021225),(367,1396149973036613654),(371,8486529193584326156325),(374,129208119943341),(379,855785096552431766),(383,959369536578281629),(405,1026919682362122292),(407,855787295844155546),(410,4685927894022879576109),(435,1044961020786090153),(447,414379547786846249),(476,918837139931947165),(486,887298196832829572),(487,109412279795844),(488,950348591616016516),(489,1022406185653944452),(492,25390246427773483714920452),(499,1053968221517553861),(502,9408965504506669834359),(503,1026937276964839561),(506,15436792007),(522,269902968788186869195566759980),(523,1067481769849749549),(524,923326993851793540),(527,8670825501939333521581),(528,40878466961411726737831724805595258933),(529,986377388634980484),(530,1058434982672908420),(532,128657491853447),(534,9076626847213796245651),(539,4949487369053308801332858196344916),(540,1391682110624333869),(545,56825859922511189674950788),(546,1098981675722277045),(552,6912663593),(553,7121289991998519304352),(554,959372835784401053),(555,1098978926540505252),(557,130857454854279),(560,105564659490869),(561,130855642439825),(577,1878051626175340564),(585,14765695172),(589,869295895300309149),(592,103367511432038939215175750),(593,1058448727910678691),(594,103367511405016791560798230),(596,1040472),(598,122060220711062),(601,9408852908465986994310),(602,1908791),(611,8449410519962276364451),(620,9224362949183414198299),(627,262472305979671137239970709570),(636,1148545463832068286),(639,9408884439714182324393),(644,14462679751585358856222),(645,12913288357382577635358),(654,1008928926708973726),(655,1144037465621479582),(656,1144036915530088606),(661,69823915700442471447568425),(662,7859155249147243921555),(665,9408852909017017884806),(666,6936754982421794078865),(673,3969935580539473968679928356883916310154911780),(684,6778445865),(689,571996005079829805081154723881),(693,1108007568822427846),(697,64877964754985),(699,1062977070777794724),(701,212945635287622766310694371332),(702,135254830145683),(705,886458763938104537794700689430),(710,1108009218089869510),(713,1071984270166769830),(715,1148544913002274982),(734,14794640053176776130566),(742,8670825501388973645981),(750,1044962121572974761),(757,1067479020399337635),(760,14093884496543895527471),(761,1648378493627318318),(770,9408965512754416304303),(772,1144045712696983726),(789,13134568224771864559652),(791,15532708014095745040434),(797,7919673385),(827,869299743725060230),(835,208914390417453),(844,5152341179578190681795455718834308),(848,58337607600932823378354320),(854,1720444884026638398),(855,139653010940059),(861,140203706269886),(862,7748454942596971497850931870908534),(864,963872581348958266),(865,1071984270166999255),(866,14647012050793696116740),(867,1924905699427054138844654238666713368797608075438134968324),(868,14794586003383372529668),(869,11437445230550361497641),(870,14610172612439680614406),(871,3547451),(872,15089787958356128956422),(873,1108014716520554694),(874,93393504530379917767442468),(875,3481897),(876,35968937730808280984756244),(877,3547447),(878,9408708773487305949344),(880,14351918195407746891782),(881,101167351988383),(882,15385134061506068627506),(883,131403183644834),(884,3481959),(885,130856716443824),(886,1004400035360940166),(888,3186967),(889,123159665344601),(891,33551602663466231138893870),(892,1076460377775333538),(894,11611119761),(895,3318049),(896,3252519),(898,3350823),(900,3449129),(901,11400556238304780271652),(902,3547433),(903,986386185600581779),(904,74357571982443518782259332),(905,6980116565),(906,193133457167108237248782532614),(908,97318390186118),(911,129207449059484),(912,126456052408487),(915,959370087072440467),(916,9261373514976482222230),(918,140202833797280),(919,2941239),(920,3449191),(921,127008962683044),(922,3416379),(924,1076457628526428294),(925,89070240825423),(929,3547457),(930,14499618272979467206722),(931,8523265057399155851398),(932,134705677983913),(933,864791188107345973),(934,14610298737421724516418),(935,11806488200064876781609),(936,1044956624216260784),(937,118209849516168),(938,240188780772721990180549558340),(939,837765198806908986),(940,3121461),(941,101166412464273),(943,3449175),(944,3514711),(946,9076653869361651851427),(948,463041867043928677747883294852),(949,1044961022799421613),(952,3514721),(953,774708206148550700),(954,3416421),(955,3449189),(956,945856013929690417008525394038),(958,3383655),(960,3137857),(961,756693807639068712),(962,125906229469350),(963,15237560108916392214578),(964,1144003375592931454),(966,1026909785281298532),(967,8560158545546373832840),(968,89070912028804),(969,1035916984536039526),(970,963859390498111574),(971,810737003167514676),(972,864780198695960640),(973,819744202422255670),(975,156),(976,74357719596934553090203814),(978,36876074875930963876356137),(979,135802639581365),(981,1031425481348817032),(982,1396185707433091094),(988,47152018080079915230937104),(989,954852191243370580),(993,9224214310602019152006),(999,122060220711095),(1002,1053962173800874068),(1004,65894279507321682803384404),(1006,8080516166485946712196),(1023,140204243247326),(1024,11437512784544503603238),(1026,1396185707433091110),(1039,11437512784544503603222),(1041,1711437684637442101),(1053,120960574849203),(1055,8523653161),(1066,16846069956),(1068,1053962173263806516),(1078,56826413387887094682329232),(1080,869298094323638441),(1089,1053966022695403578),(1091,15101296833),(1099,58337570662409229239976070),(1101,71333560125763489614766213),(1108,1148521271623344298),(1109,1144037465621422271),(1111,1099008615502201037),(1113,14647012061241271173124),(1115,125908847075538),(1117,96767761850508),(1119,986391134744920196),(1121,1148520721598988442),(1123,7121289989799294533766),(1125,11437445230550092947478),(1127,852055),(1129,1012664271464551554390421651462),(1131,74357719596932354134294694),(1133,125906632220845),(1149,1008923976489705526),(1150,77078097856988695796269234),(1151,73752924596187718491054169),(1152,6899911046515867852950),(1153,52594619603403980974112900),(1154,8523224525002375504008),(1155,1148544913002471592),(1156,169880720990261),(1157,968378385838825650),(1158,8560158541697680441480),(1159,3416373),(1160,58337460022478833164984454),(1161,7919689829),(1162,1071984269763879057),(1163,208914457526331),(1164,3449141),(1165,66498447197157976588894340),(1166,968375087236645000),(1167,3416405),(1168,1387141674270367764),(1169,3481957),(1170,267426484283635808378470940708),(1171,1026915284316102803),(1172,64878166155349),(1173,3383607),(1174,292173496603584993958035767328),(1175,11843341154166113714214),(1176,1603340847884836900),(1177,3416445),(1178,3121473),(1179,1715907196317302816),(1180,127558181560518),(1181,169328750534676),(1182,1044936279962468497),(1183,9003056070092773499049),(1184,1053966022695256104),(1185,63144820948319891804539543058653790253),(1186,8560158541697680457892),(1187,1044941227764793508),(1188,1013416030708703366),(1189,101166412513425),(1190,11363649245956354228269),(1191,1387164214124494893),(1192,9224227824150619988131),(1193,11363464594523139973161),(1194,71333523232275341860118673),(1195,9002853380618328506525),(1196,125908847091925),(1197,123706736386182),(1198,134155184283795),(1199,3121467),(1200,1108007568553976006),(1201,3547445),(1202,855784546460819582),(1203,1098981675520925843),(1204,314473646274691918979631038534),(1205,3449143),(1206,3137847),(1207,101166412464278),(1208,17047535735),(1209,1108007019066613958),(1210,1108007568553951391),(1211,9076870067985375895718),(1212,3383679),(1213,945824577910340330971661320231),(1214,1108003720128938134),(1215,1148539965200285846),(1216,3121505),(1217,36875816589985437895327776),(1218,3984911086825136062496),(1219,9003078586990325285029),(1220,1099002018432434333),(1221,2150158270771006118235229424582662),(1222,115457101795695840444506167),(1223,1112523260997075125),(1224,75566940623006104307515555),(1225,2576168112700718175857000131002448),(1226,1071984268623225001),(1227,9408708775135029731462),(1228,101716972797992),(1229,17047142519),(1230,1013416031379701896),(1231,14094388937636923261046),(1232,99517815881786),(1233,959364587500781715),(1234,15101296800),(1235,954858789118541908),(1236,1099003118413848772),(1237,7919558741),(1238,127558449938568),(1239,8412530542063915925548),(1240,2629941),(1241,8449401514412490408072),(1242,97318120980524),(1243,129757943177392),(1244,15235457220),(1245,127558718496932),(1246,8560316187477793636484),(1247,134155184333013),(1248,1148555359436939479),(1249,9002857885867424686243),(1250,4706083584322330994628697533776004),(1251,843877),(1252,11437553318590417379366),(1253,486424497843789872),(1254,1044962121572728982),(1255,8523265057398015049862),(1256,74355727132375418508853392),(1257,6980116567),(1258,9224227823600461521050),(1259,869295345141883030),(1260,869299743993495686),(1261,257522057164172485525500239908),(1262,139652406853751),(1263,8560018913614342701188),(1264,12349415584),(1265,1148555359436677303),(1266,1603338098971279396),(1267,9076626847213192241302),(1268,1044961022799683748),(1269,604179122219279010053476859964),(1270,74053606357933454424907910),(1271,208913383776309),(1272,869292046204256390),(1273,134154714382483),(1274,1711434935388569645),(1275,1711437684167639085),(1276,127008023134358),(1277,1144037465016746073),(1278,8560329682331811217544),(1279,1148519072331612319),(1280,8560118012050081652872),(1281,1071984268623085677),(1282,1445688469291827220),(1283,109412682227752),(1284,9002857884217955950755),(1285,9003074085041173471428),(1286,852023),(1287,70126146975197199200444552),(1288,619026846056096037842839535750),(1289,140202833838295),(1290,1013411081765437576),(1291,6980034645),(1292,8560118008751278309512),(1293,74355948493304303560294534),(1294,8560118009301034098824),(1295,1148524020670529670),(1296,3137917),(1297,837764093053476917),(1298,720983),(1299,15101296797),(1300,7919640663),(1301,123709353992352),(1302,15235514581),(1303,1711423389912539181),(1304,77077138554231572078747805),(1305,9408947465916891193494),(1306,1040434329870999715),(1307,134153036554421),(1308,14093884496543493054526),(1309,123705595445384),(1310,134155184300245),(1311,208915196117052),(1312,55531243233321),(1313,7919640661),(1314,9039760383413524512922),(1315,1148555359034204350),(1316,123709958095008),(1317,1148522920890466438),(1318,720951),(1319,828759099802173576),(1320,9003042533452146950313),(1321,1008900880973963325),(1322,869287647553699985),(1323,74357461333478982599090322),(1324,16846127317),(1325,9003074085041038721187),(1326,7859155246397659463827),(1327,1044961021926940841),(1328,1062977070778040533),(1329,100067101573164),(1330,1098996520874254493),(1331,56523776100114064710279313),(1332,3449173),(1333,88521222914112),(1334,1148545462288375977),(1335,117659959255191),(1336,1720444882952634419),(1337,94905362591999278646181930),(1338,1026943871617933408),(1339,1148553159742546110),(1340,208915732987964),(1341,1148547113166889158),(1342,130855843791017),(1343,1387144423317872676),(1344,8560320698775009304709),(1345,77078097838972098397413542),(1346,127008492937366),(1347,130857454403729),(1348,9408965504504119541894),(1349,106114751643782),(1350,9076870068535266361559),(1351,1053962173263740972),(1352,10738647049),(1353,77078097843478997297979561),(1354,9003042553245503996109),(1355,127557644632197),(1356,869298093988061344),(1357,134155788263634),(1358,15369674962),(1359,9003074086690306425001),(1360,1099007517265797316),(1361,11806488200064943972400),(1362,97318121750662),(1363,1031425481080356997),(1364,3121463),(1365,3137845),(1366,106115624149137),(1367,628947897159989207148763996310),(1368,1387137825644060708),(1369,208914457845820),(1370,114861087431616193936982052),(1371,1112505668474814553),(1372,1396180759362289671),(1373,1387138925357015076),(1374,127008962699430),(1375,9076766459352336187558),(1376,139653479850037),(1377,1387141124380270633),(1378,940942028239799860733904650276),(1379,9003056068993060470917),(1380,1148547111555825837),(1381,119859250946199),(1382,11843079940439588315177),(1383,127008023134391),(1384,40878466961410820043467013833714229301),(1385,129756332163241),(1386,55617081717386495296544919),(1387,712789),(1388,968378386040152233),(1389,1130533264211386532),(1390,828762947488735368),(1391,134152700993700),(1392,118211594469559),(1393,138003139313847),(1394,6980042807),(1395,208915732856892),(1396,64379690687998437372633124),(1397,1099008066954502308),(1398,1031427680909017261),(1399,8449478083853298319529),(1400,140203236393136),(1401,134155788370125),(1402,1053962173263904832),(1403,74357461157846844609806505),(1404,64878099079256),(1405,118209446625427),(1406,1004422576154566802),(1407,14462598659850004201478),(1408,869292046472691846),(1409,1391648023146627120),(1410,75566940622992358264578211),(1411,36876222463396004252581924),(1412,32644834507276463230050340),(1413,118210453495968),(1414,959374485118951588),(1415,208914457567291),(1416,959374485387387044),(1417,123709353918621),(1418,11437512780696078565398),(1419,1387144423317872660),(1420,3568522166964807085882078008816484914179637256),(1421,1098981125563719844),(1422,15053020595190753755202),(1423,1144019866924589109),(1424,869298094323605668),(1425,76775866352537745013063830),(1426,1148545463832297670),(1427,1044936280432255142),(1428,990895283725639825),(1429,1720444884563509310),(1430,140204176105638),(1431,574461911225529120721575608465),(1432,7674638261117061832844),(1433,9076843046387410395302),(1434,8412679162495584509989),(1435,7748489600081777517864607317213207),(1436,1396170314471628838),(1437,1035932928931324066),(1438,1026937274548166740),(1439,1148522920622030982),(1440,123709488152735),(1441,4685887358876850208804),(1442,869299194036560032),(1443,140203236565190),(1444,130857723273424),(1445,6510256183),(1446,959370087072440498),(1447,14362787959),(1448,1053962173263822902),(1449,10738532375),(1450,1860056473011994686),(1451,11363464595622852927529),(1452,13134550210374361522217),(1453,1026913077574344741),(1454,579421832369809290518511001762),(1455,32644834507276463230066724),(1456,9408938480160462266546),(1457,887309743919513732),(1458,589439014775443754214742512521901666377778),(1459,1148553160682168510),(1460,11400574283493642043428),(1461,123159664336981),(1462,29017097570010325697298438),(1463,11437445230550093045801),(1464,1148547662922703024),(1465,1044961020786090148),(1466,571996005891815326338626527273),(1467,51512290811308670691255915532754763798),(1468,139649520173100),(1469,981886984086839432),(1470,1724914395572043808),(1471,1053962173263708200),(1472,115457101795695840444555323),(1473,846777897163530373),(1474,9076843046387409870887),(1475,1860053724232704050),(1476,1720444884832141391),(1477,14093884496544901898271),(1478,11806208974139200757801),(1479,619044377583409274917980520580),(1480,6778716201),(1481,15975452360723302637616),(1482,2150158270771006118239079124484100),(1483,100067638698036),(1484,1040488),(1485,564532698138107373520033136656),(1486,1531274456747122755),(1487,819754649997312054),(1488,1585320401323098191),(1489,106115557138476),(1490,105565599014965),(1491,1071984270166646947),(1492,130857387352227),(1493,58337054090504974547550261),(1494,792376530320781445275872280607),(1495,954867036999491668),(1496,954869236559683668),(1497,1720497661725818942),(1498,869298644415062074),(1499,127008962420909),(1500,15369789653),(1501,77077581321130277935513686),(1502,1040454672580345942),(1503,14295793757),(1504,12953559221),(1505,1062977070777917636),(1506,6715389554328785559589),(1507,127008022913171),(1508,69217681669002059599462444),(1509,1031427681110368300),(1510,106115556081708),(1511,1008912432087433260),(1512,869295895300382880),(1513,535978937151823908),(1514,86321730297992),(1515,129757943210197),(1516,1098980576008347709),(1517,1062977070777934020),(1518,118211795796151),(1519,1107986125795147926),(1520,123709353779357),(1521,127558449922184),(1522,9002853382267797348521),(1523,11437553318590417379350),(1524,128654404575399),(1525,9224227824150619857043),(1526,102266661511229),(1527,11806353092076122857503),(1528,14056968488198980911154),(1529,102266796204086),(1530,1031430430157873321),(1531,134155184283827),(1532,609136625549371930727639335046),(1533,6863004039872313966650),(1534,7121289990348245016721),(1535,134154714497157),(1536,4949437846010870081953144497045637),(1537,75566940623006105717063858),(1538,122060220710935),(1539,109414628720790),(1540,1040432130579038342),(1541,1040435979809480854),(1542,1441187619047604269),(1543,4685959419220137009184),(1544,124808999780535),(1545,6980132952),(1546,8560176560494236450949),(1547,3568263527607189239452275158109090302256349190),(1548,208913719582780),(1549,135806062338244),(1550,314473646569911867457222787094),(1551,9002839869819446394941),(1552,262472306053471624333691027522),(1553,1071986469189820585),(1554,1387141674270367780),(1555,7919689769),(1556,843817),(1557,140204511649951),(1558,127008023158967),(1559,869298093988061341),(1560,8523427204578195865762),(1561,1035930175923855418),(1562,869290396399935622),(1563,8523427188634202849338),(1564,103366241099940),(1565,1108014716520554662),(1566,15772475607),(1567,10883930309550351187974),(1568,8560230603689764896913),(1569,12349333640),(1570,1040432131049070728),(1571,824251651280068744),(1572,314469414812993869586142437412),(1573,101167351881864),(1574,8228094621576007491724),(1575,1098984424568430739),(1576,8338788606713825362083),(1577,8560118005452542083217),(1578,109413689352324),(1579,1711433285852897340),(1580,9076838516946373992598),(1581,3800443646087973494825),(1582,8117490718327281238149),(1583,8560118009301034107025),(1584,1044936280432255140),(1585,1144045712898310318),(1586,819750801170038951),(1587,828761848849662109),(1588,7084364974254185283648),(1589,1148555360443285679),(1590,1148555360443310255),(1591,135804787269789),(1592,1711437684167680045),(1593,9002853382267797389469),(1594,9371761233896812986494),(1595,8560320675682782093445),(1596,98967589724219),(1597,74357461130824696754151574),(1598,70124486732196270763475077),(1599,609136625549169268745078964393),(1600,9408668240540568248489),(1601,1107986675685277831),(1602,7785341243557791547526),(1603,73752334259828468519084166),(1604,77078245480485829914345686),(1605,6936696433977169420421),(1606,77076142290422958602297478),(1607,1148553160883134647),(1608,1720444884563640414),(1609,9076626847213796245663),(1610,8117409660680814092428),(1611,9076870068535265927331),(1612,1108007568553853107),(1613,1040456318291329156),(1614,9076640358562769789097),(1615,1112518865903722660),(1616,1144042962843959422),(1617,169881795002428),(1618,75566534542408513138040986),(1619,7896035225944817025160),(1620,9002839869819446435973),(1621,4706088536082561891598145462485128),(1622,1031425481550143621),(1623,794711),(1624,120960574963893),(1625,8117553784117240504460),(1626,9076667383459068919958),(1627,531480287877177385),(1628,1711427238538879036),(1629,9371972910221762240575),(1630,8080529691580627828893),(1631,869298094323663008),(1632,8634071639123922493494),(1633,1058464122146701366),(1634,9003069581441411858596),(1635,1391671665398423588),(1636,4685959419220137009200),(1637,9003042535651170205859),(1638,9408708775686396182662),(1639,8523620437),(1640,954863185084293174),(1641,1720444883154165822),(1642,959382729979379844),(1643,1044931881915957412),(1644,7084410011900531949695),(1645,6913007701),(1646,8523669605),(1647,1950094376739184676),(1648,8449568168490229342342),(1649,93696104699460626340290579),(1650,4685959419219801382953),(1651,11437512784544772055078),(1652,134154848739524),(1653,7121298999747462693021),(1654,959370086871089316),(1655,8117414164280441520261),(1656,846777897163497605),(1657,11806208974139200823344),(1658,11806208973589176516653),(1659,11806488200064876847136),(1660,9076640358562769715350),(1661,15369732309),(1662,127008694124740),(1663,9408830389920846012573),(1664,8302034752697527656605),(1665,105563585749045),(1666,117111746961541),(1667,56826376431345803499552908),(1668,1108003719927554207),(1669,1035933474257084469),(1670,1044962122512638125),(1671,9408947490659057287334),(1672,104465954168967),(1673,1148549307223376006),(1674,9408947486809692496006),(1675,135254360342663),(1676,14765695109),(1677,75566940623001156505264311),(1678,1148544913740709993),(1679,140203236540614),(1680,9408870918461617520724),(1681,140203572125904),(1682,32644834507258870574235684),(1683,9408902450813351018582),(1684,1053968771273293926),(1685,8634058123378244501636),(1686,1053965472738410592),(1687,1053962173935091798),(1688,8523220012605446946950),(1689,123709958095053),(1690,9408965512754416566462),(1691,74357461333486680052932740),(1692,9408947465916823945366),(1693,42374132410399674562227208282933870711),(1694,1148544911525994675),(1695,15436791927),(1696,7822284280641524047925),(1697,954868679756455989),(1698,106115490037814),(1699,126454709936230),(1700,963875879145414709),(1701,1148545463832068262),(1702,229256697970748),(1703,101166412382341),(1704,609136625549164757446923698309),(1705,1144019870683160640),(1706,5172633493308538213648956292317342),(1707,12349317265),(1708,95668115939462),(1709,77078097838949556261634192),(1710,134155788280021),(1711,77078097627279823683788944),(1712,74357498236005667501957283),(1713,9408970009756571443397),(1714,130857723297937),(1715,15101313169),(1716,631423777496863933121885970598),(1717,5172623585253866478661833120153734),(1718,69822255308815611099938950),(1719,8634107672321068671133),(1720,1053967671761666148),(1721,25389877335262174476550148),(1722,783714856452989062),(1723,118209849221256),(1724,1148553160883396823),(1725,12349341841),(1726,106114550341766),(1727,9408695264887715373203),(1728,9408947493956786774206),(1729,4990047236499126695458811828830342),(1730,9408843898517953052806),(1731,1148555908588691606),(1732,1040435979809530006),(1733,345767763238335145609568141869844916256902),(1734,15369691349),(1735,86321730297989),(1736,1148544913002512567),(1737,1040449723704467509),(1738,69823399006920689207386165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c6ca8bbd1b21 0x168c3894d919582 0x364443c88771b2b 0x158c5ba852b0cc2) (w 0x19846c988688a57 0x14ae295865f113e 0xb245b485d11a4d 0x158e47485a3030e)) (q (w 0x116c2c881d50965 0x12ce2fd8ac088b7 0x12cc2a385a708b5 0x24643d1869f09b6) (w 0x2d3c56086590592 0x116e30f86250696 0xfec1e780c31475 0x178c5d3857707ca))) (q (q (w 0x12ce2d3860114f6 0x289c27584f31a5d 0x210c5a7865f0966 0x2b0422d817d0306) (w 0x158c32f880902aa 0x197c32e86250696 0x19144e0445b9582 0x12ce28980cb12fe)) (q (w 0x2d422b1cac108b6 0x12ac53d8bc307ba 0x144c1f985a70b1a 0x1aec091853a8bc7) (w 0x136c2fd85a50c2a 0x1e8c34e869f0ba2 0x187c31282c91232 0x19843e58ac10a26)))) (q (q (q (w 0x178c2c685ea92ff 0x5a2f1c3f31862 0x2f122f5c68f0d22 0x77c2b1897f0bc6) (w 0x2b04295845b0696 0x34ca2f1c6590cc2 0x1a3c34f8b5109b6 0x17ec4e087a31af2)) (q (w 0x21e40c382c91232 0x144c1a585e30ac6 0x187c312865908b6 0x116e2958ac10cc2) (w 0x116c44f84b310d1 0x2b04330865f0a56 0x17602e811488b7 0xfb622d83ed1581))) (q (q (w 0x197c0018c5d1011 0x23741f488548a57 0x5740e984190a56 0xbe469780c31596) (w 0x1a3c3488cb50e8e 0x19641f686470d26 0xc2c68883ad0cbe 0xfa6560845b0726)) (q (w 0x32c1f6cd3d1969 0x2b0432c839307d2 0x241c5a743e988b6 0x116c0ef8ac107d2) (w 0x116e2cb8ac087d3 0x5f41368b0314fd 0x1542d789fd040a 0x14ae19e81cd061a))))) (q (q (q (q (w 0x7540428bd50fe5 0x146c4b283010096 0x2f1c542864d0f06 0x2b0432d8659159e) (w 0x32c6058d8907d2 0x7345538d368ac7 0x2d4428c856a8b2f 0x177453d840b0866)) (q (w 0x15ae1f980550b5e 0x178e5568d850d71 0x31c6b5804f1ad9 0x2b0432c8d891a22) (w 0x197c1f48827061a 0xe74295888a920f 0x2b0444f890706d6 0x14ae32f83e9104e))) (q (q (w 0x73429583931a75 0x197c32c8827061a 0xeca295c3e91582 0x2d405983b10d8e) (w 0x1b645e982330e86 0x12f4270879d0f52 0xd2c30f862518ae 0x1b6661688248d8f)) (q (w 0xdac1ce88190d8e 0x20744108ac10ac6 0xfb22b1c3e90f7a 0x32c2b1881b0726) (w 0xfa456086591052 0x116c29543ed8a56 0x2c21f6c3ed039a 0x15ac40b445b81de)))) (q (q (q (w 0x198432c83ed169e 0x209a1f6c3e91582 0xfa4560865f0966 0x73454144b387da) (w 0x2b041f684b30a56 0x25d404244b38cb2 0x245435d864504ce 0x17ec2d689c11506)) (q (w 0x2d3c40b87cb0a26 0x2b041f483ed0966 0x34fa1f4c6610cb2 0x21221f6c3e91b1a) (w 0xdfc3d487a316ca 0x18941a584e118ae 0x238c25e882d0c46 0x19741f488a507da))) (q (q (w 0xb9c57488a487db 0xfb447a85a3058e 0x12ce1f4865d105a 0x168c259871311c5) (w 0xfa441683ed11ea 0x15407043ed8cba 0x14ae18680cb0967 0x34fc330887b07da)) (q (w 0x7621f6c65d07d2 0xafc32382f718da 0x25c41c98cb50616 0x34fc06583ed0cb2) (w 0x19741f4866110f6 0x158c4eb85e28ac7 0xc2c65a8d110c8e 0x25c432c83ed0726)))))) (q (q (q (q (q (w 0x1974330887b0196 0x34521f6c3e91a7e 0x32c28984ad007e 0x196469f866110f6) (w 0x19741f688f112e2 0x153c6b043e987d2 0x7541cc830087db 0x26c43a745638ce6)) (q (w 0xfac016456b94fe 0x15ae0c1856a87d7 0x178e15e80c314b9 0x1a9a312c9b114fd) (w 0x2092363c2570dee 0x20c2046c827011a 0xcfe511884f067e 0x20c2483c34b1029))) (q (q (w 0x316248ac34b069a 0x1843dd49658ce6 0xdc25287de92eb 0x140c25040378066) (w 0x270613a83b492ff 0xec2135c26b0f41 0x42a511c34904ea 0x91a513cd070262)) (q (w 0x14d40424a3b8e32 0x356252ec00f01de 0x22c1d84a838072 0x2e345d68b6d06e6) (w 0x1a34152833d19ee 0x2260448b6c9583 0x2db2574c1450215 0x9ee1d883b304f6)))) (q (q (q (w 0x2b02581c5e71475 0x1e743d482330e86 0x20641ac87f29583 0x2cee59d8bde96cb) (w 0x2da60d681990031 0x2e025bac3590ff9 0x5146ba4b818d1a 0x13c0a880da9787)) (q (w 0x36c0a2808497a7 0x315e0248bd597a6 0x28625eac7d317a9 0x19e42cd8bd50392) (w 0x1e525eac055061a 0x1eea62cc1910342 0x1e6262ec1910342 0x2db265ac1910342))) (q (q (w 0xecc1d8808b04e2 0x349e55281fc9a2b 0x34ce0c881a10031 0x287269bcaa50409) (w 0x33da69dc5b7154a 0xd244e046258c4a 0x193462a8ae09a7b 0x35860c289309ab3)) (q (w 0x2a426b5c5270765 0x60c69e8b19027a 0xf8c0164a9184ea 0x271c54e882a9aeb) (w 0x2094657882708e6 0x3726c2ca431852 0x13241fd851f025a 0x11cc2578495092e))))) (q (q (q (q (w 0x12a26c8c67512fa 0x365e4138d938976 0x36426ccc5b117ad 0x30a440d4d918196) (w 0x37c04b89d09b37 0x19d4065809781c2 0x367e0258c549b3b 0x19f26d0cc291049)) (q (w 0x32bc46e4da38de6 0x369e37984a89b4b 0x100a6d4ccaf104d 0x2d626d5c3e10b62) (w 0x3825acc5450b3e 0x32c5578d9d1b3e 0x30a44144aaf8cea 0x2ba26c2cd851b3f))) (q (q (w 0x1d0c5484ae981da 0x22ac1994a918e1a 0xaf45678a850d5e 0xd2454848ab8196) (w 0x238c3288d909523 0x19f42d184bd11ea 0x1de26c8c8eb0cf6 0x2cf454886850f6e)) (q (w 0x34406586731082 0x1de66ce859b0ce6 0xd6c1f98ae31155 0x34ba3bcc2bd0ef2) (w 0x2bcc2ef849309da 0x151c3288d9907c2 0x12f43bc86f311d2 0x1e7c33d867d0b46)))) (q (q (q (w 0x216a3bccd851b22 0x19ec521859b01a2 0x19cc3bc885d1b3a 0x32bc15e8d851b22) (w 0x1954639879e81a3 0x3441838d9d1b4e 0xfb421b40d1857a 0x27e41f98c3d0c6e)) (q (w 0x30b42cd8675167a 0x12740658d910cf6 0x210a21bcccf1b0a 0x168c2b588e91a1a) (w 0x222c6c8885d0b36 0x10dc6d38caf0cf6 0x1e52068c0d11b0a 0x6b40cc849708ee))) (q (q (w 0x19ec2d188e907c2 0xb5c21bc655195e 0xc1c6ce8da70caa 0x1b62068c0d1056a) (w 0x3446c2882d199e 0x288a068c0d11b52 0x1b661a48183140a 0x3443bcca431139)) (q (w 0x12ec616889e9157 0x361445288ab0cfa 0xad46ce40d181a2 0x372502c3071157) (w 0x4b460583d10096 0x32c59184ad0272 0x2dac5e383f3159e 0x2a4633987e50952))))))) (q (q (q (q (q (q (w 0x177c6968475092d 0x19441f08a6115e6 0x19ec2cd8a750a8e 0x36144788a9111be) (w 0x27cc00c40d181a2 0x11a42054a9187c2 0x243c53882c895c7 0xecc39e873f12f2)) (q (w 0x2dae04780689647 0x2492605c5490b9d 0x2372492c6290c4e 0x33e41d44d85999e) (w 0xf403e807f1a22 0x32bc4744cf98076 0x12bc3768cac9b23 0xbdc3268d590392))) (q (q (w 0x15406580e305f6 0x27c4e84dad861a 0x277c5b180c301c6 0x283c205840907ca) (w 0x36be02a830d0b6a 0x2b8a6d8ca1d13bd 0x16d42044db38b6e 0x36c26dac05507c2)) (q (w 0x1542db8aa5152e 0x2abe1868aae9b63 0x362a6c2ccaf1b09 0x734339830d0196) (w 0x9ae2a7826a9b17 0x27f26dbcd931011 0x73433985a914ae 0x36bc57c88a294af)))) (q (q (q (w 0x12ec5ea4db98fa6 0x19e42cd8d3697ab 0x36e45ea80c705ea 0xc3425d80550fa6) (w 0x2abc1fa889f0ffa 0x302217ac0d1114a 0xbd617a80550fa6 0x125a5eacaaf01a1)) (q (w 0x274431c864d16c6 0x38406f8bd30092 0xec6d84d37861a 0x15462580e11886) (w 0x34418684a90de6 0x1e825eacbd507ea 0x18944454db98bde 0x2140be813d193a))) (q (q (w 0x16bc6ab89fd01ca 0x12a425d885d00aa 0x19cc1868d37018e 0x33e46c58db71b4e) (w 0x3441868bd50ce6 0x1bca17ac0d105ea 0x310c6d84625955e 0x2abc1fa80551896)) (q (w 0x12a431287e5061a 0x62312c2f501a2 0x19cc4b282fd0582 0x214135876492cb) (w 0x259406180c70032 0x1f941868049009e 0x3022135c1cd0ce6 0x1f946c5826b0fca))))) (q (q (q (q (w 0x9ae06882f50c4a 0xa6c06389d1188d 0x81a17ac30d154a 0x16dc17a89bd0342) (w 0xfd46d782b5061a 0xc341358cf9155e 0xf41e642f581a2 0xc343c28a0f07ca)) (q (w 0xc346258409137a 0xfd465485b70c4b 0xad417a86310cea 0xbd6068830d04d6) (w 0x64464283cd092d 0x38416b8ca90076 0x324c6b647658caa 0xbd433981cd19f2))) (q (q (w 0x3441868c4b0eca 0x34402a826b056a 0x154625876481a3 0x23ca135c2b5061a) (w 0x34447280d11486 0x34461488f885eb 0x2e24b2c0d1105e 0x19f25eac2a70552)) (q (w 0x34417a8c2d13f6 0x32bc47642f592ca 0x34417a88f3155e 0xbd623d845a81a3) (w 0x116e1bc837310cd 0x1e0a4b2c1ad0f35 0x1be2557c1ad0332 0x16542c78c9d82da)))) (q (q (q (w 0x362e13a8c0c9a6f 0x2de36486ef016d 0xd261a48acd1445 0xbd616280c505e9) (w 0x25920f0c34b03c1 0xd416f46c98332 0x4fc46946ef8066 0x25963208c9891a7)) (q (w 0xadc17a86c905b1 0x288e0688cd08d93 0x1aa428085ef11ad 0xb8c0dd862914e2) (w 0x19ea46bc67105be 0x169c2104a71967a 0x238c342867107e6 0xde433e84bd10b6))) (q (q (w 0x333c53844219852 0x2092210ca230842 0x368c21085a79486 0x6640d687928843) (w 0x32660d382d8959b 0x2a1446bc0bb11ad 0x30a44714cd187e6 0x25e44958cd09b63)) (q (w 0x362c5db884099a3 0xde459587b70e86 0x210439e8d8a9b6f 0x14041bc8bb719a2) (w 0x333c6d88a711b6e 0x36142d384211446 0x169e51488dc8843 0x3012210c4210ef1)))))) (q (q (q (q (q (w 0x16842c3858307e2 0x329400a4583837e 0x31ca2c3c2c501de 0x1edc5954a23856e) (w 0x1aaa602c37903c2 0x25b6346880512da 0xb2639c13101f1 0x11c405f4d858096)) (q (w 0x17bc109447188de 0x200435480bb0376 0x84e39587af103e 0x36c654e863b10f1) (w 0x1ea457385250cf9 0xde41a58c0503c2 0x36c62398db11b6f 0x2a5c56880c51935))) (q (q (w 0x19c468b83f313f2 0x271c33d882d0b36 0xde43428a9d1056 0x10842398db1102e) (w 0x32bc43a4c9b81a2 0x34464d8d971b6e 0x3634195867a9937 0x36c61a088349b1b)) (q (w 0x36de23986551535 0x235e4fc83f311ad 0x168c6b88c3d11e9 0x30a42768db70cf6) (w 0x195424a84970876 0x326c6c6879f08e6 0x244c4164d8d8842 0x1e0c0b9864f0ce2)))) (q (q (q (w 0xd6434a8ced0056 0x195423982f5056e 0x25e446b882c9b6f 0x2b9c3ce89c71256) (w 0x20ac6db88190682 0x13b426d8b7f153a 0x1fcc24a849709ea 0x205c40a83790caa)) (q (w 0x108406884731b1a 0x23ec33e4d8d9936 0x36ee6c9885c9b6f 0x23a221bc4370e65) (w 0x30a447584370c76 0x36346cb8dbb195e 0xcda21bc4211936 0x32639c33118e6))) (q (q (w 0xf441988d05042a 0x1934322847508ee 0x1e6264dc2ff06b6 0x229217fc2f505fe) (w 0x5b455e4d0591ae 0x168c4518c310e66 0x206c614867b114a 0x3634514889e9b1b)) (q (w 0x108606884370842 0x10de46b89e51149 0x24ac4bc8b37103d 0x27965db884491af) (w 0x13942dd85a30829 0x29e4261867b0d52 0x1ea43db83490d3e 0x784151834b180a))))) (q (q (q (q (w 0x334259bc68506f2 0x1cf44bc8b2b0a02 0x362c4f24d8d86f2 0x30a447883791b1a) (w 0x2cdc42f8da71052 0x233445a882911be 0x365e53a867a93cb 0x2284068887713ca)) (q (w 0x10c461049e58842 0x208c57386a90b76 0x30140f087a90f6e 0x22d446686850696) (w 0x20a4068887706f2 0x279423f84211142 0x21145db8d969843 0x369e4148c2911e2))) (q (q (w 0x332447785d11b31 0x369c13a834d066a 0x308442f882906f2 0x108443b88a113ca) (w 0x64c3cd433581a2 0x6440d0879a8843 0xc4c06284b293cb 0x10860d284209843)) (q (w 0x1ab6227844d0d59 0x64c42782f50f2d 0xb4a6d3c1a3034a 0x1e626dec3130346) (w 0x36fe4e1896719e2 0xc4c4b38c5d05a1 0x370e0c987ba9b83 0x371617a823b0f2d)))) (q (q (q (w 0xc4c6e3c19b05a1 0x372e136861a9b93 0x1ddc534862b0915 0x1d0c6b58b2a8c57) (w 0x35ae3ce87a912f2 0x373617a823b0f31 0x373e6ab8c430109 0x14942948b7d1655)) (q (w 0x2df62548d6b0d3e 0x21026e8c68506f2 0xd2c1a6885b1b92 0x21cc44e8dd10676) (w 0x372619a80d11486 0x147a6e9c31313c1 0x1543b24dd5825a 0x271c66147658626))) (q (q (w 0x2c8a660c8791982 0x2b9c2ad85290a4a 0x2c8e6b5867b14f2 0x25e42cd86bd10f5) (w 0x31c43ce867b1226 0xbd43cd83b91066 0xf8c1ed8b2308b6 0x21e46608a2d0926)) (q (w 0x1fe43428473153a 0x35d23a5c74b0cfa 0x124660c19d00c2 0x1d2c1a58dd09987) (w 0x1e5a3a5cdc901a2 0x245417a823b1986 0xde45be87f717da 0xcd43a5884d0d0a)))))))) (q (q (q (q (q (q (q (w 0x12a23a5c0d11b92 0x17445eb48fb91f6 0x19ec53c88e90b36 0x19f425d8d6b1646) (w 0x36ec47d83790696 0x1d2e6e480d10e96 0x6843208d170799 0xb4416a87271386)) (q (w 0x23ee32a8473092e 0xae44b28bff079d 0x13ec2648c210eca 0x374c21d88fb020e) (w 0x19542398497092a 0x11145ec48fb8626 0x19546434b238676 0x2c8e32a8b2296fb))) (q (q (w 0x136c5eccb7d0929 0x1540708ae70076 0xc4c32a867d1ad6 0xc4c5918db706f2) (w 0xcd4068874b11f6 0x248c21b474b9b92 0x1c74391892b12f2 0x11840c582a30592)) (q (w 0x244c6824437906e 0x27bc3ce892b12f2 0x10dc3fe82ff10fe 0xf541f084db1146) (w 0x11cc24b849517fe 0xfcc56842ff913e 0x19ec2cd859d114a 0x18d431886511146)))) (q (q (q (w 0xbfe44f868505fe 0x20dc230818b1685 0xce410883cc886f 0x133c26688bf15f6) (w 0x228c21b8dcd09f6 0x2ffc1f083db09b6 0x11cc3e98497092a 0x1546608dcc886f)) (q (w 0x10e621c894e899b 0x1ff257dc83708c2 0x19444518afb099a 0xdac1c0887f086e) (w 0x28a4151889f05fe 0x21a46e4833510a2 0x278217fc0d10e96 0xc4c25d8983027a))) (q (q (w 0x125426d85030d0a 0x36fc19d88fb113e 0xbfc32a831316fa 0xcd46e4874b0fa6) (w 0x10de15d82d685ff 0x71c10044cd8032 0x1246004503831e 0x2df415d82b90032)) (q (w 0x294a3a5c3130fca 0x27224c1c33b1b8e 0xde4495897912f6 0x2c8e2438ae695f7) (w 0x300638e879d1242 0x23c4610cafb1419 0x25e4595850119a2 0x1a141bc834b1802))))) (q (q (q (q (w 0x260e1898982990f 0x25e4478897b05bd 0x283439e8d8d1256 0x38409e80bb0766) (w 0x260c342837901ca 0x154643885f0626 0x25ee46f867d0de6 0x272435481bb1b71)) (q (w 0x321e1bc892b12f2 0x34443b897b0669 0x30824bdc2ff1142 0x2f5c4774c218d0a) (w 0x208c2cd859d0ba2 0x3306610879d141a 0x19f2668c47313f1 0x33444738d05893e))) (q (q (w 0x25e440f8b2b0176 0x24fa668c3791256 0x8ac47788450ca2 0x2834411859b0ab6) (w 0x1cf43ce8c251546 0x33044788cd10e3a 0x34443b83350696 0x24fe4bd82ff1142)) (q (w 0x2b9c660c4db0929 0x303a668c7af1266 0x4f44228d178bb2 0xb5c07288ef0336) (w 0x1d2c24b805507c2 0x1f945be865510ee 0x217c47d89830626 0xbfc450897b127e)))) (q (q (q (w 0x239217fc0d1066a 0xcd617f88f31486 0x125a3a5c3df0059 0xf84588893f99c2) (w 0xf8449f873292f7 0x259c63a82d0927f 0x35744fd49838626 0x27ea670c67d1623)) (q (w 0x35ae26d867d147a 0x35d6670855911ed 0x2fbc3438279182d 0x253c2ec8ca284f3) (w 0x24cc4f788929947 0x207c3c4872b0772 0x299406e80bb018a 0x2ffc1d98811027a))) (q (q (w 0x3143c443b988e6 0x271c47c8a3513f2 0x2ffc417836d1126 0xa8c651884b08e6) (w 0x1a8c2ad867a946b 0x36364878933184a 0x212c51a83b90e7e 0x19f44fd80551946)) (q (w 0x23dc6ba882f0546 0x1caa1dccd6b19c2 0x1640164a359b1a 0x3240ce83e3010a) (w 0x8342be84af0f12 0xccc19889510d5e 0x1fc41b5836d1126 0x271c47c405980aa)))))) (q (q (q (q (q (w 0x1abe40f80bb13f2 0x27ec4258a3500b2 0x18e4151867d1946 0x20bc31b86330c62) (w 0xee432888f70ab2 0x1cf449586ae80b3 0x86c6504d6b8766 0xcc417a80f10f12)) (q (w 0xdac1b688930666 0x124c1ed83e31ad6 0x204433e89fb0a52 0x194447b805909b6) (w 0xee431c86330c6e 0xd6c408405991e6 0x2c463288b108773 0x224a357c4730d5d))) (q (q (w 0x212c357836d0772 0x2c4447b8ca3146a 0x164151867d13f6 0x1d043d182788773) (w 0xd6c425894f1232 0x35ac1ba836d1126 0x14a4588847311ee 0x1374408867d13f6)) (q (w 0xa8c02c83b909c6 0x236446087ef163e 0x229c068887d11e6 0x338202cc33505fe) (w 0x18ec41740d18caa 0x23dc33e89fb11f6 0xcd402c886501a2 0x137c5ca405985fe)))) (q (q (q (w 0x1a1c48784830596 0x22fc19940d19266 0x22e217fc69701e2 0xcd61e583c70aca) (w 0x21d21dcc2bb0ee5 0x324c69343c787e6 0x1abe510869a8907 0x2c0a45fc5ef1405)) (q (w 0x192c3b548fb8356 0x93c60e49fb95da 0xeb402c4a03849a 0x66452d4a358d4a) (w 0x20145c286a894b7 0x1a72581c92b12f2 0x1cd44998a73044e 0x6543c14b118d0a))) (q (q (w 0x1dca58fc813034e 0x2c7c0cd81910342 0x2bde3398af6963f 0x123623784b90919) (w 0x1a7a557c1a3155d 0x66c6334b8589be 0x30764068847172b 0xfd4670c5b71359)) (q (w 0x1542da86249a4f 0x153c6548b8e8c4b 0x33826b5c6350c86 0x22ac6bac3f500aa) (w 0x38a6dbca351b1b 0x7244ad4db992b6 0x3240714dbb81c6 0x81c12d8aa512b6))))) (q (q (q (q (w 0x371e2db80550406 0x2a3260accab1829 0x5540724a8d8ce2 0x2a9462f80849957) (w 0x3ac0584c5f8b6e 0x7240ff40eb819a 0x37262db8aa518be 0x9cc1d9811f04f5)) (q (w 0x161c34a801484f7 0x373627584f30b0f 0x16c50886970b0d 0x32540878dd180ca) (w 0x69c3c980ef1b9a 0x351e11d8d471636 0x43a6ebc1bb03d1 0x1e5a6ecc0ef1b9a))) (q (q (w 0x454087806101de 0x30144374ddb8476 0x377658d8812980b 0xc740b4c1690381) (w 0x1d0c13d8b2a9bbf 0x9ee3ce87a912f2 0x212208fc11f16d9 0x351e15b880f1a8e)) (q (w 0x29e258dc1a71635 0x192c5764de18ba2 0x203c6f1c76b06c6 0x379e46d88429bcb) (w 0x112c227844d12d1 0x30162268c049bd3 0x37a26f5c0450145 0x2afa6f4c8c908de)))) (q (q (q (w 0xc40444abf8cea 0x45403087828063 0x37b60e688ea8113 0x1b226f7c0551955) (w 0x213443a83590ca6 0x2f943fa46c98ff2 0xc4c60e86531446 0x2e561898b9497cb)) (q (w 0xd045f68db10ff6 0x129605d84a48ff7 0x2ce05982a90595 0x2e7a165c04f03f9) (w 0x9846324b9f856a 0x1e9e1af87a684c3 0x21c224dc3110935 0x19cc1f6487186ba))) (q (q (w 0x2d9e3358b6687db 0x34e2519c66f1465 0x19b46bc4c658cde 0x35e63368d809a73) (w 0x296a2b1c2bd0ac5 0xfa44004a5b8ca6 0x207e1f4881e9003 0x25252ac15d14a9)) (q (w 0x1694686409586be 0x33be1b18cee9a1b 0x32a22cbc6410b2d 0xd6c2c34ca98626) (w 0x36061838c4a8b0f 0x36f26d9c0531b65 0xb040754dbd8ca6 0x37361ad8dcc81d7))))))) (q (q (q (q (q (q (w 0x356a63fc64118fd 0xc346af4d5b8ce6 0x1996332897e9abf 0x36fa4bfc00718ad) (w 0x1c47d4c578626 0x30761898c1c91f7 0x19f26dfc35b1bb1 0xfa433f4dd987d2)) (q (w 0x20e64180829be3 0x35422d4c5a917f1 0xd6c52e4bf9800e 0x24fe328893e94bb) (w 0x25b2651c34f1945 0xd6c6ed496d8702 0x376e2cf867e9aa3 0x360a496c3e91259))) (q (q (w 0x19d46d64d838612 0x7861f481e09b5b 0x120a57dc3e915f5 0x18f46b544839906) (w 0x321e1f48c869ad7 0x9e246bc3e911ad 0x19c41094279869a 0x17762d785dc8427)) (q (w 0x19926afc66f1abd 0xaf40414665896e 0x16a633985a88107 0x25b25fcc67317f1) (w 0xd343fd496d8cce 0x376e32e8dda8ff7 0x35aa6c1c6731b05 0x19a42c14d6b8626)))) (q (q (q (w 0x3461a780d08b07 0x47a109c6670425 0x47e1d983b10116 0x218c334c0cb1509) (w 0x47c3554df390ba 0x1ab43f588910d1a 0x1a346ef88049beb 0x18a41714ddf8556)) (q (w 0x2db46fbc11b1716 0x224461b888e9bf3 0xbe46f68826986f 0x2e3a6f6c2bd1216) (w 0x1e4a6fdc00d002e 0x19cc63d4dfd81de 0xc1457b4c7b860a 0x17cc382878a9bff))) (q (q (w 0x1aa412a85c11bbe 0x8cc4bc880514e6 0x18ba382c2ab1256 0x1c0c23881c102d6) (w 0x1d62de80750dea 0x36e20b5cd75104d 0x33e41cc839b1506 0x5ac06586751216)) (q (w 0x20aa0b5c2b50972 0x15e46c6865b1226 0x11c6614865b146a 0x2abc317c0c301bd) (w 0x28d43f9815505ae 0x1c0e32982b50cb6 0x281465483f50c49 0x11fc23886530e06))))) (q (q (q (q (w 0x11c66148579056a 0x12e415a8d9d11d1 0x189632d883f0cfa 0x194c381ca230f3d) (w 0x30c0cc86989aeb 0x37c67c82d70096 0x1e7c55b81551956 0xad423f83ad0cfa)) (q (w 0x1a943128d750ca6 0xb5a34cc65b146a 0x36dc4164d75835a 0x31646e44d8d8cb6) (w 0x367406180c7104e 0x1e7c25c815501be 0x1d26dbc2b50cfa 0x20045f38df7049a))) (q (q (w 0x1e8c045892b12f2 0x208c6648c0f0f3a 0xde4342834b07d2 0x95408f40758546) (w 0x1d0440086ab0d52 0x1c7448c892b12f2 0xd2c1f48379184a 0xf945f14be78d0a)) (q (w 0x349a6dcc5b10096 0xc3402a8ad915ee 0x27f46e383f49bbf 0x27f602a8ce1061a) (w 0x2004045824d1bf1 0x1cac3d78aa30766 0x38061a583e90e7e 0xfb4701c02b0799)))) (q (q (q (w 0x151c2d28aeb0ade 0x256c59780849c0b 0xc341cd8399154a 0x381e0a68c46965f) (w 0x3312704c5b51375 0x176462445498a92 0x33161a68d169893 0x243c4bc8bb30425)) (q (w 0x84e34283e90e3a 0x2d3268bca2118e1 0x2122705c2b706b2 0x2172706c7930476) (w 0x199c5814e0f9bce 0x384634b864e9607 0x33b2709c5e50add 0x62c6244e1586b2))) (q (q (w 0x176c2ea8b1c9893 0x1a1c21884e68bab 0x175258eca7915ce 0xadc70a4e1789ba) (w 0x38662f285769c2b 0xcda70dc0790a41 0xd5c3fa4e1d8b92 0xd6c4184e1f86b2)) (q (w 0x204a710ce1f0fee 0x34f2711c7f306c6 0x19246584e259362 0x8ec2c3879a9963) (w 0x161c3c94e279066 0x26ea714c8490476 0x1c42715c5b50346 0x18b42b247118a1a)))))) (q (q (q (q (q (w 0xad4183890a9c5b 0x37b2718c88b1c5f 0x23ac18386250ce6 0x26ac1b9836b1c62) (w 0xdac32d8cdd1c5e 0x38c66ff88188c4b 0x20c43fb81551aa1 0x1d1428486c69aa3)) (q (w 0x35445f645099712 0x15926a8c9150446 0xb3433e862d0912 0x1e8c4b18777129e) (w 0x17644fb818b0f52 0xf1c6704e338cb6 0x205c33e80550972 0x19ec2ce85a310f6))) (q (q (w 0x15450043c78cb6 0xde431283c69c6b 0x2cf46ff88e28c4b 0x21cc15b867b0b3a) (w 0xdac32d86251112 0x377a312c37906e6 0x213c1958e37857a 0xdac32d8e330cf6)) (q (w 0x3b42904e3986e6 0x19140328acf0222 0x32f43e18a4916fe 0x1fcc176815506b6) (w 0x168c41687bf1026 0xaf46ef8b990b3a 0x2c9a088c36b0d4a 0x20640e6830d051e)))) (q (q (q (w 0x166c2ce85a31122 0xdcc08888351732 0x4461bc83c71c72 0x19ec15e8ddf1679) (w 0x4441e3c88910e6 0xde41b9836b0cb6 0xd2c6a841118c4a 0x1a62088c6250222)) (q (w 0x102a312c30708e2 0x14541f985631506 0x26ac47445638196 0x166c2d088f50ac6) (w 0xde443c865b1732 0x29244158373111e 0x11946ef880d02aa 0x238443c888f057a))) (q (q (w 0xde41b9836b0222 0x1a6632d8a348223 0x20b44138c3d1281 0x19f42ce85a30972) (w 0x196c15e8ddf0cf6 0x28d634c811106d6 0x18942388e311b19 0xdcc1b582b5060e)) (q (w 0x19ec61e8c3288e3 0x12a444184b91116 0x1a640888373146a 0x158c54248838cb6) (w 0x166c4158c2911ea 0x19ec56c80cb08ca 0x223c25484b911d2 0x1a641b9836b1106))))) (q (q (q (q (w 0x167443d48838cb6 0x21d45a8867b187a 0x1fe425c84eb09e6 0x1a944418cbb0952) (w 0x1a6408883790cb6 0xdac34c865b078e 0x19a2088c37906e6 0xfcc67043c78ac6)) (q (w 0x25ba334c87500aa 0x2cbc6f64883861a 0x11942b187ce946b 0x158e416882707e6) (w 0x158c1868cf91469 0x16742d184b9156e 0x158e33d867d0b36 0x7d613e81f50285))) (q (q (w 0x1a6435283ad0ac5 0xc1c6db45638cb6 0x285251ac8150f7e 0x217402a8ce1094e) (w 0xc3467c8db71be6 0x168c25c8ab7146a 0x19ec33e879f0b3a 0x196c34c86a5075a)) (q (w 0x27345a08d30942b 0x209c37e80cb07e6 0x30ce3df882d1026 0x312c69d802b079d) (w 0x27f4703840b17c6 0xc3467c846500aa 0x38cc61949fd8b36 0x168c25c8ab713fa)))) (q (q (q (w 0x19f43cf859b0b3a 0x2e9432d86a50cf6 0x1a641d68563142a 0xc1c3128db68ac7) (w 0x1fa432d869910c2 0xf7c00649fd8ac6 0x11e467e83ed171e 0x2f1c1f9864d0c8a)) (q (w 0xf7e33a8c3d159e 0x23d461488831055 0x12e447480cb07be 0x195c33d867d0b36) (w 0x20340aa89fd058e 0x196c34c85630fd2 0x2b3c31b83de87db 0x12e4334887a87bf))) (q (q (w 0x205c33d867d0b3a 0xfb441f865b0d32 0x1bbc3568df88ac7 0x9c43ce892b12f2) (w 0xecc045865b13ee 0x93c0fa46578762 0x7d604586a91716 0x7040a1811b05bd)) (q (w 0x1c5c38d87010dfe 0x1bea0e0c08b04fa 0x280c0a180bf0de2 0xab415781c100de) (w 0x29e424085550dca 0x1ebc36d893315ce 0x22c32b81f50f6e 0x167434283b10766))))))))) (q (q (q (q (q (q (q (q (w 0x196c33e84b90cf6 0x140426d8a488287 0x25e44998b2b15ce 0x5540a1873d0e7e) (w 0x50e32d85230f3e 0xc4c6f78a010fe9 0x21620e0c0550b6e 0x218c27584f305da)) (q (w 0x7043fb88311aa2 0x7061a5834d0ff6 0x8ec4a08dbf0111 0x20643f982ed02aa) (w 0x16740e08813105a 0xcec1a683411732 0x44441f86990286 0xfcc42e40898ac6))) (q (q (w 0x2ecc524414390c6 0x1a7c39e84db12f2 0x196c1a68d8b04f6 0x35c20e0c6850a46) (w 0x23a428680650b72 0x12e45248115082a 0x19f426d84df09ca 0x148c13d869f0d3a)) (q (w 0x70442386851172 0x1f9c468880d02aa 0x13cc6b841f58cb6 0x1e34030811509d6) (w 0x223c11d82ed1b7e 0x211c1b181f50682 0x44459b88610382 0x23d434c880d02aa)))) (q (q (q (w 0xfb443c88b91852 0x22432d87e711a2 0x7d61898dee8383 0x7d44308c211801) (w 0x15467083f311ea 0x196c33e84b911d2 0x3074430424f901a 0x20ac127834d0696)) (q (w 0xfb404488790382 0x16dc71a40898d32 0x30c3dd41c18626 0x33e47038d6c849f) (w 0x238213ec30d156e 0x3452156c089107e 0x1d0c595811f00de 0x27dc3ce87a912f2))) (q (q (w 0x44434c85230cb6 0x22447087db118a 0x238c02a827c80df 0x9f633d867d0b3a) (w 0x30941f6c55b14f1 0x21cc700890f1266 0x2e5442d867b04fa 0x1a941d6806f1082)) (q (w 0x44434c85230cb6 0x201c47087db118a 0x1be04482ad104a 0xd3442d8b951081) (w 0x201c1d6806f1a86 0x1be04482ad104a 0x342088c3dd1c31 0x176c24382cd0312))))) (q (q (q (q (w 0x3464998a7915ce 0x1b14459817f1561 0xab64b180d084fb 0x9f405a81890599) (w 0x12063d78b8a816b 0x1edc53c88bf0d51 0x185a26fc6850f52 0x5c55285ef0bbe)) (q (w 0x140428685150d4e 0x40c19c45558b66 0x5c34a821b0662 0x1eba2b1c2c309d6) (w 0x14e42aa87b7055a 0x21d417a879b0ac6 0xf7401f8e3710d6 0x36e402a8be319c2))) (q (q (w 0x55434285b308ca 0xc346888dac855b 0x202229cc8671116 0x14e415687f915b2) (w 0x1bc34c84a90972 0xde41b9836b0cb6 0x1f2471b87cc8a73 0xdcc1bc853906d6)) (q (w 0x12e46f445398d32 0x195e4378ad91192 0x12a425c816b10b9 0xaf41868ad915ee) (w 0xdac0ef86a5075a 0xc4c51187f882d7 0x14e40b5884d0ca6 0xdac03786990cae)))) (q (q (q (w 0x213a0b5c68506f2 0x219c23888850a72 0x5ae1bc837302d6 0x1eac64f804f1435) (w 0xc3468885b3033e 0x195e1b58e368a73 0xce4524851501f1 0xb0c11d84270e3e)) (q (w 0x18241fa87210026 0x9a42c5895b03ba 0x2b6c30b8ce11366 0x179c2d9846500aa) (w 0x20cc07cc28f033e 0x1bc35286570f96 0x1a641bc816b06d6 0x2dcc0248b628c13))) (q (q (w 0x67c68887ab0a72 0x219c41a830d0bce 0xdcc1bc816b0c12 0x5ae03785b306d6) (w 0x154597803f19c1 0xbd43fc45399c6e 0xab43fc44218842 0x10846e38313109a)) (q (w 0x12e432d87c910ea 0xab602a8ce1007e 0x321c0be85d1193d 0x21745f380751802) (w 0x15e42a3879f03ea 0x1a6429183f50fbe 0x12e434281df00de 0x34648780d080eb)))))) (q (q (q (q (q (w 0x2e1c49586ef1c02 0x1a1432d82a31802 0x17bc59c85888c13 0x185c36d86e90376) (w 0x1edc3d985df0946 0x14542aa8017154a 0x1e5c2b18a490a1a 0x7d417a8da710c6)) (q (w 0x36e4232831902aa 0x16cc02a8be307ba 0x1d41f986090f3e 0x33841f8803f055a) (w 0x14e4254868500aa 0x5ac32d806f0b66 0x1e7a156c6990a46 0x25e4600885703ea))) (q (q (w 0x1a1432d8b8910de 0x2cac2f8811e8947 0x2134068873f0f5e 0x21ec2108dc70626) (w 0x1f24435887507e6 0x196c25184b90d0a 0x12a402a8ce1007e 0x148c03785b30a72)) (q (w 0x136c6a644218d32 0x145468a8a490e7e 0x152c62883ab022e 0x369c3e287970586) (w 0x1e7c0aa81f505ea 0x1d46dc86a5075a 0x182418c805519c2 0x14e425484a30842)))) (q (q (q (w 0x1a64291806f0b66 0x14e425484a3055a 0x1a6403785b302d6 0x8140618dba822f) (w 0x283c01f8aa513be 0x36e402a8ce11c0e 0x1a64156c30d0b66 0x2e2c68a442180de)) (q (w 0x34439f87af0766 0x1556342865b0a73 0x158e18981a31b8d 0x21ac43a8555109a) (w 0x128c25c806f0f92 0x12a402a8ce1007e 0x155634c85230842 0x17c42bf892f023d))) (q (q (w 0x1a1432d8b2b0d52 0x1d0c58883b08aff 0xaac2bf87b70f5e 0x19ec0fa884f0286) (w 0x12e4291865b0f3e 0x1554304805519c2 0x108425484a3022e 0x45e34c852302d6)) (q (w 0x45c3ef85630f89 0x338401f85550c12 0x128c25c806f00aa 0x5ac21085230952) (w 0x1e403341178d32 0x7741d582410476 0xfcc10082670e42 0x179c0cf828f01f2))))) (q (q (q (q (w 0xab46dc883310ea 0xfc2d98be307ba 0x3402033c05519c2 0x2bec5958e290a02) (w 0x300433d879f12f2 0x20c207cc6850cb6 0x154c5f2879f1b8a 0x1d41f980f900de)) (q (w 0x45c35283ad00ce 0x2f8c1ee8ce11b72 0x128c25c85b300aa 0x1bc156816b0952) (w 0x92c5b640678d32 0xecc5d68a730116 0x1d0c36782a50762 0xa3c0e084df109a))) (q (q (w 0x196c3e488671066 0x6ec61b40758d0a 0x24ac57d89c90e0a 0x77c32d8c010cf6) (w 0xb8207cc4b90d0a 0x80426f81bb0db6 0x213c0cf828f0556 0x210a0fac5b31062)) (q (w 0xc4c0e081a31b8e 0x19c03a80f903ea 0x12a401f84b90946 0x119402a82ad19c2) (w 0x16cc2a986990a46 0x45c0b5865b00de 0x18dc6038ae080cf 0x1d606585710aee)))) (q (q (q (w 0x17942ef871116fd 0x1e0c2a5816d00ea 0x32c33a82f50602 0x16c43f9882702aa) (w 0x21203ac2bd1b72 0xec06381bb1666 0xc40438b1903d2 0x23ac69e854716da)) (q (w 0x30a439f8707156e 0x148c3ef88b101a2 0xdec1be806f0d32 0x3e60c182750972) (w 0x1c1c69e80311631 0x45e0c182750e7e 0x243c4998b230599 0x3e40658675022e))) (q (q (w 0x148c15e80750306 0x1bc2d880670d32 0x12e41bd837d06d6 0x375c55e40f98952) (w 0x30a469e887b0062 0x34413a873f0e0e 0x1f24435881710ea 0x1a6429180f9178a)) (q (w 0xde4111806700de 0x12a425c837b06fa 0xf7c61488d481f3 0x1f5c410886f1192) (w 0x12a425c80f902d7 0x19c03785b106f2 0x30a443140f98d32 0x1f1c42e81f587be))))))) (q (q (q (q (q (q (w 0x19c03a82418c4a 0xdac34c806f0b62 0x3e41bc806f0d92 0x45a07cc4a90972) (w 0x222c55b80cb1ab2 0x12a425c80d11852 0x1f344408885109e 0x3e422d84711032)) (q (w 0x148c1b9837d06f6 0x1a640378db900ce 0x1ef440e853881a3 0x3e625486850cb6) (w 0x1b6439f84871a99 0x196c51a41179b16 0x7d63e381f4855b 0x12a425c82410559))) (q (q (w 0xadc55782d88483 0x209c1ac82f50ca6 0x2922156c7f3102a 0x1e7c28084db02aa) (w 0x25e44998b2b15ce 0xdee6c5873d0e7e 0x3e2156c65b055a 0x3e625481171042)) (q (w 0xecc68a8b110901 0x45e342865b0762 0x1cf44bc857f0e09 0x2064155867b022e) (w 0x196c41087bd102e 0xab4120837b0d0a 0x34425484b901f2 0x16c403386990a46)))) (q (q (q (w 0x2062068c65b00de 0x1e5203ac81700ea 0x20240aa823b1b7e 0x8ec3c940f99086) (w 0x30a417a8e0c822f 0xf7471342418f3e 0xf42c68cfd07be 0x9043388abd07e6)) (q (w 0x36e42d880f90f3e 0x30a444842ad86f2 0x19d4180803d07be 0x116c4458d590196) (w 0x12a425c8075055a 0x1bc6dc85b100ce 0xdcc1b580d10d32 0x12e4254407586f2))) (q (q (w 0xbd411d8782855b 0x14045aa871c86f7 0x136c2438a49162e 0x92c08f437d8cb6) (w 0x1d0c5398b2b0762 0x1e743d4823312f2 0x2064152837d15ce 0x55425c882706f6)) (q (w 0x1ef43f988130952 0xdee32d85231042 0x30c4210c23b1065 0x19c3cf8241078e) (w 0x1bc6dc85b108ca 0x2cda1e3c69901a2 0xa8c6008c05170e 0x116e342865b05ba))))) (q (q (q (q (w 0x116c25c83c701f1 0x1bc6dc80d106f6 0x1a6403a84a900ce 0x224401e83de81f3) (w 0xdf44458867186e 0x154c3cf8c2902aa 0x12a425c806f0b62 0xf7c6fa437d8d32)) (q (w 0x1b43e487df1852 0x9ec4bc8743005e 0xdf4573879d0f52 0xdec22d816b01f2) (w 0x36e42d880670a46 0x12a425c80d100de 0xbe34c865b00ea 0x20544098e2313f5))) (q (q (w 0x102c0e88a8280db 0xfcc07ccc311682 0xf1c16e8241157a 0x12e46dc84651c1e) (w 0xbc03686990952 0x1bc03385b101a2 0x21d4312885c82d7 0x7d631281f48483)) (q (w 0x20cc3fc8de31099 0x16c434c824103ea 0x378c42e41f580de 0x3e455e42419086) (w 0x224207cc8630286 0x17444028a5b1862 0x24cc1d88a7903ca 0x1edc3d787430db6)))) (q (q (q (w 0x3794424427b85ba 0x1aa428085ef151a 0x90407c827b1656 0xb7433d879f1852) (w 0xbc036816b03ea 0x16c4232868500ce 0x12a425c80d100de 0xbe34c865b00ea)) (q (w 0x36f41a688db1025 0x2062033c33b056e 0x19e03387fb0682 0x28ea036c34d1b61) (w 0x1d60038061034e 0x34664a80650b0d 0x3c64a8dd11b7d 0x1a5465240f9856e))) (q (q (w 0x7d634a8e1c82d7 0x3722120c2550d51 0x70c0bd4255860a 0x9ee3428b888387) (w 0x37721bdc6891709 0x176c351437d963e 0xf7e2e58be8878f 0x262a22dc4e5078d)) (q (w 0xb62238c8b10fbe 0x128e3298481835a 0x1b9a272c5e900e9 0x145c689453982de) (w 0x23222aac6b90d6e 0x19f22b1c44b0942 0x2894413457f9a7e 0x11c646484708b13)))))) (q (q (q (q (q (w 0x14722b1c44d0ac5 0x37ea28ec13309a6 0x21da2f8c429002a 0x101a304c88d06da) (w 0x290a312c3d50b36 0x2c7c169465787d2 0x1ab649b869c8cd3 0xbe2364c5e51691)) (q (w 0x373407c46d9873a 0x14c20340f981de 0x19bc59f85548dcb 0x2cfc30386b68aab) (w 0x2b4a377c66f010a 0x310430d46f188d2 0x1bee2fd85ad154a 0x12ba37fc9350d45))) (q (q (w 0x31aa380c6370c62 0x218a383c0851496 0x1482388c8f50ca6 0x134c085471789a2) (w 0x11e428c84ae8e37 0xcc413286be8e3f 0x2440874265873e 0x144c38040918226)) (q (w 0x24cc39e89428e03 0xd34395892b0e6a 0x62c61247ab8d16 0x1f5e0c981fe8f9b) (w 0x1fa64f787591275 0x297a1f3c3e71c25 0x142c29747f38b6e 0x8e616082388a17)))) (q (q (q (w 0x1252441c5f70fa9 0x32ca459c4971ade 0x178400648bf89da 0x24d61fa8db2925f) (w 0x9c61ba82711819 0x11cc4a0c6551311 0xad418182f89287 0x57c6be80589313)) (q (w 0x27262d88ae29317 0x5c60b6817105f1 0x25242aa86471901 0x155614c86dd02c6) (w 0x3ee23b847501f5 0xf324a4c68f1805 0x2c12075c07d01d6 0x195451b49fd8bd6))) (q (q (w 0x285632e8af89403 0x320406789350109 0x3ac1e681b31346 0xb3c4fe802b1906) (w 0xd8c27a866f056a 0x195424b8a010206 0x33e32a82b508ae 0x10a400b83cd10a9)) (q (w 0x252400a85f1001a 0x19bc27684f5019e 0x2c92067c655056a 0x3400b8643079e) (w 0x166c4a480150be2 0x33c47e88b281d7 0x33e33782b50caa 0x40e0b88d57167d))))) (q (q (q (q (w 0x392167c66f1906 0xb3c5c784578046 0x41c16b866f1906 0x33c32284771402) (w 0x33e1838655056a 0x1b441b834710fd 0x19ec31087a4859f 0xf42459c5a30f4b)) (q (w 0x358c32749358332 0xb5a47ec49911fa 0xc1c64186550206 0x6ca081c66f056a) (w 0x320c067810317b2 0xac16a83630cde 0xad432a830705ae 0x380c23b88fc8207))) (q (q (w 0x33c08181990ad2 0xc1c641865505ae 0x24d2081c66f056a 0x40c2494569835a) (w 0xdb436540cf819e 0x1b2e3358d368207 0x38247ec1cb1ad1 0x176455a4935994e)) (q (w 0x960128c1493fb 0x289633785ad1525 0xcca114c5b30451 0x17b251ac339046e) (w 0x343a51dc41b084e 0x297e2d68a498cd6 0xe0c18e82510d51 0xbe44a58b3e84a3)))) (q (q (q (w 0x38b416443838cde 0x1ea43d189630eee 0x2942549c5d913ee 0xb22528c2b5060a) (w 0xd0e152818b0686 0xa8c0df870b1561 0x474018470b8306 0x1b6633786d8956b)) (q (w 0x1c743ce83ed0591 0x2a040c98cd487db 0x2ade2a38733116e 0x162569c6950c9d) (w 0x11cc4f54ad99aa6 0x2b6e0958a2693d7 0x1282504c2b91411 0x4cc1994b058372))) (q (q (w 0x2c4652587070d72 0x8c619982310671 0x10e2203c099080d 0x17ec6474439869e) (w 0x2c8e34587869633 0x3494492862d160d 0xf341e884908c5b 0x10a400b800d002a)) (q (w 0xfa432f885c8853 0x211c4898848924b 0x2a040c983ce960f 0x2c9670485b51b6a) (w 0x2cbe3e9834b0f8d 0x34aa302c68f0c09 0x82a599c3e307b6 0x29cc35480a702ca)))))))) (q (q (q (q (q (q (w 0x6c1c087ad100a 0x2a4002420b84a2 0xc7c35485c102ce 0x16128801b14e6) (w 0xb941708125017d 0x2dbc55489ee8153 0xef40ae89d8817f 0x18c44c74167878a)) (q (w 0x17061c98e2e84a3 0x1eb623d80c50961 0x16b62d68c7f15ed 0x1624c7c4d315f9) (w 0x11e4255858d0a32 0xfa433d458d87d2 0x116c1bd874c95fb 0xae44c8474d8d0e))) (q (q (w 0x125c1fc87ad079a 0x2ccc2f5847317fe 0x25843d685190f32 0xfe45ff87d30cda) (w 0x1466239849707b6 0x146456c89410ff9 0x11cc24b83f917ba 0x1542d782028a33)) (q (w 0xc278889c8bd7 0x18407787989323 0x2cde11d8115021e 0x2bf22b0cc130ac1) (w 0xd6c59b4b398b46 0x26444d24b3788c2 0x2e924c8c52314d6 0xf845894b37966e)))) (q (q (q (w 0x12ec6ae889e9627 0x12f444e8b418ca2 0x228c4c888a11bb2 0x29ec56c49919672) (w 0x229253dc3f3159e 0x14645998a7b138e 0x11cc24a849709da 0x12ec5a0889f1146)) (q (w 0x214432a85230fa6 0x19ac4a445199322 0x13d41ed849294f7 0x229c067886895b3) (w 0x29825a0c65b0cc2 0x2d562e88b498b62 0x214428c8b410cf9 0x16c44fd45199322))) (q (q (w 0xfcc5a388a29323 0x229444f86810b46 0x229c521865d0cbe 0x146444e84bd0952) (w 0x1dd44998ac48a33 0x2b1657e886293f7 0x7bc08e82530061 0x1c343a183b103d6)) (q (w 0x1a7c70b869c83df 0x23d42f38bd684a7 0x19ec471859b0b46 0x238a5a0c82d1486) (w 0x325b1c4bd1b32 0x23d25b7c5df0bca 0x1a546944b858c76 0x11fc0174b898d2e))))) (q (q (q (q (w 0x221e44388a49717 0x4525c7c97100b1 0x36fc3c94bb380c2 0x56c278823b1766) (w 0x342c424880f1122 0x2f1619d834f068a 0x257e18f895f0d39 0xb640d381950f25)) (q (w 0x1cb44754bd786c6 0x23e4330867d0972 0xd040aa847f005e 0x79461f816897b3) (w 0xc745d6824d0116 0x1b3c67983b305c2 0xaac33087430db6 0x14a45b6416986da))) (q (q (w 0xecc126808b0236 0x1a2c1a0869f19e6 0xaac33082e105c6 0x13140744be586da) (w 0x8cc18f81210156 0xaac1718be50e7a 0x1a7c218867d06da 0x19ec0b487a90d3a)) (q (w 0x2f9e34583410cc2 0x13142df852909cd 0x1cf418f831d0766 0x2f9c395892b0e6a) (w 0x1ea434f869d0862 0x198433d867d02d2 0x1a2c1a0836d0556 0x23c45ec880e9803)))) (q (q (q (w 0x1fac33e8c01097a 0x2f6633088d5117a 0xbc475872d11f1 0x45a601c47f0972) (w 0x2f4c6af411785ea 0x301618680c30582 0xafc0e282cb1abd 0x6843c942cb861a)) (q (w 0xbea609cc050322 0xad400980c31676 0x2b3447a4b3b860e 0x2e443884c159722) (w 0x33c4074c21858e 0x304c03c8dc89867 0xc1c15a87ed1abe 0xad461082d6986f))) (q (q (w 0x30864168b3b182a 0x33c47184bd186e 0x23e43378307101e 0x2e3e3528b8e986f) (w 0x20b261bc523186e 0xb5c1358acd170a 0x19544b882b5060e 0x194c5668c1e970b)) (q (w 0x238c044802f060e 0x23e445282b5170a 0x2e1601788e28113 0x2cec19d863f1536) (w 0x22943298a5112ce 0x2a6e044830711f2 0x1bc23b8941101d 0x30dc47888a51536)))))) (q (q (q (q (q (w 0x30cc044c08911f2 0x12e46ce88ea9537 0x304c4168b3b182a 0x19bc15a880f05ae) (w 0x2a6c47183070112 0x13c655880e9827 0x30dc47882b51abe 0x308260ac3070112)) (q (w 0x305418380890cde 0x2a6c47188eb0972 0x2a6c06587009537 0x30dc47880891826) (w 0xad41818d9c8113 0x115440747018112 0x15fe380857e9537 0x238a609c35f101d))) (q (q (w 0x2242bf84b91536 0x27c2044c70111d6 0x15fe1e283bf0722 0x1c065458147101d) (w 0x21ea54dcacd05a1 0xef2566c0891696 0x19b435b4c158512 0x1fb438083bc983f)) (q (w 0x313c54d4701877e 0x1c4616388f50e22 0x193415c8bff0f25 0xae416a4a9b85aa) (w 0x290443d4c218f26 0x1e4a520c4bd0112 0x238a4e1c9c319e2 0x20b43888a9b1482)))) (q (q (q (w 0xb424e1cc4f1386 0x23c40b08c2108ae 0x267222bcc4f1386 0x4d456d84430042) (w 0xa7449381310716 0x1c043f682931516 0xf1424d87110aa6 0x23e21c5c1df02a6)) (q (w 0x1a2c3428891071a 0x2ff435080da8e03 0x23c41c5882d03f6 0x54c24d83c51696) (w 0x1954471808910f6 0x284a1c5c80f08ae 0x27da22bc72d0a66 0x19ec2d187050f3a))) (q (q (w 0x14ce330868b0702 0x21ea1c5cc130715 0xe2a350c089149a 0x1a344c6438b8622) (w 0x1a2426e869a8e0b 0x263652188e28e23 0x22443d8bd91121 0x26324cec38b114a)) (q (w 0xadc4078359169a 0x22443d8661133a 0x168c4bd88f4931b 0x20b440783590cf6) (w 0x19844ce87ed0626 0x238c32a808910f6 0x291a4c6c98d159a 0x300c475815f1496))))) (q (q (q (q (w 0x267434987ed0972 0x2294471802f11f2 0x270e4c688f10716 0x10fc034808f01b9) (w 0x124c5eb8a6f004e 0x385423b810f022a 0x250432a894309e2 0xadc04486a11386)) (q (w 0x203c0aa899d06b2 0x37aa044c98d11e2 0x184588846b052a 0x1954037879311f2) (w 0x8ec07c86310c66 0xd344248d4711b6 0x203c1ac81550112 0x22943f6898d11e2))) (q (q (w 0x2264ce82b70716 0x22fc07880271235 0x195c43140f98836 0x1784694438b8112) (w 0x2ba438c82470bd2 0x10fe1ad87ed117e 0x1947148a4b05fd 0xd6c3f6806100b6)) (q (w 0x45c47542ff9092 0x10fc5a08caf033a 0x218c1f4884905fe 0x138c13c41178112) (w 0xa8c2ec8ca30e22 0x261c5b142ff84e2 0x11cc17f88f50ca2 0x1e8c33e8caf11d6)))) (q (q (q (w 0x1fac0be82c91232 0xa8c1f488d5117a 0x26ea21fc08910c6 0x1a86506846b8b36) (w 0x23d43e6875905fd 0x1fac08b843f0d42 0x22443188d5117a 0x2f64448838b11c6)) (q (w 0x2e3a08bc8f9101e 0x15ea17fc3ad0a46 0xb841728377014e 0xa3c02a82010376) (w 0x1f340c0882d1092 0x166c4dd88f505ce 0x283400d817d11c6 0x24846128a43195e))) (w 0x1cf439f892b121e 0x1fac15182ff022e 0x22443183e9117a 0x22f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,121501739647029),(2,285875019621623332832922959478562863493757370345103366),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(18,4706088540011644650869879785930885),(23,954832945695694908),(24,3542126168214151086089),(27,12618536781614682906631),(33,145136608681988),(35,1148544913942175927),(38,1031438677166071941),(44,139653010686070),(46,8117490733720645378193),(51,1031423824832733224),(54,102266124640317),(55,125358553686081),(58,71333560148281487013421189),(65,74355837817346209709605008),(66,95668115996806),(68,15436521574),(70,64685353525544476593324072),(72,990895282651873425),(74,869294795788623926),(75,1107986675685277846),(84,767606849055217928368432660498),(89,1387155418501259283),(90,8052879209406021859830113964802054),(91,19949194638158980586717188),(92,25389877335258875740340228),(95,31133234335241879987593257),(96,117110539018387),(103,1148535015250239645),(104,8117549279966917795987),(105,963870386419851410),(115,4685959416470888136740),(116,28683330126454147512456834814838543505086860214290),(117,5172623589183502739356414096326761),(121,9408695264887715545258),(123,986391685037916307),(124,544759813833350976849025736861),(125,959382731590189211),(129,11437445232199628939305),(132,53199119357142800555049013),(136,127558718431396),(139,8485961694399062048823),(143,6490608786370943529366907299151878),(145,105015240040582),(151,130857454641328),(157,65893984296366659362726035),(161,896315288739037236),(179,7121289991998519246982),(180,71946939985828455861025151938879479814),(181,8670816494189718904986),(184,9076653869361651818659),(216,1026919682631073957),(218,539798683283568282616250826892),(220,3383639),(224,12148121769),(225,68310876637340193592213667),(235,819750800968704162),(236,1035923583082487970),(237,1035927981732987047),(238,1035927981531652258),(240,15975173135896802664489),(247,71946574880165415389265117652260782113),(250,8744815140217403359386),(252,93697986771819781488566322),(261,2341888177456319076855661271398141874608073662858923253766),(263,140204243247294),(265,765117070499266764176638795829),(272,1076462577201275042),(276,1031438675689709737),(278,1031445275242553477),(280,75564874330933331781591194),(281,3383611),(284,9076766462650938220691),(285,102815948365981),(288,115457101795695838296924199),(295,7822243735055235055700),(296,135802304004277),(297,1010273924511176140123651145773),(298,6752323575429989646470),(299,14093884496544902397999),(304,100067035119783),(306,631424986976067841270991962287),(309,117110270763177),(312,1441187618577834029),(313,11806488200064943906857),(316,4237577165269192257023071354952499991641694214),(317,210015244697679),(318,983017480915911197966488092676),(331,74356059173768196061970566),(342,8523538517),(357,9408663733092046110883),(359,105565599924285),(360,103366442524836),(365,11437445230550093021225),(367,1396149973036613654),(374,129208119943341),(378,118210050629779),(379,855785096552431766),(405,1026919682362122292),(407,855787295844155546),(410,1603406818917769252),(415,837768498280669245),(417,1387164214527172653),(420,2398355981899552628777),(435,1044961020786090153),(445,208913316880444),(446,73751374894019848358428712),(447,414379547786846249),(449,77075810226508334688944262),(453,126450683093077),(476,6678527593585029709868),(483,1711418441103540269),(486,887298196832829572),(487,109412279795844),(488,950348591616016516),(489,1022406185653944452),(492,25390246427773483714920452),(495,131403183644839),(499,604185469892033728732838142157),(500,974901),(501,8449532113851935424645),(502,124524045366235017458917426),(503,1026937276964839561),(506,15436792007),(515,8560226107788530950289),(522,269902968788186869195566759980),(523,1067481769849749549),(524,923326993851793540),(527,8670825501939333521581),(528,6899902028320287932460),(529,986377388634980484),(530,1058434982672908420),(532,9003065071243976417484),(534,9076626847213796245651),(539,1098979476296204435),(540,572012681570435117),(545,56825859922511189674950788),(546,1098981675722277045),(552,6912663593),(553,7121289991998519304352),(554,959372835784401053),(555,1148541614467588230),(557,1711414592812843053),(560,105564659490869),(561,130855642439825),(565,125908376911977),(568,529870376669163829950157144080),(576,9003042535651170205829),(577,609122116668419432823647404168),(582,1531274456680013844),(585,14765695172),(589,106115020128413),(592,103367511432038939215175750),(593,1031427680909017221),(594,103368729025234195102474310),(596,1040472),(598,122060220711062),(601,12349415574),(602,1908791),(611,8449410519962276364451),(614,604182445806381054213051416672),(620,9224362949183414198299),(623,1069650319314744444029474684988),(626,61964385046268110909448325),(627,262472305979671137239970709570),(636,1148545463832068286),(639,9408884439714182324393),(641,70126220726139199461548168),(644,4259615216634865379300079022350520556188090398),(645,58493130969887786238063657035741003806),(652,864777446627999785),(654,123160269340827),(655,1144037465621479582),(656,1144036915530088606),(661,14429905065),(662,7859155249147243921555),(665,38387158363452064718577709),(666,6936754982421794078865),(668,131403183644837),(673,3969935580539473968679928356883916310154911780),(676,1099007517265797284),(682,77077322904561674620313734),(684,6778445865),(688,13134568226422340124708),(689,12618536781614682906703),(692,8449559144797226287238),(693,4685765761137155350569),(697,64877964754985),(699,1062977070777794724),(702,135254830145683),(703,58337607600940520563802246),(705,886458768070675113715790438441),(707,8043699253277296402579),(708,117659019182120),(710,9076784490794282647605),(713,1071984270166769830),(715,8523427187535832834217),(723,963886876409471060),(724,8523427186985137258630),(726,8523251547150365360297),(734,14794640053176776130566),(736,1148536115432972469),(742,8670825501388973645981),(746,15053034105989635784749),(750,127008023019689),(753,959369537249321107),(757,1040432680335098020),(760,75566940623005555088785586),(761,1648378493627318318),(770,1148553160681832623),(772,8264979114614571147327),(786,936857583271878725),(789,1042378157802076468892043608100),(790,3984965149811873849380),(791,101167351988371),(797,7919673385),(811,6510256181),(818,12618144956902162473030),(820,604171565474004530245985992744),(827,869299743725060230),(835,208914390417453),(844,15033425985),(854,4501491978483175751712),(855,210564664885340),(861,140203706269886),(862,7748454942596971497850931870908534),(864,963872581348958266),(865,1071984270166999255),(866,14647012050793696116740),(867,63473212966842433501781209536843579458),(868,130857253339341),(869,631419546256495273124151230629),(870,14610172612439680614406),(871,3547451),(872,15089787958356128956422),(873,1108014716520554694),(874,93393504530379917767442468),(875,3481897),(876,9408681751889541742758),(877,3547447),(878,9408708773487305949344),(880,14351918195407746891782),(881,101167351988383),(882,8560226107788530884753),(883,131403183644834),(884,3481959),(885,130856716443824),(886,1004400035360940166),(887,77078245412901594504233094),(888,129754184622225),(889,123159665344601),(891,33551602663466231138893870),(892,1076460377775333538),(893,631419242290789703765602738310),(894,11611119761),(895,176478864769084),(896,1035934029986095206),(897,134152969453749),(898,14093884494344268242999),(899,77078245480457787938046086),(900,3449129),(901,31435871586986662495100969),(902,3547433),(903,986386185600581779),(905,6980116565),(906,193133457167108237248782532614),(907,1144036915261628574),(908,97318390186118),(909,8228234248557685874828),(911,1148553159608295574),(912,126456052408487),(915,959370087072440467),(916,9261373514976482222230),(918,140202833797280),(919,2941239),(920,3449191),(921,127008962683044),(922,3416379),(924,1076457628526428294),(925,89070240825423),(929,3547457),(930,14499618272979467206722),(931,8523265057399155851398),(932,134705677983913),(933,923328092960784517),(934,119697676050193161264791597),(935,11806488200064876781609),(936,1044956624216260784),(937,118209849516168),(938,240188780772721990180549558340),(939,837765198806908986),(941,101166412464273),(943,3449175),(944,3514711),(946,959366238378991762),(948,463041867043928677747883294852),(949,1044961022799421613),(952,3514721),(953,774708206148550700),(954,3416421),(955,3449189),(956,954868682038452288),(958,3383655),(960,3137857),(961,756693807639068712),(962,125906229469350),(963,15237560108916392214578),(964,1144003375592931454),(966,1026909785281298532),(967,8560158545546373832840),(968,89070912028804),(969,1035916984536039526),(970,963859390498111574),(971,810737003167514676),(972,864780198695960640),(973,819744202422255670),(975,156),(976,74357719596934553090203814),(978,4501473983875741229097),(979,135802639523997),(981,11474167581911940481069),(982,135254360244371),(988,47152018080079915230937104),(989,954852191243370580),(993,9224214310602019152006),(999,122060220711095),(1002,1053962173800874068),(1003,70126146975193350909771939),(1004,65894279507321682803384404),(1006,8080516166485946712196),(1012,50581494734868),(1017,125908376985769),(1021,102265923313725),(1023,140204243247326),(1024,1396149973036736550),(1026,1396185707433091110),(1039,1396149973036736534),(1041,1711437684637442101),(1053,120960574849203),(1055,8523653161),(1066,16846069956),(1068,1053962173263806516),(1078,56826413387887094682329232),(1080,106115020202153),(1089,9408915957763809050708),(1091,1035951624118124608),(1099,58337570662409229239976070),(1101,71333560125763489614766213),(1108,1148521271623344298),(1109,118209849516213),(1111,1099008615502201037),(1113,549494683903303721),(1115,125908847075538),(1117,96767761850508),(1121,1148520721598988442),(1123,7121289989799294533766),(1125,11437445230550092947478),(1127,852055),(1129,123616244075262640916799494),(1131,8377244297794979301006968348926005),(1133,125906632220845),(1149,8449455557607280443525),(1150,77078097838972648086167721),(1151,73752924596187718491054169),(1152,6899911046515867852950),(1153,52594619603403980974112900),(1154,8523224525002375504008),(1155,810740296265998376),(1156,169880720990261),(1157,968378385838825650),(1158,8560158541697680441480),(1159,3416373),(1160,58337460022478833164984454),(1161,7919689829),(1162,98967589756989),(1163,208914457526331),(1164,3449141),(1166,968375087236645000),(1167,3416405),(1168,1387141674270367764),(1169,3481957),(1170,14362771575),(1171,1026915284316102803),(1172,64878166155349),(1173,3383607),(1174,19647332235249081842450464),(1175,1067472972145860741),(1176,1603340847884836900),(1177,3416445),(1178,963871487542050952),(1179,1715907196317302816),(1180,127558181560518),(1181,169328750534676),(1182,1044936279962468497),(1183,1040457422299635846),(1186,8560158541697680457892),(1187,1044941227764793508),(1188,77078097897524392185446578),(1189,101166412513425),(1190,11363649245956354228269),(1191,1387164214124494893),(1192,9224227824150619988131),(1193,11363464594523139973161),(1194,71333523232275341860118673),(1195,9002853380618328506525),(1196,125908847091925),(1197,123706736386182),(1198,134155184283795),(1199,36876222274222277297324058),(1200,1108007568553976006),(1201,3547445),(1202,122060220711091),(1203,1098981675520925843),(1204,314473646274691918979631038534),(1205,3449143),(1206,572008833682432038),(1207,101166412464278),(1208,17047535735),(1209,1108007019066613958),(1210,64079451742694310860136532),(1211,9076870067985375895718),(1212,3383679),(1213,9003042549395535339654),(1214,1108003720128938134),(1215,6789185538379547328645),(1216,3121505),(1217,9372044971119771721854),(1218,3984911086825136062496),(1220,9076667383459068944550),(1221,9371729704300032606326),(1223,122608030015634),(1224,125906699329709),(1225,2576168112700718175857000131002448),(1226,1071984268623225001),(1227,9408708775135029731462),(1228,101716972797992),(1229,17047142519),(1231,14094388937636923261046),(1232,99517815881786),(1233,959364587500781715),(1234,15101296800),(1235,954858789118541908),(1236,1099003118413848772),(1237,7919558741),(1238,127558449938568),(1239,8412530542063915925548),(1240,2629941),(1241,8449401514412490408072),(1242,97318120980524),(1243,129757943177392),(1244,15235457220),(1245,127558718496932),(1246,8560316187477793636484),(1247,134155184333013),(1248,11806208974138261184544),(1250,4706083584322330994628697533776004),(1251,843877),(1252,125907370123400),(1253,486424497843789872),(1254,1044962121572728982),(1255,8523265057398015049862),(1256,74355727132375418508853392),(1257,6980116567),(1258,9224227823600461521050),(1259,869295345141883030),(1260,869299743993495686),(1261,257522057164172485525500239908),(1262,139652406853751),(1263,8560018913614342701188),(1264,12349415584),(1265,1148555359436677303),(1266,6715430087282637553718),(1267,9076626847213192241302),(1268,1044961022799683748),(1269,604179726792869281810321522748),(1270,74053606357933454424907910),(1271,208913383776309),(1272,869292046204256390),(1273,134154714382483),(1274,1711434935388569645),(1275,1711437684167639085),(1276,127008023134358),(1277,126034501659974905484509220),(1278,114861087413600143408472100),(1279,1148519072331612319),(1280,117110606323893),(1281,314473646569695690826415726614),(1282,14429905077),(1283,109412682227752),(1284,1098981675319533731),(1285,9003074085041173471428),(1286,852023),(1287,70126146975197199200444552),(1288,619026846056096037842839535750),(1290,6913040472),(1291,6980034645),(1292,8560118008751278309512),(1293,74355948493304303560294534),(1294,8560118009301034098824),(1295,1148524020670529670),(1296,3137917),(1297,1098981125765111965),(1298,1148544913740587177),(1299,57733144700127760042049676),(1300,7919640663),(1301,123709353992352),(1302,15235514581),(1303,1711423389912539181),(1304,77077138554231572078747805),(1305,1148520721666203798),(1306,75564874330933331513000077),(1307,134153036554421),(1308,14093884496543493054526),(1309,130307430506668),(1310,134155184300245),(1311,208915196117052),(1313,7919640661),(1314,9039760383413524512922),(1316,1148545463832297638),(1317,1148522920890466438),(1318,720951),(1319,828759099802173576),(1320,1099004215442186409),(1321,1008900880973963325),(1322,106114214707345),(1323,8523427186985137225864),(1324,16846127317),(1325,1062977070777671843),(1326,56523702313132271911280787),(1327,1148544913740472486),(1328,1062977070778040533),(1329,100067101573164),(1330,1098996520874254493),(1331,56523776100114064710279313),(1332,3449173),(1333,88521222914112),(1334,1148545462288375977),(1335,117659959255191),(1336,1026937274548273236),(1337,94905362591999278646181930),(1338,1026943871617933408),(1339,1148553159742546110),(1340,208915732987964),(1341,9408938485109069856946),(1342,130855843791017),(1343,1387144423317872676),(1344,8560320698775009304709),(1345,11678236809),(1346,127008492937366),(1347,130857454403729),(1348,9408965504504119541894),(1349,106114751643782),(1350,1071984270166966487),(1351,1053962173263740972),(1352,73752924614201564023783520),(1353,38387121321345129193512996),(1354,9003042553245503996109),(1355,127557644632197),(1356,869298093988061344),(1358,15369674962),(1359,9003074086690306425001),(1360,1099007517265797316),(1361,11806488200064943972400),(1362,97318121750662),(1363,1031425481080356997),(1364,3121463),(1365,3137845),(1366,106115624149137),(1367,1031423831544315944),(1368,1387137825644060708),(1369,208914457845820),(1370,3542126177560872361993),(1371,70126220964855821188276358),(1372,1396180759362289671),(1373,1387138925357015076),(1374,127008962699430),(1375,968375087236792486),(1376,7727912524778362573706740929732614),(1377,1387141124380270633),(1378,126455917641830),(1379,9003056068993060470917),(1380,1148547111555825837),(1381,119859250946199),(1383,127008023134391),(1384,40878466961410820043467013833714229301),(1385,74357940975877835846017202),(1386,55617081717386495296544919),(1387,712789),(1388,14295867549),(1390,828762947488735368),(1391,134152700993700),(1392,118211594469559),(1393,127556637565064),(1394,6980042807),(1395,208915732856892),(1396,846779544954445964),(1397,1099008066954502308),(1398,1031427680909017261),(1399,8449478083853298319529),(1400,140203236393136),(1401,134155788370125),(1402,1053962173263904832),(1403,8523251547150365376681),(1404,64878099079256),(1405,1022576860345975360118189383733),(1406,852021),(1407,14462598659850004201478),(1408,869292046472691846),(1409,68626385329632782282582868442585980983),(1410,124825944730198607066210374),(1411,1035953270164471852),(1412,32644834507276463230050340),(1413,118210453495968),(1414,959374485118951588),(1415,208914457567291),(1417,125909182619805),(1418,11437512780696078565398),(1419,1387144423317872660),(1420,1148553160413372599),(1421,1098981125563719813),(1422,7707630115175153710719401860759597),(1423,815242252061605928),(1424,869298094323605668),(1425,15237542083521692524594),(1426,1031448573777354898),(1427,1044936280432255142),(1428,990895283725639825),(1429,1720444884563509310),(1430,140204176105638),(1431,105565196967997),(1432,7674638261117061832844),(1433,1053962173867925638),(1434,8412679162495584509989),(1435,66498004349191165414187061),(1436,6778429481),(1437,9076834012796856631443),(1438,1026937274548166740),(1439,1148522920622030982),(1441,4685887358876850208804),(1442,869299194036560032),(1443,140203236565190),(1444,129757741859029),(1445,6510256183),(1446,959370087072440498),(1447,14362787959),(1448,1053962173263822902),(1449,10738532375),(1450,125909249728621),(1451,11363464595622852927529),(1452,1603338098971090985),(1453,1026913077574344741),(1454,579421832369809290518511001762),(1455,32644834507276463230066724),(1456,9408938480160462266546),(1458,851279846650101800),(1459,140203505017022),(1460,8449617691592382103648),(1461,918828891447042180),(1462,29017097570010325697298438),(1463,130307497607301),(1464,1148547662922703024),(1465,1044961020786090148),(1466,864795044854800448),(1467,51512290811308670691255915532754763798),(1468,139649520173100),(1469,981886984086839432),(1470,7859263336088862007430),(1471,1053962173263708200),(1472,14093884494344268292155),(1473,846777897163530373),(1474,8486457106853230288956),(1475,1860053724232704050),(1476,1130529963998928998),(1477,69824693149756),(1478,11806208974139200757801),(1480,6778716201),(1481,15975452360723302637616),(1482,99517413531805),(1483,100067638698036),(1484,1040488),(1485,564532698138107373520033136656),(1486,1531274456747122755),(1487,99517815881782),(1488,1585320401323098191),(1489,106115557138476),(1490,105565599014965),(1491,1071984270166646947),(1492,130857387352227),(1493,58337054090504974547550261),(1494,792376530320781445275872280607),(1495,954867036999491668),(1496,954869236559683668),(1497,8117414164280642871429),(1498,869298644415062074),(1499,127008962420909),(1500,15369789653),(1501,77077581321130277935513686),(1502,1040454672580345942),(1503,14295793757),(1504,12953559221),(1505,95668317429894),(1506,8486515700927386066997),(1507,127008022913171),(1508,69217681669002059599462444),(1509,1031427681110368300),(1510,106115556081708),(1511,1008912432087433260),(1512,869295895300382880),(1513,828755250706038929),(1514,25389877420843761536122884),(1516,1035883993750790199),(1517,1062977070777934020),(1518,118211795796151),(1519,1107986125795147926),(1520,123709353779357),(1521,127558449922184),(1522,7708108024707812296371281290780678),(1523,767553654843325292293596307462),(1524,128654404575399),(1525,9224227824150619857043),(1526,102266661511229),(1527,11806353092076122857503),(1528,14056968488198980911154),(1529,102266796204086),(1530,1031430430157873321),(1531,134155184283827),(1532,8560329682331811102853),(1533,6863004039872313966650),(1535,134154714497157),(1536,252565158334418832104274452486),(1538,1148518521636102291),(1539,109414628720790),(1540,1040432130579038342),(1541,9224444023324234522794),(1542,1441187619047604269),(1543,4685959419220137009184),(1544,124808999780535),(1546,869299194305118383),(1547,3568263527607189239452275158109090302256349190),(1548,208913719582780),(1549,135806062338244),(1550,1026920232185004076),(1551,1148555359906619582),(1553,1071986469189820585),(1554,1387141674270367780),(1555,7919689769),(1556,843817),(1557,140204511649951),(1558,127008023158967),(1559,869298093988061341),(1560,8523427204578195865762),(1562,869290396399935622),(1564,103366241099940),(1565,1108014716520554662),(1566,15772475607),(1569,12349333640),(1570,1040432131049070728),(1571,824251651280068744),(1572,38387232150449250344804397),(1573,101167351881864),(1574,8228094621576007491724),(1575,1098984424568430739),(1577,8560118005452542083217),(1578,109413689352324),(1579,9002875902464957423680),(1580,7896021708000048857174),(1581,3800443646087973494825),(1582,7822234731705210650708),(1583,6789185538380017156230),(1584,1044936280432255140),(1585,1144045712898310318),(1586,1148520721598955670),(1587,828761848849662109),(1588,7084364974254185283648),(1590,1148555360443310255),(1591,135804787269789),(1592,1711437684167680045),(1593,619035913036677177452637946002),(1594,9371761233896812986494),(1595,8560320675682782093445),(1596,98967589724219),(1597,8523220020303370723478),(1598,70124486732196270763475077),(1602,7785341243557791547526),(1604,77078245480485829914345686),(1605,6936696433977169420421),(1606,77076142290422958602297478),(1608,1720444884563640414),(1609,9076626847213796245663),(1610,8117409660680814092428),(1611,9076870068535265927331),(1612,9002857884217955950725),(1613,64383085276264854132596870),(1614,1076460377775333541),(1615,1112518865903722660),(1616,1144042962843959422),(1617,454914143456477229),(1620,1098977826827477125),(1622,1031425481550143621),(1623,794711),(1624,124809335447733),(1626,7084364968756828586048),(1627,531480287877177385),(1628,1711427238538879036),(1629,9371972910221762240575),(1630,8080529691580627828893),(1631,869298094323663008),(1632,134154714497117),(1633,959361839728402565),(1634,4685927894022409789472),(1635,1391671665398423588),(1636,4685959419220137009200),(1637,9003042535651170205859),(1638,9408708775686396182662),(1639,8523620437),(1640,14131304955882677198908),(1641,1720444883154165822),(1643,1044931881915957412),(1644,7084410011900531949695),(1645,6913007701),(1646,8523669605),(1647,1950094376739184676),(1649,93696104699460626340290579),(1650,4685959419219801382953),(1651,11437512784544772055078),(1652,134154848739524),(1653,7121298999747462693021),(1654,959370086871089316),(1655,8117382639083049926789),(1657,11806208974139200823344),(1658,11806208973589176516653),(1659,11806488200064876847136),(1661,15369732309),(1663,9408830389920846012573),(1665,105563585749045),(1666,64877562093591),(1667,56826376431345803499552908),(1668,1108003719927554207),(1669,1035933474257084469),(1670,127008962683053),(1672,104465954168967),(1674,6490608781232529167146917457805318),(1675,1724948483049791533),(1676,14765695109),(1677,75566940623001156505264311),(1678,1148544913740709993),(1679,140203236540614),(1680,9408870918461617520724),(1681,140203572125904),(1683,1035951623716020360),(1684,1053968771273293926),(1686,1053965472738410592),(1687,1053962173935091798),(1689,8264956589474239889504),(1690,9408965512754416566462),(1691,609136625549358428175966994597),(1692,140203706245335),(1693,6789163017082942587014),(1696,7822284280641524047925),(1697,954868679756455989),(1698,106115490037814),(1700,963875879145414709),(1701,1148545463832068262),(1703,101166412382341),(1706,5172633493308538213648956292317342),(1707,12349317265),(1708,118209782374532),(1709,9408879910273146044560),(1710,134155788280021),(1711,1148518522240180368),(1712,13134568225872583958569),(1714,130857723297937),(1715,15101313169),(1717,69823841719803699407241350),(1718,69822255308815611099938950),(1720,1053967671761666148),(1721,25389877335262174476550148),(1722,9003042533452146950277),(1723,118209849221256),(1724,1148548761561784510),(1725,12349341841),(1726,106114550341766),(1727,9408695264887715373203),(1728,100617461850248),(1729,70126220802705890684764294),(1730,107763146522757),(1731,1148555908588691606),(1732,1040435979809530006),(1733,1441187619047579689),(1735,86321730297989),(1736,125358687682657),(1737,8523620439),(1738,55531847458857),(1739,1026943871618039904),(1740,15839568085),(1741,105564391399488),(1742,118209849516210),(1743,123156577443936),(1744,116559507677268),(1745,123159665344630),(1746,117661972045908),(1748,117659019255848),(1749,125908377272518),(1751,9076829517443700695174),(1753,13288939665),(1754,125908377190569),(1758,1031427680909017257),(1760,9002965974457504833620),(1761,69218825353623829635694676),(1764,6789226070776663490694),(1765,130857454665777),(1767,828757999484993670),(1769,12148088992),(1770,1144037465621479585),(1772,720949),(1773,56631627546665),(1776,208923115118652),(1779,8449572658895716532268),(1780,7895778487776479715407),(1784,6980042805),(1787,945879886451055117350778183711),(1789,5071211541165355067697819817230470),(1790,69520134439794206617665638),(1791,8523251546600475345065),(1793,887299847174111366),(1794,604186074318050032504494243974),(1797,959369537316626589),(1800,74357940935341590908985522),(1802,959369537115160733),(1805,1144036915530088593),(1807,103916399665196),(1808,103916398608428),(1809,851279846649987112),(1810,11400380600668360351776),(1813,125908377051305),(1815,118210252169397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b42d18a9d11e9 0x238c47584730a56 0xfa45218caf0cf6 0x45c43d808910c6) (w 0x2246858862822f 0xc8208bc117075a 0x357447542e7854a 0x218c32883e91452)) (q (w 0x238a17fc8f50112 0x2faa17fc2ff0716 0x1944ec87931712 0x1f5a190c05b00c2) (w 0xe1c6754377838a 0x19dc1e1438b86aa 0xa640a987ed009e 0x10fe08b88a50612))) (q (q (w 0x9c06388bb0109 0x33ac1b089c512fe 0xbfc2a980890fda 0x10fc3c7820702a6) (w 0x45c45282990612 0x19dc1798a548af7 0x1fb421f82050af6 0x45c45283090532)) (q (w 0x1bc221fc80f0b6e 0x1ec2db861b18c6 0xfb433d457b88d2 0x166c63043ed87d2) (w 0x258c164867b02fa 0x22443183e90f52 0x1c044fa88488d43 0x30bc35083c306c2)))) (q (q (q (w 0xa6417f831502a6 0x218c1518117114a 0x203c21f887b0112 0x1a8618a8166887f) (w 0x10fc044834510c5 0x1bc435088908de3 0x229421f833b0532 0x276208bc7ed022e)) (q (w 0x10fe1df83c5053a 0x55c61a89d91829 0x20b2378c355087e 0x218c17f81171672) (w 0xd1416441178112 0x2ecc6fe42ff854a 0x2762388c23b021e 0xa461e283bf0522))) (q (q (w 0x1d323acc0551219 0xd6c388427d84fa 0x1e3e18a89e08e23 0x1fb4190479382a6) (w 0x1a3400243218476 0x168c0448ac4800b 0x238a3e6c82d11ea 0x1cb427888eb15ae)) (q (w 0x23c44078155134a 0x2c244a947d7822e 0x2e1236ac5d90daa 0x342c3eb88f91626) (w 0x23c41d6808910c6 0x2a4a3f5c80f022e 0x1fac47a88bd8316 0x124c38883d51092))))) (q (q (q (q (w 0x1f5c47c8b8509e2 0x45c478880f02aa 0x22443183ad1a16 0x1f362a987cc8e23) (w 0x2f6443d852b1a4d 0x1c4444887cd00aa 0x23d2388c11711e2 0x452388c7110fd6)) (q (w 0x1c4445281610642 0x9f2190c11711e2 0xc2c229427d8166 0x203c190889088a7) (w 0xc1a783451092 0xcec388808910c6 0x2244318bc511c6 0x23c2190c11711e2))) (q (q (w 0x218c0018117110e 0x359a3e6c7110112 0xe4429586770a42 0xc541e187ed0aaa) (w 0x45c47881610532 0x36622aac711114a 0x19ec2d188f50bbe 0x34a4044886307d2)) (q (w 0x1f344718a2b09d2 0x23c438888a502c2 0x2aa440f47d7822e 0xdac38080bb0d3e) (w 0x15541e180df10f6 0x1f5c41683150532 0xc840b084db09d2 0x1f34471808910c6)))) (q (q (q (w 0x1c44452811711e2 0x1c444528161134a 0x162044c11711e2 0x1fc3ab8c650616) (w 0xec01e807d00ee 0x45e3e58d110cb2 0x31bc3dd8b2f005d 0xc2c18387990f22)) (q (w 0x1fc40088007001e 0x344401d803d18ca 0x1fc3ab81170f96 0x269a08bc07d00ee) (w 0x1dc1a58b8b18de 0x1f1a190c07f00fa 0x1e4431883211446 0xc860088007001e))) (q (q (w 0xc842aaca290031 0x45c1c382eb0f32 0x3c32c86750fc2 0x31943f88011000e) (w 0x1f403b807f0eae 0x45e3e5803b007a 0xe433d859b1359 0x196c02c865b007e)) (q (w 0x1fc415e8301070e 0x45c01d803d18ca 0x1fc03e80770eae 0xec5ef41178f96) (w 0x2f72175c7cb007a 0xbf2190c7cb007e 0xf401d830b1ab2 0x1f3a1c3c0070f96)))))) (q (q (q (q (q (w 0x1e2452187e50a26 0x1eec1c38799005e 0x1f1c1f483450642 0x44003800f05d6) (w 0xbae08b87cb007e 0x3762190c30d0f7d 0x5543c843878972 0x352c3f6470181ba)) (q (w 0xf433d8c290b36 0x1e42388c3e9007e 0x1efc6af875797c2 0x44003800f0e22) (w 0x2f7c3e38387134e 0x1f8401e87cb0076 0x1dc03f807d05d6 0xea43ab83008e23))) (q (q (w 0x3c1c389a70e22 0x1f403b8011000e 0xbac3f0831900fe 0x2f7c3e38117075a) (w 0x155401e87cb0076 0x1f840088007001e 0x2f7c3e383e905d6 0xf601e87cb0076)) (q (w 0x1e4203bc30b0f95 0x44003800f02a6 0x1dc01c803b01b6 0xf601e87d300ef) (w 0x19cc0448c290641 0x1f403b83a91a22 0x45c18c803d0cde 0x1f9201ec7cb00fe)))) (q (q (q (w 0xfc01c84bd135a 0x3c3dd867b0b36 0xf43308011000e 0xe401d870080ef) (w 0xe6003800f0022 0x19b428f84c91479 0x1f844be84ad0c62 0x1dc01c80190976)) (q (w 0x44003803b001e 0x198433e807d007e 0x16845724007807a 0x462ef8612801f) (w 0xa8c4a6818b198d 0xee2ef8c0a8073 0xf61c68693183d 0x22201fc5a50111))) (q (q (w 0x15e41fa4077920a 0x1fe2a3808880fb 0x22208bc54d0111 0x163c04442eb8bf6) (w 0xe1e2ca80888643 0x2221fac5910111 0x166404445478b26 0x7762bc81dc8a9b)) (q (w 0x1c820ecc57903b1 0x16ac04445558af2 0x164633980888b1f 0x2222c9c5af0111) (w 0x19ac04445958ce2 0x7360e680888b33 0x2222a7c54f0111 0x17d404445a58c06))))) (q (q (q (q (w 0x16be30080888b57 0x2222fac6070111 0xfcc04445fb8bfa 0x74e0e9808887e7) (w 0x2220e3c1c70111 0x72c044458b8b16 0x7560ea80888397 0x2220e8c1d10111)) (q (w 0x2af404445fd93f2 0x180e4e680888c03 0x222303c7330111 0x2bc4044466b965a) (w 0x13fe27f80888ce3 0x222339c7490111 0x2e9c04445438a86 0x1c465d480888e03))) (q (q (w 0x222390cb710111 0x2ef4044473395d6 0x1d5e5e380888e93 0x2223a3c7470111) (w 0x30ac0444791968e 0x1f1e61d80888f7f 0x2223e5cc3d0111 0x30c404447cd9812)) (q (w 0x13e627c80888fa7 0x222361c6c30111 0x2b4404447d79512 0x1f965db80888fc3) (w 0x2223f5cacf0111 0xbb404446bd8d7a 0x1fb6686808885db 0x76a3f8ca850111)))) (q (q (q (w 0x1e8404441db8af2 0x203e68e80888f43 0x2222d4c5a90111 0x2fe4044482d9b06) (w 0x17762ee80889093 0x222431c9e30111 0x348c044487b9a3e 0x22465058088910f)) (q (w 0x222452cb670111 0x362404448bf939e 0x238e2bc897091ab 0x222475cd6d0111) (w 0x165c04448f19846 0x23d64bb80888b2f 0x222023c0470111 0x30b404448f99ab6))) (q (q (w 0x243669b8088920b 0x22248dca570111 0x24fc04445038a06 0x250657b8088927f) (w 0x2224a1cdff0111 0x35ac044497198f6 0x261e64b808892ef 0x2224c6ce050111)) (q (w 0x84c044499d951a 0x1b4e36980888427 0x2224d2cc450111 0x1bbc04449a79606) (w 0x1bee37d80888ddf 0x222012c5790049 0x15e458349ad9492 0x25264a480889387))))))) (q (q (q (q (q (q (w 0x2224e2ca5f0111 0x16b404449cd944a 0x17ae2f580888b5b 0x2224e7ca7b0111) (w 0x23f404440eb81d6 0x1b2e365808891fb 0x2224f1cb190111 0x15e459d4089956e)) (q (w 0x15e62bc857a93eb 0x15ee2ff83950d75 0x1b962db84690dc9 0x1fe24fccd4510d1) (w 0x27c2210c8670842 0x19041e283bf1a12 0x240a505c0070c9a 0x1c0424903800e))) (q (q (w 0x276600389d8810b 0x256a508c0071421 0x1c376495b800e 0x27b600389ec8ddb) (w 0x1ce2509c0071515 0x1c38c4739800e 0x286e0038a1a8e33 0x287a4cbc007132d)) (q (w 0x1c5254a1f800e 0x28ae0038b3e944b 0x19da091c0070245 0x1c0844677800e) (w 0x225e00388968213 0xf4220cc0070831 0x1c21243d1800e 0x277e00389de884b)))) (q (q (q (w 0xf4a211c0070845 0x1c1e643d3800e 0x1da60038768879b 0x1f72520c0071601) (w 0x1c46347dd800e 0x291e0038aa4918f 0x30d23a3c0070e8d 0x1c3e64a49800e)) (q (w 0x1f5e00387d68f9b 0x3212488c0071221 0x1c14b4a4b800e 0x295e0038ccc852f) (w 0x27c252fc0071919 0x1c2d449f1800e 0x20b6003882c8b53 0x23aa45fc007117d))) (q (q (w 0x1c6be48eb800e 0x1f0e00387c294f7 0x2df2542c0071b5d 0x1c4bd4a89800e) (w 0x2a2e0038dce92f7 0x326a49fc007127d 0x1c4bb4a8d800e 0x2a4e0038dc892ef)) (q (w 0x317a4c6c0071319 0x1c69d4a9b800e 0x9560038254954b 0x1bba55bc0071bf5) (w 0x1c37d46ef800e 0x1c1e00387068df7 0x380a0b3c00702cd 0x1c1c14abd800e))))) (q (q (q (q (w 0x2b160038bc28707 0x15a2566c0071665 0x1c0444569800e 0x262e003898a8113) (w 0x1a8222bc00708ad 0x1c21f46a1800e 0x1bc600386f0887f 0x15fa148c0070521)) (q (w 0x1c5d5457f800e 0x12662368498800f 0x4c108823b18e5 0xb0c10b81c2959f) (w 0x4a404e80848387 0xbe204ec3bf04b6 0x74c3808217933e 0x2b460638084933f))) (q (q (w 0x2b6e18681cd0bd5 0x1eb41f281c70031 0x1d242ca85dd0c02 0x2b9646f84b90de6) (w 0x19da575c0c705ed 0xc2c1df83c5053a 0x2bde33b83c295e3 0x2c062d6804f0ced)) (q (w 0x2bc41de838f14f5 0x2c0e4ec8332871f 0x289412e8a2b074d 0x1ad430a8d650272) (w 0x167457e43a78d6e 0x18f40bc82f8960f 0x2c262c9854682f3 0x35d2588c2eb0d69)))) (q (q (q (w 0x1eb2589c307056a 0x52c5094b1987e6 0x621c7c38f165b 0x38ba597c2b90576) (w 0xd1448b4b3386d6 0xecc08d8d149677 0x33ec46f4b3f869e 0x233445a87e304fa)) (q (w 0xbac35b4b41869e 0x2d8e3498b478b32 0x23bc55881891681 0x21141a782a3129a) (w 0xa643ac4b4189b6 0x5f44a688ef0b66 0x243c4a988291562 0xa8c422834f0e56))) (q (q (w 0x8ac5a086a296cf 0x2ac4499834f0762 0x2284151872b121e 0x24ac39e884516ce) (w 0x130c21886f68457 0x1aa43438ae714f2 0xd3c1f486851656 0xfc03f89ac9683)) (q (w 0x2d044798d9716cf 0x1c7448c89790f46 0x20a45ab82db037a 0x21141a783e9116a) (w 0x8ac40081bb0546 0xa6463687d6837b 0x24643a08b3f1142 0x27144778643129e)))))) (q (q (q (q (q (w 0x23343f1859916ce 0x9045a042db8546 0x1a141f487a30f62 0x5f44a380588483) (w 0x23cc12089191562 0xfa445a859305b6 0x2c9a120c1bb0546 0x23ca16dc299062a)) (q (w 0x16cc16d47d79732 0xd3c2ec8038928f 0x2ac66368084938b 0x1d0459f89471141) (w 0x23343f18abb1232 0x9044e288ef0376 0x8ac1718801037a 0x251e42283e90546))) (q (q (w 0x6ec14c85b31289 0x200412089c511de 0x25161f482a305c6 0x24cc13e89bb11bd) (w 0x22d43f1873f121e 0x335a13ec34f119a 0x228413e83b104da 0x5f40c485b3128a)) (q (w 0x9044e288ef128e 0xb8c40081bb037a 0x21141a783e90456 0x152c1e941898546) (w 0x191424888de837b 0xf5424284db0c66 0x27142b386d5168e 0x1c8c49181830bb2)))) (q (q (q (w 0x2d5c33f8b9911e6 0x23ba115c3e9069e 0x9062cd822b0b62 0x12fc204849d00f9) (w 0x2a213ec8df07c2 0x9f425c80430002 0x16f436f87630dea 0x9bc02081250dc2)) (q (w 0x1c2c0f682e504ee 0x1f8c2d081bf001e 0x60c15183e9119a 0x1c8c36b871d1256) (w 0x1422000c34f16ae 0xe14343845b06f6 0x12e45dd88f30d0a 0x1c744bc83e9116a))) (q (q (w 0xd3c5ab89190f46 0x3e1b582410002 0x22dc020c4db0d45 0x17442ef8d2d08ea) (w 0x24643d18b4915e6 0x403f834f16ae 0x237c328836b0482 0x19f44228189001e)) (q (w 0x29d4115400187d2 0xdac0ef800111de 0x139a000c8450312 0x1a242b2842f090a) (w 0x1a1c34e8ca30c4e 0x1c8c49188cd116a 0xa8c4a789190f46 0x19f41a785d90316))))) (q (q (q (q (w 0x3e42283e911de 0x16cc55d817d0eb1 0x228414c8845001e 0x4414818906f2) (w 0x194435e86f28087 0x2a6342807f0c6e 0x1a7c26d808915c9 0x1a1402189190f46)) (q (w 0x3c6ec85b3069e 0x10e42280011052 0x2b943288a811521 0x23cc1758599130e) (w 0x16cc03f8dd90086 0x10e0008829001e 0x19446da8ce900f9 0x4414808987c2))) (q (q (w 0x1032021c00f0086 0x13da092c43b086a 0x164336812514ee 0xdac1f48003075a) (w 0x28c4304412591be 0x1e4c23c88a100b2 0x7b616e83e91016 0xdac2fb868f183d)) (q (w 0x202c17a80188457 0xa6418a888d143a 0x8ac47980590702 0xf941ee81ed1a5a) (w 0x90602a85b307d2 0x3142be8dd501c5 0x18c402c8019062a 0x2a7c1158193034a)))) (q (q (q (w 0x117c69685df0aee 0x7b402a85b3081a 0x1bcc02a81250482 0x16cc0c483e90086) (w 0x37640008829001e 0x252c33b85ac8003 0x3e0e683090532 0x20a2021c21b0849)) (q (w 0x19bc1f48a85184e 0x49603e800110ee 0x17640c5859d0c59 0x4944774189869e) (w 0x12ca092c8450312 0x2bf42d08829061a 0x443b81250196 0xfcc608887a824b))) (q (q (w 0xe4c394886283db 0x2c12115c66f0616 0x1c7428088df0de6 0x315456186bf17fe) (w 0x223431c86470c9a 0x19bc1f48a3305f6 0x2702120c3f111ce 0x1b5c3a081e90062)) (q (w 0x1c8c48c836f06e2 0xd3c1528ac30692 0x185a018c2750306 0x37402883fd053e) (w 0xda410e8ac50bbe 0x1afc28e83330672 0xfc380866f058e 0x2284018888d03aa)))))))) (q (q (q (q (q (q (q (w 0xba446681bb0456 0x7b417587910482 0x21dc2d4882916ce 0xe7409288450002) (w 0x2284018888d0d26 0x20a45b381bb0456 0x21dc42288cd0b52 0x2bf2115c1250002)) (q (w 0x192c4e6424194ea 0x90418681cd05fa 0x443b866f0456 0x154475422b824a) (w 0x11a42064241861a 0x2d9c1f281d5010a 0x1c4400c804b0b1e 0x9be06180c705d6))) (q (q (w 0x37c426d8d190de5 0x9bc4778a750daa 0x7b41a787110032 0x90441482eb0306) (w 0x49411580c3018e 0x4960008877108a 0xfa42e88a611b45 0x20b20f6c03f00fe)) (q (w 0x132c27d422b80aa 0x33ec57984970716 0x2a44468a1307c2 0x60c33e82ff0de6) (w 0x25e44b1822b1052 0x7b434e879d0f52 0xd3c1f4807f007e 0x2a606580c70d0a)))) (q (q (q (w 0xd3c4148a750f49 0x2a400781ed91de 0x151462440a98d0a 0x62115c34f0b3a) (w 0x367c4f88377195a 0x23bc137c5b10616 0x30c06380a90456 0x24743798dd88153)) (q (w 0x1d1c0d780510c0e 0xc2c16388bf0b52 0x23cc1f480590152 0x4c0048845024a) (w 0x30a400088770582 0x275c52a808484ef 0x16405482771052 0x49443b88f307d2))) (q (q (w 0x37a13bc8450002 0xc2c13b826f117e 0x23cc1f480590152 0x2114000812510ee) (w 0x9bc0a580de84df 0xc2c42288f30152 0x21dc1f4812500b2 0x295433b414b8002)) (q (w 0x23bc0f6822b11aa 0x16434280a90296 0x443b812511e6 0x231a000c84507d2) (w 0x217c1d68a6b06be 0x3552054c80b0002 0x4965f483df084e 0x494461851d0d71))))) (q (q (q (q (w 0x1b640a5ce2f018e 0x2234337839d1466 0x187c341868b00b2 0x442f82b5060e) (w 0xe740a541ed8152 0x217c18386931466 0x362a0a5c66f0002 0x197c3a188e71666)) (q (w 0xd3434e867b0f52 0x442f81ed108a 0x362a115c0a91142 0xbec384836b0e82) (w 0x640be80c303d6 0x2c4c03f803f0ae2 0x17442ec88ef0ca6 0x217c15a83070456))) (q (q (w 0x228442282750002 0x2b1406d41eb8152 0x259c06183650457 0x194c58980510032) (w 0x7540e981eb14ea 0x217c15a830711f2 0x6ec33780a90002 0x20a461488290296)) (q (w 0x2c4c0d184cc8297 0x24720f5c3070ca6 0x9ac20286f3013e 0x157c33c83f107aa) (w 0x197402783070b0a 0x1df43bb859d0a8a 0x176434e879d0f46 0x357c0e281eb11de)))) (q (q (q (w 0xad40dd814b039a 0x2a44508845069a 0x27e0f6800110be 0x1954067836505a9) (w 0x239c32f867d0de6 0x27c17e86d90196 0x2a415a83070cde 0x16204fc00110be)) (q (w 0x2a404f88f30cb6 0x2a61af880a813f 0xc44379865505aa 0x27c43b866100b2) (w 0x198433e800110be 0x24320a5c09f10ee 0x23bc4e387490b1e 0x1e9c16a86350ca6))) (q (q (w 0x164188835f0936 0x217c04f88770cc2 0x202c0a5849d0002 0x2da424d880a8297) (w 0x1640a582bb1b2e 0x217c04f88770cc2 0x164c35e414b8002 0x202c3c9814a83d7)) (q (w 0x27c43b866100b2 0x228453589968297 0xd1c529888d1016 0x1bca0f6c14b108a) (w 0x1fc17586c3127e 0x19f4614859b14ea 0x9be4148661141a 0x217c04f88770296)))))) (q (q (q (q (q (w 0xd4416a42778002 0x10424a427d856e 0x10649986551512 0x223430482ab0f55) (w 0x202c24d83591142 0x27c43b884505a2 0x442f82770626 0x1214313856485cb)) (q (w 0x21dc330867d0d3a 0x1a8c39589330eea 0x10446f82e502fa 0x9dc18981ed013e) (w 0x1cac499800110be 0xb961a881668083 0x295c1de815d143d 0x2a614c80a905d3))) (q (q (w 0x310c05d8a4716ed 0x28342cd805501c2 0xc4c330869d0c52 0x2b4092833885fb) (w 0x8141b58d331632 0x4f452383b3040e 0xadc07080e51886 0x2f9c44680550d26)) (q (w 0x28342cd859d0b32 0x228417e87a90e86 0x21dc46688b50fc6 0xc4c0f6814b013e) (w 0x104000885f04ee 0x2b61558b228083 0x52c18980a90081 0x106000885f04ee)))) (q (q (q (w 0x291a054c5b5158d 0x15d410380250f7e 0xae459780490b66 0x68c16b864b0c8e) (w 0xc4c0a5809f0ca6 0x6000885f04ee 0x447785d90081 0x11d46444001908a)) (q (w 0x193a012c64508e6 0xc1416b40418d22 0x1fc5a4409f856a 0x52e5f2867c824b) (w 0x23343f18c0510ee 0x1640ce818f0032 0x1c7449583e9075a 0xbfc48c87a30e82))) (q (q (w 0x40cd817d10be 0xb04216418f911a 0x63e0c7880a83db 0x339a13bc5b718c1) (w 0xbf644688770c12 0x41b4c28f04ed 0xad4065897086df 0x198442f88e710ee)) (q (w 0xdee1f4865d0cbe 0x1a7c48784871275 0x2f9c60087a90e56 0x1a7a1c2c68b02d2) (w 0x243c499893b090e 0x26cc0dd82fd0e56 0xa3c3f9805511be 0x21dc1c2859d11de))))) (q (q (q (q (w 0x19ec189830d10be 0x22d43f1836f0cfa 0x1a2c3fd8001119a 0x63e1bd818f111a) (w 0x2d1a17ec0c31465 0xeb402c8693160e 0xdbe477818f07d2 0xdbc51286fd1015)) (q (w 0xeb402c8001031e 0x28946bf436f87d2 0x641bdc35b12aa 0x179c1f2880b0476) (w 0xdbc0cf85b316e6 0x63c1d683e900b2 0x202a00cc001051e 0x400c885f172a))) (q (q (w 0x244508810e8033 0x8cc4bc820a8123 0x1fa45a1879d1256 0xd1434583e913de) (w 0xa2c617418f854a 0x400c88a106c2 0x2c0403b40199016 0x72456a89d680ef)) (q (w 0x9fc042420b94f6 0xc44174427f851a 0x54c003436f8526 0x447980590d32) (w 0x367a02cc80b11be 0x29d43eb43df8032 0x2f3c00c87e506de 0x287a1b7c0010446)))) (q (q (q (w 0x16400183c11652 0x54c1b7885f07d2 0x88c1d68293179e 0xf7c40588df0002) (w 0x2bf41c2867c80b3 0x2eea1b7c34b07d2 0x2bf42cd8a751356 0x9ba1c2c3e90032)) (q (w 0x1bf447c426f8032 0x9bc43b8307056a 0x1a64479838510be 0x202c1ef80591142) (w 0xef202cc8df0002 0x51c5248a410712 0x150a137c3530522 0xc445c143858eee))) (q (q (w 0xff61a08cf28713 0x306a216c6551635 0x1fb4000442f8c62 0x221a000c3df00b2) (w 0x2bf442f443588be 0x1a4c1c68b4688b7 0x1f2c69c8acc890b 0x19ec32f88e7092e)) (q (w 0x23cc1758599004a 0x29d41ef80591732 0x116a012c0190002 0x453a80250caa) (w 0x269a000c01900b2 0x11d421440198702 0x1665468494804b 0xf7e225844f0b01))))))) (q (q (q (q (q (q (w 0x1cb2214c5a115f9 0x116e2328a6d12b6 0x2314243c34b005d 0x26dc2b68758897f) (w 0x236425f88990532 0x2f8c205807d08b6 0x16cc044805508ca 0x290c04488c488b7)) (q (w 0x20841f4845b0002 0x115c464445b8852 0x115e25e84b90002 0xfa422d891311a1) (w 0x12fe2708ba088b7 0x132e2ca83f3070d 0x5c00a800d0e75 0x13ee01788c4899b))) (q (q (w 0x1472284c63b1041 0x55c58185ff007a 0x1a4c636864106aa 0x265c0ad8a490af6) (w 0x20403c8896807b 0x56e0ad80008a3b 0x20acc1590001 0x13c4000415582aa)) (q (w 0x117622e800089e3 0x2279c4f30001 0x144c00044ef89de 0x143e28780008a27) (w 0x2288c5110001 0x145400045178a2e 0x14c629880008a2b 0x2232c4650001)))) (q (q (q (w 0x584000446788ce 0x13a6274800082c3 0x2275c4eb0001 0x53c000450d8a1a) (w 0x5360a68000829f 0x20a4c1490001 0x57c000416382c6 0x15062a0800082bf)) (q (w 0x229bc5370001 0x14f4000453b8a76 0x629f80008a7b 0x13da28fc5230a3d) (w 0x16cc1b344f78a46 0x148e03d898a86cf 0x15fa29fc45f0d91 0x199c38243098612))) (q (q (w 0xb6e2db82da8a87 0x1da1c7c30b071d 0xc541054077862a 0xf9e20d83e68417) (w 0x3e22afc0790df5 0x199c50140f989da 0x47608e8df68acf 0x257a2b6c34f1179)) (q (w 0xeb4003457b8d16 0x15f60c186d4800f 0x186a2bfc1610a81 0x16060428a130bf6) (w 0x14dc2a0812d02c6 0x1024219800c8b0b 0x33c3dc45ad8816 0x182628984708b7b))))) (q (q (q (q (w 0x1ffa313c4650c39 0x12aa333c66d0a26 0x1b262ca869987e6 0x1b5622e84ef0a6d) (w 0x1b5e1758d390999 0x236434286af04f5 0x184c35d865f0ba2 0x1f2c2d581231192)) (q (w 0x136c27484cd0ea2 0x163c23285370002 0x2d6441046af8daa 0x2b2430d883d0b6e) (w 0x13342fb86bb0246 0x119429b800109d2 0x23643bf87750daa 0xf7c39887b104f6))) (q (q (w 0x1974468859d0a8a 0x13a426646af8d5e 0xf842d885371542 0x1abc32886d508ca) (w 0x1b560cc873a8d5f 0x196c32f860911b1 0x103c039807100d6 0x1242304c4130822)) (q (w 0x2bca248c4c909a2 0x124426684ef1352 0x19441f085b11542 0x15141ef44d18d5e) (w 0x1abc304867a87bf 0x1f2c56684028dbf 0x1b86232850d07e6 0x1bce30d81f70a8d)))) (q (q (q (w 0x16ac04285110999 0x102c1ed86f30bf6 0x11943578db30806 0x133427785408de7) (w 0xfec0428491025a 0x26fa029c6af00a6 0x14c2068acd0992 0x119432a86af0bf6)) (q (w 0x2b34206412d8de6 0x291c143851100a6 0x1954357812d0c36 0x9ea029c6f308ca) (w 0x145c41e88d91a2e 0xa64523828f1132 0x119402985ab0c36 0x166c2d1859d1042))) (q (q (w 0x182426888d10dbe 0x288413d40538d5e 0x291c28b88d913ee 0x1184316412d8c12) (w 0x221c50987190ba2 0x2e6446c85170ce2 0x119422d85a3030e 0x1184096883c830f)) (q (w 0x2262096c299051e 0x208c442833b0d42 0x1ebc4998b3b0d3a 0x23642e8868504f6) (w 0x208409686710c3a 0x116c232858f030e 0x1abc304805310ae 0x1cea029c4d111a2)))))) (q (q (q (q (q (w 0x11c2096c2bb0572 0x1c403584bb19d2 0x104c208840f00e6 0x1a44266418780a6) (w 0x11dc45789cf0c9e 0x224430381990e76 0x1246328859900fe 0x12442d08e2b1041)) (q (w 0x12644b444918b36 0x264c26d89591192 0x113c22584490d0a 0x12663288053089a) (w 0x166c24881ad1375 0x4b40d685748923 0x126446c84910c96 0xf840c386790b36))) (q (q (w 0x11c64e44918ca2 0x11c426586c30bba 0x1c4035867d0976 0x104c208840f00e6) (w 0x181c01f807f00a6 0x124442b83e108b6 0x24cc5df869a8933 0x23643428c910f5e)) (q (w 0xf842b785d10932 0x215c22d807f007e 0x113422786510922 0x10240648a828923) (w 0x1b0c1f985fd04d2 0xf7a24cc58f0996 0x19540c344d18b3a 0x11cc24c845b10ae)))) (q (q (q (w 0x1ac33e84bb08e2 0x1044207807300e2 0x261a0c3c0530826 0x11d41e88acd0b56) (w 0x12661f1863f08ee 0x3aa304c6551981 0x324446c85990082 0x18245d0876d12f2)) (q (w 0xf6c1f1812d0932 0x166c2d1859d1042 0x113422786550cf2 0x61c24888d100a6) (w 0x3ac6ec885681d7 0x18264b98acc81d7 0x1a6e2ca83f30f96 0x1a86248863b11a1))) (q (q (w 0x4b41898d770ec9 0x71c39d46af80aa 0x116c2ca84cb1632 0x20842db86af10ae) (w 0x12ec23883e30d42 0x1cc038806b01d6 0x14c2098411081e 0x1abc28440eb830e)) (q (w 0x61e1f1849111a2 0x28b2248c69b1961 0x116c08b83f30c12 0x3ac31e818710ae) (w 0x3ac3248635092e 0x2324514805281d7 0x16f4437405381d6 0x196c330885711b2))))) (q (q (q (q (w 0x1c4035805307d2 0x104c208840f00e6 0x138425e875480a7 0x102420583d508ce) (w 0x32423680851506 0x113422487f10956 0xfcc2ca8053118a 0x14c52188c481d7)) (q (w 0x2a0c233840a830f 0x21ba236c515010a 0x11b2284c8d9008e 0x1b0c13480eb030e) (w 0xfc1f9860100fe 0x196c330850881d7 0x68c21b40eb81d6 0x3ac56b88c88a13))) (q (q (w 0x1b52075c053118a 0xfc2ba45bd835a 0x1a8623284028c13 0x158c25f86af87e6) (w 0x14c462875d0ede 0xfcc20146d58b1e 0x12f435784708dbf 0x1cc038806b0972)) (q (w 0x23142098411081e 0x4ba357c58f00a6 0x1334515845f080e 0xfcc3e58d3909f2) (w 0x2364238886f05d6 0x1ac32d865f0cc2 0x1044207807300e2 0x14da203c58f0826)))) (q (q (q (w 0x18742fd85410dda 0x13e621d843d0c26 0x37a428684790d91 0x1b2646c84cd0d0a) (w 0x231430988870b56 0x170c36446ed80a6 0x1b2602988c505d6 0x143c09188a50999)) (q (w 0x136c46c85370a82 0x247c3d8848b04f6 0x11bc250875d0ebe 0x102c1f988c90cbe) (w 0x14c462844d0896 0xfbc37686c90c36 0xf54075805309f2 0x1d5431181868897))) (q (q (w 0x2314226844909c2 0x163c225444980a6 0x101c225c3d50892 0xd34341869c8943) (w 0x174444c883d0f7e 0x221c14c828f148e 0x1b7c6f444cd8ce2 0x208426688d90d0a)) (q (w 0x19e436a85a31266 0x2314225858f0942 0x112e07588d100a6 0x32443e586d711b1) (w 0x6e44bc84070ac6 0x12fc224876d07aa 0x1134227845f08ca 0x101e2258053118a))))))))) (q (q (q (q (q (q (q (q (w 0x184c30e85150e71 0x10ec21e85370a82 0x1194357840b07de 0x12f423883f30b1e) (w 0x1c403584070972 0x104c208840f00e6 0x3ae0758053118a 0x1ee2203c0d705ad)) (q (w 0x1194000444986be 0x215c31b84070897 0x259425680eb08b6 0x1a7419d82d8880f) (w 0x2e6c2da8c9f0ba2 0x1ba42c184d11042 0x1ebc3d986db1266 0x2364342827b0f6e))) (q (q (w 0x101c25586310cda 0x1ac22787cf10de 0x1044207807300e2 0x116c42b865d0826) (w 0x2e6a203c96501d6 0x160c26888210346 0x1edc3d986db0dd2 0x1cc038806b089e)) (q (w 0x19742098411081e 0x1136075845b10ae 0x168c1ef872f1195 0x16f4410836b11a2) (w 0x191423d8a4b0d72 0x9ec46c866d0956 0x116c42b865d089a 0xf7e25680bb01d6)))) (q (q (q (w 0x101c1ef87cf10dd 0x101e61480ea87bf 0x1c420784110891 0x1126209806b00e6) (w 0x116c42b83051155 0x58c000444d81d6 0x1134410444f88ce 0x3244f8444d880e)) (q (w 0x1540b080e30786 0x3ac22d8857061e 0x236422b867e88bf 0x14c46285a11732) (w 0x2bba22bc0eb0cba 0x2e6c0ad835f1416 0x1ecc37484d11006 0x117c50f88d904f6))) (q (q (w 0x113c22b8821061e 0x103c039807100d6 0x215c32e84130822 0x1ba227c0eb08b6) (w 0x116c42b84fb00ce 0x14da033c05301d6 0x15d41ee83f709fa 0x2a2c15c854b16c2)) (q (w 0x1e14103825b03ba 0xf7c32981a30b6a 0x20841898055089a 0x3ac22d885700a6) (w 0x113c44c806711b2 0xf7e4e380ea84b7 0xf7c5cd840704b5 0x103c039807100d6))))) (q (q (q (q (w 0x2bba12dc4130822 0x27c4656812d0892 0x2e6c2038821061e 0x1044038865d09a2) (w 0x104c0358073081e 0x1ae075845b10ae 0x1ac44c840700cd 0x236413d87b30dd2)) (q (w 0x197412d85150a26 0x26ac464406781d6 0x197402988c500ce 0x3ac32e818701d6) (w 0x19e04a87f880a7 0x91a035c1a3135d 0x135c32740718e32 0xe44520407389aa))) (q (q (w 0x244404ac3bf078a 0x4b6288853c81d7 0x2bc20c3c4670809 0x5c5ae425b871e) (w 0x2c5c2b5800484f7 0xa946a08a7f06e6 0x1f6c4568889104a 0x23d2002c65b10b6)) (q (w 0x4c0d7438f839a 0x5b40ec40098012 0x76602986cc835f 0x1b421efc05315fd) (w 0x14c3a2440580a6 0x103e02984e6880f 0x3a2208c0530829 0x14c60b40e980a6)))) (q (q (q (w 0x10560298b6c8827 0x234a224c0531581 0x14c68a444d80a6 0x9e60298278889f) (w 0x47a22bc0530e29 0x14c58e411f80a6 0x117e02985d488b7 0x1d32238c0531569)) (q (w 0x14c5f3447b80a6 0x7be02981ee8943 0x94a0b4c05302d1 0x14c018425380a6) (w 0x52e029814a8063 0x2102029c05306dd 0x216c44488250ad6 0x7621b7c33f005e))) (q (q (w 0x11401641d98d8a 0x5ac3dd8a250202 0x8ec2c387d90662 0x21cc4e58889056e) (w 0x2394633868f060e 0xb61b187d500de 0xb41fa83f90a99 0x170c13681d7138e)) (q (w 0xe7c31a86310ba2 0x3264122823d1152 0x1eec08088e5034e 0x5ac2e688e100de) (w 0x236c11d85870fb2 0xd8c3ea81df056e 0x1a7c55484a0805b 0x1f6c183887318b6)))))) (q (q (q (q (q (w 0x75e1a0868b115a 0x21cc1fccd9d11b9 0x2cf433d8a0d0cbe 0x2e0c0ca87bb0576) (w 0x22240eb82d11796 0x77c1118363005a 0x21c47c402d89b6 0x21cc4728415056a)) (q (w 0xff43a78c2906e2 0x1d0c60689c1171a 0x9d43ed869f0f52 0x216c0eb868b069a) (w 0x1a8c0f787a883af 0x9d41a685d9130a 0x238459e802d1082 0x288c168865302fa))) (q (q (w 0x13cc27584db03be 0x29c21b8c35909e2 0x24c30b44bf83be 0x110c0fa84650b56) (w 0x166c2d080ef0216 0xb640cc867b0f76 0x88c25f86530946 0x7d615b835902aa)) (q (w 0x7d4016c02d1081 0xdc418388730cc2 0x13c427984eb0faa 0x136c0eb802c83eb) (w 0x13c442d84f309d6 0xb40fa8888805b 0x3482016c4f110b6 0x257449a41d7995e)))) (q (q (q (w 0x244c2cc41f5947a 0x11cc34c43718cb2 0x166458844bf8b2a 0x13a42ef8ca0899b) (w 0x42268c4ef14c2 0x13ac3cf40118b56 0x135e1af896689ab 0xfcc255858f0dc1)) (q (w 0x2e62273c4730b2a 0x19ea27cc8e5167a 0x13a445b44fb91c6 0x2a8413d851188ea) (w 0x24fc30387ed15e6 0x152e03f865107c2 0x16022b1c4f10f3d 0xfba2c0c163029e))) (q (q (w 0x1b7c2a0840b1272 0x11942c783f30b02 0x11e409c851e8b07 0x32c32e89dd0fe2) (w 0x28144cd45bd9336 0x1756269851e8b9b 0xad418385bd1215 0x23b41f488651336)) (q (w 0x5b430045bd8cbe 0x2a5c47b87890c0e 0x2c641f9859b0b46 0x23b4614867b0b2a) (w 0x19f425e84bb11ca 0x53409645bd8b7a 0x74400b8a8312e6 0x18043e9840b07ba))))) (q (q (q (q (w 0x1f2c2ca83f30dbe 0x22da311c58f08ca 0x13445508af3004a 0x12e447283e10ca2) (w 0x23dc03f862311da 0x77c33e867b0b46 0x309c2de858f1336 0x233c47640259336)) (q (w 0x168c27d8025120a 0x19dc48544d191ee 0x58458544fb80a2 0xfa42e688648d07) (w 0x239425c88ed0cf6 0x134647b85a309a2 0x197c43285cd11d9 0x134434045cd87d2))) (q (q (w 0x124a268c8f70b46 0x173433d469989e2 0x12b40ea846c8d5f 0x11b6065860107e6) (w 0x152c47284b911da 0x1abc2cd85a10cfa 0x16f401284d10b9a 0x379c445402583be)) (q (w 0x11b431144ad90ba 0x227c001857e89a3 0x42648d2e8b9b 0x12b2362c0110a82) (w 0x12b61a6834b0682 0x58436246c9805e 0x173442e865315e6 0x19f425c86c9113e)))) (q (q (q (w 0x119403f80250cb6 0x166c2d084d10a96 0x13cc40345cd83be 0x150400084c90faa) (w 0x1b2623281610022 0x240c19c46cd8a96 0x4e4099836f0012 0x111c29080650102)) (q (w 0x18cc31c84f30a7a 0x103401188070836 0x77c2f283dd0aee 0xa7a1b7c2c708ca) (w 0x1f0c0ea84c11c36 0x22241fa86170d8e 0xdcc2f785bb10e6 0x22b435586a706f2))) (q (q (w 0x14043198631113a 0x8c444444478ba2 0x185c104829f05ce 0x20403c81390266) (w 0x1f5429085ab0b9e 0x185a104c4c1098a 0x21438c82318bf6 0x16e437e87d5025a)) (q (w 0x82422d840f1082 0x10c422387b70d9e 0x22b43428a790ba2 0x18cc31c88071a86) (w 0x7a2104c4650a7a 0x60c13a89c108e2 0xfd43e181bb1082 0x1a9c1bc85ef10e6))))))) (q (q (q (q (q (q (w 0x1c3444486ab04ae 0x1ea422489790e86 0x16842cd865b0f3a 0x18cc31888070fb6) (w 0x7a41048ae683d3 0x1a140ef853d0a02 0x119444e8d430b36 0x826012865b0b42)) (q (w 0xa7c1da80870829 0x8643ec827304da 0x1d0c44485070c2e 0x7a42d585df0b9e) (w 0x2b9c3ea87a90892 0xdbc10484db09d6 0x237403f86850c66 0x22746a1880709a2))) (q (q (w 0x9423287db0d9a 0x77c2cd85a10a96 0x5bc55e40878b9a 0x173c176800902df) (w 0x152455085df0d2a 0x346a004c07f0b56 0x1aac1bc88730b22 0x4b429e87170a02)) (q (w 0x243ea84eb0d2e 0xb1c002880702aa 0x1fc44e859b0cb6 0x8cc2d081df167a) (w 0x1ea44b1879d12f2 0xbec4cf824e800b 0xadc2c883071626 0x2a8c444836b10e6)))) (q (q (q (w 0x210413a874f1b16 0x2bcc002885b0fca 0x1fc23286850cb6 0x166c2d08b3d09a2) (w 0x1e744bc889d03be 0x201a002c7a90e86 0x216c352808702aa 0x21e0ef8b3d0ca6)) (q (w 0x163425580c90a3d 0x32bc46e83f30bfa 0x18dc329885b010e 0x2cf42d086a50c62) (w 0x16343ea408783be 0x23743e583f30b2a 0x1a5c3ea41e9995e 0x2bcc0f442098d2a))) (q (q (w 0x77c59e807f010e 0x2e4c43941e98b42 0x11e435e87eb0f6e 0x32bc46e87cb0faa) (w 0x216c3f2884104ea 0x166c44e865b03d2 0x2cf403f808715e6 0x7a634285a103be)) (q (w 0xd3442d87e51081 0x22740f4824f8696 0x7a60ef8b3d0b42 0x93c352800515cd) (w 0x77c59e808703d2 0x360212bc89d0b42 0x243698abd07f6 0x21cc44485910e22))))) (q (q (q (q (w 0x15242d5837906e6 0x92404242739542 0x14f437b814d02be 0x1aa435585010a0a) (w 0x9cc1d8873d12f2 0x136c0028a790862 0x237430b826d04ae 0x16e43e585ab0bbe)) (q (w 0x1a14456865b0d4a 0x21c0f48465049e 0x16840ef8b3d0b36 0x57c14f4257913a) (w 0x1bdc29e82230492 0x1aac2dd85010822 0xec439e89790d52 0x1bf4403427384da))) (q (q (w 0x4f4420812d010a 0x17ec3a183b31b16 0x196c139861709be 0x130434285a3115a) (w 0x10c42e882570faa 0x1457384db14f2 0x119444e824f0d4a 0x1fc0438af303d2)) (q (w 0x166c2d081df167a 0xce423e816e84e7 0xaf434b80730c9e 0xdcc43988890b22) (w 0x15bc139836b06f2 0x1453c85d10ae2 0x166c0f4824f0d4a 0x2bcc12b87d5113a)))) (q (q (q (w 0x77c59e807f010e 0x3c404840058b42 0x145cc40738d2e 0x10c42dd8410810f) (w 0x5be06480848123 0x43c08a80ef12e9 0x24bc03a41e98476 0x1eec677812709ca)) (q (w 0xadc03981e901a2 0xe3a03ac23b06b6 0x58c4ec40d18b22 0x49e1a98291077a) (w 0x248c3d18ab30ac9 0x7a661287231232 0x93e2ef85e50fa9 0x1334175850f074e))) (q (q (w 0x291c30d42578b32 0xa7e28b86b304e7 0x291c42083491049 0xb0450d42e78e32) (w 0x12402787bb1456 0x19bc165830d040e 0x19b428986b8840f 0xce62db86268597)) (q (w 0x1ffc23186910fa9 0x1aec3378a2b0d6a 0x17a42f087d486df 0xd540ad83c0871f) (w 0xcc402187d48823 0x22241aa8cbd17d6 0x2392021c36b0702 0x119c00044159732)))))) (q (q (q (q (q (w 0x11c6232840a888f 0xe12272c18b1575 0x283443943858e12 0x141e292840e8a0b) (w 0x159664c8d7f0f75 0xa3427b802d1049 0x69c1228a670882 0x1d4077805b0f76)) (q (w 0x22744038357058e 0xadc567838d0652 0xb626983570d26 0xb419884630fb1) (w 0x134c1ab8693056e 0x1eec0d38246805b 0xd5c03a8d7f0882 0x17c1c780708ae3))) (q (q (w 0x8543ea820d010a 0xccc26981330662 0x1c61ab8693056e 0x1c41178571100d) (w 0x834042805f12a2 0xcc410a87d50266 0x1a4c15b833309a6 0x3bc403405f86ae)) (q (w 0x8be0ca81a70f76 0x239202fc6b300bd 0x1c22b8c8db00de 0x17c117802d144a) (w 0x29041888126805b 0xb428f8571113a 0x201a016c4d30266 0x212038c31104de)))) (q (q (q (w 0x201a093c14f02c6 0x36f4412407580ea 0xd5c5cc800500de 0x1a4c472889d056e) (w 0xadc1ab81390666 0x147c2648074845f 0x189e38c86188ae3 0x27545128535100d)) (q (w 0x8bc1ab85710d26 0x13da368c02d00e2 0x275409184c90dd6 0x15c402f86d10d26) (w 0x1d4038802d045e 0x8be32d8b2a80eb 0x20942b8c3571b81 0x2a6a368c071010e))) (q (q (w 0x83409c83ab060a 0x1b44319833713aa 0x239404388250336 0xb403882b706ae) (w 0x1f542318a2480e3 0x1a4c02f850f13aa 0xb40b5807500e2 0x14d2016c2b706ae)) (q (w 0xd5c5338329158a 0x1eec0a88a5c80bf 0xe7c11d805f034e 0x201c1d08719144a) (w 0x18c42b2880680bf 0x1a4c02f86b912a2 0xb601682b706ae 0x15c41d680871049))))) (q (q (q (q (w 0x238202fc02d11ca 0x239402f865319ba 0x1f94037405f805a 0x17e02f802d11ca) (w 0x236c137830f09f1 0x201c02f889d005a 0x16541f98972805b 0xd8c18180ea80bf)) (q (w 0xae405487ba80e3 0x1d6329864b0576 0xd7465f8153100d 0x281446e40eb8526) (w 0x2cf4439867b0cbe 0x77c61487e50942 0x1e7449587db115a 0x3ac44e83410d3a))) (q (q (w 0x3ae01688890d16 0x3ae07581c11049 0x103a137c5130955 0x10c426285bf0a52) (w 0x1a7c18e831f0766 0x24ac3d487350e7a 0x128433e81690e56 0x1a2c1a0836d0cf6)) (q (w 0x2cf2194c6610556 0x10521abc7e510e2 0x1744149858f0e42 0xca444e835701d6) (w 0x222445687db01d6 0x26444704357805a 0x21cc1ab8a0d0b3a 0x5d41104357975e)))) (q (q (q (w 0x8fc30a81ff0102 0xc1414785b704aa 0x3ac2e8802d0336 0x309c412402d86ae) (w 0xb632e8baf005a 0x7342c9828f03fd 0x13f20bac19b060a 0x1a3c3ea42218876)) (q (w 0x163c21a83a70d22 0x5d427c825585d6 0x174401683570b22 0xb601687e501d6) (w 0xd5c0168071100d 0x24c4938a26805b 0xefc1cb8a1f13e2 0xc440a9849b14be))) (q (q (w 0x3ae1a3891680e3 0x5d62db82990ea1 0x27fa1abc9c711c1 0x1454000435d856a) (w 0x1b7420a43a7829e 0xad43a3829d02ba 0x22221d5c31106ae 0x103e1a388070de2)) (q (w 0xeae59e83ab0a09 0x14cc4728bb105d1 0x1dc17288731112 0xc4420783ab0532) (w 0xd5c470802d1082 0x186c6218a4680ef 0xb96189805508ca 0x17743e5843d0bd9)))))))) (q (q (q (q (q (q (w 0x9541728da505d3 0xbac2cc859b167a 0x1dc44e806f11ca 0x2372172c357005a) (w 0x95417282e9119e 0x227403788e50b32 0xba61ab8077005a 0xe143d18a3f0cf5)) (q (w 0xba4412818504ea 0xd3447085d90b1e 0x1bc47282eb0b32 0xb44208077113a) (w 0x2392016c2e506ae 0x135c4034077810e 0x194c0d681990f76 0x201a172c311005a))) (q (q (w 0x392172c2e50936 0x71c3dd42e982aa 0xc4c05485eb086e 0xe1603f86530346) (w 0x1a4432f8a2904ad 0x93c04388e51a42 0xb9401f86530e66 0x95e0168385104a)) (q (w 0x954127847d0081 0xb9403f86530b32 0x6b40cc87bb0576 0x209403b802d04ae) (w 0x10601682e5070a 0x68c189807505ad 0x1043298c29104a 0x117c65c402d805a)))) (q (q (q (w 0x1d60ac80848083 0x1cf44958b53103d 0x311c439836d19e6 0x216c19e8ac500aa) (w 0x291c143826d005a 0x5fc6b9831a80ef 0x5fe00d82a5044a 0x179c4f785290671)) (q (w 0xec433e817f1082 0x1cd4499873d162e 0x24b4395892b121e 0x81c0dd88731002) (w 0x1f6c456817d0402 0xb442d833d07d2 0x21ca0bfc0550b66 0x37418680bb103e))) (q (q (w 0x1d041d9813d01ca 0x29fc38e89191256 0xb442d833d02fe 0x30143dd417f80aa) (w 0x81c1868a0f034a 0x201c0bf836d10e6 0x8aa0bfc0550b66 0x8143dd81c90186)) (q (w 0x81e1868a0f18ee 0x25b42b38527023d 0x80406e81bb0176 0xec41d9817d027a) (w 0x19f438e873d14fe 0x81c4398afd15f6 0x5fc47283730d1a 0xcf41f487db00aa))))) (q (q (q (q (w 0x1dc2d9802d10b6 0x244c4704077900e 0x22241f4882500ee 0x1de614802d10b6) (w 0x189a08fc4650a81 0x89c22b417f8a2e 0x2eb459d808b0496 0x24cc1d88cf714e6)) (q (w 0x1edc3d787430d9e 0xdcc345833d054a 0x17bc068806e840f 0x14c43982070d52) (w 0x22b40438373104a 0x216c1d683e90fb6 0x23e2043c68b005a 0xc3432582078abe))) (q (q (w 0x2094113c9cd039a 0x21041c786188457 0xdac233834905ce 0x216c3df8b470dde) (w 0xdba127c2eb005a 0x29c20bfc38f02fe 0xfa401881bb16ce 0x11743ea403183be)) (q (w 0x143c127817f0d1e 0x8ac018884106de 0x2394175805310e6 0xa943ed88ad010e) (w 0x2cf2018c02d10b6 0xfa4113867b03ae 0x21e018802d10b6 0x216c3ed88ad00a5)))) (q (q (q (w 0x21c439417f805a 0xf943dd408782fe 0x2c642ee81c702ff 0x20942ca807f0996) (w 0x166c00288dd00de 0x21c472867b1452 0x216c1d683e90062 0x30c48d4031805a)) (q (w 0x1dc01840878b52 0x167c57e40319112 0x239203bc02d10b6 0x77c59e800516ce) (w 0x210446d888883af 0x2d2115c34d0682 0xc4c28440b38166 0x7416640b58ca6))) (q (q (w 0xa1c0ee401f803e 0x12463b8b130406 0x68c32983130016 0xae45ff878883bb) (w 0xc4c544843705ae 0x41c408424f8caa 0xc4c02a895d01ca 0x93c63a86551306)) (q (w 0x23b415a8abe849f 0x197432f899b039a 0x7343e342558626 0x324c47542578b26) (w 0x2862143c2b5039a 0x148c4e842e58396 0x1032173c91d0196 0x19f218dc5b708ca)))))) (q (q (q (q (q (w 0xba4408425584aa 0x95412788e5097a 0x25c2127c31300aa 0x1543e642558b3a) (w 0xdbe2c58616867b 0xe1623281550a81 0x18b21c7c3e91629 0x13b465043ab8316)) (q (w 0x29ec072440f89ea 0xeae2ec83aa882b 0xf0a21ac0671099 0x12ec526443782c2) (w 0x2a60d280a8887b 0x21fa142c28514f5 0xd445ba445f976a 0x14643fe445f88be))) (q (q (w 0x11f60768a1288c7 0x179c26bc4650c25 0x13c408f44f9807e 0x11f408744fd82b6) (w 0x43c0988a1288fb 0x141618883bf078a 0xe3a284c08b08ad 0x71c26545198176)) (q (w 0x93422b41c78a9e 0x111e0af84468a53 0x144c2238a2b0595 0x24cc059847a8a67) (w 0x11ee23b83d08167 0x14ac6da807d010d 0x534042452b80aa 0x13c57b453582be)))) (q (q (q (w 0xc3410583c28abf 0xa5a2b2c04f0cee 0x7de320856503ee 0x7f410582ef0785) (w 0x7de18681f70532 0x7dc6af83931559 0x82e142820a83ef 0x2d1433b83b70af1)) (q (w 0x82c18481f7061a 0x19dc17b400f801e 0x3c18681f3009e 0x7de0b080e483e7) (w 0x38a105c39115d5 0xa1618681c914f6 0x29ec14282f30785 0x3c0f8830d0392))) (q (q (w 0x82c4f88a4e850b 0x157a105c285061a 0x7ec18681f301aa 0x87a007c00f0416) (w 0xbdc318839b0a92 0x291c14780c71926 0x64c263837704b2 0x35618682bf038a)) (q (w 0x357a0f9c04918f9 0xe6c04241fb857e 0x13c0fd87948417 0xbc46e41fb8092) (w 0x9663298a50843f 0x23b412c826b00dd 0x23b212cc00f113e 0x167419e42859732))))) (q (q (q (w 0x14ac10f4285850a 0x217414288e91a92 0x3c44f88ed04b2 0xa1614d8c7684b3) (w 0x13665680a10099 0x154043807d1509 0x28612c866f010f 0x192c4e6807d0811)) (q (w 0x73214bc05504b2 0x357c1c186e500fa 0xa5e12c830d052e 0xa5a04fc655013d) (w 0x13c62542978b6e 0x9641608d5f05df 0xc345494309861a 0x1e414b8309157a))) (q (q (w 0x202203cc2591abe 0xf3403c82f112fe 0xa5c18681c90612 0x28ac32386b680f3) (w 0x19bc14d84830c1e 0x7ec55e820303fa 0x19bc186807903da 0x81a03cc29704b2)) (q (w 0xafc0e28259061a 0x276c42e41fd80f2 0x1674241817d18b2 0x1b6444581fd0a8a) (w 0x4c15f81c503f6 0x23a414b83d500f2 0x3c44f830d0142 0x9c2590cde))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,122059750637664),(1,121501739647029),(2,7822284248207340503081),(3,869289846576422965),(4,604185772123488610947104571494),(6,128657491853445),(7,12953510057),(8,1058473471150522470),(9,117660026478678),(10,128657491853459),(11,128657491853475),(12,8377244302933504330179503731466295),(15,1387146622408237061),(18,17046683689),(22,14228562004),(23,954832945695694908),(24,116560715481153),(27,12618536781614682906631),(28,32644797613770723289374765),(29,1126030764498788522),(30,140200686084253),(31,15638241382),(32,1010273923588807410691026157613),(33,340317595600916221537103326625334477447223),(35,1148543813490761830),(38,8449500599651606339717),(41,30830043663157188679344134),(44,73752592523255998645117085),(46,8117490733720645378193),(47,121510733471846),(51,106115087376438),(53,815244452360388652),(54,102266124640317),(55,125358553686081),(56,631418335928551965510073680029),(57,8117553784117240676509),(58,783714856452989024),(59,954819752630059049),(62,14362927207),(63,15369789542),(65,74355837817346209709605008),(66,11678236816),(67,1108011416777318569),(68,125908376952935),(70,64685353525544476593324072),(72,33551713334925124348428332),(74,7121289990349184671904),(75,1107986675685277846),(78,58337681405931764204232855),(79,959367338091946148),(84,1099004218327769221),(86,15237542083521692524599),(89,1032535083188361238807258177542),(90,125906229469331),(91,19949194638158980586717188),(92,25389877335258875740340228),(95,31133234335241879987593257),(96,117110539018387),(103,1148535015250239645),(104,1071982617677865062),(105,963870386419851410),(106,1044961019913642147),(115,4685959416470888136740),(116,3501383072076922298811920849334702630886424594),(117,208914457518125),(121,9408695264887715545258),(123,986391685037916307),(124,66196547783655893411078301),(125,959382731590189211),(129,11437445232199628939305),(132,6494033124647932264501),(136,127558718431396),(139,15772442726),(142,115463853326544813659791391),(143,14765260896),(145,12819243169),(146,129757741752422),(147,106114550341728),(150,8117553795110544859232),(151,130857454641328),(157,65893984296366659362726035),(161,896315288739037236),(164,88521357631584),(165,940931155359970965451350401030),(166,10805829728),(167,106113677910112),(170,10805813344),(172,88521223315552),(173,106113677893728),(175,10805715040),(176,12953329760),(177,106113677795424),(179,869298094726381744),(180,8782585447488825119798252865511430),(181,8670816494189718904986),(183,118209178165392),(184,9076653869361651818659),(186,995415378376532137),(188,8375677594560688963747),(191,8449563657192745353300),(195,891820488090779744),(196,56631627259949),(199,314464577707573686643198361606),(215,783718705347731559),(216,1026919682631073957),(218,539798683283568282616250826892),(220,3383639),(222,125909316288644),(224,12148121769),(225,8338770590665645785251),(227,1044953322392674406),(229,96218610196582),(230,100616656707686),(232,96218475946086),(233,100616522457190),(234,100617059360870),(235,64080152736954920077000745),(236,163421989087109479419942584324),(237,819752450236145767),(238,8560320674033044594791),(240,15975173135896802664489),(244,32644723678175640747941924),(245,7748440082480206291807544749768806),(246,1107986675685179539),(247,8782540878925962670389389932396577),(249,8560118009301302583429),(250,9003002016998620577928),(251,106115221225568),(252,93697986771819781488566322),(260,1130520068394278996),(261,860290345447309456),(263,140204243247294),(265,765117069908574623306829193269),(267,63475626863283187360505185475377447030),(271,7896161296493450895420),(272,995415378645000348),(275,140200014848102),(276,1031438675689709737),(277,8449563648391417176125),(278,1031445275242553477),(279,210015244501054),(280,8707908152265480200294),(281,3383611),(284,9076766462650938220691),(285,102815948365981),(288,100616656633958),(295,139650124816510),(296,135802304004277),(297,123324453675680680362082349),(298,55315034770457620072177765),(299,1108014713231712358),(301,12953551031),(304,100067035119783),(306,631424986976067841270991962287),(309,117110270763177),(311,9408947481311798935648),(312,1441187618577834029),(313,1071984268623028382),(315,101166882300068),(316,517282368807274444832554790810963528753158),(317,70730204146705235658997925),(318,1098984424501346485),(319,97318390276254),(322,8560320675682312134789),(323,74355727132377068313051238),(328,7121289991998519222432),(335,77077581294099890051555424),(342,8523538517),(357,1148555358362910816),(359,105565599924285),(360,103366442524836),(365,12953395366),(367,1396149973036613654),(370,8560118008751278063718),(371,628947896827808193986803335286),(372,101165606961248),(373,17114718310),(374,129205167038566),(375,828762948092715153),(378,118210050629779),(379,855785096552431766),(382,1148520721666203795),(383,169328750534692),(397,107763482034272),(400,9076870068534930620518),(404,269901759271963350668662988806),(405,1026919682362122292),(407,855787295844155546),(410,1603406818917769252),(412,129754184622176),(414,12282306662),(415,837768498280669245),(417,1387164214527172653),(420,2398355981899552628777),(427,125358553489492),(430,1148519072331636895),(435,125907236135081),(436,101166680973476),(439,71335183583371458252169318),(440,17114783845),(445,631420753558776215540413472915),(446,73751374894019848358428712),(447,414379547786846249),(449,9408668240540568199334),(450,14765236320),(451,9076843043636752203878),(452,869298094323638405),(453,869297544702066845),(455,1396146124611698710),(467,968388282047258720),(469,468429890610700333),(476,6678527593585029709868),(483,1711418441103540269),(486,108312768168068),(487,109412279795844),(488,116009349562500),(489,124805442584708),(492,25390246427773483714920452),(495,1765436344710070278),(499,73753109117679898526916813),(500,974901),(501,8449532113851935424645),(502,15200689129418710753330),(503,1026937276964839561),(505,14430036070),(506,9076870068534930358374),(508,7822248250201546080340),(510,1441187618846335024),(514,1841997538375368710),(515,1769972933713297474),(519,9371999953267587260542),(520,7121298999197236961376),(521,435579043897361967101744708191226041860102),(522,106115221536904),(523,1067481769849749549),(524,112710814679172),(527,8670825501939333521581),(528,819744746271850540),(529,120407396073604),(530,129203489095812),(532,6912647209),(534,959369537115234437),(535,16577634500),(538,106115086336052),(539,869299194036617312),(540,572012681570435117),(542,6510272567),(543,869298094726381728),(545,56825859922511189674950788),(546,1098981675722277045),(547,14899355744),(548,943348696872300162516592697350),(549,14899478624),(550,15089873537195483340806),(551,792310641760670112783140110342),(552,6912663593),(553,869298094726373536),(554,959372835784401053),(555,14811038588914364519153670),(557,940872816793842005702246629421),(558,14027432032),(559,103915996053562),(560,105564659490869),(561,105559626350633),(562,1712224),(563,14026940512),(565,125908376911977),(566,8560320692725681537120),(568,127556637491296),(573,117112149655684),(574,66498041368796602658193565),(576,9003042535651170205829),(577,609122116668419432823647404168),(578,140200686084198),(579,954832945695694901),(582,1531274456680013844),(584,8375790200495231377510),(585,14765695172),(588,8560248632933560426598),(589,106115020128413),(592,93695514453198111282487302),(593,1031427680909017221),(594,103368729025234195102474310),(596,1040472),(598,1031441968183910461),(601,12349415574),(602,1908791),(607,122060220833894),(611,8449410519962276364451),(613,1044959372793659494),(614,140204511576166),(616,8560320692724674904160),(618,14832853088),(619,130857723297888),(620,9224362949183414198299),(623,1069650319314744444029474684988),(626,1387164214258737197),(627,118211795009632),(628,121510733455456),(629,121510732996704),(631,121510330736736),(632,121510330343520),(633,121509793472608),(635,995415378645057633),(636,1071982617006227552),(637,7932969247590541836425),(638,117110941655136),(639,9408884436961980653670),(641,70124191570778093102628966),(642,8117436690526526242973),(643,262472003748216236331858755650),(644,14811038588914364720594950),(645,58493130969887786238063657035741003806),(646,122610245099616),(647,140202699612256),(648,125908779966560),(649,140202699579488),(650,122609976205408),(651,140202699120736),(652,1396198901304172582),(654,869297543829512349),(655,1144036915529629793),(656,1144036915530088606),(657,139648782442614),(660,14810964783923121415651334),(661,125908377067689),(662,7859155249147243921555),(664,122610379268192),(665,1148555358362853472),(666,11678261344),(667,122060556337248),(668,131403183644837),(669,122060555944032),(670,999920077515260000),(671,15973785805),(672,120960239009888),(673,1720444882952609847),(675,1071984267951915110),(676,1099007517265797284),(677,8560320691625163276384),(678,9076870065234516426854),(679,15235047526),(682,100067035111527),(684,6778445865),(688,13134568226422340124708),(689,14832803936),(692,1031440325292630162),(693,4685765761137155350569),(694,572012682577092653),(697,64877964754985),(699,1062977070777794724),(701,3984775976087468785690),(702,31435797966647402495844393),(703,120960239280224),(704,8560226105037402456160),(705,8412683688092625584224),(706,8560280156481415594080),(707,8043699253277296402579),(708,117659019182120),(710,9076784490794282647605),(711,1908838),(712,16577388646),(713,15637749862),(714,16577650790),(715,8449437548707738624102),(716,17114783846),(722,131407411535974),(723,963886876409471060),(725,16040943718),(726,8634121181469676208261),(727,140203773485158),(734,139646433239081),(736,1148536115432972469),(742,9371977371489923670057),(746,1144036911503073377),(750,118210654707814),(753,959369537249321107),(757,828755251310133350),(760,75566940623005555088785586),(761,1648378493627318318),(762,140203772993638),(765,16040452198),(766,118211594076262),(768,125908511146086),(769,1044953322191241318),(770,1148553160681832623),(771,125908376911974),(772,9003042556542897651814),(785,8449577159745692549216),(786,936857583271878725),(787,1071986467646316702),(789,1042378157802076468892043608100),(791,101167351988371),(797,7919673385),(811,6510256181),(818,12618144956902162473030),(819,140203504885856),(820,604171565474004530245985992744),(821,140204175573094),(824,140201692627046),(825,134701919838310),(827,106115691372688),(833,118210453495904),(835,208914390417453),(844,117111142981728),(845,995413729444667494),(848,127556637982816),(854,4501491978483175751712),(855,17046683752),(861,140203706269886),(862,7748454941085408372399395587407974),(864,963872581348958266),(865,1071984269831364710),(866,4706086069270386356261281877196886),(867,63473212966842433501781209536843579458),(868,70126147101303481828114516),(869,631419546071901722800456769638),(870,70126147015721345012727892),(871,3547451),(873,1108014716520284262),(877,3547447),(879,1044953325010190438),(881,101167351988383),(883,131403183644834),(892,1076460377775333538),(894,11611119761),(895,176478864769084),(896,1071984266945257574),(897,134152969453749),(899,9408965512751194816656),(903,986386185600581779),(904,130854165962854),(905,6980116565),(908,11879686302),(909,8228234248557685874828),(911,1148553159608295574),(915,959370087072440467),(921,1099008066819752038),(929,3547457),(931,869295345343004774),(933,923328092960784517),(935,11806488200064876781609),(936,1044956624216260784),(937,118209849516168),(939,118209782112358),(941,101166412464273),(944,3514711),(948,56523665410635824920395908),(949,1044961022799421613),(952,3514721),(953,774708206148550700),(955,3449189),(956,954868682038452288),(960,3137857),(961,756693807639068712),(963,15237560108916392214578),(964,1144003375592931454),(966,1026909785281298532),(967,12953395360),(968,140203102093414),(969,12953395357),(970,963859390498111574),(971,810737003167514676),(972,864780198695960640),(973,819744202422255670),(975,156),(976,74357719574409954863661158),(978,4501473983875741229097),(981,11474167581911940481069),(982,135254360244371),(989,954852191243370580),(991,140204511060070),(995,1108014716520022118),(997,15772344422),(1001,8449577159745693040742),(1002,1053962173800874068),(1006,986391133604241540),(1008,40878466949022954550415721220490584117),(1010,125906229502054),(1013,118211594346598),(1014,125908376985702),(1024,1396149973036736550),(1026,1396185707433091110),(1031,1148542163081830502),(1039,1396149973036736534),(1041,1711437684637442101),(1053,120960574849203),(1055,8523653161),(1060,8560113501851840716902),(1066,16846069956),(1068,1053962173263806516),(1078,56826413387887094682329232),(1089,9408915957763809050708),(1091,140203571937382),(1096,9003074085041038983270),(1101,71333560125763489614766213),(1111,1099008615502201037),(1113,549494683903303721),(1117,96767761850508),(1127,852055),(1131,8377244297794979301006968348926005),(1141,6789226070776260657254),(1144,1071986465297473638),(1149,8449455557607280443525),(1150,77078097816448050262253670),(1151,73752924596187718491054169),(1152,6899911046515867852950),(1154,118211795673190),(1155,810740296265998376),(1156,169880720990261),(1157,968378385838825650),(1158,609136625364764877852272533606),(1159,3416373),(1161,7919689829),(1162,98967589756989),(1164,3449141),(1166,968375087236645000),(1168,1387141674270367764),(1170,14362771575),(1171,1026915284316102803),(1172,64878166155349),(1173,3383607),(1176,1603340847884836900),(1177,3416445),(1178,963871487542050952),(1179,1715907196317302816),(1180,127558181560518),(1182,1044936279962468497),(1183,125908377051238),(1184,7010591510958326489190),(1185,7010587006259187490918),(1188,77078097897524390775898214),(1190,11363649245956354228269),(1192,9224227824150619988131),(1193,11363464594523139973161),(1195,9002853380618328506525),(1196,125908847091925),(1200,1108007568553976006),(1201,3547445),(1202,122060220711091),(1203,1098981675520925843),(1205,3449143),(1206,572008833682432038),(1207,101166412464278),(1209,1108007019066613958),(1211,8375637058864567959654),(1212,3383679),(1213,1099004217455509685),(1214,1108003720128938134),(1216,3121505),(1219,9076870068531105128550),(1220,9076667383459068944550),(1222,73753182891128349166551142),(1223,122608030015634),(1226,1071984268623225001),(1228,101716972797992),(1230,1071984269562929254),(1231,519992335122039003631696772935862404956262),(1232,99517815881786),(1233,959364587500781715),(1234,824255500174557286),(1237,7919558741),(1238,1148545463496261734),(1240,2629941),(1242,97318120980524),(1244,15235457220),(1245,127558718496932),(1246,8560316187477793636484),(1247,134155184333013),(1248,11806208974138261184544),(1249,1026915280960151596),(1250,463926290647785517),(1251,843877),(1252,125907370123400),(1254,1148542162075721830),(1257,6980116567),(1260,106115691405456),(1263,1044924183790813316),(1264,12349415584),(1265,1148553157460549734),(1266,6715430087282637553718),(1267,9076626847213192241302),(1268,1044961022799683748),(1269,604179726792869281810321522748),(1270,9039746869864923635853),(1271,208913383776309),(1273,134154714382483),(1274,9076622342513986003047),(1275,1711437684167639085),(1276,103366307348534),(1277,126034501659974905484509220),(1278,114861087413600143408472100),(1280,117110606323893),(1282,14429905077),(1283,109412682227752),(1284,1098981675319533731),(1286,852023),(1287,70126146975197199200444552),(1289,12953460894),(1290,6913040472),(1291,6980034645),(1293,9076653868811560493200),(1294,8560118009301034098824),(1296,3137917),(1297,1098981125765111965),(1298,140200551866512),(1300,7919640663),(1301,140200551833744),(1302,15235514581),(1303,1711423389912539181),(1306,75564874330933331513000077),(1307,134153036554421),(1308,14093884496543493054526),(1309,130307430506668),(1310,134155184300245),(1312,106114751766686),(1313,7919640661),(1314,9039760383413524512922),(1315,11879653534),(1318,720951),(1324,16846127317),(1325,1062977070777671843),(1328,1062977070778040533),(1329,100067101573164),(1330,1098996520874254493),(1332,3449173),(1334,1148545462288375977),(1335,117659959255191),(1337,94905362591999278646181930),(1340,208915732987964),(1341,12953436321),(1342,130855843791017),(1345,11678236809),(1347,130857454403729),(1348,959382731456159913),(1349,101166747984008),(1351,1053962173263740972),(1354,9003042553245503996109),(1355,127557644632197),(1356,869298093988061344),(1358,15369674962),(1360,1099007517265797316),(1361,11806488200064943972400),(1362,828755251108757640),(1363,1031425481080356997),(1365,3137845),(1367,1031423831544315944),(1368,9408965512751597469840),(1371,619044377583661507287331520658),(1372,1396180759362289671),(1373,1387138925357015076),(1374,108312969625746),(1375,968375087236792486),(1378,11678261405),(1379,9003056068993060470917),(1381,119859250946199),(1382,128657491927237),(1383,75565907353110007013286051),(1384,100616992120976),(1385,74357940975877835846017202),(1387,712789),(1388,14295867549),(1389,100616656683110),(1390,828762947488735368),(1391,134152700993700),(1392,118211594469559),(1393,127556637565064),(1395,208915732856892),(1396,846779544954445964),(1398,1031427680909017261),(1401,134155788370125),(1402,1053962173263904832),(1404,64878099079256),(1406,852021),(1411,6913040437),(1412,1071965574308085862),(1414,959374485118951588),(1415,208914457567291),(1417,1099004215442186373),(1418,11437512780696078565398),(1420,135254359826534),(1423,815242252061605928),(1424,869298094323605668),(1426,1031448573777354898),(1428,990895283725639825),(1429,1720444884563509310),(1430,12953460897),(1432,7674638261117061832844),(1433,118209782390847),(1434,8412679162495584509989),(1435,66498004349191165414187061),(1436,6778429481),(1438,1026937274548166740),(1441,4685887358876850208804),(1443,140204511314022),(1445,6510256183),(1446,959370087072440498),(1447,14362787959),(1448,1053962173263822902),(1449,10738532375),(1450,125909249728621),(1451,11363464595622852927529),(1453,1026913077574344741),(1455,32644834507276463230066724),(1457,140200484757606),(1458,851279846650101800),(1459,140203101831270),(1461,918828891447042180),(1463,130307497607301),(1467,51512290811308670691255915532754763798),(1468,139649520173100),(1469,981886984086839432),(1471,1053962173263708200),(1472,14093884494344268292155),(1473,846777897163530373),(1475,1860053724232704050),(1480,6778716201),(1483,100067638698036),(1484,1040488),(1486,1531274456747122755),(1487,99517815881782),(1489,106115557138476),(1490,105565599014965),(1494,792376530320781445275872280607),(1497,8117414164280642871429),(1500,15369789653),(1503,14295793757),(1504,12953559221),(1508,69217681669002059599462444),(1509,1031427681110368300),(1510,106115556081708),(1512,869295895300382880),(1513,828755250706038929),(1514,25389877420843761536122884),(1517,1062977070777934020),(1526,102266661511229),(1527,11806353092076122857503),(1528,14056968488198980911154),(1529,102266796204086),(1530,1031430430157873321),(1531,134155184283827),(1533,6863004039872313966650),(1535,134154714497157),(1539,109414628720790),(1542,1441187619047604269),(1543,4685959419220137009184),(1544,124808999780535),(1548,208913719582780),(1550,1026920232185004076),(1554,1387141674270367780),(1555,7919689769),(1556,843817),(1559,869298093988061341),(1564,103366241099940),(1573,101167351881864),(1574,8228094621576007491724),(1575,1098984424568430739),(1577,8560118005452542083217),(1579,9002875902464957423680),(1582,7822234731705210650708),(1588,7084364974254185283648),(1592,1711437684167680045),(1595,8560320675682782093445),(1596,98967589724219),(1605,6936696433977169420421),(1609,9076626847213796245663),(1610,8117409660680814092428),(1616,1144042962843959422),(1617,454914143456477229),(1620,1098977826827477125),(1623,794711),(1624,124809335447733),(1626,7084364968756828586048),(1627,531480287877177385),(1629,9371972910221762240575),(1630,8080529691580627828893),(1633,959361839728402565),(1634,4685927894022409789472),(1636,4685959419220137009200),(1637,9003042535651170205859),(1639,8523620437),(1640,14131304955882677198908),(1641,1720444883154165822),(1644,7084410011900531949695),(1645,6913007701),(1646,8523669605),(1647,1950094376739184676),(1649,93696104699460626340290579),(1650,4685959419219801382953),(1653,7121298999747462693021),(1654,959370086871089316),(1657,11806208974139200823344),(1658,11806208973589176516653),(1659,11806488200064876847136),(1661,15369732309),(1663,9408830389920846012573),(1665,105563585749045),(1666,64877562093591),(1667,56826376431345803499552908),(1676,14765695109),(1680,9408870918461617520724),(1687,1053962173935091798),(1690,9408965512754416566462),(1697,954868679756455989),(1703,101166412382341),(1707,12349317265),(1708,118209782374532),(1710,134155788280021),(1711,1148518522240180368),(1712,13134568225872583958569),(1720,1053967671761666148),(1723,118209849221256),(1724,1148548761561784510),(1725,12349341841),(1730,107763146522757),(1731,1148555908588691606),(1733,1441187619047579689),(1735,86321730297989),(1736,125358687682657),(1737,8523620439),(1738,55531847458857),(1740,15839568085),(1741,105564391399488),(1742,118209849516210),(1744,116559507677268),(1746,117661972045908),(1748,117659019255848),(1749,125908377272518),(1761,69218825353623829635694676),(1765,130857454665777),(1769,12148088992),(1772,720949),(1773,56631627546665),(1776,208923115118652),(1784,6980042805),(1797,959369537316626589),(1800,74357940935341590908985522),(1802,959369537115160733),(1807,103916399665196),(1808,103916398608428),(1809,851279846649987112),(1810,11400380600668360351776),(1815,118210252169397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x353a03ccbd30fed 0x57c07140a1861a 0xc346a78d5882bf 0x4c6ce80130196) (w 0xbc4324013861a 0x1e404241fb90b6 0x1e65f6830d0736 0x1e603c839917d9)) (q (w 0xc341d4812b12dd 0x148c07141fd801e 0x7f41cd8085009e 0xc344f386590cde) (w 0xea4291852c81c7 0x7ec4d18131010a 0xb040f686590cde 0x3c18680e30f2e))) (q (q (w 0x312a03cc0790142 0x2a92071c30d00aa 0x204071879700aa 0x1e618680a100f2) (w 0xc343fb8ac512dd 0x1e603c80a18392 0xc3403c80a105ed 0x31c489824080f3)) (q (w 0x4c03c88610cbe 0x35463b87968143 0x2842d9830d148e 0x1e603c80c3018e) (w 0x2b42050c05508e1 0x28ac32582f711fa 0x4c24e830d1abe 0x1b8a071c1cd0b22)))) (q (q (q (w 0xb5a095c3070256 0xbec3188591035e 0x20415a812b05ee 0x1ba095c307018e) (w 0x25a0d7c6550ca6 0x57a04bc307056a 0xbcc13380851506 0x72649f88e882bf)) (q (w 0x7f62cd85a11359 0x2c4c0d481990ee5 0x2862db80a08407 0x14ea038c35f00e1) (w 0x211a103c15509e2 0x9062d185a1127e 0xc1c6ce8843119e 0x4dc28f4259856a))) (q (q (w 0x249c06980dc852f 0xb06189805102a2 0x11cc5328949151d 0xe841608a2485e3) (w 0xcc2160c0cf1c16 0x24fc16086b70a72 0xadc32a869305e2 0xb061638e2101f2)) (q (w 0xbc632d8a2909e1 0x11dc58f82411731 0xbc4179c655092a 0x4dc28f84f085e3) (w 0xfcc2fe896105e6 0x212c178884308e6 0xb1c71080f90582 0x19544bd89c281f3))))) (q (q (q (q (w 0x3e432e82c71c42 0x212c178884281f3 0x211c4e183710b2a 0x195407c865912f6) (w 0x2b4a07cc2c71c42 0xa5c4b04117822e 0x210a14bc3f30bfa 0x57a160c4b90d06)) (q (w 0x4c4858abf0256 0xc1c25c815f9086 0xc1c0af42f1856a 0x259c334415f856a) (w 0xbc625e82f085e7 0x211a184c30705a1 0x168c4258843008e 0x30a434084a9195e))) (q (q (w 0x30c12a89d286e3 0x204c58f801300d6 0x211a12ac2b506e2 0x80c33f83718b46) (w 0xc1c15a82f312ce 0x30c2b98b1e8407 0x18c43298097108e 0x9540af865f0406)) (q (w 0x1fd20afc2f10612 0x290a101c30705d2 0x80c71788430cbe 0x2a0c0e787728407) (w 0xbec06182030096 0xc1c1ae82b505f2 0xcec017884b0cde 0x80e41b847f02be)))) (q (q (q (w 0x2a0c1ce8a8b06c9 0x212c1ae82030746 0x11fc0af833b005e 0x57e4188307106e) (w 0x20c413582591025 0x24fc03e8daa8407 0x80c420425588ca 0x164c0e3415f82be)) (q (w 0x9660cc8bc88407 0x74c2a7858f0995 0x3e607c8e1483a7 0x1674071829b1349) (w 0xfa402a867b0537 0x1c443b942f182be 0xc6c2f7807d07c6 0x25e466986a90142))) (q (q (w 0x312c425837307da 0xcfc1f4805505e2 0xc340af82a5058e 0x1a2c41b8013093a) (w 0x14ac42342f1906a 0x211a178c81305e2 0xbc425866f010e 0x20dc0af82c7067e)) (q (w 0x21044098013093a 0xa6c33f408785e2 0x12e40af83e900aa 0xbc42580870026) (w 0xb1c19f82f11082 0x21e409883702be 0x20a14dcb0702bd 0x16440e68593127a)))))) (q (q (q (q (q (w 0x204c18680870536 0x283c0d287728537 0x7b4041804f18a6 0xc3449e4083861a) (w 0x82c17b42f19026 0x64c0e1420b9202 0x31c06180850ee6 0x18f455382f10416)) (q (w 0x204c18680870106 0x211c2d9829b108e 0x211a041c8130536 0x70e409829b0b66) (w 0x14ac4208461005d 0x211c409815f106e 0xa143b9420b8536 0x82c42582fd1abe))) (q (q (w 0x211c04181c50386 0xaf4409830d0536 0x20e0af8b39010e 0x125c2f28475151d) (w 0x16c41f08aa11b32 0x20c42380878ca2 0x144c6c385328107 0x12f425c88430196)) (q (w 0xd2c0178dd91096 0x20dc0af80831082 0x57e51488428107 0x57a0e1c2cb1085) (w 0x204c614854b120a 0x3c041415f8b36 0x19ec0af83708417 0x11cc14b415f9026)))) (q (q (q (w 0xfa40af8840850b 0x11543fa415f8416 0x20c420815f1062 0xb445d1808282bf) (w 0xa5e6ec88308417 0x2120a7c14f1425 0x2741de41298252 0x82c14b409d85f6)) (q (w 0xa6e1c98b788417 0x57c04184bd0581 0xefc0a783bc82bf 0x57c14d8082829f) (w 0x197c0af867c8537 0x2a0c48e42c19086 0x1dcc011875285e3 0x82c33a823902e2))) (q (q (w 0x82e160829b02be 0xf0211cca130821 0xc0c14b429b9426 0x20e041815f0416) (w 0x224403585a11025 0x211c329859b0aee 0x57e0418a6280d7 0x1412105c5010a79)) (q (w 0xabc671429782aa 0xb0603f8608855f 0x45217bc0030709 0xa7405142fd86aa) (w 0x18e45fb415d82ba 0xcfe15c83b88613 0x1a21aec1330ba9 0x249c5658d070836))))) (q (q (q (q (w 0x355c02a89d90886 0x39401180df026a 0xc445e5849b02a6 0x20ca09ac831179a) (w 0x2daa1b2c083087a 0x124c08683e307b6 0xdc41b284f086e3 0x394041884314de)) (q (w 0x1b0a1bbc15301be 0x1dcc61485510b4a 0x1540258a831026 0x20cc330867b0b36) (w 0x13b427a8a8f0106 0x37c06280c901ca 0x263a1ccc37702a6 0x355c255806905fa))) (q (q (w 0xf8c1ed83fb0c62 0x3942498371147a 0x11cc0a980df018a 0x1f2a17ec39906ee) (w 0x2a3c1b288431852 0x204c27884ed09ea 0x211a1b2c2fd062a 0xd9424983e10c76)) (q (w 0x204c04188330cc2 0xefa17ec2fd062a 0x56c4188311026a 0x3e607c8830826b) (w 0x20cc58f82411419 0x56e42088310106 0x56c4b38313124d 0x2104418865512f6)))) (q (q (q (w 0x9063e38acc82b7 0xd9604183fd1065 0x119442185130001 0x290c1b8c4b91096) (w 0x204c0448841005e 0x1674614867d108e 0x20e43e0805315fa 0x1b41d9813d0cc2)) (q (w 0x20c419836d0632 0x290c1b8815e86ef 0x4f43308841005e 0xdb418c806d0766) (w 0x374a1b8c0831066 0xc6403683b3027a 0x204c1bb883106da 0xe6604188330ab2))) (q (q (w 0x5a417081030a51 0x4643ce87a91256 0xaac330857b0d3a 0x40e045868b06da) (w 0x40c2e883e100d5 0xdc41cc8847141a 0x1b41d983771062 0xdb418c87c106ca)) (q (w 0x3a2035c0831066 0x48405584c50862 0xd0418f869d0d3e 0x1cfc49982330d16) (w 0xaac39e892b05c6 0x2036c66106da 0x1b403540ab8246 0x1ae04188331072))))))) (q (q (q (q (q (q (w 0xb2c074c4471449 0x12e442588430a1e 0x20d434b847f005e 0x1444420410380d6) (w 0x96416c41038206 0x245407b82b70ca6 0x46603588350676 0x40e08c810302bd)) (q (w 0x2a7208cc4bd02bd 0x464420812188ea 0x357442141038206 0x2104328815f0976) (w 0x12043b942598232 0xadc3298a5b05ea 0xbc19d89150fea 0x20d42ef86671096))) (q (q (w 0x12e4421825900d6 0x21c42085b102be 0x154614881286cb 0x2a3c1ee840d0dbe) (w 0x40c2d8846506ca 0x57c25c884304b2 0x47a043c0871082 0x40e2328a6d0a6a)) (q (w 0x204c54b89870ee5 0x168c1f98b1905d6 0x966336859b0b3a 0x1fd403580f91069) (w 0x21b4279805c86cb 0xcc42e586e7151e 0x1fd40aa8cbd0d7e 0xadc08c851304ca)))) (q (q (q (w 0x210c336833b122a 0x212c349815f0972 0xd94043884100de 0x1ac41a83ad08c2) (w 0x210c425851301d2 0x210425c811900de 0x20d41d6846106ca 0x1760af808700d6)) (q (w 0x210c07c825915f9 0x20d408c84bb1082 0x1fd4043884700d6 0x210a07cc15f01d3) (w 0x210454784b90cce 0x150427884eb09e6 0x289407c815908ce 0x57c3fa806b106a))) (q (q (w 0x57c25c81c281f3 0x3e403588350d26 0x2104278838480d7 0x57c07487f500d6) (w 0x174017884080d7 0x235a074c06b1096 0x210a07cc4730b2a 0x3e440f8b2b093e)) (q (w 0xfb42ce892b12f2 0x3a41b282a315fa 0x1ac42583790d0a 0x21c423815f00ba) (w 0x17604188330cc2 0x160451d8175023d 0x204c14c84650672 0x20dc2cd859d0b46))))) (q (q (q (q (w 0x2e64035c55300ba 0x21e0418833087a 0xa1402f8a2d03d5 0x168c03585951026) (w 0x210c2398b990b3a 0x19841f68979010e 0x1a9404188330546 0xf8435040878d0a)) (q (w 0x174407340e980fa 0x1fc3038a6102fa 0x1684044881281cf 0x20cc151859b01ce) (w 0x2e6404388470106 0x3e62ca8284810f 0x2f6a0acc46b15f9 0x33ec26d86a30ba2))) (q (q (w 0x24643d1867b0b36 0xf840ac817d0592 0x20c41982a30cc2 0x12ec12c884282b3) (w 0x564423867b00d6 0x20c419866102be 0x2242035c0871096 0x2ffa043c3e1007e)) (q (w 0x14420a41598caa 0x56419f41c38622 0x17c07c41eb8c9a 0x11fc0ad8cec84b3) (w 0x2f34035883103d6 0x1ae035805d106e 0x1a3418f84d90a85 0x204a0adc2ab0702)))) (q (q (q (w 0x1d440ba858f08a2 0x15040008a130a1a 0x20c4198465074e 0x57c0b084b91086) (w 0x20dc03588410232 0xbf441b406b80ba 0x4d2041c7f500ba 0x464035833b05ee)) (q (w 0x21043fa805d106e 0x1a3400c405d8106 0x237421e88728033 0x20e1f48a2880d7) (w 0x184c12f85350a81 0x119400185b10c3a 0x1d60a480748233 0x4d609f814107bd))) (q (q (w 0x122a075c5d901d5 0x97435b413f896e 0x6d20a0c5ff0c36 0xd4c02e41498e32) (w 0x6d6149805c82bf 0x1fda0f5c4f310b1 0x289435f425f89e2 0xf8c3cb42658d26)) (q (w 0x16740e385dd1632 0x2184318859b0656 0x163c54b42938caa 0x9e427183c685fb) (w 0x19ea18fc27104f3 0x216c32886610526 0xcfe657885d1696 0xde46388a21045d)))))) (q (q (q (q (q (w 0x40c29e88650a02 0x15429a831b091e 0x2184195859d0ce6 0x12e442d84650ca2) (w 0xa4a1a9c59b067e 0x17fc0b742938ca2 0x144c35a84af088e 0xd4c42e829303f6)) (q (w 0xd34330867b0cfa 0xcfc31b86330c62 0xbac0fd416f90a2 0x21740a1899d12c2) (w 0x453685348527 0x216c0fd8a4308ca 0x30a443088150112 0x19ec2cd82930b3a))) (q (q (w 0xcfe29a80008527 0xd4e43080891029 0x19b42ce8c2903f6 0x19ec14983658b2a) (w 0x25cc4ac429390ba 0x1e4457981fb10b2 0x216a1b8c7cb00fe 0x2843cb8b4b152e)) (q (w 0x50c1b8832b038e 0x19ec1b2859b1632 0x21440b7885d069a 0x290c28941438cc2) (w 0xd4a0e3c85b03f6 0x19ec0a1859d1852 0xd3442e8293038e 0x21a0a1c66110a2)))) (q (q (q (w 0x17442ec886101d2 0xcac2d0854a81d3 0x40e2cd8103102a 0x29e4351886509b6) (w 0x166c25c885b01d2 0xd34330867b0cfa 0x50c657849d02de 0x4f410541c790a2)) (q (w 0x21941bc8c0f1656 0x198433d84650206 0x19ec2cd80e904be 0x1e744bc816f093a) (w 0x12e442d8caf069a 0x198442881c70cfa 0xd3422740e98286 0x7342cb82168207))) (q (q (w 0x25020a1c0d10b22 0x67c02e416f8b2e 0x1a240208412833f 0x153c1e9404184a6) (w 0xd343438040838f 0x23b430088f68083 0xfcc175854683f7 0x85e2cd8b6711d2)) (q (w 0x1802129c76b00b9 0x2b3212fc1bf0376 0x124c4df83f50b5e 0xbfa149c5991962) (w 0x541e742ff9212 0x2ada1a9c017001a 0x193423b84750882 0x1721b2ca9d19f6))))) (q (q (q (q (w 0x3b414d4197832e 0x11942bf429b81fe 0x13cc2c3879886e3 0x2e9459b823b09d6) (w 0xfcc474437782aa 0x1c46e43998b46 0x12f42e6439b8fda 0xd3c07388dd0cfa)) (q (w 0x39e15186610b36 0xe6c1d3c1531011 0x1b12073c0e700ba 0x23741d38ccf08ca) (w 0x217432981c915e6 0x166c12f889f01ce 0x1fc2d1821703f6 0x87a073c1bf0376))) (q (q (w 0x97c2568cc916aa 0x7ec0f2807f01ce 0x6ec0df85a3042e 0x12c571808481cf) (w 0x153c2fd878d0192 0x132c2a387ad0c06 0x166c47483990b2a 0x6ec07381c98b46)) (q (w 0x132400040e7837e 0x7ee232858106e2 0x39c10bc4b91499 0x77c21e86cd04bf) (w 0xe6e0df859b01ce 0x75c1d3ccaf0a95 0x6ec0ef839b04be 0x75e0df80e70b36)))) (q (q (q (w 0x150428784ef0029 0x2d1c26681c70246 0x12ec2328bff0ce2 0x77c12f8b3d149a) (w 0x16643e3866b01ce 0x166c4d686490c86 0x97e0eb81bb037e 0xd2c16489b11545)) (q (w 0x9021cdc8610546 0x26fc24a84930c7e 0x1bc2cd81bf0376 0x168c0eb825f11ee) (w 0x90632a839a837f 0x9040df843d0ac5 0x23dc0f281e300de 0x39c2d181d704be))) (q (q (w 0x78e27e879e837f 0x6fc45182ad167a 0x75c12f88f7087a 0x39e0ef85a301ce) (w 0x136c406835f052d 0x75e03c884c837f 0xcaa0f2c4a910c9 0x2494426804700f2)) (q (w 0x79433e865d0cc2 0x119419f40478d02 0x11a4028840c83cb 0x97e2f3805c8483) (w 0x6b60d6803f158d 0x1b0a0d4c1a900b9 0x1e740a542978b1e 0x198439b823312d6)))))))) (q (q (q (q (q (q (q (w 0xe6e1258456867f 0x22c19f831d175a 0x1a2c03683b319e6 0xede155836d0682) (w 0x2ae28980ab0595 0xb2e232858f0b01 0x332a1dcc6770779 0x15a424b43c78572)) (q (w 0xf763288311161a 0x1ff21efc02d10b5 0x18721fec003070a 0x172204c4650b62) (w 0x10460b0831117a2 0x284c034835f1899 0x24e402580510442 0x102c20184c90ea2))) (q (q (w 0x16c41b882550002 0x5841888bd108ca 0x16627880588443 0x55444e80030a75) (w 0x2f041e24207840e 0x16602c805c84ab 0x105643480131035 0x277a20dc3cd092d)) (q (w 0x1542c98203152e 0x110e2ca8b1907e6 0x21211ec23d00b9 0xc841c3826908d2) (w 0x3242ca83f30816 0x12f443984730bfa 0x71c2c784bb10ea 0x12ec43a85951632)))) (q (q (q (w 0x17d412c8492889f 0x744265854d0802 0x1e6c0e3844f1506 0x17f458c80c905fa) (w 0x21d423983f30b2a 0x96625e88730976 0x96217ec91310f1 0x22417e44019852)) (q (w 0x21cc1f48401102e 0x17212cc259097a 0x192c4bb420d841a 0x100615b895685fb) (w 0x1721b1c36300b9 0xd8402e435b86b6 0x66e0cd805c86c3 0x172147c28f00b9))) (q (q (w 0x6ac02e428d851a 0x69e0d3805c8357 0x1720cac19500b9 0x17a402e419d833a) (w 0x11562f0805c889f 0x172123c24700b9 0x88c0db423f847e 0x6c611181b0836f)) (q (w 0x172032c06500b9 0x91402e42438486 0x876111821c848b 0x6ca034c22300d1) (w 0xa2c02e41b38446 0x846108805c8517 0x172030c06100b9 0xa0402e4215842a))))) (q (q (q (q (w 0xa0e141805c8503 0x17214ac29500b9 0x8dc02e4235846a 0x16e02d805c846f) (w 0x172235c9ed00b9 0x107c02e44719652 0x11de38c805c883f 0x172084c10900b9)) (q (w 0x290402e44818ed2 0x4ee09d805c891f 0x17224dc2231669 0x88c07b44b7992a) (w 0x13164a8805c81ef 0x172265caed00b9 0x1bf402e423b8476 0x1186111846089b3))) (q (q (w 0x172271c2231229 0x70402e44fd91f6 0x141644d805c8383 0x1720b5c16b00b9) (w 0x282402e436786ce 0xb3e11182ce8a1b 0x172114c22900b9 0xa4402e4523946a)) (q (w 0x14a65d9805c8523 0x172295c8f100b9 0x1f9402e452d8fda 0x1e003805c8a67) (w 0x172176c2ed00b9 0x88c13d45038a06 0xdee1bd805c84f7 0x17204ac09500b9)))) (q (q (q (w 0x2b3c02e427f84fe 0x10b6216805c8a73 0x1721c4c38900b9 0x13e402e45439706) (w 0x1516661805c89f3 0x31e22a7c62700b9 0x88c03845518446 0x88e1b4805c80e3)) (q (w 0x1720f9c1f300b9 0xddc02e41498292 0xda60ca8abc80bb 0x976131825d0479) (w 0x143416c81a708f5 0x10b429c847a84c7 0x11ea1bbc6451c3e 0xef20d3c1a7032a))) (q (q (w 0x150c3c6442d836a 0x30e22afc50d12ce 0x24a22b2cb7f163e 0x2dfa2b3c5750b36) (w 0x166c2d189bd00aa 0x19842b3878d0cf2 0xf3c1e98adf0f36 0x12f420c84250846)) (q (w 0xf441e684970f76 0x125c65b87ba8acf 0x1e3458f83d1079a 0x2b843cd45698352) (w 0x15a432f86610f2a 0x159e1e783d10ace 0x1b1a2a4c5b30a91 0x19f42ed84dd0a4a)))))) (q (q (q (q (q (w 0x27bc3438c290b7a 0x25e45c387a30d3a 0x1a2c4a9871d1232 0xd16152834507d2) (w 0x1f243e8800f0f79 0x102c289807c89bb 0x792292c051088e 0x21d22b4c0850a2e)) (q (w 0x2cb40b345718026 0xa744ec4573877e 0x1020b3c57302ce 0xd440b34041889a) (w 0x27640b1843e82cf 0xd461a689c082c7 0x93c21fc025105d 0xd3c0a98006849f))) (q (q (w 0x15ce31c8a44889b 0x2b722bcc07d0141 0x124072457b860e 0x80c58c89de8aff) (w 0x17f22c0c59300aa 0x130c048458788e6 0x29e434286a9045e 0x27e0cd809e8123)) (q (w 0x70a0cdc47506ed 0x27cc1ee407b80f6 0x53a0e1c3e10ca2 0x266440a416382c6) (w 0x47a1bbc3ad062a 0x9d402042cb8596 0xf1a020c35104e2 0xd843cf43518ca6)))) (q (q (q (w 0xf760aa879e878f 0x27822c5c5630929 0xc342cbc79f02aa 0x94417887d0b3f) (w 0x21f404180128b4b 0x93c4328025105e 0x22422140258b4a 0x12f425d88e511da)) (q (w 0x21941f488f70cfa 0x110c4724089849e 0x32bc5a5818911da 0x2241278865004a) (w 0x328416280728313 0xd6c1768789081e 0xedc14788930a06 0x2b64357859b0b3a))) (q (q (w 0x23043f780550a8a 0x94044879f03be 0x1e4c45340258312 0x1e7c32b88e5004a) (w 0x1602012c24f10ca 0x4dc06e40738b2a 0x15042648751148e 0x1542db84650002)) (q (w 0x9601283dd004a 0x19441f089f31649 0x6261f285dc8113 0x972012c025087d) (w 0x14a424980750056 0x16424a847b00c2 0x166278823b06b6 0xb9a03ac049079d))))) (q (q (q (q (w 0x16342d6424f89f6 0x1f2c2ca83f300e6 0xa4a12ec0550b6e 0x9440a84db0cd6) (w 0x24cc11784e5145e 0x1cf439f8979121e 0x127c05e8b3d0206 0x1ef430188270972)) (q (w 0x2ec2ce85530b36 0x136c1c2879e817b 0x11943384103945e 0x17cc2dc84168527) (w 0x185c29e878b0882 0x4742f78501080a 0x9434286a9045e 0x166c2ce84650526))) (q (q (w 0x1e7449589790cf6 0x4f4045826d0206 0x1ef413883b3181a 0x40e1a686610aa6) (w 0xb8417181bb0179 0x1a7433d867d0c52 0x1cf439f892b1266 0x40c1a685d90cc2)) (q (w 0x2d8c40c40bd902e 0xdac1bc836d004a 0x2f62ce8817017a 0x124c21584e916fd) (w 0xaa41ea801d07b2 0x62c2b682cd054e 0x7623f87bd0872 0x6cc55e804b0819)))) (q (q (q (w 0x25c56f899f0186 0x164432a82b5060e 0x109406080848207 0x103438881d50096) (w 0x20642d587c70482 0x15b41a1801d07aa 0x25e44b18103102a 0x1bc342879d0f52)) (q (w 0x166c2a98c710cb6 0x167405e859108ca 0x11042a0401d869a 0x4f41b5820f082e) (w 0x1d0c1a683b5181a 0x206413680eb0f52 0x944f188870526 0x119405e8591003a))) (q (q (w 0xb5a00ec5530b3a 0x19e205ec653155e 0x3ae534848b0c4a 0x2de15982b1016d) (w 0x93a08eca13086d 0x90615a85c10cea 0x112a127cbc11035 0x9c625e851302aa)) (q (w 0x9c45268a05102d 0x9456b88270f3e 0xcec23f824f005e 0x25f40838c06849f) (w 0xb8c05d8495092e 0x1984155836d0f56 0x1954067866d102e 0xd7c40d8b651c46))))))) (q (q (q (q (q (q (w 0x93c41284730f3e 0x1a7c2938936819f 0x12a424a84db09e2 0x196c1b98cd10d56) (w 0xcec23980cf004a 0x1a2c12788250caa 0x1e7c1af881b16ca 0x19ea138c589019f)) (q (w 0x13c467d882b003a 0x209c32f82710976 0x388c1af881b019e 0x33e12788250f3e) (w 0x1d1a127cb33104d 0x2b12138c2b500f6 0x18e45ff42a78bf2 0x1bc3bc42a98c9a))) (q (q (w 0x54c33182a916de 0xa9c2e7842702aa 0x2b1410c86470c96 0xace52188e08563) (w 0xac40128a250c09 0xac656281510c82 0x206a173c34b1145 0x164c1fa434388c6)) (q (w 0x72e320864b0396 0x1c1c1afcb990049 0x190432583f50b36 0x2ffc03743858c8e) (w 0x18e410783d9804a 0x2e5a107c64d0c82 0x83c1a1440587d2 0x2dbc0e5838504ce)))) (q (q (q (w 0x86415385cf0562 0x54c323864b084e 0x5445628155028a 0x193431c83d8841f) (w 0xd6c10681488433 0x6c4025874a854f 0xadc0068063054e 0xac65628145041e)) (q (w 0xac467f804b1269 0x54c15b8317058a 0x3612158c219057a 0xa9c00681b10876) (w 0x99415881050992 0x2b1415b86410bfe 0x8640a28151041e 0x3a6074884c820b))) (q (q (w 0x21cc41283790691 0x86671289528363 0x86440b8b4b1049 0x13f210cc4e301d2) (w 0x32132c35b00c2 0x86411684f509da 0xaf4150810504ca 0x5140a9813d056e)) (q (w 0x5541a1820f02aa 0x18c1f5410582a6 0x18e40548104841f 0x17ec0e542198c96) (w 0x2d2c5ff88e08397 0x8640e589c710f2 0x55415e864d0c72 0x8f2082c105158a))))) (q (q (q (q (w 0x5240e5c27f033a 0x133c19682b715d2 0x18408281150216 0xc9c645421986b6) (w 0x9965128323045b 0x2ffc13fc3fd1139 0x1252153c64d0c72 0x2ffc44e42b189e2)) (q (w 0x18e442882a70cae 0x15fa153c2b70c9a 0x1be414b4323862a 0x2094614858f070e) (w 0x4dc06984a70552 0xc9e320864b01ba 0x42c5748ab106b9 0x190419380450042))) (q (q (w 0xc8c1aa82c30c8e 0xaf41628105054e 0x132403184f6808b 0xd72031c10f0216) (w 0x11423f8063007a 0xf608282a706aa 0x4dc574802101b9 0x276414d810a808b)) (q (w 0x41406e8d8f0042 0x15c0ae406386aa 0x58c1e080d913b2 0x276202bc3551426) (w 0x18a0aec355045a 0xd54298804500ae 0x11608282a7007a 0x11408780ed0471)))) (q (q (q (w 0xa9c1aa803d02ba 0xa438d403d820a 0x83c2a48575001a 0x6c40d285b30092) (w 0x125a022c06f005e 0xac41ae810b0052 0x941d68461008a 0xa4264810c808b)) (q (w 0x83c2a48575001a 0x6c40d285b30092 0xc94154806f005e 0xa843258025008a) (w 0x1184082864d0c72 0xf41d6821901d2 0xc5a022c2bd056e 0xa407285750b66))) (q (q (w 0x15ba010c021004e 0xf9431c864b096a 0x434014c4c916de 0xa408a4057864a) (w 0x144c43a402980ae 0x21cc6ec86570972 0x192c010802880af 0x11402b81050c72)) (q (w 0xadc01e83ad01d2 0x209a010c2bd0432 0xa625c80dd00aa 0x191c47089c5168d) (w 0x19f4614802880c7 0x144c28b8b4701a6 0x8403183e90cae 0x994162864700ae)))))) (q (q (q (q (q (w 0x8640748105008a 0xaf415b803d075a 0x8631c864d17fe 0x1904014c2650d71) (w 0x2a40d8403d8c8e 0xeb4230806f005e 0x1140148024808b 0xa8432580e90552)) (q (w 0xaf432386410c72 0x8410c8105056e 0x99469a4029875a 0x81a022c6470c82) (w 0x15e428889d199e 0xf04144802103c9 0x9402b835502ba 0xadc0108029008a))) (q (q (w 0x13dc23e4063820a 0xd540ae83c100c6 0x94213841d00ae 0x4140108029008a) (w 0x87428e4045856e 0x11410c82390512 0x4141aa815d0782 0x101452140458586)) (q (w 0x11602282bd056e 0x60c5a184db08f9 0x11442d8825069e 0x57435c83c1004a) (w 0x1904150831706aa 0x41415b82bd0c8e 0xefc18a80210432 0x9402b835502ba)))) (q (q (q (w 0x8408282b7007a 0x13ac0f540218052 0x8615480208053 0x193431c84970f75) (w 0xb0c01082c5079a 0xb1415b87970cae 0x259201ec2c30042 0xf3c25c87950a26)) (q (w 0xadc6ec8796808b 0x193415887bb008a 0xb14010803d0c72 0xeb417b40458586) (w 0x1e5c32682b10f76 0x8431c803d056e 0x1e6202bc2c50586 0x1140128057090e))) (q (q (w 0x1e5c01e82b10f76 0xadc16182c50042 0x1e52010c6390c9a 0x108c2f8866d1356) (w 0x1a4c1f48419084a 0xd2c23f802f004a 0x12e41378794807b 0x3764022c3d1079e)) (q (w 0xd2c23f802f004a 0xf6010803d0c62 0x15e1e686990f75 0x1e0c027831305d1) (w 0x1e3420c8b9100d2 0x6bc01280450ca6 0xcc2031c0570c62 0x18c2388a250902))))) (q (q (q (q (w 0x8431981af004a 0x55408780ed022a 0x15c01e879706b2 0x941cf80f280c7) (w 0x11c411a806f010a 0x34e1ac80210352 0x34c034808f030d 0x45407680630802)) (q (w 0xf341e78155021e 0x1e5c1ac847f0832 0x1b2a031c057007a 0x19ec012859b0b42) (w 0x23e23f834d005e 0x23c0d485590f19 0x1e6c18986610f06 0xf4c51b8a230802))) (q (q (w 0xf43cb8359079e 0x2e442b2408f80ae 0xd6420c84250846 0x9402286530f1a) (w 0x18c401e8797035e 0x250a069c057011e 0x279402789311456 0xb440728a4d02fa)) (q (w 0x1e0c3d183130eee 0x34c5c885d9145e 0x194c012878d008a 0x136c0478631035e) (w 0xd640aa802100c6 0xf602b803d0f2e 0x1161aa831102c5 0x15c02282f70f2d)))) (q (q (q (w 0x227201ec03d0f32 0x2494022c89f1356 0x18e48780b280af 0x186c29285ff0ad1) (w 0x2092047c4650526 0xc444e407780ee 0x2dfc1e780a08167 0x34e00b800d002a)) (q (w 0x2a62079c2990671 0x1684415410582c2 0x1bc451415d8b3a 0xbec0ea812882c7) (w 0x13bc54a412985f2 0xd3c5ab41878ca2 0x54e0a9879e8363 0xbc1a0834d0841))) (q (q (w 0x1f4c48689e9000a 0x21e42ca83f300fe 0xeb42cd81df10ea 0x7ae01285a30b42) (w 0x18dc23c8b6f1319 0x74c58c87eb07a2 0x1684103c59107e6 0x1e3402f8d18841f)) (q (w 0x74c2738757050a 0x168c1d6820f02c6 0x83e01285a10b22 0x2bcc23a8aa11a5d) (w 0x1e7a10cc3e10c6e 0x12a447f822d89da 0x2a842f28d2f0a22 0xf8453082190ca2))))))))) (q (q (q (q (q (q (q (q (w 0x23a403f84ad043e 0x168c2d0859b041e 0x1744672420f804a 0x86603f8a610a5a) (w 0x23a410c84ad043d 0x8662d185a10b36 0x1432d8a430c45 0x87e2d083ad03be)) (q (w 0x87c1f9890d0c0d 0x8642ca859b03be 0x168403f820f03d6 0x1ec4117421f804a) (w 0x2ec28082df12d6 0x58c23985fd097e 0x39c1bc8219043e 0x16841d6820f03d6))) (q (q (w 0x58a0f5c0250b46 0x83e21e83ad0b16 0x346429a81d108f5 0x17bc1fa85630a7a) (w 0x1ec411786a90a02 0x1924342865b12d6 0x1edc0488ae683a3 0xa8c0f083490f52)) (q (w 0x22e432d83ad05ce 0x83c31f81d08123 0x10f423283ad02c6 0x74468282de83a3) (w 0x66c24a41d18cb6 0xadc3a18d8b0ac6 0x25b4117888f0f6e 0x24419581af03a2)))) (q (q (q (w 0x21e465d80e7087a 0xeb42cd81df02c6 0x7ac01285a30b42 0x66e0ef854a8123) (w 0x66c0e8c9ab0009 0x196c2d083ad0b36 0xd34299419b887a 0x16841d68005005e)) (q (w 0x7ac0cd809083c3 0xd2c426419b804a 0xeb400281e1005e 0x2d446c98510800b) (w 0x19440438af30bbe 0x24403f819b000a 0x160f580250b42 0xe9a043c2bd1c21))) (q (q (w 0x16840f5859b03be 0x7ac32d83ad03a2 0xc1c3814091804a 0xeb401281630caa) (w 0x1d3c3c081028337 0x125a081c65b03be 0x30c0818369034e 0x66c447809715be)) (q (w 0x19543428d9308ca 0xeb401281630b22 0x43c11b810c8207 0x16ac29081330b9e) (w 0x8c404241339ae2 0x2964099812d08ee 0x2c3c29e85d1145a 0x13c426c815515b2))))) (q (q (q (q (w 0x1f9c2b5879f0892 0x11941d6802502c6 0x11ac25b878c825b 0x13c402c823b1a32) (w 0xeb401281630f3e 0x1304499845a80b3 0x16ac3538acd0f5e 0x124c01e87110bde)) (q (w 0x3464342847f0bc6 0x14f4280879f09e2 0x1e7c2788155007b 0x1194096888f00b2) (w 0xeb40b1849d0cb6 0x21841a580251172 0x2440128d930206 0x16842d181eb000a))) (q (q (w 0x17c51640058b36 0x9423980f90d7a 0x2ec36d8b1480b3 0x6ec4be87b710f2) (w 0x23840e48059120a 0x12742ca83f31486 0x1a1432d85a10b36 0x1e3202fc0250b46)) (q (w 0x28a447440918186 0x942d1865b00be 0x1645218b3c80bf 0x16842cd8d9311d2) (w 0x1a142d181df0cb6 0xfc40754059804a 0x11a4028846f0cca 0xad4120874711d2)))) (q (q (q (w 0x12f42708a4d10f2 0x223a075c3110cb6 0x21e4073880504fa 0x3ac470865504e2) (w 0x1ed43d886db0ec2 0x168401280590f6e 0x77c02f832b0622 0x16600285a31146)) (q (w 0x2cf42c182ad11d1 0x77c451805903c6 0x168c2d08005004a 0x7ec1a9822080b3) (w 0x4403f865315e6 0x166c0ef84d108ca 0x9202fc0590b42 0x333c1ef40eb999e))) (q (q (w 0x1f4c46e40f9858e 0x17a081c2dd087a 0x19da02fc02501f2 0xd840da8ceb09b2) (w 0xe2c14e874681f3 0x3e41a28889057a 0x77c08188730f3e 0x74c6c988dc81f3)) (q (w 0x824021879e8207 0x5dc1c088890222 0xfcc30087e1121a 0x21cc21e88dd0b2a) (w 0x216c07c800b0206 0x94342807f03be 0x1642d0859b01d6 0xc165404380be)))))) (q (q (q (q (q (w 0x16402186c9000a 0xdc2075c59b0b42 0x1194008879f0052 0x166c02f804301d6) (w 0x112014c0590b42 0x290c0ef84d10cb6 0x142cd8029113a 0x164012865b0b42)) (q (w 0x2bd41a185108053 0x1fc1f08af31542 0x48413d40438ca2 0x1fc579852d0c0e) (w 0x70c32883e11542 0x168402c80290086 0x160ef859b000a 0x151a014c44d0f3d))) (q (q (w 0x59a021c5fb04ce 0x50404240458622 0x185a02cc5990f7e 0x4543cf405f88d2) (w 0x1254184826281d7 0x193413140f98caa 0xdc208ac6550207 0x238403781218006)) (q (w 0x141af412d82c6 0x1d043d180408267 0x30a424889b88083 0x19b423986550c9e) (w 0x32bc5a588e911c2 0x50615b81330d26 0x48c04c8b5305bd 0x1a4c5b1805906d6)))) (q (q (q (w 0x12842328293111e 0x19ec614859b01ce 0x19843f388b912d6 0x30a45b140598266) (w 0x33d41d8888f06d6 0x4cc13a80590e82 0x5044474059869a 0x2d5c61488610942)) (q (w 0x164020891912d6 0x1063f388b9069a 0x48202cc58711d1 0x2661f48a43075a) (w 0x228c029815d1419 0x77c3f388b90132 0xa4c14a8a248133 0x19ec34985a1168e))) (q (q (w 0x58c0208657004a 0x223c23f83e91146 0x121409941238132 0x264091888f1852) (w 0x23a42e088788133 0x197c3308861004a 0x1e7a091c3e90cb6 0x1c6012831900e2)) (q (w 0x1540d08d770f19 0x38449585188267 0x4cc4308abb0e3a 0x9dc50e81bb02fa) (w 0xc5414c82db0b6e 0x38602a800f10f2 0x4120a0c299185d 0x5043cf41058532))))) (q (q (q (q (w 0x55628980248283 0xfa4342878707d9 0x5de5f8869c82cf 0xd4c1f38649030d) (w 0x11942d88dab1542 0x61e328851107c2 0x46c126816503b1 0x200404580a70036)) (q (w 0xecc4908c25103e 0x1d0c4b186db1546 0x130c283401b86f2 0x1aa411784310b76) (w 0x1ea43db88230d3e 0x196c1bc867d0036 0x15e40a140a78d0a 0xc3432d87b7195e))) (q (q (w 0x25ba08dc013093a 0x4f463b87bb0186 0x3541d883b304da 0x21cc08d8743061a) (w 0x22b42cd83df014e 0x1a9400288250fb6 0x364c050411b8d0a 0x46c1b5816f00fa)) (q (w 0x21cc009830d093a 0xf7c45687db014e 0x2e643528005104a 0xd2c115885a8237) (w 0x169a08dc06f0236 0x704149885b04ba 0x46c01283ad051e 0xa3410241438cc2)))) (q (q (q (w 0x21cc18681cd01c6 0x9402a85930286 0x70442d40e38236 0x2384071859d15fa) (w 0xb345ea82c881c7 0x2cf457e83de8287 0x12ec2bc40e381c6 0x940098227093a)) (q (w 0x2be447041658236 0xc146ec885a82df 0x27340e6864b0706 0x46c012865f02de) (w 0xc6a0b2c01302ca 0xf5412e80551b4a 0xd341d6818b03d2 0x21cc07188e10bb2))) (q (q (w 0xbf414b416582ca 0x5941ef416f9632 0xeac1ef416586ae 0x23840b28b3d069a) (w 0x1a4c05940e381c6 0x59608d8025075a 0x34820cdc2eb0049 0x38c08d8025093a)) (q (w 0x45c05780dc834f 0x14d44448055058a 0x22b43ed8da500a6 0x34443984ff034e) (w 0x16642d789870f76 0x2a401f811b004a 0xfc00480e300fe 0x143a004c0e3058e))))))) (q (q (q (q (q (q (w 0x243ea84cd1b4a 0x69c03f8af302ca 0x2cc08d802501c6 0x1e7a004c3df075a) (w 0x16644f1405386b2 0x2d1c1b583488153 0x9405488730546 0x194c42d81650236)) (q (w 0x1332054c0e30012 0x36945a38465053e 0x46c012803f02ca 0x2be07180a9104a) (w 0x177458c820302fd 0x16640548825015e 0x2cc071811b004a 0x12ec27c40a9875a))) (q (q (w 0x46c0128d2105d6 0xfa433e80a901c6 0x38c004865310b6 0x1e7a054cc290013) (w 0x2a441240af86b6 0x23c055807c81a3 0x38c2d980a108ca 0x9401886930012)) (q (w 0x132018c0d10236 0xc34009849d00fa 0x2408d80251abe 0x64c241404d81c6) (w 0x13c186866f038a 0xbbc3dd404f9abe 0x38c6af804d009e 0x136186811b004a)))) (q (q (q (w 0x13415a808310b5 0x13606880310026 0x291c1d0851b0d71 0x1f52027c66d0d26) (w 0x370a01dcd790076 0xbd40548825034a 0xc46d2879f01c6 0xec38f8882811f)) (q (w 0x20041c7836b0176 0x306418f403b8cda 0x1cac49589330e7a 0x131c02487ba8157) (w 0x16cc01d81bb0402 0x1c7c10d80168077 0x7fc02480d90f76 0x21cc01d85550402))) (q (q (w 0x13c33685b30d26 0x20942d981108077 0x2ac01d80e30152 0x1f6c6d2802105ea) (w 0x2408d8025115a 0x20941d68d430062 0x23c02688730152 0x26071885b0f3e)) (q (w 0xd6c1bd85050f75 0x2412f828f0476 0x940548825011e 0xb43cf80e30236) (w 0x1ea41128cde8013 0xcfc67a814b063a 0x86345836d0556 0x261d680090165))))) (q (q (q (q (w 0x2ae4170824d0269 0xc65218008805b 0x12f401883e9008d 0x2b5c42e40318012) (w 0x11e32d8b808077 0xcc01a838f0f91 0x194420e83e68067 0xad404e8988806b)) (q (w 0x143c01240498606 0x13e10a832e809b 0x1e7a044cbb90111 0x2444e408f86c6) (w 0xbe0178008813b 0xe22054c6531625 0x165458c40b39746 0x36615f817881a3))) (q (q (w 0x3092071c59104ad 0xa3c11441118696 0x46e0af8290822f 0x143209ac59305c9) (w 0xfc008414b8caa 0x57e0fe80048023 0x6b206ac5b301a9 0xb0c29c416580fe)) (q (w 0x5fe2d0839882f3 0x120c9c3130afd 0x164c24c4005901e 0x69e1828286834b) (w 0x1aa20d6c34f0755 0xfc23641c38d0a 0x7462d981dc8393 0x90200ec5a30039)))) (q (q (q (w 0x164409441d3860e 0x7661a7857c8253 0x5ba0eec2070c45 0xd2c0f4416f8b2a) (w 0x7a6328836483c3 0x340a0dfc4e1037d 0xd3c031405d80ba 0x7ae349802480c7)) (q (w 0x920fec66f0049 0x1a3c01241ff8cda 0x81634880248407 0x92104c5990049) (w 0x1acc012420f873a 0x86e35880248433 0x9210fc5f70049 0xe4c01242218bfe))) (q (q (w 0x89e1c68024844b 0x92114c3a50049 0xe54012422b8746 0x8d61cb80248463) (w 0x9211bc3a10049 0x145c0124239873e 0x90635d80248477 0x92126c6b70049)) (q (w 0x1ad401242578d72 0x98e3528520804b 0xea2132c6a50a3d 0x3bc3cf426d8d4a) (w 0x3f607e879e81df 0x1e7a076c0ed0f3d 0x3fc3cf41018202 0x3c6078879e81ff)))))) (q (q (q (q (q (w 0x1e7a137c4f50f3d 0x5443cf406580ca 0x55e0ab879e82a3 0x1e7a030c0610f3d) (w 0x16c3cf4107820e 0x51e0a3879e80b7 0x1e7a0a2c1450f3d 0x43c3cf427189e6)) (q (w 0x44e089879e821f 0x1e7a086c10d0f3d 0x884126410b8216 0x9f622a854e84ef) (w 0x212142ca4714f9 0x18c431c8a1b0456 0x5ee321817a850f 0x392148c05b0145))) (q (q (w 0x11bc09f404b8096 0xa4e078810e827f 0x9920b5c0ef02d5 0x9962588137826e) (w 0x8440bc80f1066d 0x158c24940f1815e 0xa5611689be82f3 0xf7414dc563023d)) (q (w 0x118c13f8463053f 0xa862c784d684ff 0x3c2153c19b1611 0x2a1a0bdc21102f6) (w 0x54c1e242a98b1e 0x4dc25f42b1862a 0xfbc20541378b0e 0x3d438742bd8806)))) (q (q (q (w 0xaa404240f5802a 0x93411a8a130462 0x80c1a9832085b7 0xb7e1048643040a) (w 0xa24509813903c9 0x53c0b082e1878a 0xb840a742e58622 0x35c20a7c1611782)) (q (w 0x9ca170c2050406 0x9412685310272 0x2652139c5930412 0x212173c5b708ca) (w 0x952118c2350462 0xf4420d425582c2 0x19540068017002a 0x2f0417242e989d2))) (q (q (w 0x541e9854c85cb 0xbae0068353002e 0x1cfc1728d8b113d 0x23a45af89fb10ba) (w 0x9340aa836b0936 0x174426d8209004a 0x110420b85c30b8e 0x5540ff802485df)) (q (w 0x5540ff84aa804b 0xf3420142f586a6 0x2dbc1a98017002a 0x11042ef85b105ef) (w 0xd4c35042f988ca 0x5c00a800d079a 0x542cd88ce802b 0x1dc47040158882))))) (q (q (q (q (w 0x166c17c8563142e 0x27203bc58f0b6e 0x228a17dc563142e 0xaf2020c8790082) (w 0x1194220807d0ac6 0x206c00e867a857b 0x197c15e82731056 0xd3437f8d8a84e7)) (q (w 0xdac33d85a31146 0x174426d8209049a 0xbea15ec4550b8e 0x197c13982bd0b42) (w 0x902139c4550b8e 0xa7450982310476 0x5403b861b04e6 0x217200ac2f908ca))) (q (q (w 0x168c0ec807785ca 0x23a426d82e7104e 0x54697845505f2 0x8ec0f241d98882) (w 0x358417740818102 0x2041428827003a 0xd3435187a30eee 0x23a422a81d9113e)) (q (w 0x136c17c80151a5e 0x135423284410ba2 0x81410182f4802b 0x110400a80250c8a) (w 0x182c2328750802b 0x5626a80150c1a 0x1f2a012c5df05ed 0x58c57a889f0b3a)))) (q (q (q (w 0x166c232802500de 0x1da0ecc09d0972 0x2cf428a84b90006 0x940ba80011426) (w 0xeb40b084650ea2 0x12a426a844103b2 0x9600a8b990b36 0x9203bc27f1035)) (q (w 0x55400040258ac6 0x1324131821883b3 0x86601280010c32 0x9ce15c819105b1) (w 0x206213fc1070929 0x241441342bd8c76 0xb9e4e3863b195e 0x2534539808b0735))) (q (q (w 0x1b3c67b83b1175a 0xdcc1a5874312c6 0x1112177c2a50d1a 0x62403942f58caa) (w 0x626106833080e7 0x1e5a17bc19b0499 0x44a17cc2c50586 0x1154196800d045a)) (q (w 0xa3c123823d115e 0x1843268639033a 0x44e5068878801b 0x66c11882df05ed) (w 0x7f4126419d8412 0x38c4334247843e 0xbbc44088190036 0x33406e42fb8696)))))))) (q (q (q (q (q (q (w 0x14f41fd842504c6 0x109c2b181791a32 0x1f2c657853508ca 0x1f1c41581d502fe) (w 0x164407187010da6 0x1f9c45c80a710f2 0x1bc23f834b0b56 0x3361f4867b0b36)) (q (w 0x1edc02385630415 0xbb429a82fb057a 0x38c3e3801d03aa 0x11e2cd83e90b22) (w 0x15b422a828f0c2d 0x119402a831b07aa 0xedc17688188417 0x82c40e8817003a))) (q (q (w 0x166c2d58465008e 0x32bc10587bd008f 0x19ec2cd806f0b56 0x98e1f480cd0c76) (w 0xa8c21c84550a55 0x209c02380e304b2 0x98c2d587cb0fbe 0x19ec33e80cd0c76)) (q (w 0x82a023c3e900de 0x38c44f8869087a 0x166c2d1881b0f96 0x11c45185ab1732) (w 0x33602d8084808f 0x38e05780ed0665 0x21e40cd8c110d85 0x30a4474859b02fe)))) (q (q (q (w 0x12a46578681149a 0x1a6a105cc1d1056 0x45407c84971852 0x12ec47088e90caa) (w 0x3074415808f097a 0x8e40c4420b8416 0x8dc071418983d6 0x23c16840e383d6)) (q (w 0x11940cd8dca84c7 0x290c228859b0762 0xedc089836d00da 0x198445c87e70682) (w 0x54445d406d90f2 0x38c23b808500b6 0x223c15b8e1f0312 0xeb40b1800900da))) (q (q (w 0x1e340618096857b 0x7f4131819505f7 0xaf4183854302c6 0x28da131c08f075a) (w 0x162a15ec655011e 0x23c08a86550416 0x1ea4587411584c6 0x44c22881690652)) (q (w 0x21e445c87e70d16 0x64c08383088227 0x1e3418981a105a2 0x64a0b4c2b90576) (w 0xad443c8b4b07ba 0x2415c82bb0f1a 0x104415416982d2 0x4541d682b502d2))))) (q (q (q (q (w 0x2a0c115817082d3 0x5c602580e50366 0x544042822b0251 0x25c02580908253) (w 0x7545414091860e 0x64e18381ed0af6 0x66c38881290121 0x4ac183816902ba)) (q (w 0x20ac08a83ad0082 0x3464083804a8123 0x233c47441a1969a 0xc1c0b480911b3a) (w 0xeb441581150082 0x5cc0af8b988123 0x68456f81b302da 0xc1c0b4802f035e))) (q (q (w 0xeb44158041069a 0x7f4048416d822a 0x4541d6804102da 0x2ec25940919056) (w 0x21e415580ab05c6 0x22e43f3837304d6 0x223c19d8659022a 0x24418982d500a6)) (q (w 0x18c431f858b02d2 0x4540ff8d90822b 0x456318863f0b16 0x7fc43c821711d1) (w 0x454004816303fa 0x2d2c2cb4115875a 0x5b600480910626 0xb5c654819105f5)))) (q (q (q (w 0x5444f041738626 0x5cc04b80c7050e 0x58c08a816d10f2 0xeb40b480910626) (w 0x32bc09988e8812f 0x2a2416b858b0322 0x24418980970caa 0xa04093409182d2)) (q (w 0xee204bc3bd077e 0x2540a38157091e 0x8940fe8048812b 0x160bf80048093) (w 0x1e3208ac5a10595 0x194075412780c2 0x1a546b8413384de 0x30a40cd41698d2e))) (q (q (w 0x5ce012861882db 0x228c0228071111d 0x2e8c21640458122 0xc4403d8231008a) (w 0x472022c0911146 0xefa038c2410476 0xa2453d83111782 0xeea03dc0911146)) (q (w 0x228c03d831102a6 0x2444518bc10122 0x23a40708c1c80f7 0x228c0078879087a) (w 0x3ec24a40e18122 0x43c47081310caa 0x2f0403d84db037e 0x3ee04888a302a6)))))) (q (q (q (q (q (w 0x21e4228858f1339 0x140447485ef03a6 0x25e45958a390386 0xd1c07d8ae70f3a) (w 0x24445181230632 0x1ec1b580450d0a 0xaca022c0e11056 0x48c022888f05ea)) (q (w 0x2444518bc10622 0x114406888e8808b 0x64a07dc82b087a 0x3ec43c839113ea) (w 0x157c0ca86310f1a 0x54c16880450166 0x24445183111782 0x1502022c0e100f6))) (q (q (w 0x1140a7407b8432 0x11604888a30622 0x3c2048c15511d1 0x170c36140b38586) (w 0x16c07540e18b8a 0xf1c091c23101f7 0x11400388608263 0x6560da83c0829f)) (q (w 0x23820a7c14f1145 0x228c0b0814f0536 0xa342338b30829f 0x21e402d80991056) (w 0x8dc11c820f010a 0x24022886107ba 0x1b20d0c3ad02c6 0xeb40b1800905ba)))) (q (q (q (w 0x16c23b88ba80db 0x8a411581af810a 0x684447806d10f2 0x6861d6816307ba) (w 0xcbc03080ed0395 0x35c409d82150f1a 0x18605784d504e2 0x43c07580ef024d)) (q (w 0x26443c4127815e 0x1846b8882b083e 0x131409384d504e2 0x11443080af03d6) (w 0x24412b406187ba 0x9c433e82e10972 0x246022886107d2 0x95c110823b035d))) (q (q (w 0x21e40fe83dd049a 0x684030888f00da 0x53c00483ad02c6 0x8ec10d854e8133) (w 0xb84227845d0a7a 0x21e40fe80910132 0x684030888f00da 0xf741d6800902c6)) (q (w 0x3c40934009829e 0x1b608983b680c3 0xd2c45c87e705ba 0x2964030888f08fe) (w 0xf7400485630612 0x2460228861029e 0x16c04d8b7b0219 0xf74026822b010a))))) (q (q (q (w 0x2eb428440998272 0x1b3c0af83b30762 0x1edc12482670e86 0x2645c0826d0cf6) (w 0xdac09c809110f2 0xd2c1d683e90fce 0x14ec2808a2d0a82 0x184447868b054a)) (q (w 0x242b1830914b2 0x114430814f07ba 0x1341238d708133 0x92c0f38456809b) (w 0xb245d6831d0116 0x258c36783b30762 0x2e0433d87b70e86 0x24443c804d06e6))) (q (q (w 0x223c152868b0132 0x2964280843300c2 0x5e429d85410612 0xd2c1ee80090ac6) (w 0x21841f487e7029e 0x3ec4ec4009808a 0x8d4247404d878e 0x195c4304061877e)) (q (w 0x2384004808b808a 0x13140a981268123 0x3b40274099878e 0x8b4137848f1ae2) (w 0x54c04c83c1009f 0x26604888a3078e 0xf1c1e0804f024d 0x27c0911146))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,122059750637664),(1,121501739647029),(2,8412733168858547535913),(3,869282694717415468),(4,125351037239340),(6,64382236712522266295967788),(7,12953510057),(8,129207985897574),(9,12282306646),(10,130306959982688),(11,128657491853475),(12,1022612829947937540303772672055),(13,1072094459851175067233418649606),(14,6198578942259063431213),(15,1387146622408237061),(16,53175407670547263463777220122682695686),(18,15906611296),(20,106108576833589),(22,65138459632621177910949352234379780129),(23,116556755902524),(24,116560312934465),(25,170436516552711),(26,1044961022799683789),(27,12618536781614682906631),(28,32644797613770723289374765),(29,117659824463924),(30,20098022825809562331364650682477401500164100161581),(31,15638241382),(32,8412580088802280054825),(33,1044943978020331622),(34,15302303844),(35,8670996640920169660469),(36,869298094457921662),(37,12349341829),(38,8117436692176196337708),(39,564558088790377054914447147052),(41,12685107381),(43,963886881376206912),(44,8412674646802403459158),(45,9731940396),(46,58033309714318412401254444),(47,1071986469256954001),(48,58337607600937221424660524),(49,15384967399729533394950),(50,13758472236),(51,106115087376438),(52,918813498284212269),(53,963886880704438356),(54,310367760597248939756147560488682719117318),(55,125358553686081),(56,8781519478279782776928),(57,125908511170662),(58,896309245452107913),(59,105564391079989),(60,824257699197231156),(61,64685206055201620609974368),(62,14362927207),(63,15369789542),(64,10671341664),(65,6510272565),(66,11678236816),(67,74357940935341590908985527),(68,15369674921),(69,125351037247573),(70,64685353525544476593324072),(71,12685058092),(72,125358553464876),(74,869298094525046828),(75,7121298999747529146412),(76,75566276296998675223674924),(78,14228652116),(79,959367338091946028),(80,13288939616),(83,314462159855961481731526533126),(84,125906363785349),(85,770028023321895170439221977094),(86,15237542083521692524599),(87,12685107244),(89,137451504164908),(90,125906229469331),(91,19949452973657298688851972),(92,25389877335258875740340228),(94,8449437547608159698984),(95,31133234335241879987593257),(96,117110539018387),(102,95668115972140),(103,103915996905512),(104,14429610086),(105,1053962173263118376),(106,125906363687075),(108,1022421581367271587),(112,1067482319874089062),(113,842270997524496428),(115,57728051781671),(116,864791196093284397),(117,120958896832652),(118,12550660251),(119,12550627475),(121,129755325472864),(122,1053954474937409683),(123,986391685037711405),(124,990909028627816492),(125,990895282853126188),(126,10805797005),(127,14832378011),(128,14832328845),(129,9002970490701985783852),(130,106115489931360),(131,14832607393),(132,6493974536619681030188),(133,103364831690892),(135,120958896832666),(136,1387144423049437220),(138,990898027940806697),(139,125908041408556),(140,8707894579887839117365),(141,869297544769044524),(142,869299194036469856),(143,14765260896),(144,869247510345416757),(145,66498041382307950154989612),(146,129757741752422),(147,68916889127688496659333164),(148,55617340012333174694592614),(149,100617462022303),(150,8412670130558258118709),(151,130857454641328),(152,8117436692174384119852),(153,959379433189539884),(154,828758550046113894),(155,8043748807163761180769),(157,65893984296366659362512940),(159,12544222869869724082244),(160,12953551017),(161,762596454077246619397306499076),(162,1319071),(163,12953329823),(164,539798683283541258268901998636),(165,959370086870966316),(166,10805829728),(168,1319057),(169,1581217),(170,122609975935072),(171,12953329809),(172,117112082702469),(173,63477006094381798199058578649008005175),(174,125355600715879),(175,124255954870313),(176,12953329760),(177,1026937276158959716),(178,1099004215307575398),(179,38387121456465213112361010),(180,1130528864487301220),(181,8670816494189718691884),(182,16040050729),(183,1071974920962252902),(184,40878385715393044684765228200994258989),(185,1071978221309132896),(186,995415378376532137),(187,36876591416290226611912754),(188,14295793760),(189,6899884015571516547116),(191,1026930123494572073),(195,15369674848),(196,6936818042713389645868),(199,314464577707573686643198361606),(201,74355690229870176029007974),(202,869299194304921644),(203,125905155678252),(205,16040050790),(206,8560208090637752320102),(207,125905424130092),(210,959382732328476774),(211,9076622342514053021798),(212,125906229436460),(213,125905155432492),(214,57181383073837),(216,1387138925357015081),(217,8412471993069535789101),(218,12953460780),(219,8412526036265064235053),(220,3383639),(222,125909316288644),(224,12148088876),(225,1720444884563640382),(227,124804368728166),(228,1031442524449587296),(229,56825786176067840299278380),(230,100616656707686),(232,1031423831812644967),(234,100617059360870),(235,810740846021754932),(236,968388279832395872),(237,819752450236145767),(238,1031442523442954336),(240,32644723678178389527011364),(241,14295769184),(242,14899593312),(244,9224480052670942191829),(245,16845856894),(246,1107986675685179539),(247,8782540878925962670389389932396577),(249,8560118009301033852972),(250,9003002016998620577928),(251,106115221225568),(252,93697986771819781488566322),(253,1044955523026042976),(254,16577388670),(255,16577650814),(257,16846250110),(258,16846119038),(259,125908511285350),(260,16576921702),(262,102816082649132),(263,105015911309438),(264,102815814148140),(265,765117069908574623306829193269),(266,129205167022124),(267,5839167543),(270,1053937981793255469),(271,16040943742),(272,16040452222),(273,101166412496940),(274,106115691372670),(275,106115691405438),(277,105015642808446),(278,14832853205),(279,210015244501054),(280,106115691053182),(281,3383611),(282,106115691176062),(283,105015911112830),(284,105015911243902),(285,122606217838688),(286,6936768498718703976492),(287,8707709976289287110700),(288,130856783429758),(289,8707709976289286914092),(290,8707709972990349377580),(295,6752323574874998562856),(296,135802304004277),(297,1044961022799421484),(298,869295895300407392),(300,819708464468508725),(301,12953551031),(302,968379484343156789),(303,15906676780),(304,100067035119783),(306,609133904986599416346117660769),(311,14832804045),(312,14832738400),(313,1098981675319500963),(315,1126035159524958334),(316,517282368807274441810203325768245036032006),(317,70730204146705235390537773),(318,1071985917890379820),(319,1098995421161169057),(321,11879702572),(322,130855843733662),(325,106114751733804),(327,11879653420),(328,7674638256168252801068),(329,990912327162749088),(330,16376357077),(331,130857052069990),(333,14295498848),(335,1744992),(336,130857722232928),(339,891805646093008998),(340,130853696053350),(342,8523538517),(343,11437512780695071793171),(344,106115489988777),(350,117110270763052),(352,1099004216314462310),(359,105565599014957),(360,103366442524836),(365,9224480053217945698406),(367,9261337509270549151846),(370,12953493600),(371,7859137226498974195809),(372,8634071639125399085152),(373,74357719610440953254690918),(374,129205166456876),(375,1072094461142447151843197124614),(376,7932928714643535560862),(377,73751411801025943632707624),(378,959370087273791669),(379,1126035159524556902),(380,842272098378350644),(382,1022416632558010470),(383,50581494734884),(388,14765695155),(397,107763482034272),(400,9076870068534930620518),(404,269901759271963350668662988806),(405,1026919682362122292),(407,855787295844155546),(410,1603406818917769252),(414,12282306662),(417,105564391350336),(424,125906699329699),(425,128657491853511),(435,125907236102188),(439,71335183583371458252169318),(440,14765531232),(443,106115287646248),(446,73751374894019848358428712),(447,414379547786846249),(475,19949674366113581162102790),(483,12953559084),(486,108312768168068),(487,109412279795844),(494,1319008),(495,14227767348),(500,974901),(502,15200689129418710753330),(505,14430036070),(506,9076870068534930358374),(508,7822248250201546080340),(510,864743910718046261),(514,12215287927),(515,1769972933713297474),(516,129757741449312),(520,106115019571244),(521,435579043897361967101744708191226041860102),(522,864738411750539304),(527,8670825501939333521452),(532,6912647209),(535,16577634500),(538,106115086336052),(542,6510272567),(545,118211795558502),(546,1098981675722277045),(547,14899355744),(549,14899478624),(552,6912663593),(553,869298094726373536),(554,15906725932),(559,103915996053562),(560,105557210341421),(562,1712224),(563,14026940512),(571,11879563308),(582,1531274456680013844),(583,106114751643692),(585,14765695172),(593,1031427680909017221),(594,103368729025234195102474310),(596,1040472),(607,122060220833894),(610,9224227824150619906092),(613,1031427680909017132),(618,14832853088),(622,35187996295175),(623,1069650319314744444029474684988),(625,98960409075757),(628,121510733455456),(631,121510330736736),(641,70124191552760394246045740),(645,58493130969887786238063657035741003806),(652,1396198901304172582),(657,75564874330933330237825068),(661,1071986465028489260),(662,125908376404012),(665,125906228920364),(666,11678261344),(667,122060556337248),(669,122060555944032),(670,999920077515260000),(671,15973785805),(672,120960239009888),(679,1071986467646193708),(680,98960140623917),(684,6778445865),(688,13134568226422340124708),(689,14832803936),(691,73751153447510475356774444),(693,4685765761137155350569),(694,572012682577092653),(696,117659086274614),(697,1103486374928408730),(699,1062977070777794724),(706,8560280156481415594080),(707,118211795402854),(711,1908838),(712,16577388646),(713,15637749862),(714,16577650790),(715,12349415520),(719,12282306656),(757,828755251310133350),(766,118211594076262),(768,125908511146086),(771,125908376911974),(789,1042378157802076468892043608100),(791,101167351988371),(797,7919673385),(811,6510256181),(825,134701919838310),(827,106115691372688),(854,4501491978483175751712),(864,963872581348958266),(865,1071984269831364710),(904,130854165962854),(905,6980116565),(915,959370087072440467),(921,1099008066819752038),(929,3547457),(936,1044956624216260784),(941,101166412464273),(952,3514721),(955,3449189),(961,756693807639068712),(966,1026909785281298532),(967,12953395360),(971,810737003167514676),(972,864780198695960640),(976,74357719574409954863661158),(978,4501473983875741229097),(997,15772344422),(1001,8449577159745693040742),(1002,1053962173800874068),(1006,986391133604241540),(1013,118211594346598),(1039,1396149973036736534),(1041,1711437684637442101),(1053,120960574849203),(1055,8523653161),(1060,8560113501851840716902),(1066,16846069956),(1068,1053962173263806516),(1113,549494683903303721),(1141,6789226070776260657254),(1154,118211795673190),(1155,810740296265998376),(1158,609136625364764877852272533606),(1164,3449141),(1168,1387141674270367764),(1170,14362771575),(1173,3383607),(1183,125908377051238),(1196,125908847091925),(1201,3547445),(1203,1098981675520925843),(1212,3383679),(1214,1108003720128938134),(1216,3121505),(1219,9076870068531105128550),(1228,101716972797992),(1232,99517815881786),(1242,97318120980524),(1244,15235457220),(1245,127558718496932),(1247,134155184333013),(1250,463926290647785517),(1251,843877),(1252,125907370123400),(1257,6980116567),(1264,12349415584),(1266,6715430087282637553718),(1269,604179726792869281810321522748),(1275,1711437684167639085),(1276,103366307348534),(1278,114861087413600143408472100),(1280,117110606323893),(1282,14429905077),(1283,109412682227752),(1286,852023),(1289,12953460894),(1290,6913040472),(1294,8560118009301034098824),(1302,15235514581),(1303,1711423389912539181),(1307,134153036554421),(1313,7919640661),(1315,11879653534),(1318,720951),(1324,16846127317),(1325,1062977070777671843),(1332,3449173),(1335,117659959255191),(1345,11678236809),(1348,959382731456159913),(1355,127557644632197),(1360,1099007517265797316),(1362,828755251108757640),(1365,3137845),(1367,1031423831544315944),(1373,1387138925357015076),(1374,108312969625746),(1381,119859250946199),(1382,128657491927237),(1387,712789),(1389,100616656683110),(1391,134152700993700),(1392,118211594469559),(1402,1053962173263904832),(1406,852021),(1415,208914457567291),(1424,869298094323605668),(1436,6778429481),(1438,1026937274548166740),(1441,4685887358876850208804),(1445,6510256183),(1446,959370087072440498),(1447,14362787959),(1453,1026913077574344741),(1455,32644834507276463230066724),(1467,51512290811308670691255915532754763798),(1471,1053962173263708200),(1484,1040488),(1486,1531274456747122755),(1487,99517815881782),(1500,15369789653),(1503,14295793757),(1504,12953559221),(1526,102266661511229),(1527,11806353092076122857503),(1529,102266796204086),(1530,1031430430157873321),(1533,6863004039872313966650),(1535,134154714497157),(1539,109414628720790),(1548,208913719582780),(1555,7919689769),(1556,843817),(1573,101167351881864),(1575,1098984424568430739),(1579,9002875902464957423680),(1582,7822234731705210650708),(1588,7084364974254185283648),(1592,1711437684167680045),(1609,9076626847213796245663),(1617,454914143456477229),(1623,794711),(1626,7084364968756828586048),(1634,4685927894022409789472),(1639,8523620437),(1644,7084410011900531949695),(1645,6913007701),(1646,8523669605),(1720,1053967671761666148),(1725,12349341841),(1737,8523620439),(1738,55531847458857),(1740,15839568085),(1741,105564391399488),(1742,118209849516210),(1744,116559507677268),(1746,117661972045908),(1748,117659019255848),(1769,12148088992),(1773,56631627546665),(1776,208923115118652),(1784,6980042805),(1815,118210252169397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480834 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e3441d802b0479 0xcbc16280ff01fa 0x123c042820d0312 0x13140278157028e) (w 0x228c1e381eb044e 0x2b2c02c402b8122 0x2fc526810b0976 0x21e402d84db045a)) (q (w 0xdac11282310262 0x223c1e381411056 0x244451804510c2 0x228c1e381950012) (w 0xae45181530056 0x3f441d8abd0479 0x62419782c501fe 0x13e0f584c5041a))) (q (q (w 0x134614822d026d 0x10f447480911146 0x262026c02b0012 0x21e4415804d02d2) (w 0xf1c22983150266 0x136451811b0122 0x136c33d8a2d0009 0x21e40c7843d08a2)) (q (w 0xfa445c87e704b6 0x11443081411056 0x24445183c70012 0x54c026888f0056) (w 0xf8c3c640059146 0xae23980c5092e 0x72a026c20f083d 0xcbc3c680ed0202)))) (q (q (q (w 0x35c410a80af0276 0x8e4066824280b3 0xa3c02c8455046e 0x13410a83ad062e) (w 0x49c11681331ae2 0x2401881eb0166 0x1360578005008a 0x23a431a802b01bd)) (q (w 0x87c22a80830b9e 0x8b46b88215009a 0x2401881270266 0x2bc0228861000a) (w 0x13a015c1eb0166 0x51404282390506 0xc4057802b02a2 0xae00280450012))) (q (q (w 0x5741db801310f1 0x23a433d87cb1852 0x8b433e8d710976 0x21841f488b90fce) (w 0x1402280090062 0x21e2026c02b111e 0xd2c45c87e700da 0x132027c04510c2)) (q (w 0x114004803104de 0x301c249404d800a 0x23a423980cb15c2 0x11fc027804d195e) (w 0x11400280090062 0x2202cc02b111e 0xc246ce406d995e 0x30a40ea409191d2))))) (q (q (q (q (w 0xc34184882b0602 0x8ac0fe804d01ae 0x11fc015888f009e 0x51404280090062) (w 0x114002805902a2 0x164036809080b3 0xac447804f009a 0x14004803108fe)) (q (w 0xd2c053402b808a 0x20ac0bf867a809b 0x23a4009847315c2 0x333c0268879195e) (w 0x22e43f3802b005e 0x141a5800907d2 0x2382002c04510c2 0x55422540098116))) (q (q (w 0x241ee8ad711d2 0x14642c3400991c2 0x32bc61480e711d2 0x6c438e892b0cf6) (w 0xae022886107d2 0xa641e1875b0461 0x78c015882b062a 0x22027c00502a6)) (q (w 0x306413c4059853e 0x2aec48c87410f46 0x291c1ba820102fa 0x37405d80c9103e) (w 0x2ac15183e903f2 0x2604297406d869e 0x11641fb8bbf0d46 0x16dc30a82850ba2)))) (q (q (q (w 0x12bc4be8501148e 0x4f423981ff069e 0x5140a880850442 0x21842db805500da) (w 0x1f9c65788e9008a 0x1402788a31172 0x2ec06b8b768117 0x1b40a28a470116)) (q (w 0x20ac47485b700aa 0x16402080ab195e 0x1f9c004804f1146 0x141a783e91172) (w 0x11443088790546 0x2e6426d81148013 0x20ac5ad80411686 0x218443c82a3069e))) (q (q (w 0x11fc0264041808a 0x22e43f388a302c6 0x1e3c026c04510c2 0x2443c80050082) (w 0xac470404187ba 0x20ac5ad8b4309c2 0x11443082a3069e 0x13e0a9878e8057)) (q (w 0x24020802b009a 0x162004c00510f2 0xae02288610cae 0x30a4657890511d1) (w 0x238441580590012 0x32bc009402b8056 0xac02c80418012 0x574232803c8057)))))) (q (q (q (q (q (w 0x158c44783dd15fa 0x22e445181630ad6 0x2184002834f07d2 0x20ac0158009008a) (w 0x58414d812c800b 0xac002804510c2 0x23a46148904800b 0x240b184a90976)) (q (w 0xae002882b0056 0x73c06c815f1be1 0x23a43c686770976 0x32c06180511506) (w 0x12c06f80e5018e 0xac00481530616 0x114430882b000a 0x142cf8008800b))) (q (q (w 0x2402080048013 0xa840128584800b 0x672004c4650b1e 0xae2c782a9025e) (w 0xf60f5823904ed 0x1063a181ef0769 0x14ec06e815514dd 0x12e46ed82a0808b)) (q (w 0x55457a889f043e 0x426a8271004a 0x141ee84650a82 0x12c14d809c8097) (w 0x3aa025c3dd1036 0x1360718189019a 0x212028c1eb0165 0x88402cca830522)))) (q (q (q (w 0x9411d84770a9e 0xf7423285410002 0x1dec3d489fc80db 0xd340c282750082) (w 0x19ec32f88268083 0xf74232800102aa 0x12c036801d0082 0x8ac1204001800a)) (q (w 0xba2020c1e50442 0x27ac5a7404b89de 0x554020408b8c42 0x283440b4041904e) (w 0x2782048c0cf1402 0x2660ef83dd1332 0x26e32f86610829 0x11940cd80810509))) (q (q (w 0x38c0c48084814f 0x271c05340ab815e 0x252000c0050002 0xffc02240958616) (w 0x5840bc8541021e 0x41e385630002 0x15041ff81f6808b 0x158c0b0830b02f2)) (q (w 0x98413e82ea8177 0x9c40a4816d08ce 0x8c402d80fb09aa 0xf1c0b082dd046a) (w 0xf1c0b081950412 0xf1c0b0812280b7 0x209440a8003032a 0x5841d6805b017f))))) (q (q (q (q (w 0x30a405f405b878e 0x1140b083ad00b6 0x11600083c705ba 0x8d4247831104a9) (w 0x1141e38161032a 0x55403d40458002 0x8d41188467088e 0x5cc08f405b82c2)) (q (w 0x5b404084651426 0x1ee00081610002 0x16e11a8a1300b5 0x20544e2819b0011) (w 0x4002807b05ca 0x8944fc4009808a 0xc2c4fc4045875a 0xeb41e38045012e))) (q (q (w 0x2022c0090002 0xb94426405b80b6 0x25e26d837080f7 0x42ec834f16be) (w 0x2fe00281850b46 0x1ec18580810239 0x1140008009017e 0x184429e404580b6)) (q (w 0xc08e80710476 0x33c40a80bb104a 0x89418583bf0786 0xeb40b08045102e) (w 0x3ca004c0090002 0x240b0811f004a 0xc41a140018002 0x1166ca809c8013)))) (q (q (q (w 0x11402dcb4b102d 0x1160028001013a 0x12038c3430001 0x1ee04e80011b2a) (w 0x197432f87eb104d 0xad417986371486 0xbc205dc307019e 0x209c2cd8e2f0086)) (q (w 0x197432f8a070e26 0xc4183812b1486 0x1c404e800100f6 0x2a0c0514043808a) (w 0x5440554045810a 0x402d809c8147 0x2fe018800080b7 0x187c32f824f0d59))) (q (q (w 0x2ec2ec834d1486 0x1ec40d805b017e 0x1404e8043027a 0x101433d40438002) (w 0x249203dc5a300b7 0x168c614867b120a 0x10c002807b000a 0xd34045867a80f7)) (q (w 0x3e2045c5a30bb2 0x3442b340bb811e 0x30a433d8b4f02b2 0x168c04781030296) (w 0x1400086550116 0x2fe03d80710086 0xaf44e3812902e1 0x14095830715be))))))) (q (q (q (q (q (q (w 0xad40fe80430caa 0x1a8a03dc07b017e 0x24641ea87a3177e 0x2fe15182c903c2) (w 0x2ae0518d7b0155 0x19341628bff0f05 0x206402880ab0c72 0x2ae40e87bd076e)) (q (w 0x2ac0c585d9017d 0x2ae40a8817062e 0x205405583e905cd 0x34454b81c68157) (w 0x2aa05fc3f30d86 0x1ec0028043120e 0xdf2038c0710002 0xedc40c82b702d6))) (q (q (w 0x2ec137822d16fe 0x205c32a87bd103a 0x2fa055c0cf1402 0x209c2cd859d0336) (w 0x40028caf0122 0x10e021807b00e2 0xa5a026c0a30099 0x195c42840718336)) (q (w 0x24612e889e80f7 0x26c33d8caf0b3a 0x287455e40a383be 0x70405188508177) (w 0x9cc63482d8817f 0x405f80048187 0xc2402640bf8086 0x28340eb40cb815e)))) (q (q (q (w 0xebc01640cd8382 0x3460e08030805b 0x2bc026800d05f1 0x2bf4066400d909e) (w 0xa9c03a8200809b 0x261c05282af0376 0x22c203ac2090336 0x1d405c80a58886)) (q (w 0x20c0be818d0302 0x258c01989210222 0x11fc3ce87a91256 0x1d616e834b07d2) (w 0x2e60f083d5177d 0x32c51680711115 0x1a8c065c4db0106 0xd2c1478075161e))) (q (q (w 0x19f40098258819b 0x33406bc3e90106 0x1d9c016850a819b 0xca406584070826) (w 0xcc5f78083014a 0x246449587710e82 0x44460c871d0e4a 0x11fc16e82a300ea)) (q (w 0x175c2e9834b07d2 0x3342e8861708b2 0x156c06b828f0336 0xb62ce859b019a) (w 0x9bc11682ed10b1 0x214c1db800d109e 0x70401687c503ae 0x344026859d03be))))) (q (q (q (q (w 0x2fc0218001000a 0xb6162816a801b 0x1ab2026c27f1ba5 0x3a203ac36d0d16) (w 0x41c5a6407980f2 0x374c5ff8495173e 0x214432b80008107 0xe46578090814b)) (q (w 0x2af44dc40398bb2 0x1c440f685eb0f42 0x1a042ce819b039a 0x7f4186849d0976) (w 0x27401c8869082a 0x344288461014a 0x10c0ef8001000a 0x2142e4805e8073))) (q (q (w 0xcdc0f88237043a 0x18d407783f50ae6 0x315c0f582b7196a 0x261c19d82cf05a2) (w 0x15409a82090336 0x2c202fc1df1332 0xc8407783f1094a 0x18d431b8cb5014b)) (q (w 0x117c15b844505a2 0x4fc2ab80ad10fe 0x1e743d181b914d2 0x21a4237805f0d46) (w 0x1540b781a7113e 0x166c2ce82090336 0x176425e84e10cf2 0x17e0ef89990136)))) (q (q (q (w 0x1954544804d18ad 0xe44cc805f013a 0x10c002800d03be 0x2e465140398002) (w 0x35c2ec818b0546 0x279202fc03100f2 0xb4431a8637014a 0x26e02982b7088a)) (q (w 0x219c5f980b702ed 0xdc237848d0136 0x5bc0d38571169e 0x15841eb855700aa) (w 0x1ddc18982c70c56 0x164c1048a69173a 0x157409f40378336 0xdc0b7857113a6))) (q (q (w 0x29a427084bd0336 0x1e8c0dc8a4d142a 0x12f42708a2f0f3a 0x2d3201bc34d0bb2) (w 0x7d403a81071342 0x1546e98bff027a 0x19541a685d905ba 0xc4c01b809d1512)) (q (w 0x4006803900be 0x2a240418043000a 0xc4c01b809d0caa 0x4006803900be) (w 0x2a92006c043000a 0xde0e282bf1926 0x1201cc2b90799 0x55c1184043938e)))))) (q (q (q (q (q (w 0x21ca02fc3bd078a 0xb6a03ac825001e 0x34021819b0412 0x1b0c14c8da88107) (w 0x190c0cd858f0056 0x3402180010106 0x7ac11382f68003 0x42d181ac8107)) (q (w 0xa64015409b800a 0x2054021800d0336 0x1a2c3d240a58136 0x213a056c5a30aa2) (w 0x1405280ad0106 0x26c0218209001a 0x2f0402489f88107 0x1260068559075a))) (q (q (w 0x20e00280010106 0x3ac08584cf1595 0x6cc011802701b6 0xb5422282d10572) (w 0x8e1888bc102a6 0x9e1e3828b0561 0xf1c02f815300c1 0x34185805a80bf)) (q (w 0x17c00280010b46 0x2006c083001a 0x600680050092 0x3611684d3021d) (w 0x6dc47580c71091 0x164c56d8055006e 0x12fa01bc30d0b22 0x1ef2006c137001a)))) (q (q (q (w 0x32bc12c81430026 0x15b452184a9003e 0x1ea44b18abb0cb6 0x17640c58777066a) (w 0x141a789f70f46 0xd3c45940498002 0x12240bc809c80b7 0x15b425482cd07aa)) (q (w 0x27dc3d489630316 0x17e002834f0002 0xb3400f84890285 0x1ea44b1856d0952) (w 0x27dc3d18777066a 0x17640c5834f0002 0x17c1d684dd000a 0x27dc3d489631576))) (q (q (w 0x1a1402d818b069e 0x16c02480050002 0x7e00080050d0a 0x19ec25d80130655) (w 0x432d80e90952 0x20541bb89e08027 0x1432d863b02a6 0x4e00f80130002)) (q (w 0x3a41b881fb02e9 0x16741958465006e 0x45cc80050b36 0x2009c013003e) (w 0x3374000401f999e 0x2a2432a804c806f 0x18ec06740498626 0x432d80050092))))) (q (q (q (q (w 0x2fec00c89e48093 0x944168879d05fa 0xc4c63882f50e4e 0x4002859318ae) (w 0x8ba00cca010caa 0x12a466283790a4e 0x22c3ce881712f2 0x280400c834318e2)) (q (w 0x10c32a8001000a 0x7c009809d0092 0x237406280de8033 0x31740a98075087a) (w 0x2f04590830f03be 0x1c9c55e84968093 0x64402486551512 0x1265e0830f1642))) (q (q (w 0x28344fc89d307f1 0x2cf418880230c72 0x640248bc1075a 0x8a026c013003e) (w 0x7c024804d0caa 0x205a00cc0130032 0x2011c0cf146e 0x642cb40499732)) (q (w 0x206a026c0130626 0x1345cc85a3003a 0x7600280190002 0x6400e82e50025) (w 0x66221885c8027 0x27200ec2650955 0x13600f8825009e 0x88c62580bb0635)))) (q (q (q (w 0xa3c18685b700aa 0x1f74291405b8026 0x14d466c804510fe 0x296433980f502b6) (w 0x2bd427489bf0612 0x11c1198979079a 0x10c1f68503034a 0x21a442882a300ba)) (q (w 0x704000828f000a 0xf6c2db84650026 0x17602a831b07c6 0x14d466c85230089) (w 0x26fc34b87dd0ce6 0xbe4060885909d2 0x1f141db884f05da 0xf6c23281d710a6))) (q (q (w 0x7044e38503079a 0x40f1805b00ba 0x4c14785b7000a 0x11602a831b07c6) (w 0x19cc07a853500b1 0xd4c27489bf0612 0x140c1e68045008e 0xc6c1ed83e3138e)) (q (w 0x11942db80550142 0x4002828f03c6 0x78c40d40458026 0xdcc26f4059808a) (w 0x16e002800105de 0x17627484ef01a5 0xf7405782931599 0x4c02d881902f2)))))))) (q (q (q (q (q (q (q (w 0x241c232865b0f7a 0x1674023805d0b36 0x11440a80050092 0x16e02c8001075a) (w 0x16c23b814d023d 0x1242ce804700ba 0x4c0008005102a 0x11e0228059075a)) (q (w 0x12c40c89c705d9 0x195401180f9076e 0x1ef402c8047019e 0x4c0028045103a) (w 0x11641f80048047 0x1042011c0010046 0x70440d40478026 0x11c009802300de))) (q (q (w 0xddc1e240478002 0x4c1e381b5000e 0xf74084404b82c2 0x214440d8013136a) (w 0x11c011806f0096 0x4002883f0002 0x4c1e38104808f 0x8c0238825013a)) (q (w 0x11e2d180488047 0x7c011c0050046 0x1262ac8004803f 0x8a023c0470009) (w 0x34000404b809a 0x4c0a983c70046 0x340278826801b 0x27e4011843d0096)))) (q (q (q (w 0x4c02383c7075a 0x4c1e38094801b 0x21aa006c043001a 0x364c00c40438092) (w 0x7c04e80130382 0x11e00680010046 0x4c40d80ab1029 0x12600f800d013a)) (q (w 0x2aac0e14047808e 0x12e32d83790222 0x244025825d10e9 0x4c29585ef1b26) (w 0x209a025c0010046 0xde4088843d0426 0x156c025881b102e 0x174401180010b36))) (q (q (w 0x196c023867b000a 0x62023c00d0002 0x1240e0884d087a 0x8c00f809d0026) (w 0x6c06b4019801a 0x1e743d4892b0066 0x8c000834b1046 0x6401180050146)) (q (w 0x1ea2019c047001a 0x1ef41a588230036 0x64019881b102e 0x18ec0068001008e) (w 0xdc000865b000a 0x27c0eb4019800a 0x1406b82e68037 0xb7401180010cb6))))) (q (q (q (q (w 0xd0c04f88508067 0x3404e80230026 0xb7400d4037803e 0x6c02280488037) (w 0x7c04e8019006e 0xcc000800d0026 0x6400f800d013a 0x704021881c8033)) (q (w 0x64009808f1402 0x4e00f800d013a 0x59c40e82a301ad 0x4c429834b1672) (w 0x641e483cb112a 0x8c0008005001a 0x4dc11689588003 0xa7415440058002))) (q (q (w 0xfc01a819b033a 0x2006c00100fe 0x14b400040138a66 0x81410188588033) (w 0x7e04480008037 0xa7c21e800510b9 0x62002c00d109a 0x2002c00501d2)) (q (w 0x16002800d927e 0x43288475010d 0x12ec103885c8047 0x61c019c0010952) (w 0x2a840f440378002 0xfc32883e1024a 0xd400d80438002 0x42c8807f007e)))) (q (q (q (w 0x2002c005006e 0x16d4000401b8ca2 0xfe1f08000806f 0x2022c6530001) (w 0x97c00040478346 0x12e12980008093 0x2026c5770001 0xf9400040598bca)) (q (w 0x1762d8800080b7 0x202fc1990001 0x2fd400040618aea 0x1d66cc800080df) (w 0x2041ca5b0001 0xd9c0004087955e 0x22e29f80008113 0x2048c1170001))) (q (q (w 0x1ccc00040959392 0x27e30080008137 0x2051c9bb0001 0x181c00040a58fa6) (w 0x1fe03f80008157 0x2054c0a90001 0x2a8400040ad8946 0x2de0ee80008163)) (q (w 0x205ac0b50001 0x72400040118022 0x2ee0e880008173 0x205fc1250001) (w 0x35400040c18582 0x31e0b28000818b 0x2065c1e90001 0x102400040cd832e)))))) (q (q (q (q (q (w 0x34e0d4800081a3 0x206ac4cb0001 0x67c00040d79772 0x36e0d5800081b3) (w 0x205ec0bd0001 0x81c00040dd86a2 0x38e08c800081bf 0x201ac0350001)) (q (w 0x6f4000407380e6 0x1600680048003 0x24643d18de1017d 0xd3c055817d1576) (w 0x964254400d8032 0x36002800d053e 0x1b0205fc27b0181 0x5f417f84a90046))) (q (q (w 0x2ac5df80b1017e 0x164400d803f120a 0x1fc01a801f058e 0x6414f80050b1e) (w 0xb7c0214005801a 0x1fc0cd858f006a 0x26a002c0050412 0x1fc2c783f3121a)) (q (w 0x254042400d8b2a 0x17f413480c91506 0x163c36183f3013e 0x333c035401980fe) (w 0x7c23c8018803f 0x18dc00e4019800a 0x165403983f3001a 0x1643ea400d8032)))) (q (q (q (w 0x290c33d859b01c2 0x64006865b000a 0xb42006c005003e 0x1140678c4f010e) (w 0x14521809c8033 0x2b5c43a401d8cb6 0x22c14e819c803f 0x8e2c7819b0056)) (q (w 0x2f04037402b801a 0x145a5809c8087 0x1c400f40598056 0x274006805900fe) (w 0x3cc006c0050056 0x942328584803f 0x7e006801f0b26 0x284147836f0401))) (q (q (w 0x364024805508ca 0xba015c59301d2 0x1cc02b40558696 0x3400f802b00aa) (w 0x7e00680a7000a 0x1872015cbed005d 0x3423281b50092 0x9c442c40578b1e)) (q (w 0x11940fd801100b3 0x34035c58f06e2 0x60c04b8b4280e3 0xd3c43988250546) (w 0x1c41d680050242 0x15e00f800d00ae 0x217202cc4d500b1 0x1404e80b7055a))))) (q (q (q (q (w 0x1ce02a807680e3 0x14006805700e2 0xc3ea401f803e 0xa8202bc4d504e2) (w 0xf740cd811f002a 0x7e006801f002b 0x30a038c02f0131 0x31c038833b069a)) (q (w 0x4c0028047008a 0x10e00f800d0086 0x1c6163800507bd 0x1e62009c013003d) (w 0xaec167802f018e 0x1406e82d9056e 0x2dc44f4077808a 0xcec0178a4d0972))) (q (q (w 0x1c4172800500ee 0x4c006801f0086 0x2161a6802e80ef 0x293425c80a5113d) (w 0x4c03b805f010a 0x34002807105ca 0x12a009c043003e 0x19c43480850b1e)) (q (w 0x7c002807f0026 0x7e15d80d48027 0x3600680130029 0x4e02d80db0099) (w 0xce03580330019 0x3406f80051b49 0x1c1bf808c8087 0x3c002802901be)))) (q (q (q (w 0x3402184e1097a 0x15a003c03302a6 0x1408f84650022 0xcc0038153075a) (w 0x2e401d40078046 0x1cc002809d003a 0x3419e8007000a 0x1c0048014801f)) (q (w 0x3c006833d000a 0x1e641ee862e800f 0x2f0402f802f0686 0x2a451b8adf0676) (w 0x114002833d060e 0xf3a002c00d000e 0x66c2c783210326 0x164403f812b0252))) (q (q (w 0x2a41838005056a 0x3456f805f067a 0xb4a002c007008a 0x1140678967010e) (w 0x3666d8004800f 0x20c02680130799 0x3e069804900ba 0x9c02480751b41)) (q (w 0x10bc0654011800a 0xfc03a80b110aa 0xa5413d40158036 0x35c01a80a30162) (w 0x13c412801b007e 0x6e0028c2900ba 0x1200ac05d0029 0x6c008401d9852))))))) (q (q (q (q (q (w 0x114421a400d801a 0xc4451b806f0032 0x3416380451782 0xc412400d800a) (w 0x119426a8175102a 0x741d6829f06e2 0xe00682e5001a 0xc42880791029)) (q (w 0x2f401c8060801b 0x11c01b83130002 0x600280b50176 0x272008c4290009) (w 0x1ea00cc0150006 0x6400180150062 0x6c23280908037 0x5400180088047))) (q (q (w 0x1e0c21487968013 0x1740094027800a 0x38c42840138092 0xc00c80298092) (w 0x8c00980268067 0xc6cd80048027 0x5ec0ed823e804f 0xac17c8211015e)) (q (w 0x2c024802700aa 0x2e00a8005019a 0x20741db80511031 0x2401988170f7a) (w 0x8c009800b184e 0xf32005c0050cba 0x22418680c503e6 0xa2011c037051e)))) (q (q (q (w 0x6400580230012 0x19400b40278006 0xcec34b8695048a 0xac01782110166) (w 0x4c0368015019a 0x8c0248009004e 0x55403e40098016 0x1423280a10a6e)) (q (w 0x291c01280d08027 0x154009c0810026 0xbc0094017802a 0x4e00a803109c6) (w 0x1432e8c270019 0x4456b8040801b 0xbc009800d0032 0x6c1fe400d89c6))) (q (q (w 0x4e001801910a2 0x7fc40c803d03c9 0x1cac413802102aa 0x20740318ad70e7e) (w 0x197400888170f7a 0x1400a8019005e 0x4627180e9002e 0xc00980310016)) (q (w 0x34004400b802a 0x5400980310016 0xf7402c810e8013 0xac05780ef005a) (w 0x24036801500aa 0x2600a80130062 0xc00980310022 0x34004400b802a))))) (q (q (q (w 0x5400980310016 0x2e2d080048013 0x206a006c00310d1 0xc44f40118006) (w 0x5e32e80048027 0x6200dc4b90031 0x5401740219486 0xe00182ce802b)) (q (w 0x62002c4510009 0x7c0074019842e 0x2007c009011e 0x6004804503be) (w 0x2814009801b0cfd 0x440058005001a 0x160048001002e 0x1a2006c0170041))) (q (q (w 0x9c43a8810b0126 0x119408f80f701de 0x3c2cd800b0f06 0x14c06e82b7015a) (w 0x3433d83dd0012 0x209a008c001002e 0x205c00c846503b2 0xf7400e80150002)) (q (w 0x440018005001a 0x2c33d4003801e 0xc18382b5000e 0x8009002e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h64 h74 h76 h100 h108 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3967 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,(R u100 Z1860 100),Z2843⟩,⟨⟨(R u71 Z330 71),Z4051,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,Z2118,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨Z687,Z1393,Z2382,Z3501⟩,⟨Z873,Z1566,Z2615,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1075 u69 69),(R u101 Z1896 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z370 71),Z4072,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1235,Z2191,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u7 Z716 7),Z1472,Z2434,Z3566⟩,⟨Z904,Z1595,(R u60 Z2656 60),Z3875⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,Z1125,(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z520 76),Z4101,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u121 Z1277 121),Z2276,Z3317⟩,⟨Z778,(R u62 Z1504 62),(R (R Z2487 u108 108) u128 128),Z3616⟩,⟨Z940,(R Z1656 u128 128),(R u37 Z2716 37),Z3901⟩⟩,⟨⟨⟨Z290,Z4028,Z290,Z290⟩,(R u71 Z1167 71),(R u100 Z2050 100),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),Z4134,(R (R u76 (R Z596 u74 74) 76) u108 108),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,(R Z1363 u28 28),(R u62 Z2341 62),Z3382⟩,⟨(R u76 Z803 76),Z1540,(R Z2563 u58 58),Z3722⟩,⟨Z971,(R u100 Z1752 100),(R u120 Z2783 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3972 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R (R u100 Z1868 100) u108 108),Z2858⟩,⟨⟨(R u7 Z339 7),Z4056,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u120 Z1217 120),Z2132,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z698,Z1425,Z2404,Z3510⟩,⟨Z881,Z1581,Z2620,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1083,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z392 1),Z4083,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1245 57),Z2216,(R Z3233 u64 64)⟩,⟨(R u71 Z736 71),Z1487,Z2448,Z3572⟩,⟨Z908,Z1603,Z2677,Z3879⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4012,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z526 76),Z4116,(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3323⟩,⟨Z788,Z1511,(R u121 Z2519 121),Z3661⟩,⟨Z948,(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101),Z3905⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),(R u120 (R u100 Z2056 100) 120),(R u57 Z3014 57)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4141,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1369,Z2356,Z3388⟩,⟨(R u1 Z823 1),(R Z1552 u126 126),Z2577,Z3756⟩,⟨(R Z991 u28 28),Z1756,(R u120 Z2795 120),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3979 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u37 Z1879 37),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,(R Z2164 u108 108),(R u121 Z3143 121)⟩,⟨Z702,(R u76 Z1432 76),Z2412,Z3524⟩,⟨Z892,Z1585,Z2642,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3999,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1104,(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨(R Z436 u74 74),Z4087,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u57 Z1253 57),(R Z2220 u108 108),Z3251⟩,⟨(R u71 Z745 71),Z1495,Z2463,Z3579⟩,⟨Z912,(R (R Z1628 u28 28) u64 64),(R u120 (R u100 Z2685 100) 120),Z3883⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4019,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2980 121)⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,(R Z1335 u74 74),(R u101 Z2313 101),Z3328⟩,⟨(R u76 Z795 76),Z1527,(R u121 Z2532 121),Z3670⟩,⟨Z956,(R u101 (R u65 Z1703 65) 101),Z2753,Z3909⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4040,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1184,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨Z635,Z4148,Z635,Z635⟩,Z1381,Z2368,Z3422⟩,⟨(R u65 Z845 65),Z1556,Z2589,Z3762⟩,⟨Z997,Z1765,Z2824,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1064,(R u101 Z1890 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4068,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1226 120),(R Z2168 u74 74),(R Z3155 u126 126)⟩,⟨(R u7 Z707 7),Z1447,Z2420,Z3548⟩,⟨Z899,Z1590,Z2646,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1112,(R u101 Z1935 101),(R u121 Z2934 121)⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4091,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,(R u121 Z1270 121),(R u60 Z2226 60),(R Z3260 u128 128)⟩,⟨(R u71 Z751 71),Z1499,(R Z2483 u108 108),Z3596⟩,⟨Z916,Z1637,Z2700,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z285,Z4024,Z285,Z285⟩,(R u71 Z1158 71),Z2011,Z2999⟩,⟨⟨(R u76 Z580 76),Z4130,(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z1339 u74 74),Z2325,Z3337⟩,⟨Z799,Z1532,Z2553,Z3713⟩,⟨Z966,(R Z1734 u36 36),(R u62 Z2771 62),Z3920⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4044,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,(R u121 Z2102 121),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z647 u69 69),Z4161,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1389,(R Z2378 u126 126),Z3449⟩,⟨(R u65 Z853 65),Z1560,Z2594,Z3780⟩,⟨Z1004,(R u100 Z1847 100),(R u120 Z2836 120),(R Z3963 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3969 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1020,(R (R u100 Z1865 100) u108 108),Z2845⟩,⟨⟨(R u71 Z332 71),Z4052,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1212 120),Z2121,Z3105⟩,⟨Z688,Z1421,Z2388,Z3505⟩,⟨Z875,Z1568,Z2616,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u101 Z1898 101),(R u57 Z2921 57)⟩,⟨⟨Z386,Z4073,Z386,Z386⟩,(R u57 Z1239 57),Z2193,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u7 Z720 7),Z1474,Z2435,Z3568⟩,⟨Z905,Z1597,(R u60 Z2662 60),Z3876⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4009,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1126,(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z522 76),Z4102,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u121 Z1279 121),(R u37 Z2278 37),Z3319⟩,⟨(R (R Z780 u12 12) u14 14),Z1505,Z2488,Z3619⟩,⟨Z944,(R Z1657 u128 128),(R u101 Z2729 101),Z3902⟩⟩,⟨⟨⟨Z291,Z4029,Z291,Z291⟩,(R u71 Z1169 71),(R u120 Z2053 120),(R u57 Z3010 57)⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4135,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,(R Z1364 u28 28),(R u62 Z2343 62),Z3384⟩,⟨Z804,Z1543,(R Z2565 u58 58),Z3725⟩,⟨Z974,(R u100 Z1753 100),Z2786,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1046 u5 5),(R (R u100 Z1869 100) u108 108),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z342 7),Z4057,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1219,(R Z2138 u58 58),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z699 u74 74),(R u76 Z1426 76),Z2408,Z3512⟩,⟨Z882,Z1582,Z2639,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1089,Z1905,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1248 57),(R Z2217 u108 108),(R Z3234 u64 64)⟩,⟨(R u71 Z739 71),Z1489,(R Z2456 u64 64),Z3574⟩,⟨Z909,Z1604,(R u120 (R u100 Z2679 100) 120),Z3880⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4016,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z529 76),Z4117,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2307 101),Z3324⟩,⟨(R u76 Z790 76),(R u62 Z1513 62),(R u121 Z2523 121),Z3663⟩,⟨Z950,(R u37 (R u1 Z1678 1) 37),(R u101 Z2742 101),Z3906⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4036,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R u120 Z2057 120),(R u121 Z3036 121)⟩,⟨⟨Z626,Z4142,Z626,Z626⟩,Z1374,Z2359,Z3390⟩,⟨(R u1 Z827 1),Z1553,Z2584,Z3757⟩,⟨(R Z992 u28 28),Z1757,Z2798,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1056,(R u37 Z1880 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4064,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1223 120),(R (R Z2165 u74 74) u108 108),(R u121 Z3144 121)⟩,⟨(R Z703 u74 74),(R u76 Z1434 76),Z2414,Z3530⟩,⟨Z894,Z1586,Z2643,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨⟨Z450,Z4088,Z450,Z450⟩,(R u57 Z1254 57),(R Z2221 u108 108),Z3257⟩,⟨(R u71 Z746 71),Z1496,Z2465,Z3589⟩,⟨Z913,(R (R Z1629 u28 28) u64 64),(R u120 Z2686 120),Z3884⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4020,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z2981 121)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,Z1336,(R u101 Z2317 101),Z3331⟩,⟨(R u76 Z796 76),Z1528,Z2541,Z3689⟩,⟨Z958,(R u101 (R u65 Z1704 65) 101),(R u62 Z2758 62),Z3910⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4041,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1187,(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,Z1384,Z2370,Z3424⟩,⟨(R u65 Z847 65),Z1557,Z2590,Z3763⟩,⟨Z999,(R u100 Z1799 100),(R Z2829 u56 56),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1067,(R u101 Z1891 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4069,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1227 120),(R (R Z2169 u74 74) u108 108),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨(R u7 Z710 7),Z1468,Z2427,Z3550⟩,⟨Z901,Z1591,Z2647,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1121,(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,(R u121 Z1271 121),(R u60 Z2229 60),(R Z3261 u128 128)⟩,⟨Z754,Z1500,(R (R Z2484 u108 108) u128 128),Z3613⟩,⟨Z917,Z1653,(R u37 Z2703 37),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R u71 Z1161 71),(R (R Z2034 u36 36) u56 56),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4131,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,(R Z1340 u74 74),Z2329,Z3339⟩,⟨Z800,Z1534,Z2554,Z3716⟩,⟨Z968,(R u100 Z1749 100),(R u62 Z2773 62),Z3921⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,(R u121 Z2106 121),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨(R Z651 u69 69),Z1390,(R Z2379 u126 126),Z3469⟩,⟨Z859,Z1562,Z2595,Z3783⟩,⟨Z1008,(R u100 Z1848 100),(R u120 Z2837 120),(R Z3964 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R (R u100 Z1866 100) u108 108),Z2847⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1213,Z2128,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z693,Z1422,Z2394,Z3506⟩,⟨Z877,Z1572,Z2618,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1077,(R u101 Z1899 101),(R u57 Z2922 57)⟩,⟨⟨Z387,Z4074,Z387,Z387⟩,(R u57 Z1242 57),Z2194,Z3211⟩,⟨(R u7 Z722 7),Z1479,Z2436,Z3569⟩,⟨Z906,Z1598,(R u120 Z2674 120),Z3877⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4010,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1127,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z523 76),Z4114,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u121 Z1280 121),(R u37 Z2285 37),Z3321⟩,⟨(R u76 Z785 76),(R u62 Z1507 62),(R u57 Z2490 57),Z3620⟩,⟨Z945,(R Z1658 u128 128),(R u101 Z2732 101),Z3903⟩⟩,⟨⟨⟨Z293,Z4033,Z293,Z293⟩,(R u71 Z1171 71),(R u120 (R u100 Z2054 100) 120),(R u57 Z3011 57)⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z4139,(R (R u76 (R Z598 u74 74) 76) u108 108),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,(R Z1365 u28 28),(R u62 Z2346 62),Z3385⟩,⟨(R u1 Z814 1),(R Z1550 u126 126),(R Z2566 u58 58),Z3746⟩,⟨Z977,(R u100 Z1754 100),(R u120 Z2791 120),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R (R u100 Z1870 100) u108 108),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1220,(R Z2140 u58 58),(R u57 Z3118 57)⟩,⟨(R Z700 u74 74),(R u76 Z1428 76),Z2409,Z3515⟩,⟨Z884,Z1583,Z2640,Z3830⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3994,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1098,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4085,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),(R Z2218 u108 108),(R Z3235 u64 64)⟩,⟨(R u71 Z740 71),Z1490,(R Z2458 u64 64),Z3575⟩,⟨Z910,Z1606,(R u120 Z2680 120),Z3881⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4017,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2310 101),Z3325⟩,⟨(R u76 Z791 76),(R u62 Z1515 62),(R u121 Z2525 121),Z3665⟩,⟨Z952,(R u101 (R u65 Z1692 65) 101),(R u101 Z2746 101),Z3907⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4037,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1182,Z2064,(R u121 Z3037 121)⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1375,Z2362,Z3412⟩,⟨(R u65 Z840 65),Z1554,Z2586,Z3758⟩,⟨(R Z994 u28 28),Z1758,(R Z2804 u126 126),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4065,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1224 120),(R (R Z2166 u74 74) u108 108),(R u121 Z3149 121)⟩,⟨(R Z704 u74 74),(R u76 Z1437 76),Z2415,Z3545⟩,⟨Z895,Z1588,Z2644,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1108,(R u101 Z1933 101),(R u121 Z2932 121)⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,(R u121 Z1265 121),Z2222,(R Z3258 u128 128)⟩,⟨(R u71 Z748 71),Z1497,Z2476,Z3591⟩,⟨Z914,(R (R Z1632 u28 28) u64 64),(R u100 Z2689 100),Z3885⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4021,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z577 76),Z4122,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1337 u74 74),(R u101 Z2320 101),Z3333⟩,⟨(R u76 Z797 76),Z1529,Z2542,Z3708⟩,⟨Z961,Z1712,(R u62 Z2762 62),Z3914⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨⟨Z638,Z4153,Z638,Z638⟩,Z1387,Z2373,Z3427⟩,⟨(R u65 Z849 65),Z1558,Z2591,Z3776⟩,⟨Z1001,Z1817,(R u120 Z2833 120),(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1072 u69 69),(R u101 Z1892 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4070,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1228 120),Z2170,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R u7 Z713 7),Z1469,Z2430,Z3563⟩,⟨Z902,Z1592,(R u60 Z2649 60),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1123,(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,(R u121 Z1274 121),(R u60 Z2235 60),(R Z3262 u128 128)⟩,⟨Z758,Z1501,(R Z2485 u128 128),Z3614⟩,⟨Z922,(R Z1654 u128 128),(R u37 Z2706 37),Z3899⟩⟩,⟨⟨⟨Z288,Z4026,Z288,Z288⟩,(R u71 Z1163 71),(R u100 Z2048 100),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z4132,(R (R u76 (R Z594 u74 74) 76) u108 108),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,Z1341,(R u62 Z2332 62),Z3341⟩,⟨(R u76 Z801 76),Z1537,Z2557,Z3718⟩,⟨Z969,(R u100 Z1750 100),(R Z2776 u56 56),Z3922⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4049,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1205 u56 56),(R u121 Z2109 121),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨Z680,Z1391,(R Z2380 u126 126),Z3472⟩,⟨Z864,Z1563,Z2598,Z3784⟩,⟨Z1017,(R u100 Z1851 100),(R u120 Z2839 120),(R Z3965 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u100 Z1867 100),Z2850⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,(R u120 Z1215 120),Z2130,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z694,(R u76 Z1423 76),Z2401,Z3509⟩,⟨Z879,Z1580,Z2619,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1080,(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z389 1),Z4078,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1244 57),Z2214,(R Z3232 u64 64)⟩,⟨(R u71 Z733 71),Z1485,Z2442,Z3570⟩,⟨Z907,Z1600,(R u100 Z2676 100),Z3878⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4011,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1128,Z1957,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z525 76),Z4115,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1288,(R u37 Z2291 37),Z3322⟩,⟨Z787,(R u62 Z1509 62),(R u121 Z2516 121),Z3632⟩,⟨Z947,(R u37 (R u1 Z1666 1) 37),(R u101 Z2734 101),Z3904⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4034,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),(R u100 Z2055 100),(R u57 Z3012 57)⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,(R Z1366 u28 28),(R Z2351 u14 14),Z3386⟩,⟨(R u1 Z817 1),(R Z1551 u126 126),(R Z2567 u58 58),Z3752⟩,⟨Z983,Z1755,(R u120 Z2792 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3975 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R u37 Z1873 37),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z361 71),Z4059,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 Z1221 120),Z2160,(R u121 Z3142 121)⟩,⟨(R Z701 u74 74),Z1431,Z2411,Z3519⟩,⟨Z891,Z1584,Z2641,Z3833⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z1103,(R u37 Z1910 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z428 65),Z4086,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1251 57),(R Z2219 u108 108),(R Z3236 u64 64)⟩,⟨(R u71 Z742 71),Z1494,(R Z2459 u64 64),Z3577⟩,⟨Z911,Z1614,(R u100 Z2683 100),Z3882⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4018,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2945 121)⟩,⟨⟨Z535,Z4119,Z535,Z535⟩,Z1325,(R u101 Z2311 101),Z3327⟩,⟨Z794,(R u62 Z1518 62),(R u121 Z2529 121),Z3666⟩,⟨Z954,(R u101 (R u65 Z1698 65) 101),Z2748,Z3908⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4039,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1183,(R u57 Z2067 57),(R u121 Z3038 121)⟩,⟨⟨Z631,Z4147,Z631,Z631⟩,Z1378,Z2366,Z3417⟩,⟨(R u65 Z843 65),Z1555,Z2588,Z3759⟩,⟨(R Z996 u28 28),Z1763,Z2806,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3982,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1060,(R u101 Z1889 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z365 71),Z4066,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1225,(R (R Z2167 u74 74) u108 108),(R u121 Z3150 121)⟩,⟨Z705,(R Z1442 u124 124),Z2418,Z3547⟩,⟨Z897,Z1589,Z2645,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4090,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,(R u121 Z1268 121),Z2224,(R Z3259 u128 128)⟩,⟨(R u71 Z749 71),Z1498,(R (R Z2482 u108 108) u128 128),Z3593⟩,⟨Z915,Z1634,(R u120 (R u100 Z2692 100) 120),Z3886⟩⟩,⟨⟨⟨Z284,Z4023,Z284,Z284⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u76 Z578 76),Z4123,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1338 u74 74),(R u101 Z2322 101),Z3335⟩,⟨Z798,Z1531,Z2544,Z3710⟩,⟨Z964,Z1732,(R u62 Z2770 62),Z3919⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4043,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,(R u121 Z2100 121),(R u60 Z3060 60)⟩,⟨⟨Z644,Z4157,Z644,Z644⟩,Z1388,(R Z2376 u126 126),Z3443⟩,⟨(R u65 Z851 65),Z1559,Z2593,Z3778⟩,⟨Z1002,(R u100 Z1845 100),(R u120 Z2834 120),(R Z3962 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1073 u69 69),(R u101 Z1895 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z369 71),Z4071,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1229,Z2177,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u7 Z714 7),Z1470,Z2432,Z3564⟩,⟨Z903,Z1594,Z2651,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1124,(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨(R Z515 u12 12),Z4094,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z1276 121),(R (R Z2245 u12 12) u36 36),Z3263⟩,⟨Z768,Z1502,(R (R Z2486 u108 108) u128 128),Z3615⟩,⟨Z926,(R Z1655 u128 128),(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨Z289,Z4027,Z289,Z289⟩,(R u71 Z1165 71),(R u120 (R u100 Z2049 100) 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u108 108),Z4133,(R (R u76 (R Z595 u74 74) 76) u108 108),(R (R u76 (R Z595 u74 74) 76) u108 108)⟩,(R Z1362 u28 28),(R u62 Z2335 62),Z3351⟩,⟨(R u76 Z802 76),Z1538,(R Z2562 u58 58),Z3719⟩,⟨Z970,(R u100 Z1751 100),(R u120 Z2780 120),Z3923⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4050,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1209,Z2117,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨Z682,Z1392,(R Z2381 u126 126),Z3473⟩,⟨Z869,Z1564,Z2601,Z3786⟩,⟨Z1018,(R u100 Z1857 100),(R u120 Z2841 120),(R Z3966 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
