import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480750 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 97318390292645) (lf 1728595) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 1482916) (lf 14832853147) (lf 2023543)) (node (lf 14966579355) (lf 68723570810925) (lf 53332622934096) (lf 16980517089)) (node (lf 8412526040113556504708) (lf 1026937276964839556) (lf 7047274569) (lf 1835104))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 50583239802900) (lf 69826572574827)) (node (lf 119307280507017) (lf 1107986675685179542) (lf 68725718556749) (lf 16577650871)) (node (lf 123705863954585) (lf 140200686117047) (lf 15369789603) (lf 3326229)) (node (lf 3221561380) (lf 119311039013061) (lf 132506789404873) (lf 123155503644696))) (node (node (node (lf 112710479093893) (lf 139650460008506) (lf 112710479093893) (lf 112710479093893)) (lf 97318524526761) (lf 119311441748167) (lf 62129856946257)) (node (lf 120407060603027) (lf 864792845495894168) (lf 139103322218653) (lf 16846250171)) (node (lf 15235063971) (lf 35738221944865) (lf 130307766132901) (lf 3195205)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 7449960547) (lf 125354795368476))) (node (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 7084346957107568115856) (lf 119311441666201) (lf 974931)) (node (lf 88521223397517) (lf 35738222026805) (lf 123710025195735) (lf 572024230805094462)) (node (lf 125905692565667) (lf 1459221259950293061) (lf 127008828350631) (lf 3211631)) (node (lf 129205167055019) (lf 62128917192781) (lf 68726792478765) (lf 131952670539816)))) (node (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 130303739125925) (lf 14430150867) (lf 139104396091597)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 64875347238962) (lf 14698569883) (lf 974903)) (node (lf 8191210140627843104918) (lf 95509714830349899919622172) (lf 15101321437) (lf 139654890127584)) (node (lf 127004935774371) (lf 15436792007) (lf 62129454227529) (lf 2064508))) (node (node (node (lf 756688309946753156) (lf 131953610063926) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040452267) (lf 121510330785989) (lf 140203907735787)) (node (lf 119309428007049) (lf 101717107974313) (lf 105181121531399715726917660) (lf 8389615707)) (node (lf 123705863938201) (lf 105015911309471) (lf 1053968771944571042) (lf 3227941)) (node (lf 57177826205732) (lf 7969930299079227113608) (lf 132506789388457) (lf 138548666662936))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 122609976533143) (lf 508967238281003056)) (node (lf 120409073868947) (lf 4501284810151336230954) (lf 139103053652125) (lf 68727732019261)) (node (lf 1017906985415508131) (lf 35738154827808) (lf 8707908163813707907236) (lf 3244363)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 15906726115) (lf 139648446742556))) (node (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 123709622395033) (lf 1007667)) (node (lf 87971467575436) (lf 33539064504365) (lf 140202699612375) (lf 17114816735)) (node (lf 125905692598437) (lf 112713432342661) (lf 8781695141208057757862) (lf 3219847)) (node (lf 1053944579064430763) (lf 123709085556937) (lf 68727060930605) (lf 100067101294636)))) (node (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 792728653582860428) (lf 14430134419) (lf 139104127590573)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 53332555817045) (lf 7986798679)) (node (lf 53330676293661) (lf 69823350956087) (lf 15101272273) (lf 138554573062336)) (node (lf 100617059360931) (lf 6979977289) (lf 57731139051561) (lf 94568200896536))) (node (node (node (lf 147339658625037) (lf 109963645616186) (lf 147339658625037) (lf 147339658625037)) (lf 8781505959783715651750) (lf 118761551708356) (lf 140203773485287)) (node (lf 972878684850667656) (lf 101717107875993) (lf 139103053766869) (lf 8523833403)) (node (lf 106113677861009) (lf 140200551833775) (lf 59930430971941) (lf 3260721)) (node (lf 128104447402149) (lf 8560262142083443753096) (lf 1080992019110461608) (lf 98966515908636))) (node (node (node (lf 9731940489) (lf 138551351017536) (lf 9731940489) (lf 9731940489)) (lf 132503030833321) (lf 9076770979996205891734) (lf 16175194345)) (node (lf 1286173) (lf 105015911211163) (lf 9298167940976811278492) (lf 68727664771132)) (node (lf 55528894308389) (lf 12953526449) (lf 1892455) (lf 3178833)) (node (lf 96218878664867) (lf 14832738501) (lf 16846282987) (lf 102265856147496))) (node (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 1008925627771322520) (lf 549504032302579762)) (node (lf 120956816408716) (lf 68723570860061) (lf 1008928926708973726) (lf 140204578824383)) (node (lf 99517413499013) (lf 125908377247941) (lf 1908841) (lf 1409068)) (node (lf 26941055131685) (lf 132506252353737) (lf 68726792233005) (lf 116559775957036)))) (node (node (node (node (lf 92918464454789) (lf 102266795671606) (lf 92918464454789) (lf 92918464454789)) (lf 1062944631225090188) (lf 51132995624981) (lf 8855504637150434525356)) (node (node (lf 2147688468) (lf 139654083887216) (lf 2147688468) (lf 2147688468)) (lf 135801968320663) (lf 68725987057749) (lf 17114783959)) (node (lf 88521357631641) (lf 106115691405471) (lf 6913040483) (lf 3260685)) (node (lf 1035923583082487970) (lf 114912455614601) (lf 7047028777) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 125356808634426) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 64877494984786) (lf 1144046262788374702)) (node (lf 87421711769747) (lf 106115288604825) (lf 139103322218709) (lf 16980598971)) (node (lf 8265006124671624773776) (lf 9371806279240076607646) (lf 468429893160960036) (lf 3277117)) (node (lf 101716168319113) (lf 1925339) (lf 1925227) (lf 109961632350236))) (node (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 106114751733905) (lf 119311441764553) (lf 16175145137)) (node (lf 51131384602653) (lf 137451705688234) (lf 69825498701915) (lf 139105000063196)) (node (lf 95119098552483) (lf 1613893) (lf 64878568865895) (lf 3211615)) (node (lf 129204227498147) (lf 14832738445) (lf 1941613) (lf 117659019165736))) (node (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 32988905898004) (lf 4501428942933745877018) (lf 2056419)) (node (lf 12819112095) (lf 35738221912093) (lf 1843297) (lf 17114833089)) (node (lf 6641602578041397330052) (lf 1026937276964864197) (lf 57731273498665) (lf 1572928)) (node (lf 59927477723173) (lf 1080987069898653896) (lf 139104396091627) (lf 126455380754476))))) (node (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 97318390292621) (lf 5839167571) (lf 139104396091621)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 12349513892) (lf 14967070931) (lf 1040503)) (node (lf 12819095703) (lf 68723570810909) (lf 53332622934048) (lf 16980517057)) (node (lf 8412526040113757855876) (lf 127008023060679) (lf 7047274537) (lf 1867876))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 46734747664404) (lf 69826572574823)) (node (lf 119309428007063) (lf 9076653869361651826838) (lf 68725718556701) (lf 2056315)) (node (lf 123708011454623) (lf 140200686117039) (lf 15772475619) (lf 3211553)) (node (lf 57177826205732) (lf 128107668906181) (lf 132506789404841) (lf 125354526933016))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 122610110881991) (lf 62129856946225)) (node (lf 120409073885339) (lf 864792845361676440) (lf 139103053717709) (lf 16846119099)) (node (lf 11476983971) (lf 35738289143856) (lf 130307497435301) (lf 3227973)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 7449960491) (lf 126454307012636))) (node (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 123709622493385) (lf 974899)) (node (lf 121506840682651) (lf 35738222026797) (lf 140202833862875) (lf 572024230804963390)) (node (lf 125906229436579) (lf 1459221260487196741) (lf 131407143297191) (lf 3285391)) (node (lf 129205167022243) (lf 62128917192777) (lf 68727060930661) (lf 138549740404776)))) (node (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 130303739125901) (lf 14698586323) (lf 139104396091565)) (node (node (lf 819742003801809042) (lf 131956697071716) (lf 819742003801809042) (lf 819742003801809042)) (lf 7919296562) (lf 16846119067) (lf 8523800679)) (node (lf 1318945) (lf 1564735) (lf 15101305049) (lf 139654890127552)) (node (lf 100617059377319) (lf 1646665) (lf 62129454227497) (lf 2080894))) (node (node (node (lf 900803498022609028) (lf 138550679928886) (lf 900803498022609028) (lf 900803498022609028)) (lf 12819226791) (lf 121510599237829) (lf 132507192090799)) (node (lf 828750302635278472) (lf 101717107974297) (lf 123709890978005) (lf 8389615675)) (node (lf 106113677893777) (lf 140200551866551) (lf 1876069) (lf 3244331)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 128108474212521) (lf 139648178307096))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 9076798002144061571270) (lf 508967238012370992)) (node (lf 981871590655615122) (lf 4501284810151336230938) (lf 9298167940976811344076) (lf 68726792364093)) (node (lf 1351717) (lf 12953575609) (lf 1044961022799544484) (lf 3260747)) (node (lf 1400875) (lf 14027432133) (lf 16846266603) (lf 94569274638376))) (node (node (node (lf 115459056910483) (lf 126458065109076) (lf 115459056910483) (lf 115459056910483)) (lf 3959873587) (lf 1008925627905638600) (lf 811091)) (node (lf 990879889489084556) (lf 33539064504349) (lf 140202699612319) (lf 17114718431)) (node (lf 99517145063557) (lf 125908377215173) (lf 9076843046387410583718) (lf 1245208)) (node (lf 1053944578930204834) (lf 132505178579145) (lf 62129722466349) (lf 102266124582956)))) (node (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 1062946280693907620) (lf 14698569875) (lf 130307497500845)) (node (node (lf 2147688468) (lf 138553901154406) (lf 2147688468) (lf 2147688468)) (lf 105015642742935) (lf 68725987057755) (lf 7986798647)) (node (lf 53330676293657) (lf 69823216705591) (lf 15101272225) (lf 3187075)) (node (lf 127005875298467) (lf 119310502125765) (lf 7584161865) (lf 98966247473176))) (node (node (node (lf 147339658756109) (lf 116560715481146) (lf 147339658756109) (lf 147339658756109)) (lf 1450033) (lf 120960574963908) (lf 140203773452463)) (node (lf 7969822190145161576584) (lf 106115288703145) (lf 121510733455517) (lf 17114833147)) (node (lf 123705863905425) (lf 140200551833759) (lf 59930162274341) (lf 3326257)) (node (lf 97318121824393) (lf 181426532859980) (lf 1049465172316979368) (lf 100066027552796))) (node (node (node (lf 10805715085) (lf 139650862661696) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 9076798002144061472918) (lf 16175194321)) (node (lf 18143888236565) (lf 138001528610971) (lf 9298154428528259072156) (lf 68726725247036)) (node (lf 55528894341157) (lf 12953526433) (lf 531485236149411938) (lf 3211601)) (node (lf 102816082665643) (lf 15906480325) (lf 16040943787) (lf 105564391079976))) (node (node (node (lf 46732801187861) (lf 123159664394326) (lf 46732801187861) (lf 46732801187861)) (lf 32988906012708) (lf 1794139) (lf 2056439)) (node (lf 120957017759884) (lf 35738221977645) (lf 1144037465621479582) (lf 9408965512754617893054)) (node (lf 125906229502117) (lf 117111747289221) (lf 62129454243941) (lf 1474612)) (node (lf 33538393350181) (lf 123709085524113) (lf 110016382146554406048989228) (lf 117659287601196)))) (node (node (node (node (lf 92919001325701) (lf 105565330604086) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693858444) (lf 46734814781461) (lf 9298240007368015970476)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (lf 855785096552431766) (lf 53332555767837) (lf 17114783927)) (node (lf 106113677910173) (lf 140200686117051) (lf 7181475939) (lf 3326221)) (node (lf 1035927981531660455) (lf 128107668906183) (lf 132506789404901) (lf 109961363914776))) (node (node (node (lf 112710479126669) (lf 126456320278586) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 64877494984786) (lf 1144046262788341934)) (node (lf 102815008792731) (lf 864792845495992488) (lf 123709890928797) (lf 17114816747)) (node (lf 8265006124671624741008) (lf 1581121) (lf 486445941139210276) (lf 3326269)) (node (lf 128105521160357) (lf 15705260236) (lf 7449976939) (lf 116558702215196))) (node (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 132504104607913) (lf 119311441764505) (lf 8892402629997261095088)) (node (lf 51131384569877) (lf 137451705688218) (lf 69825498701911) (lf 2089087)) (node (lf 99517145063587) (lf 55531042054213) (lf 131407277777095) (lf 3318163)) (node (lf 129205167038635) (lf 15906480269) (lf 62129722712165) (lf 123156577386536))) (node (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 12349513892) (lf 14967087323) (lf 2056403)) (node (lf 14966595743) (lf 68723839311917) (lf 53332690051105) (lf 17114734817)) (node (lf 8412526040113757855906) (lf 954875284611965060) (lf 7584161895) (lf 1638472)) (node (lf 2213825486369090469900) (lf 1008921229187940496) (lf 132507057873069) (lf 131952938975276))))) (node (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 130304007577771) (lf 6107603027) (lf 132507057823949)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 16846151899) (lf 974951)) (node (lf 14966579351) (lf 68723570745373) (lf 53332622835744) (lf 16980385985)) (node (lf 96218610196643) (lf 14362935495) (lf 57731273269289) (lf 1884262))) (node (node (node (lf 110512261177481) (lf 125356540198966) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 50583239688212) (lf 1648379043718709350)) (node (lf 101715631349897) (lf 1107989974220062870) (lf 68725718491165) (lf 8523849851)) (node (lf 88521223381137) (lf 140200686117023) (lf 15504007331) (lf 3277089)) (node (lf 6979657764) (lf 128107668971721) (lf 128108608430249) (lf 126454038577176))) (node (node (node (lf 918820095555379332) (lf 116561118134336) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030849709) (lf 122610110881943) (lf 62129722499121)) (node (lf 102815008776339) (lf 1531963) (lf 121510330736797) (lf 9372081034554964132026)) (node (lf 15235080355) (lf 35738289143840) (lf 1062977070778040516) (lf 3162443)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 4501501009324950700074) (lf 131951865233436))) (node (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 123709622493337) (lf 1007715)) (node (lf 121506572230797) (lf 35738222026781) (lf 140202833862871) (lf 572024230268092478)) (node (lf 99517413531813) (lf 117111747322053) (lf 9076870068535266394310) (lf 3252619)) (node (lf 837765199746654370) (lf 1513271052884082760) (lf 62129722662957) (lf 139649252048936)))) (node (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 97318390243469) (lf 14295916691) (lf 132507057627309)) (node (node (lf 963857191877664914) (lf 138553766936676) (lf 963857191877664914) (lf 963857191877664914)) (lf 7919353911) (lf 9224371956933029675162) (lf 8523800663)) (node (lf 35736342732825) (lf 35738356244535) (lf 15101305041) (lf 139654889996480)) (node (lf 127005338443943) (lf 57179973951556) (lf 7047258185) (lf 85772107743256))) (node (node (node (lf 900812294115631236) (lf 139650191573046) (lf 900812294115631236) (lf 900812294115631236)) (lf 16040452263) (lf 990910679573217476) (lf 140203907735783)) (node (lf 972865490711134344) (lf 106115288719529) (lf 139103322218715) (lf 8523833451)) (node (lf 123705863938193) (lf 140200551866543) (lf 59930162520133) (lf 3260715)) (node (lf 101716168335525) (lf 8560262138234951729288) (lf 132506789159081) (lf 92369446043676))) (node (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 8191327264458147414166) (lf 508966138500743216)) (node (lf 981886983952629915) (lf 4501284810151336165402) (lf 8265136760400524181660) (lf 68727664902236)) (node (lf 29140078370853) (lf 12953575601) (lf 1062975421309026468) (lf 3293515)) (node (lf 163831125213227) (lf 14832771277) (lf 15906726059) (lf 98967321215016))) (node (node (node (lf 29139004497941) (lf 131955623329876) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 1008925627905638552) (lf 811059)) (node (lf 120957017759898) (lf 68723570860085) (lf 140202699579551) (lf 17114718399)) (node (lf 125906229469349) (lf 117111478853765) (lf 9076870068535266164902) (lf 1277980)) (node (lf 1053944579064422562) (lf 114912724066449) (lf 68726792429645) (lf 105564659515436)))) (node (node (node (node (lf 882795696314450053) (lf 138550545711156) (lf 882795696314450053) (lf 882795696314450053)) (lf 8707655931444491223180) (lf 981902380739747986) (lf 139104127393965)) (node (node (lf 204820) (lf 139653412798566) (lf 204820) (lf 204820)) (lf 135802505322663) (lf 68725718605909) (lf 7986667575)) (node (lf 1297089471455658008) (lf 106115691405495) (lf 8302034753247350751392) (lf 3285391)) (node (lf 127005875364007) (lf 128106595147973) (lf 7584161833) (lf 100065759117336))) (node (node (node (lf 86321394720901) (lf 117660227125306) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 120960776315076) (lf 1144046262788374758)) (node (lf 972878685320454280) (lf 106115288703129) (lf 139103053766813) (lf 16980599019)) (node (lf 123708011454617) (lf 9371810785588751483038) (lf 486445941139456068) (lf 3195197)) (node (lf 97318121808009) (lf 1794253) (lf 1080992019110232232) (lf 102265050841116))) (node (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 132504104607917) (lf 9076798001593970114710) (lf 16175194289)) (node (lf 33537319477269) (lf 138001260044443) (lf 9298167940976408625308) (lf 16980599021)) (node (lf 1315079681447624741) (lf 12953460897) (lf 531485236149411938) (lf 3195229)) (node (lf 129204361732267) (lf 13758931085) (lf 15772442795) (lf 109962437656616))) (node (node (node (lf 1243039678521868309) (lf 125358687682646) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 32988906012692) (lf 6376104027) (lf 2023651)) (node (lf 10805829787) (lf 35738221977629) (lf 1144037465621446814) (lf 17114833137)) (node (lf 125905692565637) (lf 125907840311429) (lf 7047274597) (lf 1490998)) (node (lf 59926672416805) (lf 132505178546321) (lf 110016824881924623630434348) (lf 123156845821996)))) (node (node (node (node (lf 110511187370117) (lf 109963377180726) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 51132995510293) (lf 9298240007367613317292)) (node (lf 101715631349911) (lf 1107989974287311014) (lf 68725987057741) (lf 16577781975)) (node (lf 123705863954589) (lf 106115691372719) (lf 15504023779) (lf 3227925)) (node (lf 1035927981531652258) (lf 119310502125705) (lf 128108608659657) (lf 116558433779736))) (node (node (node (lf 112711552868493) (lf 131953878499386) (lf 112711552868493) (lf 112711552868493)) (lf 1369155862660481064) (lf 7919558738) (lf 1144045712696983726)) (node (lf 120407194837147) (lf 864792845495992472) (lf 139103322218701) (lf 17114816731)) (node (lf 11208532131) (lf 35738356260897) (lf 125909316706469) (lf 3350935)) (node (lf 128105521225897) (lf 1679437) (lf 7315742819) (lf 117658213859356))) (node (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 132503030800529) (lf 123709622509769) (lf 1007735)) (node (lf 3394471143134332141588) (lf 137451504222362) (lf 69825364451415) (lf 69826438225983)) (node (lf 125905424130211) (lf 55531042086981) (lf 131407277777063) (lf 3244397)) (node (lf 102816082649251) (lf 8707854109071898083468) (lf 68727060930667) (lf 125355600674856))) (node (node (node (lf 118207768879251) (lf 139652339056726) (lf 118207768879251) (lf 118207768879251)) (lf 1507509) (lf 14832853203) (lf 1859795)) (node (lf 10671579287) (lf 68723839311901) (lf 53332689952801) (lf 17114734785)) (node (lf 8412490009117514285188) (lf 1026932878649892996) (lf 62129454243913) (lf 1736788)) (node (lf 3984766962290204688396) (lf 1080978823225868432) (lf 139104127639781) (lf 138550008840236))))) (node (node (node (node (node (lf 10872832132) (lf 109963242962996) (lf 10872832132) (lf 10872832132)) (lf 95119232770189) (lf 6107619411) (lf 132507057823917)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 64875347238962) (lf 14967070875) (lf 974935)) (node (lf 14966841503) (lf 95507501207548606221221916) (lf 53332488618016) (lf 16175079617)) (node (lf 100616656707747) (lf 15436677319) (lf 7584161893) (lf 1966192))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 121510599237843) (lf 132507192090855)) (node (lf 119309428072601) (lf 106115288719541) (lf 105180088500219139439820828) (lf 8389615723)) (node (lf 106113677893785) (lf 105015911309487) (lf 15772442787) (lf 3326241)) (node (lf 6979715113) (lf 8560262142083443769540) (lf 132506789388489) (lf 131951596797976))) (node (node (node (lf 918828891648401540) (lf 117660629778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 119311441649815) (lf 508967238281003088)) (node (lf 120409073901723) (lf 34638710399003) (lf 139103053717661) (lf 2072701)) (node (lf 15235113123) (lf 35738289045536) (lf 1062977070778040484) (lf 3195211)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 16040960235) (lf 138548935098396))) (node (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 119311307448473) (lf 1007699)) (node (lf 121506840682637) (lf 68723839311931) (lf 123710025162911) (lf 572022031244836926)) (node (lf 95119098552453) (lf 125907840344261) (lf 9076870068535266394278) (lf 3187075)) (node (lf 1053937981860438178) (lf 1513271053890756684) (lf 68727060930637) (lf 98967589650476)))) (node (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 130303739076749) (lf 14698602707) (lf 139104127590605)) (node (node (lf 963870386419851410) (lf 139653278580836) (lf 963870386419851410) (lf 963870386419851410)) (lf 105015777091751) (lf 1810525) (lf 8523800631)) (node (lf 53328528777241) (lf 69823350956091) (lf 15101304993) (lf 139654084690112)) (node (lf 127005875314855) (lf 6979919940) (lf 7047258153) (lf 92369177608216))) (node (node (node (lf 1155085) (lf 105565599039546) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 120960776315090) (lf 132507192058031)) (node (lf 972878685320454294) (lf 106115288719513) (lf 123709890977949) (lf 8523833435)) (node (lf 123708011454621) (lf 140200551866527) (lf 59930162520101) (lf 3211569)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 1080992019110461640) (lf 94568469331996))) (node (node (node (lf 11678236816) (lf 131954281152576) (lf 11678236816) (lf 11678236816)) (lf 97318390276241) (lf 9076798002144061571222) (lf 16175194349)) (node (lf 981886983952621714) (lf 4501284809600976371738) (lf 9298167940976811344028) (lf 68727664902204)) (node (lf 55528357437477) (lf 12953575585) (lf 1062977070777794724) (lf 3342667)) (node (lf 163834346553387) (lf 15906513101) (lf 16040943843) (lf 100066832859176))) (node (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 1008925627905540248) (lf 679987)) (node (lf 990879889489084556) (lf 68723570860077) (lf 1144037465621479638) (lf 17114587327)) (node (lf 125905424130181) (lf 125907571875973) (lf 9076870067985174806694) (lf 1376296)) (node (lf 1417261) (lf 123709085556881) (lf 68726792429613) (lf 109962706092076)))) (node (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907596) (lf 1744981) (lf 9298240007368016167084)) (node (node (lf 262169) (lf 138554572243056) (lf 262169) (lf 262169)) (lf 135802505322647) (lf 68725718605853) (lf 17114783975)) (node (lf 1297089473536073756) (lf 106115691405487) (lf 1859683) (lf 3350935)) (node (lf 819750800968704162) (lf 110514274869385) (lf 62129453998121) (lf 102264782405656))) (node (node (node (lf 95117487743109) (lf 123157785346106) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 1761367) (lf 1080995317913796782)) (node (lf 1269787) (lf 101716973658265) (lf 123709890928845) (lf 16980599003)) (node (lf 123708011454609) (lf 9371810785588483047582) (lf 486445941139456036) (lf 3244349)) (node (lf 128104984289445) (lf 1925325) (lf 1080992018976014504) (lf 105563585773596))) (node (node (node (lf 14026940557) (lf 117661166649416) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 123709622509781) (lf 16175177961)) (node (lf 51129505521685) (lf 104466155389082) (lf 1826911) (lf 16980599005)) (node (lf 1315106069726691365) (lf 869299194036617376) (lf 64878166204514) (lf 3277149)) (node (lf 102815948431523) (lf 15906611405) (lf 9224444023324234498218) (lf 116559507521576))) (node (node (node (lf 1243039680132481045) (lf 126458199326806) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 29140413874196) (lf 6241869907) (lf 2023635)) (node (lf 10805829783) (lf 68723839311925) (lf 1144036915530088606) (lf 17114833121)) (node (lf 125906229436549) (lf 125908377182341) (lf 57731273498697) (lf 1523770)) (node (lf 59927477755949) (lf 132506252353681) (lf 132507057873125) (lf 125355869110316)))) (node (node (node (node (lf 110512261111941) (lf 116560447045686) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 50583239802948) (lf 1957999)) (node (lf 119307817394327) (lf 1107989974287310998) (lf 68725987057693) (lf 16577781943)) (node (lf 106113677910169) (lf 106115691372703) (lf 15772459235) (lf 3277077)) (node (lf 1384489) (lf 128106595147913) (lf 128108608659625) (lf 117657945423896))) (node (node (node (lf 95118293049477) (lf 138550948364346) (lf 95118293049477) (lf 95118293049477)) (lf 1369155863667154988) (lf 7919616087) (lf 1974385)) (node (lf 102814874558611) (lf 833265998702641304) (lf 123709890863261) (lf 17114816699)) (node (lf 11476967587) (lf 35738356162593) (lf 130307766132933) (lf 3178821)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 7315742763) (lf 123155772080156))) (node (node (node (lf 11879587985) (lf 131954818023496) (lf 11879587985) (lf 11879587985)) (lf 132504104607889) (lf 123709622509721) (lf 974947)) (node (lf 3394471143134332141580) (lf 1126004372998013082) (lf 1576312652513886294) (lf 572024230805094494)) (node (lf 99517413499043) (lf 1459212463857270853) (lf 128108608413863) (lf 3309933)) (node (lf 129204361715875) (lf 1712209) (lf 68726792478821) (lf 126455112319016))) (node (node (node (lf 100615985504407) (lf 125359358771296) (lf 100615985504407) (lf 100615985504407)) (lf 12349513892) (lf 16846135515) (lf 137455464104146)) (node (lf 12819095707) (lf 33538661785629) (lf 53332555735073) (lf 17114603713)) (node (lf 8412526037914533249156) (lf 1026937276696404100) (lf 62129454243881) (lf 1753174)) (node (lf 3984766962290204639244) (lf 1080987069898653840) (lf 130307900350637) (lf 139649520484396))))))
set_option maxRecDepth 524288 in
private def p2480750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d2560c26705152afe33b842c957b102422c842e957712c42464ab98976118c21a493585420a7c1158934873b113c1ce8454956f0a6c0d7827e956b1b040c14ab385da252a558c2e711652abe0388098955b009c1d64aab89321082554c66708412a9e1338a0e954b05444a04aa385da2312550c35b14c92a7e13b8a9d8cde108234ac69505110c6618c8a9b81760b5a54cc12b12792a5e1298a958486013a549c23906912a4611c8a7c951f08d41a44a8d86b20e3a545c67b08652a26359878a950f04040674a8580860862541c07d00d52a0630a8a3494ff063c14e4a7d82220d2253dc66b0a6d29e6201842094ef0acc13d4a7582e60a02539c3d50a9929c62cd854694df01bc5294a6d87c6141a535c0870541299e1728a6694d31a2441647498e920eca533c10d0689299628c853494c719ec3398a618106114252fc35b0b1214ea52ec113012528c60328a3094b714e4335842294b30d6c2124a5781060a7a52ac30b0539294e087809894a3049c07948958d0a2252527c6790b56151a526c08305620a7a525c14b04ed29262cf8546948f010c0794a4580e2108a521c23306ad29061ed80f2947f026c0df4a3d80f6001a4f3c97d0d6a19ec4f34a3b830e0a7251cc3710a9928de17183428e971d5c38ac3b30e2a1d2a51ac043043528ce112814303d928c607e80ce945f0dbc2a54a2d8cca14da515c2e9144d28a60ed8218944f09a446a4a2593f605bc0e285470a960f4c006837a944705bc49648e582422392510c083015d287e2cb839187c60e4250ec0830541286e28e869d070616742b546938d260a1a50cc5e91165285e2cf81c0942b14dc33286ce942715e40d14a038962280a508c07104f1060e18a82da82f705ec0018182941f0c041394a0d87ae17341dd4a0b8bc61b3a504c16f0389281e02f804e940b05d40b0800693ff19ec4ff4a03881610ca500c51d06d616742a549ff885a1ad435b89fd86e20eea4fdc16f06ee152a4fcc6270a4615924fbc4e1081e112a4fac07f009d27ce085834493e3052c13949ef8492013a4f6c5f713d7147c2a249e7916e279a4f4c6b50775279e1b2842c8497097c125804e93cb17e44f1c6090775278602f8223009d1d9e36686670d521a9c20f874587660d843a287670e7d1c4e38987450765277e041838308a1277631184db0dc9276e13482e104e5276628c853693af0e242d2838493ab1a9436749d38b8e18e4117822905b12746080848709e5273e201843a939b046402746e780e209d433784228dcb1b9c32e86e493971a3c4e4c3130511271e13387ce938b19a436849c39352270602789bf81760ca416d49a983a626a24dec1d3133126ee2478432937308ac0e349b786d615124dac6230c8d26ce0e9804e936302fc48e49af8a42151a4d6c747076526ae0b6828093530c9c16c49a78652013a4d2c2e3107d268e34d829e934302ec084499f90320ba43f4499d865a0cbc027499b85b6266605d804e932f05640df499583ae0b724c9c4c713231024217498f81860eea4c6c6b90d7e226a4a4c0bb0652252238bc7170e9d24f618b893c9317136c37149898fd225c43f6498781ea258e16d82dd01f2258a4c2c241009d260e350880a93030cac14f45bf83160c9c14d41cf83f607fc2df81ce92ff19f4217497d8d6a1adc1dd497b8f7e1f1c37b87c892f30bcc17087ea92ef0c8c192804e92eb071c09e81c892e712642834971862a0a7a4b7c18b009d25b617b87a892d70bdc1a4496983ae084a4b3c2f305ee1ff24b2c25102d207224b1c227009d25860ae81c492bf14742a2495d82be0a024adc6110a8d2566301854692af059412881c892ab063c0e2495387061a7422849518d4a253e2f786ce929b001c206843092971aac36845638ac61bca4a4c29f128f19cc16d494586d6152a4a1c187054125061338276927f14642ba8538927b0c64027493b831624ca49cc187053524de110893581f2013a499c31d053524c6123818b038d24be123804e925b0574003492b8392071c09e81809253102c21749278cfa10c2492c699089d248e1c1856a9243119c058491f87e20eba48ec40d00d5246e37b88488e5b1d8c3964919901e169c4094917856a0adc3e949158bfa23ca489c7690e8d244614e82a102060232487c3590861243625d842e921712e4217490988121142483c49b0222140a482c6b90cfd240e1888288920323e447fc40d0cfd23f628e859f0acd022e07e8065011523ee311864891f3058c0bb800691ef102422748f5898e1b62479c60f077523c625f84af077523be204844a91db176436748eb881a10ba473c54b11ce151a474c4a30da1239e1e9837a91cb04cc02748e38b062172470c26b061a0a2246fc6930aaa2376336828a91b709ac14548d98072086a08fc11f0262013a46bc49f0a0523560a6827291a700e403148d182a609ca467c6650aa9233628c85549197099c14348c98c0e05cc2a348c782a209ca462c26904e9230e10d8217027e07b2460c4b7077522fe0898344917b0004002817c9177103c22a48b984ce09d245bc4b1116b130c1dd48b38d561b3a458c2d1042d22be35d86bd077522b6096811d009d22ae0ad816b000d22a62d1818f038d229e25a88a589920eea451c8270af620a2450c36b0859227e44f88890af6222a44fc5870aea224244ec2390685) (ReplayFast.packedGroup 6 0x105c2678b8b0b822dec08d8a950d8e105c2678b7b01ce042c5c585c107162e2c2478ab30d8e105c5c48b850ae21e5c41e8819106e1b240388973153e0f840a58b8f0ecd2dee5c585c1091e2acc3638417099e2dec1218b9b17011cfe389873e96f72e2c2e0848f15661b1c20b826d06ae0afc5c48b790ae216ac5bd45c18d8e105c267826d0256094c01c8b930b812e2e2478977127a2e324bbc6c7082e133c025812b04a600e4074848109960edc1eb88b111851d7656487710d8e105c3bc8b4f12ee1d745c5824317312e6e5cb804e9733123c55986c7082e133c0278777172f02ec16b820301d12e56559881897171b1c20b877912ee1d745a786c7082e2de45aec48f171925de3ae848f12ed1d763638417099e2d3c12980230072170603183cd09961204074452d891e105c363826d0e0e133c2968b8b04aa2d743ae8b930d8e105c12a848f171216b42d08b850dfa17025c9c12b004a0afc1ab475d891e1d744bb4b8d95661dda3aec30b091e1c1c2968b8b0d8e105c2678255025600e437e875d01d212045bf88b097171fa43c880711282052c21084250cce0d6436685d90a661fdc2d3854e96bb1c1c29686c7082e133c247826d04aa2d744bb8b8b057e0d5c0738b8c9723052c5c7c5d904352e3612a84170d8e2e1412a848f1712195c10d814b15662a7c038879697171b1c20b84cf16ba09542d68b898d8e105c2478ab3170a1e5c40c807112821084212814b0cce0d6436685d90a66153c41c4b85899e2de4071811b009e074c16b4b738bb21b325aec2550256234a4bbc30b127a25dc3aec75d14d31a0c534475d956616f646588188a5b1c1c5c280230eba14b42de87e8968b02ec0744b2182a21fda2dec6c7082e133c24787f50d122acc3f5801d16ee132c1ec83d707a2099c01387cb00462d3c1c585bd0fe603a45a280bb017e1fe402780070b06077436482d90fee19e426a452d8e0e2e1401180270eba1b1c20b8b4f012218fc1c5848f04aa2de437e8b5d0a5a2d142e0cab3106e20643e8884110761a9458185830d9a1b240d285d91072052c13885a716421092296cab3103221045b9883504ce1a9436f84030d9a19c42e0852c970b2e143f48b878d122b022dec63f08061bf43ff86a50b792e1638386c7082e2d3c12a84cf11a61d745bc80910dfa2d745c1c48f15662e06560881896f32ddc5bc8b7f87ae132a3aec0910d8e105c185893d0eba2dfc5a2c5a116892dfe2478ab3103220ec5bec2670d251d7620b848f15661d722dec6cd0ce216f42964b7b906e2064364883896f3133c5bb84cb07b203a44dec9bd042d2dde23f848105b52dd6343868910411d764bb86c716ba1d7449e8b73906e210426d883491a70fd44694b71809e00e4074475d86162bb449e884089a7018c1ec803909a514b62018b670ce20f1c29685f306c21d0c3ae4b6f8f662db61818ad896d705444ec4b6984ce231a5b3c403083d2d5e36083ba96430d642a74ae581ca0b72364c68904ce2b943648941084a108429986670d992b963698b190a6609ca364c27108362b9420f86c90a5a19c220dc66b083614e257ec07d089d15260b4851d0a912b265648afd16421de42478b5706022c0a5afc48f16052d5e5ab848f0f56218c5af882d16120abc3f286c7082e2d3c247825b1566210418a835696cb00845b1cb4306ad2d8614f829d00fe25ba5afc30104ce2c641ac835b111e1b4c46a8a0f0bb21f940a585a90a9d2d7634186870d121eac43e882d169e2d6e2308b59855e28825abc301091e271436886d30d4a17bc3d5888f0b4e23543f282b9004e096c4f881c896ab2d0c14e4b5388062d1a5a8c18b05392d3e0938135099d2c865648301091e2c845818898969b15ec2c9885c96970c2c5a4c61f0dc12d16230869d07062d14265847d08f6112a44ac68311292d1e26d843a968b0f441e683a69643123c1808b2096870c7c18e804e9683099c1394b3f82a605343ee49c784f209d40a689c6967b12fc1dd48e391c616642c087de96770f5c1dd48e391c61f52497c259125d2ce61988333009d2cde04180b2966b008405a4b338c620eea598c02100c52cbe31483ba965b01cc53c4b2b80e609d2591c5a9163f17dc28f854695930c042478b09163e2c8c37e87d30b522c2c58c814b06b22b242a74b2996121dba593cab30fa12c96559879696472c7c24786fd0602212c0a98b0a964317a43694b1f891e0c0458ec6d3163717a43c34b198da22c5e333841e962b100c21e4b138772132a588c021009d2c3e1f1864c961b05bc0034b0b938a09ca584c301138a2352553c14d154d2c1e344828a89ab169c2a244cf89aa0ed42674a09803e2822582c66304e92c0e35286d0960314745704aff939e21e257ec48f060201c454e4afb938a09d257cc5d303cd2bde0ed83ba95eb05640eb821095e7075c0a44af1817e03b2577c025038d2bb635286e295d700e409280f28e871d943a14ae9831e2b9e01381c695cb12645558ae38da61b341388a2c95c31a5c316856495bf1a5c292867e95bb03b4074847d07b2132a49dc2ad12752b6e2288453081e13ca56cc073153b2a7413a4ad7898e2b562198435081211ba569c49f0da12b4617b8852959f01b413a474f8e9e0eca566c07104e92b2e0a8858b03512b262ec86d2958f079c16f4ac58bb21b62561c26905c2)) (q (ReplayFast.packedGroup 6 0x2d0a0eac1d517030c0c2518b8e83ab07543b64aad8d3a0e0c2b24aa387062ab24dec69b0d7e1bca0eacba90ef20c644de8b81175e0d5c1568bab0dfe2ecc352877704d20bb455186cf04e601c42ec814b12ee03cc0768a35042600e401f81d4976721043d58bb180e22a8a5d7cb43175b00e40794bab970226f43bb8ab31546126403887a097032ea43bc8319062a2e025d4cb870ee92e9e26f89138766244c3ac4ba5803206fa4dec779063226f4157835715d62d0a5cdc6230dc12b0634f867e937b1de44de86ff0eea29a456041d5973607540274ba38b1e165444549bd937a1e025cdc0bd01720eec0038a05172f076410949bd937a2e6a0eac1d503a20eec5bdc0c1000d26f65cb831916f626f25d0c4990d992e5e3bc831906162e845cb8776974309a435582ed173f03b405b82ca973b1aac17686ce973712645c64b9985da09d25cbcaeb127924de02f8936972b0b0c14e4b938a4205225c5c66d0a6d2e26043829e97032a545c080f30086081c1dd80c305ad2e065c08b7b96f603ca2b1c56305492e1629b866d04ed2dee0218b7a9703084c51a821b03ae076c01f8007077602fc36182da848b095c122804e96f3001c5abc1d705b126f65bc8aeb137a010c1038b56937b26f40774b7b84162d5e16b82d901862d5a5bcc21b0072086c1098a35007e074c0eb81db009e001c1dd80bb00f2104c03548d38046234a5b7c359083d2b260ec81488ec3184c2ff83ba8e8f0fcc28a4625876618943a387690ec11cc623483f10a291c9639887630e490c6656483190ee126263f682af050a1a84041898896db046c027431986322e025a2c6a101120a7a2e0c3d707b2085a269c30315f5114e0a582108633114c18c84d3164a1702506c083089923c613881a88b8317045c487768b83123c2e08ab316f61dda2e0c48f15660c54257848f168600e42e0879700e22a7c0a5821b141a08422e0c315168600e409784af055e142c0748a31015d134e18c88f1168a0c642e0822111e2114c2478b6d04ae00e442784d30d82076c19582dd10a602fc3b385d90bc60864502884a96db114c247804f0652134a4ebc9d70acd2d3e33e867b0bad170618c88f10b822d165928a95105d2c962478ab28b830c6422984af091e17042ec8a0d0ece214c1958b39105e00e413482ed13e208423b3c6a50d9917062478b7909a72acc417431988a61de42e084d304a6090c247804f16860c6431f86c7164a1c243b3869b00fe0a7a18cc24304a61b1c20b804f1686123c4e1831916ee19e43518a0d0402132c1e8854d0f06178c36649778f1e05443d144d38ef21b1c20b8453091e134c4bb8b45164b0abc3b3cb2500e22bec17687768b831de4229848f0b822d3c12a8766969f114c3bc85c10d8e105c247897716de2db43528ab3107a1f4436685d9170a2d3c1578356970b20dc3638417091e1e5c0388a9f155610940a581510802100c1ac8a35107220d4265854f0d4211ec2d3859b070e11c42254b6d8d8e105c2478b85169e2db25c2c357055e2db65c286fd107a2db43d34b8590822db43d54b8380e22bea5b7c48f082e1b1c1568b4586ae042c5a78ab3155e1e5a4bbc97716852b960388a9e8b831b1c20b831516ee132c1ec84d30486094c027811b168916f60a8888a89a71b1c20b831516ee09b42e08357055a170426583d907ae085c51a813f079a2e142de817f09a6086a416c6070a9d134e00584d288a72b242298770899f0c0c17687b488a7133c229848f105a2b945c3881d0f2a01c457d830305da1ecc40c8b8917152db603882ed15f52b9641684cf091e1e640388b6d15f61edc17688f1105e2a7c0ed86c10842052c572866716e60862416c4cf08a6123c4168b87103a2e543638417169e123c5c18b6e971f01cc57d4b8397062e2e47886c103b62b945bc82110bb217ec2ff814b1052297c4124b838486094c027893d172d2de647881db0d822b9410b482d899e114c247884316da1edc4788129156620bc0ed86c115ca20b410c85d90bf617fc366884f109619942c9835b0a6920b60a58a9f01d202fc502884b0b1a0d6c3a2c41b083d133e2678ac90ee11c5e1d987170e4d17060958b84899f123c55987770ef21b1c20b84cf0b822e2c1298243009e046c5cd45c18ef21d143638417099e09b42e08b85025600e41ab8b7701d20afc26580bf15ea0f5c51a8167000d1d163bc86c7082e133c5a785c116f22ddc01c84cb01d20f3405f84d3002e0f5c00381d7042d17064bb893c8b7b03a410d80bf140914b630381690a9d114e564848f07161de429685c108a620b45c187fb0f2201c42de88f10b7210842128667080a1b342f187449707123c2de848f15821e54478807115f60bb440c8a9f17062e261298243009e24f405d82d703b623c25c1c1db0842052c109866716e50ce602580490671114e3b88453105b1bfc534445388a6123c37f8ac10f6625044164b2b86062caa5c0c48f0b7b2db43b64453970616f45bd444d889a19dc2294b7b91e22a560ed89738d820b624a0c30316051d9e559883c8ebb1a741c184528b7b123c55986c7082e1d74185893d0b791d762348b4f00460d2c05a45c195921de4296838b091e1d742e087e90ff61e4403889410842109433384050d9a14cc2ee87458bce1d122e0c48f0b82198434487950d9301c421045c18d8e) (ReplayFast.packedGroup 6 0xbbc4258843109a213c3f6860702e63202391c5e1022f1d543918117012d32ce35582f111d132c63358556995f08d40d34cad89321e02655c25503a932a624c8766858f0b1c3bb4ca7800e329601f80f299471a7c29281930acd0b1e163876a994305cc13d4c9f8112013a163cc7d058e1df464b8c9d98c61dca64bc2ed0ee5323631886f298ff0b9c1768804858f31f463f877d0d5632341638c970da1326618986e0858f0b1c64942cf86260b3a64ac7070f010b1e64c82ef19420b1c64e86fd192a272c64f834b05061d7e0a581a48be717cc1d9c3b30ebd0b1e17882ef067617b43c386fd19461e2c163874f0e6608fc0d342c78d56136423c82c715d9328e3418a690f921ffc106c20d01e5328664c82ef0d5616ec2ef8c9d0dfa325434186e106160c4c64fcc9f18aa1fa264fc25506ae0a9c644cc891049325664a888e993b1fec64dca751115326635586cd192f1264649c7810e0e1e1a646c4190ef132162f085df0fda29d442544198d560b9c36786d109320f2424a8c85012a10643c087870df61e2c341830f0dc610f45d34c858d5617842dd85df190a322c6468c93192b29d43ff4c938df629d43fd4c8d98be0a02645c88b10fe1bec4474c858d060c3c3704c7f98fa31fc642877c841b00e41538b430419321e11986488e970d5c5a28a96894f1d2c25349a38642268a642c6ab190a282c36786d10bd212643c18c8d18aa321c6454c8d94ea1fb2106c283041a0d5a642c779191a3212645cc8b190532462508c8f8bce1b32646c2ef18aa322c5838774991709ac644c28102e61fa2643c68914d21bfc4114c858f061aac2f186cd012a107462a85350cda197c641c28b0ee9320628e859d0a8d31fe11d81a698fb27a43b74c7b88061a1c21e4c798a42153263bc2350ff927a64f4878898eb00fc00349e993d21df2639c30f04760b841a14c71907a20e4637c237029e16540d14c6d877618244274c6b9026180c4074c458c163112634c687139d2f7e11a8bde98cf1fec30187f698cb31443f34c6384d22b32630c15104ed314e11b823b0fd927a64f48776970b05445c24c4f854e09ea4f4c9e90ed5311e13482e1059530f61728111068930ee51a83ba9873010c1dd4757987a1d5a4f4cc25012a01bc6298c47189e30e414089e918a230ea4f4cc610e021f143fd80f301da25740218171041e001c36c80c113d1318644187bf0fea03cc3058c6298bf1fd40b9887e98a30c3c51b4c4f98a21de462a89cb1851311e6238c490b2a313c48d4c5398a6316c62f8c6098c71b64021897c98c31de43818c55139620a262fc6db09f218fc3878c5518bb272c3ba4c5b8226025a629cc5318b31de462bc6f90f153156153827c98a730fc628c595189f08ec626c2811897052c0d14c498df21c14443491b9236214a623cc4711321c044434c478dee1bd444143bf87820efc2124c458c22222a621c74306c1310611d8346987f1e2c37a8786987b10841e284228eaf1c543ab84a898772124380884e98731c143818882986f309c26f4c358466068a619cc3110a61bd44274c318df21c0c44c4c2f902e1be44024c2d8c221b62615c75909bd30a640d87051045309e202847508413096611877288f3101424884d908f1308e0388094984318443b84c1f86b2005260ec30f0dc5306e1878c04983314840034c178c461a2c36f45db8bb6146c29b4c1585420d2c15244d586ce1352609c3670b3a1512608c00f02f90996026804904c92c8635a85fd0db1299e1878a668ea30534590471387ca1c4c3a84c0f8d620c3c4c54c0d829e14da605c113021a1efa604c22b0331301e358898a980b1ac45cd4c0386b614e2600c51d0c9a17642a28bff86b20e324c5c68d13152e6e3458b9a97fb14642ab4a5b8b220d6c52d4bfb828219fa5fcc0ff020e12325fbc5970351278e4f187fa97eb1ad435b88f297e7185430083ba97e3179452f46eb889a1144375867d0ac92fbe227840f07752fb633e844a97d717643264a37846a28da5f4c3df07612f9e11b864c97cb08e43264be397c61ebc17187b497c70b9417c87ea97c301241314bdf829e06a25eec6970c62159206ec49f022203725edc87f0b1e1f6a5ecc0fd00ca023a5ebc03904212f5633d842e97a318c429185d6930b093c4c24243862a0abc5e9835704862a5c03f8bd097a7093415c835697a30a6c14f86730d3e0b640eb8198979f075c4b983ba979b2a541dd4bcb87e6018a5e4c6c309192f1e226844f0d3a0e1a5e2c51f0cfd2f0e01183f500c52f0606186c30305031e36180c703052efe5de85c1042e0f542194bbd87ae0f4c2194bbb8d861d8c16d4bb981760ca416b4bb786562ed635f82d89577006403140c58486094c54d4079881a01e4062806a953724f454d804e935b19ec2184769816a02ac22d808e8ecb1eb40a887c08ad315a433a856c8ec70324003475b8bf60eea39ec6b715751cee39e873a8e671cf439947278e7a1c9a390c73d0e411c6e39e871a87671d6c1d947198ec61c62394c7650e511c763b2871c8eab1da44d6474d8ed21d523a0c7690e811cd63b4873487671d341d94b6185622d8250cc2fb143115262cf85489577102c55d4a298c0228a25d9c57513b1272e13589ca92cb16a44b24931855a24c24dec32b13792be61148af8975f188c4664bab907616044184b8f8042))) (q (q (ReplayFast.packedGroup 6 0x14642bb8536840300dc00080130016080410482db00c60f7407180ca9777041c24184f281930324002800107722eec6d382dc8afb15f467b843c9bf319d42a34df7831e1a7c6714d9b84b2366a6fac611043537ce18a829c974b059c5d249238d422a6a012c69f004a09641238dec873711541cd844e804b063c2d28025124528262d58a08804b19d40c785a5004927ae1b585ab13d5338e2cf8ce29be30c2c6034def9262062c1238def001607026f7c04b005624c26f6cb43168a013a6c4cd89005607126f5c18b064e0a726f4ca9b053d379e12c8019039137962be8d7d8c4635f26f1c5250312159a6f0c37d0865377e208808708a9377605f80f09bb715dc5fe4dd99ae634aa676c4db19d9040e15081030539375e3d4879305ee1e626eac4150cfd374e2f281531b4537462068dcf915609fa6e6c4c509660eea6e5c431085e0f441be4dc983160cc414e4dc7849e00646e2c1670391370e33e84329b8310342194cb1996210f26dfc18f054136b66d6881505d21ff26d6c2ed05de1f9a6cbc5e913a92a6e0328d96804b0a740e38025168503f618a829f053a062c0c38dad049a09640278a9b01fa2ad40f34dbd803e05bc0e44dbb879e0ffa6dcc6a5173536de2f189d49b6b2be43794db38d720b6a6d8c2fb12a136be42682390ff136b65b683569b431a346d04dab87060eb26d4c3131809369e11381e69b4b178c6d1c5190ae614da6cfcb431b3e013a6d0c6230a3215cc2aa4d9f810a0a7a6cec0270391366e01281c89b3301040754d9781fa02326cac567073615ba6c9c4670869242e22b890a99e733cc0034d9183260a826c7c55f070d3636001819894f3128c53c4d8b85c20d120bfc001000a05fa6c4c1c100b607126c3c07300da1e726c2c30305ea21426c1c6a515a5360617b8d7f84760d0a6bec68d09b6154c33286de940f03d4503456d8d3a16941c1856c9af71b0c1dd4d79844e08ac0a44a7387b629ca15ac2b504f935de3f4814d0f9d35d655486cc9ae71a9c2ef86ce9ae317bc0a98b8b141d35be2f783011adb054c6b5c5871a4535a61f1850085470ae412c82471686013c03f82a29acf01ec4904d6581061a8422d89089a5b127c181806d15f5125e24b8d2c9ac7054c2f78d61941e19a43674ccd8d3e33326afc5e50fd5357617a8ad989362b624aac2b112a9356e08284f09ab302d407b80b09aaf14e429b83c706bd355600d80069aa7063c34f82b10539354633688c69a9f09cc33685389a9b166c4af4d4b82a214ea65bc59b196d352626486090db1351e10d82110bf607b25b6c12b16d9351631385230acd350e333843a9a83147450d8cb515592c062cd8b009a4f349c3674cc98706332269fc0bd091934f665884389a771a9c2f086ce9a73044c1a44d379a4a1b4269ac14b0a951bae1c186ea9a67145c29a468f86221a3c4654d318cee10c2697c4931a5b1aa43684d2b8da21b3c1e484930e9134a608580aa9a4f199429a4d25891e10ba691cb8b04e52dae2f18b6a9a43344429a4d1f84762b2a68ec3590865346e2ee86a70d9d346621a842f06da345e2068006936b0f8c2be89b49a2b28143f54baf8ae61a2c5d74d13891e1b42688c6650d99343e0b880069a1b19f433a8a609a170bec1a14d098d3e064c1524d078cae1b62682c14b0501340e1f185049a030bd41a248cf919e2e6a67fc14d035133f62268adb020e2d1267dc16504f533ae675854499f310242164cf78cd6154a67ac5230cfd33ce218800d016133c6258842e99df0db42184a5380da294a676c43b0cce262a675c01306f533a61f185970c95339e07d84f097ef08dc5fb4ce584762fda671c51d0ad533861dd83771405337e21985430db125662d4895899bb119c2184cdb90321aac4154cd985ee0b9c40149ef844a27ba5bccb7919af02fc16d49ef8286079a12ec25d13dd33561f883b099a726b41e88bd499a301b4667c2eb04e933361578b43053a0a7c0ca89f499970aac1504cc98d42020c4844cc783c60522662c36b124e152a661c68d09b61b7a660c68d087532e62f78c0c996b08b40cb4c9d892a1b4264dc5e90d9d325e043841112a5318e20188c98d1a2d1a349c26b06261a4a08bc1170eed1e9630287238bee0eea163c4130cfd045e1638c7d022e1df43b585950f0e1c8c3d28c9718c6232264bc2ed11931c1c40647a58d56325c65e472398fe327220cc4a31605045e3be8c7d058e16542c1858f0ae2106408b87a30f4a1e9c28e88c90f220bbc3914c8989ae2bb2391c6fd0e0e1eac3d0820d89322c0a08bc58f0b32160c2ca811706761aac37e8707041a322444387f505de1c8a644c6ab09321b4417787ff18aa1a0c3f489c984d6272262fc2ef1605083638381ef041a2f6c42c888118be181c640420d94ea12640f786fd111e2c0c17887c113960834644411786761aac64d87fb05de32f43fd82ef0d5632cc36786d10be2178424a81168e472c0c251849509421c8c3674419858e16542c185990b1e15c463e8cb508321e8c3d287a70a3a23243c887990d5632e462887aa99731bec65e87a0990b21641c18872883331f4163858f0b32160c2ca8cb50d561b4463e82c70b1e16542cc8583196a32e465f84a3092a128420c8c85022d32fe3558cbd89321b4265dcc5b0ef132e62c785990b06165465a88b2996f14744644cb585ce) (ReplayFast.packedGroup 6 0x18e23adc99513c22efc5f9875b112d2efe4f081d71cc2085c5df88971cc7091405d82d7126e03a25dfc6b91cd21e1a4f0c99503ae39845df8e630b2a08cc62589e09cc727840ac876e93c326540eb8e6113c208625dfc21713c32fcc3c4496b9cba1e244ca81d71cc239d44b58db70ede25747318e4713c214945df81490296085c2ec8ba306161544741881311163a3c36d86a50d0639ec57686e11ca6352c23a851b078a1892747c813061622645db88cb10513a0e4ca81d71cc239d44b58db70ede25747318e4713c214945df81490296085c2ec8ba31cba07bc0688e83101e3a3c40b8bb51c222012747c6db0e161a0c352830b058a0cec3b389d5060e2bb4370873908ea188472883c50e293a3649e812b01e53a0e4b58db71cc21dbc0eb89951cea27842928bbf0292052c7318e47042e17645d1830b1d063a2e6c087789d072ed449e812b1d0639ea744c5e30ecd398e73189e09d0f2edc3854bbf93c20c2c4b58db71cc21dbc4ae899503ae39d409e8193042208cc5df8e87104a232e34488ca9d0f163c0a881a2977f2004146c689051927867308e5d03ae2d5c16b86bf0176278409e8211018a091438549e1932a075c7308e7512d614945e784c516ae19ec6db8bbf05ae02ec12289e101e53a1617b881a93c319cc33d89e10ace2f5421983a30b6d39864ca80431cc22f3a6dbc18915e52f5e17b89d492d739744ae81d7132a2f5c5ab8bcf05ae19e435f8043147202ec4b589850f9a1f743f28e851b6e1f8a742c99517ae2f3c02181d705ae02ec4c2896b16ae19e451c8e5d0422391c740c14b1d0136de06282450fa61f8417b8db6930b261457a496b83ae2f5c16b80bb16ae19e44ca8bcf147239744ae896a9ca7085c10885d9029614da4b5c043098a19ec0798bbd08662efc085821906b20d9411980c5048a052c729896b1cbf223449f889292d725ac49f8e51112125ae407896b10952f5e7308e5d17ae397c4ca81d71cea257473182170422391c2ec814b1cd62ed474287089cc7075c7308e5d126e031473182d31cd21c44742c4bb01e5397e7308af5049e24dc1108e5f1cc539b61858e710f9a1f8c73687d29ce30c2c3b981511ce222322dec7e10b7a204a738cd81109539ae1858e6b0fba1f846d187de9cd739ac7388e7d109d39c67388e83891e03ca735ce6b0fc539ee36686650d4a14dc4474bd7932a075c7308e7512ba24dc5eb82111c8e052c54cca9902160c2c742832b1cf61f343f187d31d061f3a73dce871cf6204c42788291d070bdc5a04e7b9d063a1c6208e7a9d0b042c1858e811d0e3a1444c88531b02205a743c8511882225a742ce810f0e36e4741cc4110993a063ee87e30fc236943ef4e7f8976145273ece7b109939e644c88131cf2213a73dc805144a212a735c851112e08ec7354e798d1e20a273bc7e10fca36e43ef4e7582c21d8410c4e719ce239cc73a87e30476225a73ac2f70da539ce409823b0f9939c67358e6d101e1f34737ca13102139b617b83429cd71f8c4468a13112539a60eb82d905ba03fc7308995048a391a51cc1610c2628e2733c7db0476220a732c6a51315162631f8e530b121f72731c1d7132a03bc71c84c5077539860eb8995008600e41dd893d133a149c71c86c101fe270c19b8d79045e083c2eb4bd783ae26540ac8af517ae010c1dd85271c7235e472fc0ff009d39764ca86b91cb7131c72ccbf30db1395e4098b9b102115fe40788250d1e212a2b9c5731cae22242bf888a9caf15e42c588908ae71f743f085730fbd395671c83ba9ca7394c2c5859710b5394e445859110bd39462f1853a885b0d94262842c9c9f19743674e4d81da03c4029804696270edc589499581861b0c4ca46418d5e136436f86410a01392e1a98116976b0c6c5da4e49862e0b5a723c75b042d391606180ee9c8712642124e4182c60a0271fc03f043538f636081e1862e078416c4e3b8b1e069271cc6c105b938de0e982109c6b1b0c06182da92e717344b94e33825600d40794e31891e1d9a717c0ff019d38b62728afd88222bf2578c12915e138ae4478311104938a62f68e27893a1b4a712c103053a052411383349c470abc14f4d0f82be343a579c52502b22bca710cdcd085d334e6698e1a8eb718343ad4e1f83b617ec31385d69793030c5e44e1d8cfa15126f7c9270a89377e4db8ced86d6119c4934cc78572008405549df8d42277a485c409121518762938cc68c2f185c1db861c96d71a346764025855a009207ec2ad01f928962bf8b6a8dd71a5c3754a09941228924efc46113bd35061568dee99a316746a04c9d8d5232725d2c26919a1037617e80dc972f17fc5cb40c98d860322550c24f174915de2bb8aa09b7b16ac6de4dc98d363722530c6a114c129c628e8a7088f31abc23c4c138a3a304a26ac60509a92a0e2088a8293c72fcc4f149878092261a535c6a114d535363508dde9893180c6a6491b9892246a633cc4518cd2f4635d8bd097bb148c5ee4e1b8d8235ea5cbc161172d38663398675044e08bc2eb4e1781e603b401f8e15817e001a5e5c039179533562348cd49c27050c0cc4e118476068a707c48f083d383628c85771805382e0b5827e9c1335640474e0780b200b2702c1db05b9380e02e80289c030dac2184dff87c60e326fec93d05b137ee24c82f71705369e1e583fc99ef)) (q (ReplayFast.packedGroup 6 0x288c5048d889d6b2b1429a4eb3890a19fa758c5230d82387a757c2ed14153ab61a9834f053d3aae22c88a098c3198c6304ea9895e103c5e44ea780e209da752c58b0a6d3a8e09680f29d43319c3fe8607112d3a7e36088930ffa225c2918e1e9d3b20ac40f84c70f653a6e1b584349d331fc461688689d2f131c3be4e9590de37343e34d578cbe355a6c0c4111b01362e1878d8a9a6b19843318071148a09dc1ac8d349d270d6c522430d84720b8c18683429d1f04445364e8d80e62b0a526c6a114993a1e179889c9d07004c1be4e81849a075273ec5e3174139e624c8b829cef179c3694e75807e03c2738c3590a7512962f384a50da539be07480090059333e1348cce92470a74491829a9cdb0abc09383569cd71ae436c4e69880210ea731c143032d39860b689589cab127c71fc305160538e603d82a09c57053413c4da3855609f252bc6a114ad360605f8cd7052201aa69cc2351a712f3e1ad8b18977f059c71f4bb98606360a53bc16514ed2ed60cc82a4972b05440d243378db60cda5bec1031bd6013a57ac2fb15331264369445383ae066c22986bf1c560b62509cba30fc1114e229863f172a066a229c19b179627845b981d71cc2114c3b9815f043218344148899109e2656188828c930b1f943ef88fb0fc115fe43480710f45066e0eb8e6108a6066c5dc857f048a183410b457f83ae066c5db8453076e1d6c36386350e160c542bf419b88a60edc0eb8e61033603145da82170b82183431a8e8d0aff075c73080c5042204f422985c1046215ce5b680f28337114c3ad899503ae398473a819b0ae615fc49b8a1302b2261410c80bb177d284e0cd876e8aff075c57a8217042218340a08e630fc115ce0cd84530eb61b1c4ca81d71cc239d45ab82d70d7e02ec4c287d30f9e1f941888573042e08443068e808ae7091473b419b83ae067c2b98a13033615fc5ab82d70cf21afc05d8149048a057c73c4a138ae6114c3ad899503ae398473a8217042218340a5815f109e39a4409457f926e08cc2b98453132a075c7308e750afe08640a58a1313b303a405d82448aff0c2c3068e708ae725742b9419b843e066a2b9c75b132a075c7308e750ae62df454c857f02a220044ec8817062236e24ecc99503ae398473a85730eb62df40cf823b0d8e1afc73682d88aff15fc407888f0d7e0b641858d808ae726540eb8e611cea1d6c2b982170bb239f411d8e8313b115ce4ca81d71cc239d43ad823313b215cc4258a25109915ce3ad8e61132a075c73a823313b218fc73444538eb626540eb8e611cea0eec5e78e39061602ec2298219042e052c0af8233018a09142b98e551426368c73e4a139122284c4454da39b022766737880e8ae7075c4ca83bb1c7202ec7308453042e091410c815f130a149c5e7875b1cea1f847318bcb0f99114e73081d7132a0eec71c80bb130a1d6c73a84530ae627643ee87d3018a2dcc1088e6b0fbd276673081d713b2057c10880c508a61de2143c669050d276673081d7132a114c73a89d916fb052c10880c51096054440249d98ae6114c4ca875b03ae398473a89d9100a2f2c73e49d98ae626542ec8e6103ae2f3c1858e7516e60c544ec880f104a2df444449d99b461e122b9c453132a0eec2fd85d91cc2075c71c80bb130a39d4445884f018a2dcc10885731122052c4ec4453932a075c1dd833b0bf61d6c3638e87132a0eec2fd8bcf08a60c2c738c28d1051114e4ca83bb1cc2075c71c80bb130a114c3b74e638fba1f7c7318e6b82963692731c30b03ae05246bc819b176e39da54cc88902a22042229ce55067626541dd85fb0bb239840eb8e39017626145e7875b0d8e39d47358e63153224dc2294e6b8bf60cec0eb85270d8e057c0a48d791d0e066a731ce711cd539564ca8bcf1c570c2c14689e10ee92f2e4f08b730eb626540eb8e611cea3954731814b02a2212c17b8bcb061638ac35f8b569cc7075c4ca8e611cea1d6c5b989e11caa398c7478e6985ee2d04414882505ee178c73486ce9d1f2dcc3bc4e639cc2075c4ca8e631c8d39566db876e97970844119834293c3075c5dc89e1048a2edc5cacb730eb61b1c38549e183ae14940c9814902be1a7c5db8b731b6e26547308e75042e391c5ca8bcb070a16dc65189d313c208bc684829d01060b0a5e5cb9503ae39844ca8525032636dc7238e750d3e16dc2b54b95932a075c29281930292057c6db8e611c8e085c34f8bb716e62f2c1c1856f13a6278433d822f13be2e525e5cbcb1caa075c292869f177225ac7308995000a105433f8e8f05a603c2747c69f03260014684829d013a023272ac1d7132a17040718e549797075c73082170d3e064c292875b0d8e25ac4ca8e930b823a3c1dd86c10b8e270c651856f1d2a0e7c5e54e95932a075c7308e751b6e391c74985c10776085c2e385b719453a4e73080f29d1717040794b7383ae39844ca8e750eb636dc0628e471d263a2c079848f16e6085a749cbb50cca1a9444c888f0fca162c7294e919d1626540eb80c51cc225ac3ad86c71d1e03ca406c1d510193a3e2e084ca9d17075c0628e610422057c4b5875b021604bc0938b6d062e2d5c3518e8b101a219c55787a09d17085c2ec8ba10ef93a0e17b8d8106162d5c35186ce9cf71a344054e698d460b641858e8a977f0f5c07749e18d821afc31c42238446) (q (ReplayFast.packedGroup 6 0x26a400383bb009e3aee2628e329c07133c3ed8ec31e85355e2678cbb0d061f9434287df0d0e1f6437e87e10a3a024434084091c063c543e88f43099e1f543ed809107c6164c5598b99891e2ffc56a4acf8d0e1dfa267c4cf19761bfc77e4aab88ae27f467c4a6f807603ca522c6830d0e21f444a851d101b1a047a346c986ee10c2267c6610cc6133c03886c9101a29143df830304e929160388aaa901b2b3c65d8a45159e1b242678cbb0df229bc3e346c99976133c3648d5700e2198c40686bf1d862e6441b480d80e21a2419d826d0cc63aec411827505da0c0441b87f50132060c08580bb152e2032761c0711d7719845554d5780e21a0c3308aab110d1b2636484cf00e2355c630888c9aaf3cfc56746c9959e32ec3648a458df22212364cacf1976291436486f910c21bf450f8896948b1a1437c88928d932b3c2678071082e1a243438cbb01221984331859d0df220ac43d8a1b070606545ee8b6d04ee1b24522814b029a123c1ac854f0ffa27a43098bc107752b3e26780710d06226c5678c61111d2b3e2678683110e32ec19d8acf10c62c9650f8c32959f225428e8f36899f32ec0488efd1d861acc35f86bb0d7a133c433886f077634b43dd883305da19743318a2b04e62c9436787f10296046c2ec8a971469133e77e8ec30d7e1acc34286631aae3d1475d8acf099e3d3469687809e9b1d941394acf9dfa3b0c3598d570d7e2b3a7a2cf4d11253aee77e8ec31aae1afc3598acf1d761efc5d288369d771afc2678f0d1ea52b3e41f8acf0f8d355e77e8ec30d0a3aec6ab88890b1e3d726abcebb1dfa3b0c35f86631e8a355c43f8f57106d355e35f867b1976355c7648f5d1ea23d627aec67b0cbe054429c835908663d6e26288ae9eb31bf44454ec98b32163c42d4d579eb23b246ab4f598d0e198c43a88351eaf05447aac2ed04e53b2634385951d9221d441c845905da3b927a2cefd1d861acc3c44ebb9dfa3b0c35e86bb0d7e1acc34289fd1d76224c4dd883a9d773bf476186bb0d7a27f435f86b30cf63d1475d89bb106d3aee0488ebb1ea71aec35e89fd0d7e32ec7a889bb0dfa20f24ddc67b13762aca7a8ca1f0ef53d164fe80d11d2a10ca761cefd19763d144338ec30f7634b47a84ec399761bf443685951d8621a47648f518df221ba761ccbb0d0a21ac344881f0dfa21b4343886501221be44378ec3143e2152761c51d0642167450d8383155a06540c98bdd16da2c9466b8bc1176e001c1dd8ec315f12c964198b25022d3d3e1c1859d0a3a103c208800707760dbc60983cf0a96002c1d54f4d910234b43e14f459dfa3d1465d86fd0f0d355e65d826d0cbe198c340838b08b20e0c37e88ef1746222c2de84d704e6355c29b87410bda1b2c3a983e50a013d2634386fd10f13d167a18f450b2a3b243c14f458d0e1a143408f45110221cc28e8f469e8b3d0c77e868519763d147a48f4b8dfa22427a4c6870d0a0244340851d1d763d1c7984f458d0e1a147a288770812287c42e836b08b210c27a2cf431dfa024428e8ebb0d0e1a047a28f47881219fa7a2ca1f10ad3aee28e86871c063c34500859d16ea0bb418089b7106a3aec3f94f439dfa3cfc3c44f418dea1f1279fc6f919752b3e1758ace9d570dac28e859d189226dc43c8915081212c47554f3d94060eea764c65f1d913cee2638c2c9e67148433f4ec1898a3b0275dc209176d32ee3318ebb0fa63ccc3eb80711e4e3aec65d8efd0dee1f8a799cebb19763bf434387d908ae1f4c37b87e305ee10247724ebb99763bf47998ebb1846211279bc59d1a693aee343884709ca1a14426868108ae23bc1c188430b32025403687b709763aec1c74f33984632ec77e8f2b1e660bdc37d8f369e73231c4344f378d0e21e44368f358812115c7724f339e5632ec7978efc9e630e1443b8b0110f13cbe37b8f2d8df6225a795c23b1e5316540d34f2785ee09d278fc6b305ea0bcc17087bf0fea3c7c41b4f2595562142791c15113b53c8640f87bb0fe23c744194f1f985a3c7619584c9096a2f3278dc5a115c13c662b88ae117453c5e1b68434997732ec3c04f158d7e19fa701c40906d6167422c8383075a0e9c6778e029e2727f42194f1185ee0b8441f898d0cfd3c3e1b884329e1b19742ce851d11da26da785c2e10fa13c2630a860117920eea636c84f0bf231b2783c6d9185a176458787ee9e0b16642ca885e9e0711642048e009e030bcc5474eff86ca0eea77ec6830f153bee3318ede9df319745054ef7910e13043e44ef586b23b9a779c48f01d53bc612789c29dbb052c76e4eef95360b6a776c13d032d3bae0a68ee9846a068a567c663159d3b9e24784349dcb197469b4ee380da026259fcb3f0ea21f2a770c67d0852153276fcacd10dd3b762ec85469db7198c76cc27302a21e0a76bc23b06913b5633c81690a8e17647274ed388123aaa768c40b07753b3e28e8607136d3b3644982f7109936ae00f83691b553a16742882a95bf1afc56f4ecb81d203cc24080ce9d9305442f185369d8f27442274e8b80863a2a762c96710a20c043f64ec38c263afa760c37308693afe0ba83750a9d36166c287c705ee1eda568cad111352dde5bb83ba9d7b131c45b81db0f5d3aee1ac8434942f288c50b4eb980e2297275bc1670386003421a4a098b3e28226c4c92f069a022414d4a098a3a) (ReplayFast.packedGroup 6 0x133c34186f70891214e6ab86f185ea0b843da44498d8e13e442982f505e60b843e48ef70ffe21044c68db7138604b4127803901de030c05f800702ce2aec51480fd87de0eea00fc4cf0d023bf422486850d12007c378886b104e01c458286f911263d1417680fd10751bc63448775003e1bc477e488190f60bb441a47bf90de0bb4419401f8d121a142248efd099e1a0c3318681003e2204433807104ea208c424856d05ea0bdc17982e10f7e22143fa88370656335c6db82db152a2a0200fc01f0cc62b34224877c803f1a2434284491dfa133c34186810ada007c435884d104e3b346fd82f505e60b843e187f910761d6c1958a9519ae0b6c540c0071386030c0b3824f15020eea2b6c26d0cf219ec35986bf1e222e6200fc01f0ad92e664288c7f105d2d36170883e8adb112415e80710cc23ae479242bd908a0bdc437401f8d12112477e84cf012209b433086c712f6007c2b682bd1036207c17a82f305c21ecc3f488191b6e26745a6881d1732167c7498824973300e46e38007017e0b740ed88a71bb92d364ce80391b6e16941c18bdd1b8e229c6ee80068adb112477e801f0656081426780910d8e25ec69a8efd099e063c376856c840b21141708832803f1a2422484cf012209b43308205057a206c40f82f505e60b843d987e9103236dc66b8007007e059c51488a7185a007c4128e931039081677e8091099e1b1c4bd8449040a34d434084cf031e16941c1856b054a022404385251dfa15b43198bdd1732001c0278019169a093c0f38bb712f2355e41782eb0f6d34d626786611d72210c749884b0b3e147469a4b99899e063c77e86810b4a0e0c2b68bdd0ad618cc29282a5010e0224003804f003200d45a6824f00be079c5db8eca969b01c426786631496070a4bdc68712f6211a102c84505ea0bcc17087bb0fe220cc5db8db719ae0b6c00380c31386059c57b824f0c2a236200fc1670b4a007c6e381c9038a087c02780bb05ae081436c44499dfa133c32e86810892355c3428689104e2d3444486f911263d1407e883b05da282c7a54b4d9aae1a142248efd1e96355c3428efd08921a2441388810df2224c43b8681099e3d1407e883b05da3c0c42e80910cba2d341f18b990da13ad62fe854c90ef1a1434388769aaf1a242248efd0de21dd256bc65d0cc609cc76e86ce8de3133c340818f06420ab414e44498ef21a1422487848ad31aec5e244498d121dd477e86f10c5a133c2d18ad708920bdc32e86630d02063c68185670ad214746ab885910fe163413986cf1b5714cc1c74d5788120bdc34081131dca111c1528d4586160d12378c6890eea1a042678efd15ae063c204844905ee197462d8883141621fc2cf851d19c639742b386f11dca111c1524d03831e102422c8c9707061694225856b17ba13a429280071b560eea56bc44905ee1a1c77e84cf0cba1a045ba8873031e34b43de88b510ea282c43c85a30c5a35142b48567070a19f46e68393885e0e4c21948b58d023c341c28ce288931de43428efd116a112437a889288933bf434484490dea20aa224c4cf1dfa2b5c20485a30c5a02442248681031e35142b385690cf21bd44428113160a01b479f8345085e0c2c22186f295af1a1c37a887a88931a24342868105ea0bcc170897b081235bc681818f0b4618b42b486f5107e3d4422489bc92f71a1c342868116ea21dc43d818f1aad22d63428ed512f622d462d8880916b10243448efd099e024432f86630d02316c41188851106063c35988b510b2164c13a806d0f7e131c56b83591cba3ad443f4e5d8a3a19fa45ac40908b20e0c2d2844b0ad62f7427488b512fd29767a3888b0b1a217a4bdced508121a243428efd0d061a0417a82f305c235bc6818a5d110a25ec3fa88370d66131c19586d905b62a5430a898e9a07224c3e187f910761acc2638e5d06563c546168a950a51297677e8ed51e6e044c34482f505e60b846b78409099e1a0c04886811e86063c52e82711a06225c3e287fb107a1acc26389931ea21b642228f089a071c447a3865f1a0614e41ac8ad715aa1ee42478a6c9a071acc3fb885b0f8220e468184c715ae0cac26b86d907a62f245e64d6f8812105c41588190f663a743f486b30db218543008d6f07753d4e1e2838c9ea30cac1524f478b26161c42d4f438a3a3c44359867e9e6f0bd420484cf0d02116479b83830b4a112c5ee84e91e7e3bfc21a4f3f882e22dc74a4f3785c20bcc17a84090d121a143408893104e1f0c3fc883b1e060cac72e8a950a523c5276ac6870d0a3bf426780910cbe1a045ba887310ee21ec43c818f02261acc6ab8ed5070a215c671859314da21d42478ad506b23ad276ac1130d0e1a1443b84cf0cbe1694582806d0f7a131c76188750b0e2a4c3f986d90bb21854300853507760d645014ec38a3a0dac4db8a031229355e35982e1106a0cac6ab82da8e671d3c399823c9c0727f42a54d6f89d22f226abca9b054910b62048459085932ee208867e96e71a0c343887d08121a0444a851d14d2133c0c7859f13f619fc544889b0ace17440438ed5000e288c0a4854b045227f436181e8899f1a0c65d84cf0fca1bfc34184cf0fca32ec3ed8f431a5a1eb470187d71aae1f745b986fd0fc12dce3f286890f9e0c8434287df0cba282c6b782ed0f961f4454a86bf19ae2f040c180bb16e6))))) (q (q (q (ReplayFast.packedGroup 6 0x325c3ae8d0d1e32103c26b84ed06d205446308a45083a140c1a081a886d31acc36387f710720cac4d4875b009e001c5e6803506d218541f684c907b908163748bd11dfa1a241028edb05ee0bd47428d8501fa3b141958a951d2a25ea102c6eb0dd22f443448663040a219c463882490cf067c4528bdb10fe219c0a88409121e242a452c083033e198c34088a51e9a044413988f102a221a2478c409089e135c217848f0a05229633189931e71081636386eb0dd23bf434482f505e60b841028d6f103d08165e882f51dfa0bcc17088a5040a3d02452cefd17a20bd417982e10476081456587c0840b1a244c98f21040a25ec3f846eb8dd22f4477e86870d06198c3408b7510ea0544375886518c201cc3de827313b615b417b82f3106a21ec3f9832b152a0b6c4bd80c311491bae0a886870cc61bac43d82f704e51bae0a88b751dfa1a1c331827305ea0bcc17087bd0fe620d4263897a8dd319743748acf11e2212473f86eb197a2142375cacf11e2212477e8bd10d12206c3758b25108539fe77e8bd10d12206c3758843164a214407e8d851d8a0c644bd4b258d062c92629c5d90c22314c32648f18dd23bf434486830d0223c44118dc71cfe3a4e4fb882a9cff14740cf8efd0d12198433186b304e6052c6bb8611185a15345b7c48f16dd371e2b682f505e60b8474287b30fd220643088c2d142e229a478c6e911e21e046e38e4f93ee1e226fdc05d0cb5371e77e86b30d8e147429586610cc63cac13988d502963a84538854d0ff60d646d5ce0f1859362637a8f0491e32f443748acf01063bf434186810ada23c46abc0fd1b0a3b141958b791a3f270c681c01717bb049405648f185c20bcc17a82f70a563bf478f86eb11e23a8456bc6d90dea1f143fd8f1d107923c6179866104761654783848f11e21082375c0830b3a1baa374cbd11dfa1a24343868115ae211c40d86e910892b5e2958bd11dfa1a2434186811a06347c40f88671a6a355c4378689103e147477e8bdd10aa287c56b859b10d9355e4338bdd10aa287c37a886c97bb0e0c4ef859d14362f740c98f4e9a6b15b417a82f305c20af47908e989a3f14745e88efd0d061a0468f86890d023bf437484091a6a3b944154d358d121a0477e86e91046264c3d98d350dea20a269ac23b14f91ba6204851d0106113c374867e9a3f10242b6867e9a073bf434386850d061a044328d031a3e3cc47558f0d10f5347e34086830d0e3bf4681863f0e22165411d868710e63bf43598d1f14fa38443de814d098e3c1a68fc68706d6265c38387bc9a0715b417b82f505e621ec3de8f3b0fe533a600f87991dfa198c13981c30dea347c3d34bed8bfe15325e8c01f0ed524ce157811f032a24ca469c8d313850a8e0c782a29733063c15181c696e71afc66b4b4d86ee2c460ba854c960b05441274ad1810625c2555c0230169256e0b4895a9503116c4c94a69815e02d40408b10948b198432f842304e214e250bc1db17a127de32e8cbc93af187c444425d84ba22a24cbc4c70869234e12b812511a5263635e89fc92f71afc04447178e2e04524b6c1930ad525860c3896092372f144fe490b8cbe14e2460c86d1116093c42f48b5802e02d2448c02311212256011804e9123049405a4889847633a2383c2f514f916461588dbe8aff006c05844cf8b761892127c65f049d112632f886f111a21840a8824f86b6164429c41c392da1e62044caeb1385007e00f80890dfe022400f84cf0d0629a41568681112a063c6f988410d0e21f4535833b09f21974383891b1b12226444d8a1705da282c44740898386007c44a86fb0386007c44a86850dee224c127888901123be4448424f83861a1400f889510ee139404486630d02093c566886a849f115c20488ef1c020e1a0e1c0890cc6070c1278689159a207a127c1c314d2022400f86890dee20ac79a8b74838702240e1824f0892133c0c7801f0cc61a0445a84e512f623043168edf0afe198c4858acd10d9242e267859f0cc6242c2c982731c9e052c2ec8a8d0a9d242e3318acd10a9230634084cf003e198c47e86fb1df615fe2bf865d0cc609d4505807110d915fe048857f04e922d6343890a89c3275c2b74449849e070c04484cf031e007c224845708123b9400f866304ea102422b806d121a1f1a224c68710f61a1c45a88751df21bec43c424f8386022434186631136093c341868710fa133c0c7801f0d02115c204844910c626342cf851d148a2dcc2b385d1178e13844608aaa931b198c447858d04e636ac727444988ae16941c1856b13ee148c1dd84b712fd070e0e1844892f711742d2838317da15aa485c663159a21922adc6310a4615ba224c6830112198c12786830d0e21f4485801e849f2b3443840898112225400f86850dee3b32044c089049e1a24742424f811229a40e1c6f7003d022600f84cf0d060244340844915a215b44bd80fd0656022207ec26d01fa31fc17b882e81fb2d3442840899b0a3b1404482bd09ca09b437986310c6622b407e8c7f05ee0754778882e81fb3b146c2885105c220fc5bc89c305b600fc00c824f018603f4031408989ca115c47784091a06063c5e380870112070c379833116720a44456824f154239fc003805d132d070e25d86330ab6013c456824f1cfe3adc02e800702b2070a4bdc687108e0bdc4bd4449803e) (ReplayFast.packedGroup 6 0x1b1c46080a7082e11ac041869f0d72360437585250eb61ba433f817b08820d042cd870e8dd71bac003496d86b61d1452c46eb8d72198c01a80f3091e12d426483bb0a461bac009896d02f6387c387496d98921c3a492c8ff1217336407e881491ff08343c448e5802e001a460c41708d6020c41b441b8836201c17088308837105c38785991a92220c20d82e10ee5106e401883912f205441ad8a5b0c16106c458ce0f0db1229678587cc91073124301837b002629c241bc69f0b7a0a8414f80ab032a064c41b8335009203fc73748378652013c00b8051106e001a439c20d0fad219e31286de85a702ec34f89c3009e0b4c0ca829c840308cc11d8201112d16f604f85bc90b310ac1dd420188a62124003803f01e603a405d80c309962dfc72383cd043622c416a82011385212603d80bf00d6191456e4837817e03a2406c07b13611e860a689da8dd71a7c33f86630802005c01a8c1f083d1ba60c981491a121874168865c8cc3049433046638cbe2702330c017006a03cc00a84c906f1197e34f8195064e0a9232ec8a701d9191605385bd824a24d22b6c0a7126913a6208808700d627446a6444984fe05ac6e544458822021c763806a88571ad467a43418a4a25b2161cadb089a040407d80e881d7007c73d8816803f007c3428784803f007c0754271817e01aa00fcbd10d022b3c0418591003d070e550800680af020c22d8cf2803f1dbc02b8efd0dfe007c075c6890ee9007e00f80571dfa1a0419082711dfa015c190801f055e03ac19d86870d0221ec0e186bf0d761af47118ccd053a0eec03d8a310262064c003834110ca0dcc16143418d0e198c18c8b2b1b321ef2161c6871dfa1afc4dd883483871a1c075887b10e6070c32e82c3197a2192161c68701d621ec32e81c30cc6015c77e8f49141621d428e88730642007c3408f0d070a326c3f982730da2052c247849f08921ef427481271cda03b405e8a968387015c77e801f0d0e03ac19081c30d0209c60418e22849f0d5c102c233034d070e43d888106060c043de87f3024e090a00fc0eb00ae067c77e8689003e198c3ca87a903860814127897704e5093e00f87a10cba093c00f8efd0d7e1e5c35e86bb13fa26ea102c01f1dfa015c344879501d61ea40e187a10cba1bf43d38a0b0f460814127ccbd0f39081628e801f0d0e20343cf41c386420cec176830306021e5c3c687910d7e2f040c18e91152a2dcc4d483bb0176001c4e18b6d152e075475d879c81d73bf437c8057803e015c56780eb08be1daa075c7790f02015c07581c317a22b3c22d8e4f0ef9070e0e180eb1db5070e28e852b1dfa1acc36380eb159e015c33086630386116c2308d8904e623540a582051d421534538835910da36ac3fd42058cc609cc0a587810ef60f8c6298bff0a99070e28e8efd0d6603ac02b801f0cc609cc46a814b0f221844640854d08e210ac61640eb9dfa1a2434186810ada03ac0e180fd1d8a3614742832b176e2a5416d8b79138602ec0618017007e0eec57583cd07a2080400a41c3959e015c07584610386116c3448205104a207c582881c840b2b3c02b80eb0386116c1708efd0cc20d0410281510ea209c443488390842123c4bd4205959e015c07584610386116c77e82050dea2302102c0eb159e015c2308ec91c21070e567805701d6118422d82e105e60bd434086830d123bf42b686610a56371c6c48d351e3e070c11d8f071c22123c13884208387319c56b40eb85c20bcc17a86810d061a2477e856d159e015c0cf801f04da0b0c3ca81c30f1a1e443cb898106562a545ab82db010e111414e8007018626f41dd855d0c2a3afc3d1897719d1015e77e86890d0e198c3408bd1040a093c423881b09ca38b40418925089a19ec204840f0c8a158c42288e506660cac59c80cf0dee214418c8b2b0a2a1edc02b80ea849f1a0434186891dfa2f441278205159e16f43ba86811dfa2b3c2728083124a113433d86fb0ac60c2c6bf87868c8b18cc19886f28b7b3a1404185bc89d327f41dd86130a99112628e855b0bfe064c2a6837706d323fc003424f840a1bdc77e420597a23bf434486870d06198c34086e9040a211c40d884b010605441278273103615b46c280fd1d8a0cac5e58368849f1ba4102884b02a2198c127827287db1024218424f8dd20814425858f17a23bf4127884507da210c1ad8a4487db081442486e9109605442c78bd10d0e211c344881b01063bf432f83830eba343426b8f1b109e31845228537083a140432281a8849f1a1c42386891036020c34084091326113c21787b710a613a426182ff06562f344c442058d12081412783ed10463a1474943ed849e081437586e917a2067c77e86870d06197434080830b7a0fb45ed888510fe282c0a8888312160d6c42c8c850b42343457043ed882e3cac1f689f7089116f62b68d56849f081437586e917a23bf4344865f0cc61acc12788250b1e054463080730f6609cc4ed853705e620642ec87e9142e229c36c424f849e3b6a1f6c19f1dfa09b433183831a1a09cc78d85bc849f020c77e86b30d8e0bcc1708341049e1fd41f6883686830bd40cf87c10eca163c37a8e110f89093e17082f301063bf41a08ec910ce054412786f51c22217a433c6b30d8e1fdc41c83ed86561d6c1b4cb731a3e001a1a0c2e105e6020c77e838313be)) (q (ReplayFast.packedGroup 6 0x31e252dc141027e083c36c88a70eee175c3588b4893831a840cd86b906f225b6152814305b10de635c89bf0d420a3c193804f12da187432e88a701860de4079496d8d7205ec0a0813f0cfe103c16880f316420de601d83ba85a31ae400184c9114e0dec4e040a9805e11841c384e90152238c22d82d1000e0de4020c96d14b20c3c4018041106529660888c3d068a275e429880292db1ec402087ba86f31a841bc48bb93a222ec06543798d7227dc1858329064e2624027803712da00544eb83790c2a0f4436c49d78c22275c10d496d9312052c0ba876d02223404404880712da203a4c4c98914aa1f9c17c87b094ab198450bc2f50f5d0b460178461070e13a405480a708b60b4450b4a45896a03b250bc0a70d42285c63a81f189fa07c250bc9e31d960a94026819893c73b2c07f80e885a30e1c27486a10d7226fc4fb832713c60b44003466185e608d41a142d18d720e1c0278661006a03a400a89d101860b441ba8455077619f42fe85470bae19442da49e393c6001a4fbc2a505b208940cc49e38d72003c00980e901e6274406182d1099211541dd867d138205ec300821713af091438749c18bfa15142eb86510e1d26f634f818f199601ec1558dce805f368c01749b185fa10622e1c3450222170c3dd496d893625b24c4c343068a08d408887ae92f331a4419497789b610fa4b5c2e7197d259e24d8b2c81430ac40c7869f05f20b943f380a110052496158818f0d3e0bd417988530f5e02861508af301422df242ccd4310b123063bf8c0f0eed21660c7869f14aa262a12ec2b1031e1a7c01385a5038e08cc52a83428387355405540a180f6070a017c02f0562063c34f82a10206028412e870e805f00bc3bc4645813e1912017c781005e119c3be872b88c215b658a877e805f00bc2b6872b102e20543d88837893e0bf4581472b8f161db432bcbb90f11170e10687c68adb00bc2b68657102e200c2e187b08caf01043c5877d08b6182630481111b161dda304c7bd181e1ed22e1c30f187915b6017869f0ee61ae4020877d08b60e140ff86d90e1e176432b864f0c16180c2b285170ada2cfc3ee87d50b1a14da2b6c7711d921d4477441ff8962130c2138858808335743b6402f808207fc017890b0ada230440b456d8f161df422d81cf839e2c0c3bb830f1b1613ec57641cf90f6303c41f402f8ee607fc020869f0aa200bc3f287d70fc6170c22d86090d4a2c0c5eb87d90dd6330c249849d09b61f2c2dd85e910cd00be3c582c501a21a7c048856d0efa18243758771046a05341a48279021603cc01781cf0e561cf638e80748dd720344b58aeb138619ec36086c30866001c1b983ba8c13131425984271c3633d41dd456d81a21a7c2a882bd04020bdc179845b101a1d6c430887b000e136c01f860915d603cc04f856c8c13123c74a8d691d3d0b263f98c0f0fd507fe0208609102e1f9443188710b32131c164884105c228ac0ff86eb0e790b263f28eeb059118260208609106e2306401880908b62126607880a906f182402088370fae1f4422d8c0f0fb120de304804108361df426381ff0dd61cf451587768dd71a7c35b85bd106e28c407641ff898e029c079802f0dd61b6439e85d9046a05340ff46eb898e03cc35a86b70dd62a2c4fe83d506f91cf626386d90e1e176431f860b0c06319c76487511aa214da304c0410d7226fc39e860910111cf635c89bf0e7a07ec164473d8d721f5c304c45b098e13d436c870f0bf218241dd80c30e7907ee17986b9046a05341a4834302160c2c16c81cb03f600bc74b80f285931ae416487d70f96131c374c6d90c4b182c38742c98d721a7c16485bd106e020c312846a85931ae44df80a70146197c1648625898e03b436c870f018617e431f89e285931ae442a804f0fe22bac25a84c907762bdc2918e1f0c02175c4eb886c83e307c43e68c65100507c631287d10f9609a4358830f13b60b240f883428c4b1ddc1878a370ee10106020878a88370b843bb42d589e61152166c69f1b21010646080a701520b34492841708d6020c02084531a120c2c100820d068631dc3f1420192ce205417d87e6808323fc34f8417109211ac04185c308361b043618201100e001c40a83bb0b320bec02087e701e603a41e882d5002a3a2c0a58c348403170c20b88491d8a0bdc43080071c361664100803f01e60f4462580148b871f3417b87e28837105c20d8807000e20542cc849905f6198c3f3803515d603a4589848107760f4400a814b02ea25b4407441b882e3b1417b8861000e1664331803f15d603a4247848109960f4400a814b02ea25b444642cd9182029c20b846b01061ba41668d09083611e600286b50d6e38bc32e441b83261494235869f110619fc22083410ade19442db42cd8dd22304053841708d6020c34f855108360004208842b00d602dc06080b908f20eec1de84c901e60f541ed804300761b640bc804f0cf21a8c387854d032a18fc152830b0dc213f431285c3059a200c45287d089fb25e440182e30fcd106e37488c1014e105c235869f08361dbc4bb84fc92f7182c10b44fd882e220c76488a5101e201c401835b0d620c3c371834509fa0e32452cec91db219b413488311072054460148838a3a19fc20789150db21c3c26488828837229420d8977800e1bae35b86b50776132402080f28dd3) (ReplayFast.packedGroup 6 0xe5c2a58b910f050e662a885bd01061a845308a63089a100420789d1127216fc59f86550fc605444464261809a1a84185828f020e03fc227844d0cfa100420780070732052449c826103b22fbc02189e284c309840f48b3f0ba6270a23cc04d06520a940cc875b08f21ff43f18505846a05340d0439d805e15442de83cf003a029446686a1088a020c44a800703220a946bc867d073a2744279847b01d90f3e466802f0aa216f4350844501060aac20b80ad02160464092804f079e001c0c882a51af219f4290844f09ae13cc1da838107620f7c28243cf8d42013c0858af31b162dc4152821f044a0f3c3e8883f0b063c0440685570fd6146401f8c4504350f3e08583cf12de2dfc3ee8b918aea2ff25bfc5831e022ff43fb43cf86de153c1d88015079e03845bece1b12c52dd6305821a96e3042c1858937044e0c9c1a284fd12df00fc10848cd805e15442de86a1088a020c0a5896f003a08844e68399000e04f4152830b0652041c227840f02962bcc4ed87d1107e160c330880d03521fac5f9883d0466058432d88390c3e23324e6c0830d4229842268007177604f41524221803a020c350802f15b622541cc800703220a941858221045e0c9c4e1caf313b61f4441f85830cc220343f5883d0c16196a4b7c5510b7a1a842228083055602b40858119024a013c6c586a112de001c0c882a5064e1dda4b7c6a10026003c1d883df0a0a141c26b848f089e19f433d840f12de05ec4e189a7819e03c24b7c545079e1c8c6dd45bf93b616fc3e88579107124e62a5854706b20d9c3b0841f008e3bca2a9c02f0aa216f435080830aa60e7c5308a6315b6113402684d713a22eec1528e1305be15c440685570cca1464371830f107a169c41c45bf93b606943e84553805e15442de86a1088a020c15580ad02160464092804f0aa6001c0c882a506160c9c2b8834505c2203441e85a717fa20e22a9c04f021615c45fe86a115b60e542a98015007e16fc3ee8f010fed16fe2b885a70b7e203631185588aa71544007855302f616c457981ef048a18fc4468c671b16085c0e988388aa7052c2b885a702ea154c2dfc7e11e021fea2a9c6230aa2154c336866504e62e6c27e8201061627da2dec0830d420e1c5308adb089a01340248119177602b41528d8d005900be017878a89f7226419acdd30ffd09ee17282e10f6102a600d80a90482059c0c581be83871ac4370402f8f02368c01787788153006c2e189cd015500be19a8b7115ae09ec19a80a9005e0e1c2de846b16d6136c5ba887b10160bdc58184fb1b160d1441a830b101a070a2bbc2b10b8616fc40689a703870ac42e189390aee04640e145bd8b7a25ba13dcad7066a09ec5b8c4670ef909ee19a80a904f62dc45bac4db12de1dfa5b8c27b09b600bc1c380a90b7a1dfa13dc335015209ec4b78b6a94b3296c52c4b6b887e1dfa4b7c45b10121eec08882f5068a0c2c526427b805e0e1c05482b10b7a11ac26385c304f621244b7891d017215dc18586e30d622dac41a48499092200a4b7c2b10b8625bc055810b0232362c2bb883506162daa4b7c2b10036001c49c8943061619dc37184330d620d644188bab071d09ee2df827a8b87008409280aa866b0cd42e1846116a61cae4058af310f5170e19a841701520ac4017838708d61a84041829f061616f42e187b1102a0bf424d8b028b8736142e143358e560cd22bbc96f053513a66948344866b02a4158841708d6020c350829f054208ac0c3830b005e0e1c2748b71000e006c055810b01f224d449b833500a61ae456e8577100e35743dc4add902235743e1457796ea123c24d87b1068a2b743e082f306b624fc2bb8b910f5d2dd628184d708aa100420f835906b600540b7878296e3105c23583870b7925263588c1c8b7b020c35082b1054216f42748187038509ee4a4804e81531e2c3c089770efe02a4017827a96932bb427d834484f71a84155808319960a7c1158199027a09ea596c6071657091410d4b258542302414f4b1385b20a74582c2251c2527de35c89f681531de43c087730f16262422d877d0f1602a43c48af385ee0832054c0a90ef12b8608c80e895bb1b64301870e81531e043c580a915af020c4c440a981521e024fbc47913ed02a6054878a959f25b44fb49c18fb2303c3e840a9815226264bb877e91770be411a8a7c8ea315b43be42d1898e1ae436c870f0c1635242fc82d10616263c16d44798d720b6c16c80c303c60eec6a4870e83e307c440442d196d6202c33087f283f702fc5b841f183f61fc2054c0a9005e11841c3845b0d420a8414f822b033207c402082d10f9a1f5c6ae87ac85a31ae400288ba83e31dbc35080a9054200bc14f822b0332051409e8e1308c2238c1c382d103e20cd408384550cf61952168c6a10b7a0a840a2829f0456118422d819b0d7226fc02780ab00a206940d380f3046a0b443a887e681531dbc0178461070e13a422d80a908f2010435c88bb8d4225b418583291312075c45d82dc88f302a4053802f08c20e1c22d89c108f207c252dc30f0eed11e63508a5b08f20a9409e8143028a195252dc67b0d6a2b3a32ac67f081e2fcc36c8213114e1c3c32a85d688f313a4350830b051e278c23c8a5b15ae0cd408380ff08aa197433e8ac895af089c1108d79042619f42e48acf88aa274432e4a8b8c22))) (q (q (ReplayFast.packedGroup 6 0x15dc5b5890b09b62c0c43d42978cee10bc15880b1016a0a5c071894711810eb60a281fb075910560fd8017056200bc20a807f0aa600842224553882a01fc15880b5024a11160278deb1181105615880af0b8624d21d6c9770e5621920fdc445002d05160a28017088a25dc423414583f605121d3c59f144625520fdc02f002e07ec3bf84db002e0ac442c41fb831e1a7c158808314d6250c2bf8006828b25dc0fd81448587009c1b585ab075907ee350877e828b154c0a287850aea15843bf4145802e0ac40fd82c3004e154c20a8b91028907ee00b82c3004e154c29582b1005e0e641d385bf098e265c0fd88911ab202d42178bd512fe0db41b2804f0816001c0c58deb16c20eec7128937044e08bc0a5892b0bae15c42ec8e71132d16fe3bf84db181e25e41588deb0d7226fc448804e8b7b374c3f8456189b634f22a9c017005e0b0c22283890f06009c15885ab12c20ebc1d6836f000e01ec059806112691116158802f072d105604189208587005c158802f070e0b0c4c443a785620e5a1ccc07b01610b9628f85d685bf1f0c3e28de50f710b0e0418cfc8443114c00340178f02005c3bc41fb8c4a066a0e7c4890829051656e886a802f005c3b740a582ee058c4a640418b3a3b0a00bcda3002e01040688a588083005c3b680411092029448581ce814b005c0208849005e1d4428282208083005c0178041121623fc3be84091a4a2c0c3c44041805e264c3be80170082020c35080a5005e051440888030d620c3c62886e30fce135c227875d03f6100440388830e1e203c305835b1161051600b80410d4200bc2228083014a141420d87850ee207ec0a28883114907ee33d86b50d6e113c4e884f3023219720a2c95307061d741618bbb007e342400340179b46029400b802f03f625dc0a241fb83f620dc40a41fb85ea07ea0a2c111028a2044405869f01060b7c478880885bf0444483849b09ae113c3ae8401100e107c536835906b6204c624880e828b04446ae82f5068a0c2c3c2877d0efe1a7c04182a5121210242b08904802f25dc3b68773014a00bc0a28017072e1dfa0a2c77f005e1a8404184450f0a197c16f8505028a2bcc581848f13220b921bccd510a710b963f889e115d6001c027803f023203ca0a2c65f028a1ff216fc65f040205164f08007007e340c02780bb15c1005e3bf86b9137e1b1c3508083088a05144c98adb0cbe0e0c0278125015a005c0038d090eb60de2052c781014a1de2164c2e513ad02961d38399014a154401782df059209f448581cf0ee50b7e1d38399082e02942a8802f059209f416f4479927e1f7216fc2df10910e9e1cc80a50aa200bc4c486a101061024150829f164a113c0c88e130652274427986c305b90e7e1b585a7074d0e766d18772873302943be802f072e2d4c3bf43978d42020c05880af00b224d2168c82f10a62312052c0a50ef1066e2638bd50db103f62d38dde814b066c05282ab0aa200bc07e88091006303c40582c981060b2207ec19b014a0b4407e802f0efa073c041855105910b460cd80a5005e0b4404182df9382160c3be86091dd60882168c19b014a154401782d10fae0b244e042d1833602942a8802f0b063bac3be82210c120b26350890908120e1c227842f086211ec1cb84f301f602b2110c993098e0b245ea86e883370aac0cd877283e30be4547419b8ede2b5c0cd81f11b0a1db40fdcd830f1107c60cd802f0b063bac05289890d721544350877113520884185832915b60e1c406804f112a02b4085893700a60d1417a87bb0f8a102430583931d7a085a0cdc0a50aa2066c0f881fb152a1df416f82d116be1baa168c0d105a221ba16fc0d105ee0af4168ce950dd507ee185878905ee2d2458141f18a0a1dc20a2c6a10b7a05144fb419b8d7226fc155802f05a207c40cd89a9009e049405681fb11c90b46155899305a109865618776814b02943bc42218d722b3a0a2c329064e013c44a8bdc814b25dc3bf82ab0ee6020c35082ab0aa202945798d5d073a05143e38329009a1ae4152896d033105160a2826101061a84017844515e6357416f87c70f5a20343e28221015a042c09c8f0100be014c5ba87ae844335742a880830d4200bc56d838704420e5c00e8765000e14842a542618aa2020c350802f15b60e1c222814b044202b408581390096017c029826105bf35742c187ac828b020c35082ab0aa200bc0a2804d07320e1c1cf80ad01f203ec07a844f0cf60a9470982df073b105c020439981061a8420b802f14c2298c22689d117760a9470982df0081051615581450d4200bc22280830aa22b6c1c38395073e02b4085813900be014c00a80070ae2105c6ae87ad101a01043e28f010b4e1ebc3e081d70a32394a0a2c5710d4200bc22280830aa20e64026839d070e0e7c056810b01f2051415283cf827a001a1cec6a1088a020c22689cd01f6002c05643998ae21a8401784450106154456d8387073e02b408581390096017c02982618d420514003813f027a0a941858af31aba0d143e382f3101a1ebc4bd87c4828b1a842a8800303320a941858d5d068a1eb452a8bfd02ea1f02052c553073200bc2a885bd079e00741ce8023014a23343508445010609840a24399879e0e7405288cd065205162a886a101062bcc23c804d005e16f4011801d054a066470981450732) (ReplayFast.packedGroup 6 0x1ae436d830b062236cc4ad89690f66022c59284c104721f0c36c49858baa051c294495b8d7218fc3d689cd098238d436c8ae10bb2249611c898491f702243fcc10d012d1f0e35c82d90c7e17644b987c3114623ec41347c392c20aa44f7829a882b22b45d641cf80d2073a1cec63f07331a0c35740898d060222050c8530f61022620a828d0eea0224130841b01410b4e2cf895a814318fc20a895501420224130834502161abc3b684c10eee1ac41348b9e8113255431f86af082a1dac0508b710d721b6c1308e8705a60224460877113520e6426089bf07390e6619d89250f850226158863f0af6161c2c980890fee1fbc3fc8469004e0e641d3439d95d6013a169c63f0d5e028420a82611d0e25543b58b7105620cec1a1834515d2042c1ce89bd09821dc41698784937b1ae415887af17ba1f0c6db89a90652013c34f818f154228f4150439d882a2302130c39d0ed502863b58c450c7e02846298415068626f40398260937b08e44de89610ee526f63f587e7183626f43fc4c458c7e1dac0508c53082a31141a14c539b460b22622c63f04761f446d18e8d1ce52c9659287b297331a7c5cc4c358602358a2c8c69f0b212a8e2d28aa285930cec1644a8b82c22a2a568c6a115a1199e35286668ac71a6c2b14b99855a2e6260fc19f1c9530761818418981b1a7c72e40578812015a2bec6910af9045e0cf811685471a7c1514aa388c22a8a448c51d112130262338cee98071a446ed42c981a20b225edc45919912b461578ad095831a6c78a4a398b363b3a4c0c131198d25ee2908a3892171a844bd47c18676242a356c69b1ea1184634d89808ab71a5c2ad43418d3e0d022dfc52b1d4116261c58588897b0f542df44ad844a398a044c6b9095a130404444ad8d7226a45ed87c1097a12b430883bb03b6147c16e86eb0bae01a4560863a8143302435682f505f230346018da30af602844084c0d981a16546d187cc95d3164c2bd85710d7208cc60e8ae9185a05a425e84ad120e0eea574c2b10ae2227c5748a5c983b08cc1588daf15d21fba4adc51d12b530362ca878e981310543b58b710d5a0bd46d180a111822042356c6af082a1dac5b882b10d720d0c1198239073a01cc13c8275029619a45cd877113521ab43c28329031e013c01081be98071e4c4b0879097e7335c5ab8ca697bb0ac44e08bdd0d721f0c5d78bda97bb130425e84ad179a1eba5edc7c1185a1eba4e6c6b90b2a161c3d687dd09820b6c4908b21131d105620a830b0d5a2dc24b7c10d12dd1abe3c48787139a0bdc35789cd18460c445bf877506161ab25e8c75917972c5426f4bc985520a0c5e0c1650ee12eee58a880a939b2dfc3b989cd17571dc456bc16505011d5e34f829c8d5f1a943708ad70d9d1ab63b58a4d0ad9199e35686af0cce1d5a5afc7c7152a2d7a5bfcb710f0d2dd652c87fa96e33cac3b74b6b88a6329a5afce35167b2cf453f4b53894217b43664a1d8d4228725a4c7610a8d2cfe2e48528965b1eb41408ae1135e12bc2098bc895c31eb43e5828115c226ba592caf30d86030c25780ed025a258a579c7b30fd2114c1408171000e2b865228add9bba010c3744adb85fa33643d889d988a604a453f84af097e29141dd800703b600fc4ec8e4694b3114c52c4ad78c860d0a554c28d0ee929fe2298e1694c702fc52280ec94b30a040b88007017e29146ee80ed008600e44b18a558d861ba2522c4af097e1ba24fbc08313d32c5443d49e1883a09e2042c085017201aa48fc389123d0b4e57582d301d9275e0a08006923f16b448f49d188be28324e6c2fb1b2d23a617e88e88dbb052c1414559887e160436e85588af314642bc8c0c938728ec00349c18d3e29fa4d7c8ab1a1e1f2a4cbc163135d25564aa8780932720ac15487e2932319bc20f401180220dea4aac6db067625524c4c175165925ee2088087089d25e62cc81a892431324490496f80de024a3abc757155125b62ea89ee92d30aa413e4961855233ea4aacc5b126d25362d3865a8e771cec3a749398dae27a249bc0170ed5248630786d8921305440a685f2920f18040ed8212920b12d472248ff899223c630a86d891cb0bdc3c444d98d5e136437148cf878a0f2429d48cd8cf61b0c3608f12814b0dac0528a00802f005c3c548c18c46233a458c51f1d6922962058cf09123167c2a542df85be1ef2224c27f02da1122441c8291042379440e422184e20882435c2b704f909061208e3690b3044417c834490930a5c141480d89b635a23b2c93f10991bae16c86eb05b91d7608882fd06891ba61dd86c10dd11d6e00980068e571ff417387ea87670f0c1d946eb81fe032a374c0bf1c0a0eea32ec2e30fd1057e0af89688cab0124023462582e20a022fac9cb10050ece1d985f48c3b09c414c4609846a0be41a140178ef2265400b87748b7f00441be427180fa09c22bfc2351a1515de0618a448ac315ac2b2813d1969154e48282810a2e052c29c44458fee0d6c3f7441586221dd21d6c311061e206214cc8f9050109c62088270852f372c009843083f73834447414582a609e200bc0170f1500be68b8dca802f005c01782b104f900be3c08779028a07ec017897710f61ef45dc880a805f05140fd8017005e105433b83ad085e10c424784b3052e006c0138dcb13fa111403d82991182001c0ae861c888b)) (q (ReplayFast.packedGroup 6 0x1cc622983bb1a1e001c0ed803f0431187622986830d5e1cac39884530d06255473a861d000d20b607880ed008600e45be4811848a085a3f4c20705011cc605d80bf0e62001a20ac1d3082a26ca398c03f02e22caa395c68312aa02243958c2311d11cae392878884c30bf4130472585ee1dca30eca7f1bba04b44b1804314a917ce1f8894c8ab319e426a8e1a84e31cac11ec2fb134900461ea8010822b02243c388d30e0204520d4cceb0a8d04563c489b1035204544088b02822b0c440d481150d061abc3b5803511a62c0c24784950942275447d8271075a1fa43d9823d104109c62ec86830d4a0c3c18580890a5609c43f588350be6117c2dd86df09ae242c5068a0514e20e1a138c6830d4a0224295877f01061a8415282711b1e15644e8427181061a84152845f0bb214ac2ac890b141a2f1c1388387081e38743d78eb10326001c1ba83ba8ab3135c64b86de84e304a4041845f1342283428a838707ee197c027423d88a604a41388ca6835326c446984f90e4a234c3b5823d022a1dbc11a803509f20c440d4855911f620b439887b30c3a2002398c925100e16640d341a991f6053411a86a50d0602245818495094234ec0d485831855045634186af0ed6234c08a8730905b2084492880a9023128424a86a50d06022401a852b0dc2325c4ea47318d062c0c2478aed068a135c0858730822b26c408a4559861e0eb44928802844320b43b84115861e04543b588d3006a1a0c3578aa90b4e11a435280890a562c0c24a84a113aa23ec11083ad0ab220d2110c31108d21a94044877f10221fa411087b290231a0c295855981061a842f985d90b7216ec36f84d7089e2fbc1b38e1c822b08f408a857f0edd0456187877706221dac46980350d061abc55485a7047a26c4581848f13aa176408a85590f6620045788997000d15663418d3b0d4a2c0c2508495091e26c4357808909f224943e68559046a30ac393c583034d156634187b102522174398411593aa2c0c24a89b1047a234c27c8c530ede1c9c08a8f00847b1e244088559033e234c27c8089136208f2408c7890ab2234c27c872593622c0c24a84a1068a34ec38b45598d061abc469876b06220c2c34187750562293448f89c10efe1dec2ac87848cc30d9c633439d856e16b44ab4035806a1df215ec8110706202a01ac035057a0a32130c2f5102900d601a877484bb163c5ef4035806a080656d88d2806b1e0c1ce82bd11a613e401a826104021c943c442019e46278441f4035873a1dac34186af057a234c27c826104da198439287c70fc604a415880350402114c5318007003627dc05540358fc60d0c11980350aea1634449825d10c100d63f182b1025209b434186af13b20c9c194804f07ee00845988039006a1ff449585ad198927663f18a4d154221ea392c08905ee254411ec343068a08f439281148cc319844f087c713b21ff24f0c58f05ee278458142bd8efa234c15e8adb8112273e380878691d31c04409485d89ae273a15ec8d30676217424788e910de1a9456d8809057a1b4256dc31111d2249440f48e991a6217418888e910560eb42478311061626c458187b305f612bc25f8bcd0fd123a63b588d310ba24943c4848f0d061abc581820105ee2b6a469c68312a921763c1830b06761dac65a885d0f82331c10088e91b09217665a885d0ed61df4188830b11a60eb441589510fd226c43d988e982522fcc36086c31795234e34186af16d61e24187877706161b6c48f88e9136233242ba858f0fbe1f2c3d68eb1025238d44698731077619ec02189df01de02ec27b4cc993620c2c48f8b030ee22a544f087ad025238d45e5ca47077527860a889e106f123a635288e917952dae4a8878892af009c4ab485d8f060cec65a885d0f8208046eb8cc716d63612663c20103de1f0440a82fd1795217618887750efa21743b54c2b8eaa30ac433437982a20de25e5c7e716d61ec242ec7890d06022427c86a51ae62c0c5a984950eaa1d6442e8bcb10cd2176341830b10ba2ff2662cdb110c220541ad81531a9d21762ba858f0b1a21746a987d4996b0c4465a8cc705f60bf44928795075a33143f44cc7862224944154cb5862232d44928795103e0eb441587e9136233163d98b6b82522bc45b548fb886e23ea65ac311124a25444154c978b7617ca642c165058131de20b8e9d085d2b3e33d840d159e26fc0464c6984721f82633c6050a9d133e4ea8b03079211d42674c6593aa2c0c69d8c618792129a629c5f10bc21d3a622c6c117892f763028544975b1b0c33f4b9f8d8627f2203c475080e10e2596c5ab19892c961bb843495d314742cd8a710a8a0d043ad491f88d20ac40138a4d1382247a554c5a7003a0dbc66a49a180fe2682550c01f162928f626284b30dd12736013801b1b9526f600680b492b705dc13f49259b461daa47dc6830ad9228e3328556873b0e743528788873b23a43c4408b90f6020c3d440898112308c3b9808b16e20e744b483ac8117022c5b8839d84fa0aa4554408b91f6022c1ce86b91e560c2c188876f0f861ecc66b882791560a023e1c2a913811b96154869f1b7d022e1ce868301122554795809111f6022c372827d05520a3435c863f164a228c41387b30472188c2608ac50c911b9635c863f0db61f7c3d686230af6130437286d909ae17644928b2c8117) (q (ReplayFast.packedGroup 6 0x11e624289568747021400343a18d3625bc0a3828112d209f41558c55085e10cc1d083a306ca22bc00983590296042c34d867f09d62cfc2e785d5176e397c3b284790fbd1d964cc89930eca212a4ccc83b127e20e24c9c2e706923b5c119865b0f0d051e35984c7028e1b624b7c27d05561a6c4b6896f08de38824b7c69b12da0a0413e82ab18aa37344b6843300260d9445784eb877613ac09d8b7b037125b635d8cf492af001c148c69b123a0eec14886bb0cfe173c37945298d7a1232242c4f1090a0ee4294453d876a1af41be853d0cfd255613f82ab08dd253e206840b019d253609e829c802f04cc08f801692571a1c2c0855691a7264c13f48ad8812115c486489d93fa2f723f3c15d03811f0e33b84328d031d243548d2a8c6f0f04253415f8bde054c67b403b82be00ec3c54617918600e402744eb89d634fa285c7eb12c21f4222ec2e11079111641e82e30ff50a261448a170fcd0a2617c82f30f6100ee48f878900761afc144403b80761e24018837f85fa1db201dc03b0f120a2641680308077308c3b9803b0f8506e6078805301d900ee01d8a59006206e420b8091067609f4160832b176e26fc71a81dd15f21bcc27288d2807700ec144803103731a6444e8681162900ee018841714b200ec24784bf095e142c28683bb050209f40b6816b02b606ec0dc8381000e0ec405f82dd0baa19fc2008445083d00ee01884170076217444e403b89ca00ec1bf88ad08ba26744cd437f865a0b6411486f280771bec01d832d115a0a04076816b02b6385201dc4e51d520b6416d86f3045216ec05d85d315f222b402783bb0c6e000c1f7803b15be14542208ce30c2e0dfc1ee489d90f60bec3f94445888a0bec430835b111913b627686f2803300640b380148063057c018878a90bb1a1c2b648238d0a2e423fec66919051d1e0378a788c3b1a6c15286f30ac615741d54147967e19fa018c147021a00c21cdc45507360e1a22ec45d0e8d07f61338269103100c60188344828f07f437b814718490a262298625000e298c5b9832d115907f61448780828f00c40fe8147113a00c4142861d1afe3cba30ec99304f9051e0fe8c7b0512051c3c04289806222fa0a3c76d0062105c04886fb051221746bf861d1046051a30ec031082e024435f87fc828f00c442e8d7f028e187441e41478d361394379803110ba35fc27c8bb716ea08a411a88ad028d21764b4876e90470cac19888ad022e123c4a5883c8ffb1ff44f981168ffb12fc45746ef85521dba144c96910f235fc3ec42879a26045a0fecc7b03fa1dd413580310d120a220fec1fd0d7e1dda0fec0310eee07f442e85d90dde0a1c3e3887b068a0d0c08988851e5e3aa411c823b0ffa2b5c57042878f861bbc01886fb050e208441187b2913b22fc442428780621a2414386ce90bb07f43e1885d0ed9208e4148ea91045217637d86ef00620d0c11986af16ea2dc43bf877102ca3aa451a885c9047227457946af84721e1a0fec76d00621abc41088bf0d320b6c05d8e3505b2208c27286f30452174c0fe46af851a00c601886ae924b15ec2aa491f8dee1f0a485c281190a09f247dc921077523a652086d891a71a6c16c82db11a62a6c0e782a512da2b02294c5290cfd234e3128b789127101421048878c4a001a42fc13b1d9500c63e180310dee1e223e1cc5b0f0100c661180310ee51c6e3e5894f0fb900c601886af82be1e2a018c0310c3a1aac1738cad0da1187637d86ab05ce1e1c50586cf0f0617a420aca750ee10cf63e18784806300c43bb41dd83ba078c0fec3bb115a013c25f8a6e806300c419e8096806300c404b830b02be042c08681130ee21db40fe8e3505b2076c3c083bb097e291a018c15f00620f9e35f878a806331ec0af80310f150cfe0bb828080630c2c16c81cb012e0cfc089810d02160f9c60586fb0f8a327469d84150bd21d3c38d803087cf1dfc1858781028f1a6416d80bb1c6a0b640e581ef082e139437986fb0452174c57c8003027e051c1dd804f077a12fc01d83ef0a2a117430e8c9d1a761d543a787530e3600c42ec85e907ba0f9c5ff885e8c3b15c44738a5c882b128420a41fd8d7e1b0436188870ffe2cf43e44031806207f22f9c69b147516ee2e989ee882b17c43694201935e0a020d0c4a11ced057e4698c250c3a1a0c0d0834502160d0c0af82010d5e022420b80910d4a2c0c4ea8aed0dc2123c24a84a10bb2135c30f85bb022e1ccc6d887830ede1a0c4aa82330be616a40b68df90cb6151c53885110cfa0e1c225856c8343296c0afcc2504021e2430e868303420d14086810b068608cc4aa8b0313aa123c2ec876d01e603b405d80bf082a057c3b887e9846a1dba0afc15f18e91056449819f04661dc44d78415042506866128311040206843f488d992d220aa3f4c7e90342224e6d889ab0f051fa63fc868304020684188830b0d5e18744aa80970216224c4ea85d90ee2059412887e90506236415487b28fd30594141821b04260aa43f481d313321eca0d0c097067e0a040a581a10edd234e100878891272d7c3fe461d92de1a0c4aa8089139e1e2430e882d85ce1dda30ec2010f12187417d87708c3b18743b647e98fd20b5a398c6c11c09187634186af12aa18742fd860d077612bc395c0c310591876341872b12aa187425784bf148a1cc242ecaf70425) (ReplayFast.packedGroup 6 0x1b6415580e70c021a6c2e4867f0b9a2edc07c840d0812038c37b802915a903e607680f3129e003c32a40e781ce0eea02cc0530d66038c37b86d905562ef41e983db0812103456a80f30053016401440e78d36014c35980e30dee1b6414086f518aa0ed42058a030c3203e4009820f09d603ca071c28112422c847688cde80c30aac15480530d3631540308a7501c6050407d852102c6051c1478409081608a419880e711c609c41ac81430a8e17640ee86cf0cca1aac41a8831125620ea0a1c67b0d3614fc2da8629169e1bcc0a186fb1ab60a92138c2710a95039e1b58ab901cd0cc634d8053051e102c15582a918aa27f41dd854d0a9618141388ab90e2108a6290869b1402064c1c281490ab615bc11481e8851f10cc2b4898d0cfd09c656a86fb0b69051e03080fb02c6148462a8a7501c6050415582a90d360c2c198828f029207a435d8bc50b9a10244cb8c790ae20d641b583850ab616d40ee8147071e1fba0eec38f10c1051e0a387d30f1e22fc37d87da828f15fc1c7884281f70184029869b01f610cc217856906d60ddc00389fd0a7a030448e8529010e138c4aa40fb881a0cfc00340e386561afc1408cd711f1018615582a900a61a6c07188ad00c20cac35f828105b20b6c66b89bf1c6a03ec56781dd1536001c331800f1d450186071806112ba0a040b8814708c6345c486414780a6345c219890d097a144c07940618ee231540a080e30552051c138888d0fc6163c030823512f2218455c83590a7617947964271855209c441c87d10523163c0a785ef142909c635586cf0bde1e0a0a3c84b0fa6053c71d40e380a6038c2048433085e116425e80fb028e0014001837d076a03c407980f5019d051e071840900a610cc0a380130501051e071840901f6014c219842f08b212f41be83a3076e2ef40a3828084bb08d4634414785560aa40298c5501e605f409d804b00be185a07dc05308660cac35f82811582335c00989d681c70aac15480530d3603ec219842f08de0db41b280e3050203e40be40e380a6257414080e3074603b40798039115e1a6c33f81470182343a0a3c69b09e20eec2e78b390de503ee62a867b081a102c14087410d3603ec19582d9137e04fc2788db481f703ec0a0c27110a21fb4177882e81f70aac154847901f61f443f186ab0e3503ee3b8825d0f4634e443f40e78a9a17dc38840e58552382a030c2850296053c4694053898a12cc25d84c70d363154140896900a6102407c8061000202141dd80870d762f1448e867f02fa03942e485d5042e091438840618d3613141408053081203e42598f5b07762f14030800680a70a0434d8c551eb6039c199805301f6040408280e9123a0a9400783ce81cf12cc262869b0776039c5e2840d0531039e62a869b096612ec278805306560c2c26283bb1b4625a414084c7091e039c148895d027e05041d08629090a051c13883431cce044c3cb8791146e1e3a1d0c5d70bb212140a382710da6221408987a885230a4400340e78976131c62a80e70e210a4613e89690502131425984bb098e1a6c62a800102e20eec00780610d760a4421383a109e2014c185832b1d96042c0a34053896612ec02943a18d761a6c0268333137e0e840748a3102020f9415242918d7612cc25d869b0cfe038c2e785d501d22edc06789e302021bca030c4c509660eec35d8281001e00046d184bb0d363154204867f0b9e17545db8061167213b442f40618502004c204843108b20004024806081f322bc5fd406192d20a0426284b30976131c34d8c550776003c35d896d0cfe16cc2e485cf0baa2edc765805f00c2196c38840e7898a12cc1dd869b081a1aec33f85d50b920014000827d050225a4148817d01ca204202cc059000a10342d8405995720ccc195869b18aa0164322813b01ce10cc07bc94f0371039e34d842705022fec07140599572315421a84c701ce368c42f871100b201841d883a90b420e22014cab90d36315401480f9086210d44d6840b09e2014e3b286f2805325a455c869b18aa03dc08c80f501f60a9430e85630cf61bcc3b2843500a600a438882810db203c409e820f182100a6024862d0ca619443ef83ab000600a23b2c4c7098a2cbc38845638ac6038a30ec40b096614a207cc69b0c8a1ab455c8c55027603e4278840b08f610ca07cc04b0d360a944b480f90332158e09e828081f3018402c8d090c3a19ec2d840538d3619143568ab907121d4c0298d090b6219ec2058ce70ac5014e1c487530e823154085830b01f20cac59c8053028e131c50189a68ea723e4500474192ba221a356c0f7011911e642887ed105e11e442545b1957210c422c80e2828f051c242c8510fda20bc42582ef08f317bc45943e58d360a3c64681988743102c206867b0d360ccc07d87df000e1bcc7608b32828f09c41a240e384fa0aac14080e308de0a5a071c96912de09f41558c550fbe04ec025819900c2016434d8485028e0e24140814b02161b6c20b838b0742123c07184b3098a1d9423c8291075605c41dd808d0ae216c435d86ad054a18fc33f830b0a2e0f9444687f710721e8c645884b05de22fa1f2c5390a6e0f1c1af87410ea60f9428387db110a32e43fa47df8d36013419980f7176911e613e83a1098a12cc071869b12de012423c4765898a12cc071896f050209f434d80130746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e021f9c3f30f010fc61f8878089cf139c3c044e389c61e02272c4e50f0114262848780896f12dc3c044bf897e1e021f4c3e90f011bee37d8780897712ec3c0412982521e02096c12d0f011306260878088cb11943c044b989721e02380c7010f011bde37b87808dff1bfc3c0412f825e1e02382c7050f01118e2318780926f1bd4380893695af183c4964aa18d3a0e0c2b5415782ae09ca02fc25b1541016602c804f00be03ba49bc7790f02316c49b43738cf6386c2628373086524de00f8936947f09a4139458b8bc6162c0a88d229473047c0c58a3f127522a651c88a8837306e44b180ec95ab16b46ce4acf83b617fc10c427f855209fa560c69f1be52ae60988b3480cb01940574ab788ce0292556c21f1dd92aa6098893895470aac49d8981023e2d0c55b80aa87db169401389b285870dac16183ed07112a8615c8ae6822b147433f40c5818a2a5c10180bb02292a1e03f80ae94ff0c4c5cd4a7b8706114253cc60312a9256e155895a94eb116c1cb4a6388b222b2213c2b90cee109c53180b5004229c65a18b6094c719dc08f8131063a2d82275c46709d5298608f80b294bb149452cc69f0cfd14fe29f83871ac9295613482eb04e5292635c88f4948b0e4c1ac8d330ad5290649e82da940f08745034a39971e27020a2c2ff028907e611b8cfe83e707e40f98648946f0ae41a6892f143701fc14d44438c46007c2214a17856227020e2c2b1031e071250acb4b0539282612c8b30940306940f981a68dd700140eb84530dd527e634f82a493ef102434e867e841f38cc10749f385fe38aa225c4590895261611b864885ab1a84530808308be0b52321c6230af915462a886428f0b15444c247578eae1e120bdc17b0f09156e2ad8784890b154424241c5838a1e1207cc0f90f091d4e3a98784873715441cd49e393f21e124f0cae90f09277e6f187848dcb1b943c249c193821e124eccdf70f090b4e1698784814b02943c2489191221e1216fc55105bd275e2a88b1283ff07fc3c243a7874e1e122b0c5610f0927465ed87848cbf197c3c242cd859a1e12215c42b0f090a8e151878490ef154443b48fd91fa1e12499c9330f09273e606878486830d043c249bf95461e124d9cb990f0916462c8878489c313843c2404180821e124d8c5511609269e51c8784934b28243c24025804a1e124d0ceb10f09266e2a88e569333277c3c249939b2a1e124c6ccb70f0925be556878492bf257c3c2496d9a121e124abccd10f092556538878492a731243c2494f96021e1249ccccd0f0924b66098784921b32043c248e399461e12469cc010f0923462a888e28a9315243c248cb94021e12457ca1b0f0922b64a98784832b06543c2418d831a1e122afc55f0f0906260c487848327064c3c2438387061e12317c62f0f0915762ae87848c6718cc3c246318c621e12313c6270f0914962928784831f063c3c246978d2e1e1234ec69d0f09168e2d187848b3f167c3c245a58b4a1e122d9c5510b651a7e34f87848b3b16743c241998aa206620cec551033915be2b787848acf159c3c2456b8ad61e122b2c5650f0918d62a88634913f154444f462d8c5a1e1231dc5510c75148e29187848a3b14743c243898aa20e2231ec5510c7916be2a885ae870f15441c348a991521e122cdc59b0f0916d62a885b49127125444940d781ae025a446c739060d221e0b9851f17d919c63558670910b0c046cb443b94f610ea43fc02701061f9c49d811e849f0abc127485f8d72090c4d4811e909b23440a985e5171520ee18a82d8902312642f18ae30932178c6ba47f7823e027c49d42c388ce0b0a383c23b0e0d1fd633d8f0f12f91fbe0618e4c8393009c15c81c88fcf118459b47df84d23d523edc0bb1b651e8e2c68d228ecb0c547364187830e1f9a3a0cb6d03c6074c07082168e77102422d842e8e47169c4db471b8d52124c36646bf8ec60eea343c5e917cd018e005806285970bbc165467185de326a0d1c2370345198e25182f1160519562518e888ca71b1c49c46439b461ae46d982d912d22c1449146379276047c055461d85f617bc693411583c603ba018c0310229185e5908ce08bab17a468d86cf0da6193435484ff0c6d16c61ab89bf125d16863b08c788b0b056c140457f8e760c1a2bcc4c506ca364a2b4c301029a17a46b045639a2214da0e2c0270b4a071223bc6cf0792129c29784770ce1156e28e8a488a7f009c22d82b1010602c229ec487150d14a60b78de688a3104403e845089db127c1b644eb965a16ac4fd892c899f007c343880a82f705ec09e84e0890b1f4c4268579109511e6200843c88871ac464c444188820e121f2c44307090f3e7188432875716140d343a38616232a1d0c6c1173d0db62f483050da50cce35385df0d990b9e18782e7051d0cc6360867e851f1a943418aed0dc20d0c4ea8643099d09c6134815304530ba4139420f927a25ca0f1cb6d03a639220eecb89000d05f608882f90691051e6e1854c8287161c72840fb83c60b6207cc0050a4a0e0c6ea40f78bc635aa073c40b1c3a135439140e3876a0ee430c406188661d6c14040598d721adc06740539c1202c2014c27d00c20aac15480530d361acc14086d901c6016407386010b92173433f8bb70812103407c86ad0052004c0be813d054a0ccc07b8b388053014c14080590d66) (ReplayFast.packedGroup 6 0x1f3a168c001000a05e2114c9d9031e29ac1c241cb831e23f202dc103039601640b4814b11e61ae402d880910661fc4111c2690451016e544805902de1ae435186730446200c168859f0b5616a402d42d197ea1c1433c854506b20d9c4038703053b204c131c5931bfd088e5fa8705151201640b7815d000e05a40a588f30d721a8c339867b0cf20a740388073044615141ea83d106ce0f2c16882691396098c4cf827284c7098c6a085730f190b4619c8a510f2d088e0b4814b0ae2167c2d585a90376088c168834d0ff620a41748b40869b305c22184d711061e5403e839a85a31fac40c8831107a07dc5a0429d97ea016454486b90d4619cc33c82d10cde09a40fe8423055a0d642a2859f0b5206c441e879f05390b4652580588447167c0d882a1053a01ec1858b9b0f4d072e08187cd00b2052c47987d70d721f4413481cb0dae088a167c5930fa9088e1348a5504e61eb41748127148e1f2a0e5cea70f1d040e081805902da1dba081c1030ae21d7c02c410380b205b45fa88f30d6e1ad435c86790d8e15141dd82b507a231f41a9827c80b30a0402c877280b7201c409899b0b6a0c2c1898801055a28ec14f8643000e021c405405980b223cc54486b30d6a1ae433c86c700b61c0c4be860f14e615342a3835906ce0f44382810303960ba43b841cb8ae220c43f5883d039607de1f18623136a07dc32541cb8ae2167c0fc87d0820715c435186730cf2086c10c824d152e0d541a8834d0446072c51985b518fa040c2b781fd070a020405783e5021202dc16882cf106237fc41e42d1903a37fc414405b8d6e1ad402d83ba84c7279c10f405b8cf2183c2a6835911e61ae402d82750cde09a4211883280b719e4307854d07a229cc02c88f30d6e1ae4339805b04d207f419c81ed81e203cc5188eac80b719e4307854d07a20f2c1b38a7300b223cc54486830d661adc35c805b12b2156c1c381ed01e203cc5b6811b0e0a28c409384f308e224ec226828b110507b619c82d113ce087c4e581ec843f19cc53841ed8f6601cc40f405b83da19e430785470a9a0dd41e8836714e601644798a890d061acc35b86b50d721a8c339867b0d8e1c0c38285b504e6016c10f826318fa24e464142638d060d4c1a782631272049c6bb89c9067320cc03987b484c71a0c6c3826301e228c414f8c82843f012c10f801716da0b466c382638f762b343c6421f98fa087c1578c82843f01241ab830b0672262c10f87d9106a28ac3f9421f943a157c16a405b86aa0d441a6822318fa087c02d80b508d6295c1458d76843f00b413180b50156087c23584470add09960268be083db19e430785470a9a0dd41e8836714e6016447986b30d6a1ae433986c70e06086c10c824d152e094c1aa8351044628cc2da802d18fa15bc1c281bd810202aa02cc8f305021adc35a86b90cf206f416883bb0fa62014422882f0c1e29cc134854d07a228ac3f6805904ea01cc3db8a35150a03c450380f280b31ad435c8853043608643848265043a07b4002805885a306f4479828115121adc35a86b90cf2077430185470efa00c416484fd0142196461d41dd88ba202441987d718e621b20decaf3037a19e44ac8a890d6e1ad435c86a30ce60eec427860f0a9a293c2ad8375108627fc5cd830b0c8628ec0ee8846837b19e44ac88f305022a2435b86b50d721a8c57983bb100a2114417860f0a9a151c2ad8359037a27fc158879900e21b9c16882e9146a139a579c67912b223cc1408a890d6e1ad435c845d077620cc436860f1836156a22ec031011211744094a7f901220cc40f844310d927fe417884f14fe206a479c6b5116e1fd23cfc30b17351a4e34987030b691a4e34986b50d6e0eec1b38af28d272a2435c86a30f3e23cc2d386930e0923ce38485b48f3f1ad435b89fd0f3e1adc35a867911e615123cfc6b5116e2a2435c86a30e0a1c0c2da869313fe3b4c233879f15ee1e9a349c8330f3a21b43118693103e0abc5cd8cc30616295c4324af395121adc35a86b90cf62bcc580843310661a4c40f4b0181221adc35a86b90ce619ec363843310661f5c63e8ba514563ab43dd87f1146230e40784af789b6305a579c3bb09861df2241c4831d651226244848b0cfd2bc624580ce95db00ec3b544e78f2200ec3f643af88c2139c027889507e60eba574c135015d029623180a4936f167428e89b688970e0c2254ae78d1610fa571c33b19552b8619d8e8095bf1aac75744398d2210e23f7c3b50fdd2b6e2f28d6c913b0ed444e4a39857228e2454c2b911510b0e23382c28d1b1a344bb4ab985f634e202fc5ad00bd29ee15c8ab89413118453d49e78262282243fc2af10fd24de23189e6802f012c00b452d8b5214b23c0c4671e2d1c26381893689f313e4384470d89f21c32235c4f908d511c627c847088db13e4236413989f204e209dc4f90275134627c84d0899b13e426644cb89f2132a237c4f908dd1c3e27c870e8e2313e438843fb89f20fea1ffc4f907fd0fe627c83f889e713e427944f189f213c227ac4f909e913be27c84ee8a2b14543c0413382661e0209bc1370f01047608e8780824304843c0412382461e02257c4af0f01143e2878780895712ac3c04135826a1e0222bc4570f01144e289878088bf117c3c0446988d21e02286c50d0f010fbe1f7878087ef0fdc3c045118a22)) (q (ReplayFast.packedGroup 6 0x57e335815f0f6a001c07581b302ba16bc3dbc6fd0f151ed60af80eb070e35943bf866b0f6a001c0d980eb02ba32542d747b587aa03aa0afc0eb070e35943bd81b3056205ac0b785af0dfa0fb40af880b07aa205a0afc0eb036605bc2d786fd0c7e059c3da888f0ffe30c40af889a8f6b03ac1c38d650f670f543bf43ed826a0fb2335c07b0a4918de49d8a608a4b0ac431b41af83660ac40d7802116860a6a16fc2df0f9114462bd88c08167009c23480b288f716041f7c685196106ce1f7847b0316047c1588511016600840d98b628a2311ec0c5811f056201fc149892f06ad138608f82b114f627d4057447b856228dc0df8021168628e41ab442b87aa1c12213c4d71a99108e43c887d180a20d21f7c7f705620fbc4978a3700fe06cc05543ef8fee0ac41ab8b43004206fc14980aa866b21e443e8baf10e90a8e23d84f0838719ac21e417b9132205c19a888e81d70ac40c782a301d605ec0df40eb81d605ee010893881d703ac21188aa81d724e4098804b136615c41d3814b054622a40c7869f0562285c50e830b06420fbc0ac852502f6187c31c85c70ba203ac0e182a311520ac427c83ed88ca02d20e1c69f0856109c36c40eb8ca60fb43d980eb038613843708a2d0d62357a1f7c18f0562287450b832101d61a7c150807b061624e4098804b136615c41d3814b054622a432983ed0eb6001c0078167157602d41ef83ef0c3e18e41db83f908ca1e1c32385110387223c0e188388a2303ac27085e50dc21ac43f544e190c621c45f887fe87df04c415880b5054622a40c7869f07da13841f783f90a210fbe33e83cd07de10cc23547b3854622a43c3437991161f84509837880bb10d46d3804900ba02d405688eb0e760abc04747af8972280c1be8513194904ce68b842e824304cc090804e8f5b0eec26488e8831314940c48aa08d2b099c34a47a18f260bb43d4479f88ca12e4475428f86220a3a3ccc7c50ff6031441e479185721d7a1c9ce6907251e3608780968ebf096c1ab46e78e061e1a371c9170f320acc3c746d789b61a2421f46b38b3e166c3f04693804e119c05a465d8c061b6211fc1a7140208fa32cc2c5022d194e156818f158119161818b0a8b23094c01b821a8ae70c0473c45638e121c3a2aac315030639b449144e78b562512238c001085e10cc231837c889b1a845a18b511bd9112e2f786d2876316b41f883b0888f1f9c04180171269111636e8562884701ec551408580f6170c042804e874f164403d83a687f716042aa43e5825a013a1eac4db15cd0f2e17788b28347053c0d143af870a15920b2c173121904de0b282a9031e168c12881c08247048c09b804e8737178c36686651d490dd62f78bb286bf012c1fd41cb8d3e072a0dcc6c3018606e2189c51d0c4e2c7c4f685f70d82175c4d082d1027e1d6a16ac469010622bc1c1844d032a0eba165c13516b10b2624384f284472c7c70141ed881612ac450405b86d63b4c4f6805a83bb2c8447d410384d60c4c16540a18d3a102422540938e7e0d7a02dc4b709560eea02cc5e90ecd00f602c88f315121ae401e809300b6058c0ae8161014220bc3f6880514561f4a050c4fd0062202441987d70f421fc2049ca89007a01640a588f30d7205d40bb809309fa00c440489db1065024e41787ed0446201202dc03d0ef22a2402c88f30d72016c04980a102e607b4018803b0ed6368c1d6828d0cba2062050c6b50d6e2a241dd800700b61ae44798059012602840cf86830d661a8c33d8679100620240ee8179061e00c401d84d504f61dac1c384c9008603c407989cb0dc602e4094880109b60b52049c1031012024c3e6410382da05cc3e887d70f960b8c01840a18d6a1adc1dd8103014109de018877c820701640b98bf5125a052c4798a890d72040c13b885519ca21b213bc089088a00c2081c6d700b205cc544819f17ea24b447986b30d6e1ae4339867b0cf2166c4a9870107aa040c0f6c83318a21fc2081c03100762f8c3b5827d1b4603c407980a70ac228c405c838509e62f1a050ca89033e1ad435b803d077623cc35986b90ce6200c40481dd006200ec4a982c901421dac1ea83d10e0203c407989cb181e02e4400880b09e6191457e405b951209b402c814b11e61ae402d89db10661f44049c03102d213f202dc26d033e1c240ee403d8d6e1ad41dd803d00b623cc081805902962a2435c870506ea0e6c04981ed1b0e1e3403887ba83db09dc13488330f6a126c54f409382961adc35c86730ca6042c0f680930f2e09a413b41ed869e0d4c38484c9033e0f2c756894d03da28c40bc800f01e10f2e53f80710f2e272c3ca439b86ea2a2401e868b0d720e6c0fe8c82873700f402d819f00b219cc157839b010601ec1ba8705151200f402d819f00b2052c35b86b90ce60f9426d83ca87cb20d45158a550fe607b43de43cb95121a2c5fa80590d4619cc33c86e3182e0c2c4a6875b0a8a1a4c3848afe87370abc1508e23063a06621bac1030ee500f6081877317ea25f41ba805b11e601640a586b70d6a1ae4339803d106609a413982e905d61fc40f687ba807b1ddc1348a55145609dc038803d0f5e1e442648939024e29ba01ec1ed0f1a24e4025803d04a6230a0f6c4c9008607b21bac1030ee61ae41a6c1fd003e320a0ccc13d03310b5616a880a80b7016c4be43399396) (ReplayFast.packedGroup 6 0xba41bc418d831a06fa004c3e30aa9000e1c586f9098e1b5400480031642185c726805513fa150c20587ef0182001c1a68a8114a2011c02581e9051207f45ec8981052a0f4e41a88410dae206214ac77105d21dc413988d51aee1f6436b87e485130a24799829517250d36263838b0012000c30b8e4d164201544fe80c1000e22943f7840b0daa11bc1a681e18d423cca071c8d50edd01562638b211e79002626383d307b62ef421a8a5109d1000e1c5870301c61be4263861903c210cc21a867708121034220846f14a2049c0768003000e011c024805500a2033c3b280fb06961da2001c12701da17242e380e30bb2000c1078009019e28c4055804d055e0ae40cb856f0f0e16043b883e317ce1f443e784430fc907861c586d5098e12f41be80f301e2000408d8b6d03c2033a2aac589071914fe0a9853a8a4b1c143bc45118866103441344fb85d22312274c40908dd03ee36080fa821f043c53644e7881a102404741b5914a06d2270c487020213c20dac69d036912362f185871a4d111e4ef80068847048428a43ff8812115c21741ed88c607b21fbc03b00690fce1ac893e875f174c2b743a98812116c5e342c982020b221d2c2b304f90e5e2198bbd1d060a0213dc6ab11da09ea1c0c599071d0cc635386a90e910c8626b8514854316640d24115807a0452112c83b06aa2db41128554853f042c55741ab831e16940d541b5881211640da429388c6115c2db83ae8513131c5288e6d00aa185c023427b8fbe2acc0a5848f028d08c622b8cf884571b042fe88f4811b023454d804d158d087e25c84631a3106262d2818883f7148427341eb861e0d120dac383115a06d447741b78a460cc20dac10509e5041e041845b1aca1a842048387089e295c50e84470456041c44a41b388ca2ba20d8c677081a1024356829e835f248c4a341ab855a0c7c5a1892f15dd057e29185d682b3122424640eb84a22b52054c3850add0216232879f09721d6c21a401b829639c200bc77f01061a840758461010a0e1c0c782b1128629ac003801701520334185801b09d102163bf8159019a0ac4535818b010905663bf80830d420ac44a180070efe020c158801b1a5202a43bf8159019903ae06680eb0efe042c0548159802e3512075c77f01060ac405740cd949a1dfa054c05f0ef10216158839708be020c208808500d6353407f848705921844066401790d603ac350808300be0ac4402801f015220bc52686111bd60ca40278021002d02a607582b10d42020c4a1805f058a0ba442980a90fd903ae15886a10106250c07582c510d609ec05484fc81d70ac413e82b10d42020c4a18159100613f437880a981d602a4003415985621a840418091149a18446f582a10652013c0c780210a7e056406882f50512205c40480350112259440941598d420ac40418a4d065237ac02780210c22056400f8017802e02aa0acc5c30f61034e6c580b301a62b0a075c2b1143a10440c5808481671ac41878c468137006c6e2405f8562017c0d781b3036a026c5b2405f80be020c292405f864205640db807b03662c340ac82b1016a049c19080b3052606dc03d81ab01d606cc0a5815f00be1bf4003816b02ce07ec405887d0f7a1fcc17f87030361057e0ac8a7b043e0ac405a8127021613840d981b700f60c843ad80b3052603ac1c481ab02be24bc0e385af07520f7c1ff83b5076e001c065816703d61be4283849b09321f1a0f5c31d0c6a08c452081ea86430a4c0ac80eb071206ac158815f125e071c05984170366000c09f815d064216b42708a7b063a37241188635076e0e041ff83a8864306cc0ae813f02b206ac158815f125e071c07585af0ca202d408f834f046107ee19083d503f50c8640389670f710a4e0ac82b1026a02d20acc1590cd60a4a0acc1ab0166105c0ac805f08d632520acc1b302b605740ac87f703560ac40af892f038e03ac2d7846906ae0c2c190831507e6108c1d28c0713ba20f21d2c4fb102d0a4e3fb81ab0562057c49781c70166105c07581b3000e2d8c0b78511074a11ac1fb85ae83570ac40d981ab0a4a0a4c0c5811f06ad14460078aba87db1a14288429b86421e2a0d8c49b1606259c43d40b3816624c408f82b10a4a01fc49781c705260d5a0afc31f143502ce07581b30562057c43f85ad0b560e243da80b308ce359c0d883a9053629ec1f643f3911e222c602883887db2d0c1ff8007079a2afc51d429b81d621fc1c4846707520ac46b383f31686143455f89c2836f0ac431b41b18562359c2d581b3036206dc1ac875b027e0a6c1f683210be50fb643f80eb0366052c1f68131023e087c5a182310c3e0b6449f888f10ea20e42dec6b119850fb6158869285370ac41f640b3856203ac0d9815f10fe16b42d587b5036221944368869053602ca27bc4f70a290a6e0d9814b01d60ac45d98da50bca21bc3f8885f02b220cc00386f900f621c46f8829a81670ac407581b302be21fc2d685ab0f6a04d4059807b1156001c0ac85bc8f6b0e240b5801302ce16f4233878107da29ec1d483cd07fd16f643688690b7a20220afc1b3036203ac0af87b50f9605bc2d785250dfa020c43887bb10c91f2e0d981b101d60ac4003815d143a16bc43286fd10e21eee1ea8c948f6b03ac158807b14d60a6c4d1886506160c54438883307aa1ac464a8b9b10d9))) (q (q (ReplayFast.packedGroup 6 0xb4e16987708ecb32843b8476191fe1dc23a5c9890ee113f60f784fc8dd31ba43b8474595161dc239fc1ef1d89114e22987708e4329dc3b846fd8ec21dc237ccb970ee11bc65ab87708dab25ec3b840c983de0322356cd470ee11a560f789ee8ce728143b8466b8e961dc2327cbcd0ee1191e5e987708c832a5c3b845c18b821dc2121c2430ee107560ea87708c6f07bc57c4245848a1dc231aca950ee1186e57587708c3328a43b8461793521dc230ac95d0ee1184e4b28770807300e43b84037806e1dc2105c20b0ee1081e103877083a307443b8420384061dc212bc2570ee1076e0ed877083b307643b8461183de186a300c6010ee117fe2ff8770841308243b8403f807e1dc20ebc1d70ee10936126877082f307bc0bc404783de011a0f3c1ef03cd07960f781e483d307bc0f4460d91861dc210cc2190ee1085610a8770842f085c3b8404380861dc2305c6130ee1181e30a87708427084c3b8421b84361dc22fdc5fb0ee117ce30687708bd7182c3b8416782ce1dc20b8c1710ee105d60ba877084a309443b8425384a61dc22e9c6dd09321d14721429185f60a422e6c31513ad069e15081a7140207d436745c38a4e2b220efcae10ee10616293818503be05220e9c1d30ee116f63908074842308443b84107802e1f5c3ec87d5010627444d181068b63206c00b87d28b5f188c2aa408f97b2023c0248a408b432574042828084d709ac5834589970e1dca2bcc5a10ee115562c188de835706ac4e0417382e61dc229fc1770b3a28ba29dc35d162e2d4a292c8870ee113a6616877083f710242068d17070a288c0fd44918c0e1dc2242c4630972378222ac4b90db105a62d581690391031618c8ba1018a17643a081d4888f12dc1dd425f84be196a0b2c1650ee105860b087708883380474d840b167510ae42a849910c10fce0b48770833b25d40ce43e5832a013a0e5c5e90c91063e0e5869f031e28521ecc593161d0c86085832084ab11a4231825487a7203c2c68806875f124c320871a86f3127464743359126244c61b42df96221dc2114c229031e269212ac809044b00ec3c9417b84aa1dc20a2c32d05b1032e38282ad0df2017c18a86530d721c0c41d8183044a248c0a2837913de0edc1dc85fd1642147c24784cd019627ac16f817b0f5630c4087886282f710ac3bf414580be0ab418a86b9044a20ec37c86530aa21c0c3828785113e032c19a83af0ee205ec6be87a70f8a222c409806d02890ebe38182ad062a1ae437c8653113e1c1441d878501960cd4112824d06ae042c1d78d7d0f0d032e15683150d72060c11286a1168a2e2424480ca875f258402f88170f563b8c3e44379985a09340b48df507b20c544838b7686c71cfc1b142e988ae23ba107c0171aca1f620eec5190b1a1a142ab41b18922107a0c6c03d098230b208ec11d07c902c60578e070161015633e86770812103420588f90a8e15344fe836b06ee001c1c285b503260ebc5c9402980061dec3be84c70ee200a438289370e0223d442780551096063410f858518de1f4a0c6c5870bb2118c40281531ce210d202ac937098e07b40ee40298ef200a40d8877d098e1dc4381818d00aa06fc47a86190f0e131c0df88f50b9a171c2e485d90e061be41bc84010cee083c41d8774841f131c55e84cf0df20f4c107888f104a20e443a86b105d209a426d8393182e23542b7818f0fb9083e263820f1ba60d6421a87751326063c63782710fa10f4e2678c2f168e202a1bcc1bf157a10cc1ac8775107619fc34f889f06f229944074379841e223c41c834d10e9083e2c3853e837f19ec35a86b71dfe10ca0dac15d03f506363be81b1031a01561b58054831b1c0c3be86f9005206c42638771031a06fc409888b10f2054c22c8cf907e606d20dfc7710efa00a437c81b1031a0a1438184c706f21dcc43a81bf0b0e17946e985a504e214fc1e983590d7223d421986190cee10344e9820f088d0de62638abc831b0a1438186f90ee210dc36b87731866223c56d82e907a61ae447a86190b9a0b64185869480531df42638771031a2af401486f90e060e941bc81bf18661b5c43c41bf837e10b636b877e86f331543ba40298efa131c0c681b10ee225f442588f50bb20de440d802912d20a043878485117a18fc683864f18da238c3ad8a0286f3131c55e88470dae30cc63785870fa60b2628883591a0a14ea0d8c77d0ef215e4216870506ca1dc40d882c8869b188c2de41b18e061be41db83b5098e10cc33d87ad12420d4c1a7827d03621e1c3b98dd3111e21d436b882485931c0c37c8365076e0ed42638435086619f433b867b081a1eb447a811b069e0f6c07880cf13a60b644f78992852b17ac323428990ca1b5c40f400380061df2112c2ad044a0c542d8400590021b5c40540038ef2000c2928771000a1dcc0c6c03d11ea248402a85430501001637c8005030206340dfc7e518de223a0c6c4c7031a31542c487750dae06fc2f282810fba07f60a58bf6837f0f8c32682370fb2102468e838c831b203c3e6814f17ed06061d28772801310cc2748434800b1c0c40983a511161f840a782a080071de437c8525098e0e2c3b8826d0e06000c47a867b0ce61ae401e86b717aa10cc1ac84bd01e603c4528811b16da04ac1a98355059228c42378af108aa00040028387005606040c68009107a) (ReplayFast.packedGroup 6 0x39ac179876c85c30b843e4876d0ed60bce01a806d04ea09a43bb42e18f9209041dd860108aa1db40888035068a0c2c327424189861faa01ac2f305ea1db44728035019a131c20d86b914921cac3b087f0831b229423187ae819b2bb43be403591ca0bd43b682f304da02440c68039024a0b8435c890504820edc30086190dd2292433980350f161304066424185ea1db40c6812505e600e4472826d05c2241435c824089831c9426042e188ba229c30d418d85c206343bb445d8d6a180447a877d0e4a1c0422e82f78dee1e2a0c6c09111ca0bd43b682f306760bdc31a8601133a29243c5818d00690bde17a876d11ca1ae417982f70186090217bc2f50eda239435c82f308a6024417b833b1b660b744b1899d03a61e2c0c6804f006a01e479f87b5000d21361db889c8fc3166c28f86270acd1f6e282876e806300c43c4472580621e243b987250f0b1c243c347258efa00ec3b981450ed6007c392414597521dca066c1450c360332392cb710df72c5400b43c78d062522066c04f133a1f6a018c031003e1dca018c7250efa00c43c58499007625ac3688d2f15322c6433486a7078e0a2c3b9876b0eee320c58a82730656005c0668b71121111de3ce8d2d101110fe2c382f3109905160e98144878b09442d1809a82bf076c0af405b8f0e0bdc02d88c3078a007c3bf877b087a11ec33789f110f90f163c3805b11860e1403682f700760f144a7878b18ca2c0c23a843e878b230c00f83c50b0232c43bf43c580b61dea137cc5b04de3c9c1e2856284df0bdc6b9803b0cd209a44e286cf091e17b4137827900da129c23982f70d9e282c71d82f704f201b43b685d90f0e30d43b7877704a2114c3f0878484df09bc04a43c585ee007c6b980d1007609cc23b86a50d521e2c4a386d3094e0f1424686fa928f178c37dc6fb0f0d250e21e877e88ef35cc23b86d092771aa401d82f71a5e1b4423a8095087f007c3be843f11861dfa272c4e50f15221e6308b9c8d03126458c8d1b110e310c340400380da01c4001876c818b0cec3528bb9018913de37b84f6818b03143b649318ee210ba491c40b08ca12ac21749139c6a1db2485cbd901591d06079876c83c702440f18740920f14840b18944920717fc3f248ff810e1024244806a86bf2ab41af8eec91fb12b42eb47a58f4a27da47dc07d016123c618089d487eb32a43be425f87ea097a25ac4b50ed923be20586b714b123b63528cc291d30bec4ea437f891e12ec1bf8b0291bf264448144b389661db2073c36b01cd1e96622889d1af5103e34f83831412266420787a513c122d655482af116a24e21d1c3a30c8d1136156844c918b0c0c3b942df86de0b7a2ccc40d0b31230e03688c18cd60ffa10ac21510a122f604a806f00da2022459cb8b1d4d0fde1fb877c9127224c3be41218242117c53448ad944e20ca454c6fb0f15087610e81e6848f0ae412383568c97192c0e583e310c109063b083ba82cf059c12048a19036207c04488288f571fdc14083590296050a2d0c7ab0b410bbe1778cbe913f024c29a489b80f602c244cc2cd000d224e1fb8778911f30d43c4412982521db2443c5e71c4d13a601e84e880530bcc01444eb86d613ac2068cdc83131a740c4402985fe00a43b641fb93b2167c28e89cf13f607ea3d7c7af114919ae25d876c8043048405a80af004227d22b1c06d0ed906362b1818c83a306440e88b928b2f19ac6f444e7846e17a42cb40499bfe1c12016c02d0092139a097c12f0ed9165e2cb8b0e91071ddc0a88a5490ff0cec15c89170f99084e63c81d7074237f412982128b331f9400341a78b32069a225c2fb08951fce20587f2880f0f1425343c1880e129c1e08f5290fb12444aa47178812298a0b4c24d02d106862f482fb047232740d08d1b06922a6438b4871883a0a0c434c14b1ca11b7636e8a5e83130624504800690c70d44057485f812e042c0ea4853826a090a427c30b190e0d5a425cd4b1dea1b3214bc6c9181210c414b84bd04351d06181876c83c70c040bd82ed0f7a049c3a087970bf617cc4c781e28e83049c3a087968af32aa4121439f8b0606921afc35f0cb50e260b0857880b7118c1f885a706d60e7c0f6805b13da0eec1c4860512591e163c28006908b37647148330908312446f74827802e208210ac7a9007621ba0e3c79b007621520cec19d038d06664d881990429205e3b5880f8eea1de4293c05f0edd03363b58775019a1dba0ecc52703b2175a3ffc6150c4a001a3fdc17317821f723fbc77108651fce33d86250dd6345a3b8c6150ee20a023f8c60107751dc60b88d168b4306e43f041ef8b421dc20b4c1690ee1031606287708137026c3b8408d83de0232014c1ef0051000e0f7800281d703ac3b847ef9bea1dc20c6c18d0ee11fb60f78dac8fd723c43b847e5969a1dc23d7c7af0ee116462c887708fc32b743b84137826e1dc2132c1ef04c91f2e56787708c4b18943b846eb8dd61dc23e4ce5b0ee10b460f782d08a9315243b847c790be1dc23a0c7410ee11f164d087708f7b2b8c3b847bb931a1dc23dcc9a70ee11ed665287708e571cac3b841e383c61dc23d8ce590ee1170e2e18770828307bc0a047ad92161dc200cc0190ee1090612087708f5728f43b8452d8a5a1dc2398c7310ee11e165df87708b7707bc2dd439d873a1dc23b4cb490ee1)) (q (ReplayFast.packedGroup 6 0x189435c8241010a006c1be87f31d92067c02886830502372c50187f7029612141dd848f022216e43988601188203fc36d84d90a0e140c3e2824507be136c2d9865b0c3e173c2aa86e105e60ecc51640858d7236cc16c86f103b5014600d878907ee0cec185831100a202340ee87cf075a1ae46d982d904fa0a04160813f010a04440f881710482076e0ed86be83bb02346d187f90ed50236187830b07ee07746d182810ed6052c04688310fa2339441e8c5b0e0102361408da3098e1ae46d982d91cd602fc104813f12e60e5c34a86770812023415241dd898e0c2c19d83ad0d7236cc16c8e6b04fa0a0406182c1027e279436d808480a30c4400d87890eea0c3c18582a91382154441881dd1071006e3c4801b00a2316c0b3c86b0ed501461fb8585043d006e3c48051003501f62c3878680370fdc49b84550bb212e4231807d050210d429f801a80a31e240288c5b0ed501f6028876b18b61f7402883f708c61c0425c893708aa2e8c44585d904761924311897f00fa1a7c47784b908c625fc21a83951dfd01f619d8079858209f2028c07d00a201e41fb8467114a0cec6d187cf046a05f462884c7103210d47358eff0bf21b6a03ec05107ee119c45284b90372059c4bf83591dfe368c1408395104a052c49f405180f20fdc2338285062201f438084b904ba06e439d878106ca01421cac21f126e115414085c7027a15bc1ca856680a30d1c1a1810b05f21d04076804700a2242a03ec31100f20fdc36b877f0e762164263407987ee119c452833b0c2a368c31289310ee2087c00384c3098e33741ac828102961b6c1dd8601114e0c4436b8c3d07760fdc19d88c3127e21d441c807d00f2193c19b84f31c32181a461c2f50f8a20d2453c825127e0bd43e28821075a301c40c489d8cd624c244dc4bd0e81221e05f80ec8a1b1fac286865a909317643b347f585fa09da3f5c7eb11511fc617d86d285d3139430d82e88fd7176424787670e021e223e4c30513a91ed637185550f291ebe03780948e2f0bf436943259ba22122191c3250646013a22cc6910cc20eea082c45902091bde34a86370acd028638b86f701411e6615689c08f17016c3b9476d807203ba3b4c0390e811d86611877c8e571194335842e832f0cb419581968e1f12ac494470d896624a2385c66b08691bae0eb86eb01860b7237fc3e706561aea087c48f021e131a082c7170142041445284f28def041427946f5817e001a00ac03f00291bce05f8730839f19fc0e782da8ddb007405a4329865202ec0844139897e0eea068c0d10271133606884cc89a30344268404581a20112074c0e90ed903be077876c81e303c43b640ed81da1db2096c12d0ed912fe25f876c895f12bc3b6411982321db208dc11b0ed900e601c876c807f00fc3b6412b82561db2092c1250ed9049e093876c898f131c3b6404380861db2262c4c50ed91326264876c8187030c3b640bd817a1db205dc0bb0ed902e605c876c81c303843b640c181821db205fc0bf0ed91b6e36d870e89f31b6c27c46e98db61c32362c6db0d891af636d870a89e71b6c27944ef8db613ba27ac6db09e918ee36d863a8c7b1b6c31e46398db618e235dc6f30f151ade37f878a8c6318c43c5432d865a1e2a197c32f0f150c96192878a86470c8c3c546338c661e2a18dc31b0f1518a6314878a8c5b18b43c5469b8dda1e2a195c32b0f151a6637a878a8d2f1a5c3c546918d7a1e2a330c6bb0f15186e34c878a8c331a6c3c5460788b223da0abc26702ad041e15781068bab1a0c36f45a18002226a073c67d01cd162e2ca89848a77128429d4229823a08a21fdc69107f50c4e2cd83128893374422445778fea337a2b1c6851249084e0b0821280430ac4010453f8b1e1dba202c1610ed106c620281b085ab167416a44eb82f61e62238c40d08e1138e35286e082bf1b040af41d182c207420d5c2ad0355130628e853e859711a416544bb806a162a00cc0370031117602f8d4084571ad411544538a3e240a20dc5a70cc10bd634e8a0881531a845c440a58a3a029405442e5900210fc40d422b8bfa0b920dcc4650869066e380878682cf19dc217414799da13aa08ec01713b210dc1c240f3823a1db202dc05b0f121e140b3805b01e63a1c0a34167807603cc04b810b021a059c0cd891f14b61e2a0cdc77d11e61db411589210aee0eea0b3c05b0f11051e3c4803b0efa0244479818c80b7316c01d877d01e6016c01a803b03360dcc49d845304e6052c079877d02ce164c0dc82f50dfa2a340a342f5807600d422e41b986e61db401a803b0efa059c239841b1a360bd40dc877688bb08e42ea8a9288a7346c33489c50d9e179c253441b81e600ec3be805b80b602521b9c06d01290bd64438ab285c32acc418419b83361dea137c4e30f15066e01a803b0efa059c07984631d35059e24784bb0ac62bea079c0f30f0610fc3c38c5b098103ce17a876d00761df4048826d0f06316c25d8167058a0b840c6845d0d6e0eec303804301e6144c0cd416785ea1db401d877d0f0609bc62d84bb006a106c41f84530b42001c01f87b506e6047430b816710562da43f1441b88361dda260c70105c1106e01d877d01221ae40c642f5821a3b8a179c875104a1024350867e85c309bc3c4418d85c212c43b582f318420ed462d8097021a06343b642f391ea) (q (ReplayFast.packedGroup 6 0x1dac0cf80190bbe17b41d6886b071d0eb617e8a7d1a5e1cca1c7c019082e1dcc01a88450e3a0e3c03a853304f100663b5812510d60062092c49f0e2d006655884170032123c09280351ae600d4367866904ea127438d873d0e910496068880280333484369835919b20844092803900320eb4074403182ce00c216dc779007600cc3c1876b05b60cce435877285b7161c2f18035102212ec367849d093e19a4198873d04e90a4623380270b5a2b546b38ee7041325d43ad40df94da1f5206ec6970d360cb4776856e80671de4019869916fd029e19580a681a30494104403380661de462d803a806700cc3b740a781860b6a051c467024a2aac10840338f121dac199877901a200ec3c182910066029c24f82fd0145029e3c18291105a01dc24780a392961dda03bc93108ce1dc4219827d0c4a029c171837c80670f9c1368417007618943f9827d0c2a1ffc051849f02220bf43ae830b05b602dc3b180dd01be193c1de807700661c6438f43338ef2034401d8783082e1dcc2c7803502a2348c2ef85ed118e09e469789c50e9e127c2de42578a2e146434b867e824b049410840d18f121de412b87830efa00ec5b8876b02161264283896b0a76143c199877707ce08444c380d086670ccc09282fd092e2f3c389450f8bde2bd2285c0391785140e4e28c8284af1e0c01d877909fa1dbc3c487870efa1264148853b0666140c12b811105fa141c5e78d2f0e25140e4b5877684af084412b803689fb2dc43bc448d80621de203ec07d0f0510fe6b88772885301fc71140f782a20c0c07b403b8d6e00ea1ebc3e705b1035e06b809480770bdc01d418d831a1dca164c43f0ee500ee3bc83d7091a016c164803b11b2205201dc03b091a101e3fc8778807700ec20b877909fa10a43c18587080d13f63bc848d00b602441eb84d98ee62f243d642c98ef212343fc84fd00761de4246805b09b220541eb87830cd610a42f28587059113f63bc848d09b20244142805b0f5a205226cc48d0ef21e0c26c84e585f617bc34482850ffa1b3a203c2fb0bde1b3c354844b1a76101c30e44d9850a016c04887ad0ee512363b584d90ee61e243bc8035007611943c18429091a3bd425d44d9807611941eb82b71ba22734217850f01690f6e2c683da807700ec265c0cd0ef100ee1eb8779007610dc00b84ca80771df401d876b0996217400b44cb90d60512261c917050512ee2f186d2890b0cac378447180e228447538b8b0d962a7a1aec35d0da510a6454878687b70d6c30e43a9913a0ea21ebc8a907650f3629c866d19050ece5bf877887530ea43bc43ad87ce1bac37a43a98f0612ec3b94211835e08440274209842206bc104874086bb3484366833306ba1aa4355857e82470ab402f8315066e0434091439786561d5a1cac30309462e0a1b4c4e514190d1e1958634806f00e43a080e9018602fc26585c1006e0d1a101c12706ae190405d82d7040603a21a3c1d7000d0cde12682ad06ad034e07680d30e810216335846501090cbe2638abc865317242e3896e8417030c3b680ef127a082c16b409f813e24ca055c1270e8202ac07484b514610bce44e866b0fee118c44d42e3898a0a5e0218740839715ec31181ca848b04ac1ab423b948202ec027421f8256013a051c001017e247437980a30e1a10c477f8dca84230f9c1978210835f0f9c19681ae842302ec16d42098072013a0afc779001e1e0c5eb85d90c4e36c40af82e70eed07c603f832883df10a448d41dd8a3e05843f2836883b7030c1dd40638d2e18c433088fd0add00de01b83d7079a018c10d41b9807e1d02045c7a910f6022c1d441af83a60b6209dca530f5104360c581af1bd503fe01c803f127a1bc400380bf148103d6669874101da1bac069c03f0de9014641f86531055003e3c4800f00a21dca046ce6b09f9021644d870a80a301443c2833b0c7e1b6a028c05b0ed60fdc38084b908ca1e1c3c1843f010a014435c8044810b119425c80450cf61caa028c0d30eed011645287b080371e2c3b5400f8f12006c028804507ee131c19d80851cd609f41cb82810bb2103420587f3029622ac4f2825d0b6e1b6c1a3810b0e8212f41ed800f03720eec68b82c10b8e238c5d9885b12f21f72042c3f7010a131c380808d081a1dc414088ab04ba0d0c1718c710fa10236219842f097a144c3a0408587ee131c3bb80850ed6023436c867b17aa09f421980a7113502361fb84c70676023420589e50db50236219842f177a12f41be87410026029c1414085822602441fb84c7067622fc1a382e304661fdc25e874101e203d409d804b010a17ac36d40858db21ad4306404580a2006c3c483f7008a02143048771011a044461e8c41068e20f411985eb01fe1dac6d188190dae20d422d82971b9503fe0888096811b1c0425c842f08ca1dac0868a67188220f2042c0ff010a1c0461e8776810b0cec36d83f7067607bc3b58a670a161eb2022c05100361e241fb833b0d72023407f86250fe609041be808503b61e1c36d84b908aa07bc11884710c021dac00389af077604340eb8bf9068e08cc108804500960cdc5e48a5d0fba36843ec41db8f121ae41fb8051011a03fc12086830c7e1c042f581111cd6123c25883bb0b721f14140814b0ff62ecc28384d9076503fe17c885906861c04357408d80a2182419d878907ee) (ReplayFast.packedGroup 6 0x146082877301261e0c6378783012600640a98bf1001e17945d981bb0f4609c4014885100a21f8a0ddc0930c7e01f43c181530bca006434188dd0a6d04163b980930f0631bc5c381050f06054c04985e5037600ec5d98adb04e200a43f18653107d06ee0e4882a820b04145c387830126179400c863f00fa054c459876b001e08b4293878302a6024c31f807d0bca06ec00c8683162a16c2116c78301260b940e2c705105506ee459876a820b04143b98783012608dc56541058076024c3c18589020a201c43087d5103a054c065805f039220c43cd82691d4d04162c4803b0ee6024c00c87830bca054c5d981bb038a04140e487e3004a21ea0e4c02915b50416415881f020a20820e2c7830126179400c81530c7e01f434184db087506ee3c180930bca00640a9800f0c7e01f429b866d101e06ea0d6c96f06522a841168638831b00646d887828127024c3c3418994d6001a0a7c7830b1e006436b88470812116c34e843106b2154c4e5882e814700643c186d7108e24fc204845b121d024e00c86830f06028c0498189029e315419e85ef0b1e06320c4c0930f0600646d88778829f052c0a783330505050e086821e80271e0c2ba83d30312072400989be81471dcc05180190f060c044a840a38f0e024e122803b803200de0078778803300ec16d878d00760d143c1858f035a00640e280a304da0cec12085e3068e00dc3ba858f0bc61c6c1538445050612740a581430bb6024a01bc0371a0a0d4a1aec68911b61dda1a9c39b091e1eaa01bc33b04da163c2f183470d8e09ac01b8832868f12641ae4211898a0eea01bc03704210d1600c80a3067b09f4199c2b30edd0b6e051801905470ad43b540a786761b8c13e40a38ee6028c05381ad1a5a00ea053c0a30f0606b40e28019014e1edc04887871752186414d827f07ce060c108812b0b2d09fe56f8776814f00ec0d680a30f06071400c80a70b0e178c408871b04fe05446a5839b0bb61274049c2a1012509fe101801881c3038416b40a78122080c0cf81510b1e0afc3ef847106a61edc41e886d07ce029c1a3823385c60eea101c76f055a2ea2051c1ad038a006401d8783014609fc3b981510406127c322420382a21f7c10187970466094c108420382a2163c3ef8127040620442f1839b0286176c38d848f093a1d04049803907b20c8c52142038f6e20f418d820284ff1dac3b98019055e2ea2051c0a3035a1e0c01d80190ee6127c18184bb0521028e0d681c5003200ec3c1827f05461edc3c380a30f261e3c126823315be1e5a119c31b05920d5a051c7870bc60ccc56f81270f0e0cf416d87d10636028c1ab87d504660f6216dc12705b50cf63eb88330636191a199c1270f9a202416dc6470d260c8c17183f90072279a151c2a30ed50b2609582108547006415c876e84ff1e0c0d681c500320cec01d849904fe1edc3c388110bc60d72148c7b70f0d09fe00c87b700f900de129812b006d07262d281c884cb010c1ee42598d2e148c3188566835b06b43c441c584821e0c63781c484af0d5c35d826509c20a8c076424184821e1a122c7030f1107160e2876e84831edc00c41c580320e940e241c7824e071a10fc11b043d071e338880307ce0c6c123835704b208ea0e2c773035a223c3c141c38fae017c40f41bb9d4e1daa0d6cc570031067627885bb0dfd05ae18d83e70c320ab46f58183017608ec49782448233208c3c140d18676130a019c301153100663bc8033003200ec068803b006600643c18c3f023204943c4415b8f061a1428c85870aad04662f7878881cb26e40ce40d185f22a42019c77902b61e0c0728019006600ec08c86990f0e01f42f280cd098e25a42c281c304fa0a045f2814b02d606ec0d683e31766345c40e869701a1070e2f28d050d1206365c58c8282b71de4019886b023300643c1811905921e1a08cc69901cb0064019803b0f061de408c878900361394072838b019a105c0ad857505f617bc36787f10d521a9c24e80930c39056e3b582fb117e0c2c19e877481cb06340e1881d0552039413f84490296056c2378375000e021c37241c3831a1634225861d091e0d64004418d8efa0f6c0e341678f2a016c400411980661e0c00c886b111e1dca00cc019187e1de400c803300761e0c0b381191756070c544818d0e49070e43587730b0e007c3928a89048207141dd84b114061b6439d83590bb2209c0e18534838b1c9454482410ee6007c0888587006a0d1418586010db2123c53682570eee276c0a58ba90ef62ff40e242578772193a0b3c0331756162208cc77900660464048805b09b1046600c87830232161c54484c70db218042ec82410f060eec2058a0306b2095c29a41198ef200cc01d81670e4902f608c80bd01d90346522843280630d6c13140198ef200ec62d87890ef200cc01d878305b600c400c876b01a20a445d5877285230bf424f8125138a14c413940d18f0e21ac3b9858d04a200d4199853100ea09cc4ed89c5091e034415882910ef503460688818866700d45c38ab10da61b3c247866904e6052c068838e80eb099c01a8272803300c43b58019066617b42ef819f075a0ccc20b886b0ee600d400f88450e3a01d40a5852f17521dec2ab81c480eb01d413c438f903220c415880ea86671dac20b8333006a1b4c367849d09261994353889e8033))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c01786a50bc6282c1d78379139602ea022c11b0256190449e804f03a6038410b40318232004c018876b008a1df2018c031014e1dac028802f0032049c157805f0af2315427c817b06ae0c745a1831f00721d0407484b31462033c166817f0d59029e009877c808b131c02881270e82011425e8a03086619ec3d84045898e119c0df8044806300c40538144812b12cc21940318f06163c3b58b950109009605483568027105c0c68013004a1b9c3c440258032105c449809501de00643418783005e1dbc2b68baf004a00c43bd40958032105c1fb877901de034c00c801300a21e243ba89cb17521ddc04a877300de09f4100834b01ef02fc6d9403b8dd600ec00340ef81de1e0c2c387731a0a069201dc0bf148200e401d40d38032105c1fb877901ee036c06940f781a60a1400c841707ee205c077c7830b0e2e5206cc9cb0031034e31f8019005e1b6c5d4876b010b0ad43b94013805e12643c180190026163c3b385ed0bbe1a943688e7d082e0fdc0d2823f0a661cbc0d88754807704ac074401380321a9420b802f0f0639f4009402f805e1df400c802f07ee1de4649822d00321a943c1803b16a60214097802f07ee178c5058767091e125406980bb0cb21e0c00c822d0bc61d9c247815b010a04bc02880ef01b103ce1658bba81df1d0401c893881b3006401783f7010a00ec3c1822d0d4a2d4c2f18a0b0ece12540698c5d0177014405d888c81a7163c6a5841d170902ee02880190f061cb438a851b0c4207342e240778bea2002032c0650c8202ec0774065808603fa01dc07700760214097822d00ca1dba059c0430775019602881df0ee500ee00c803b192608b43c185e300a202140978019005e0fdc3b3848f0166245c43584c30dba1f5407689af08d20192059c019045a1e0c2c385e30ece02cc15381528167006401783f704da08b435287831416014404285870bc61d9c24a84a101a60c1c05982b30671034e3c180510e6e1ce4394871502aa176a059c76b0f06161c4388094810b00bc3be80850f5e1daa042c077056a02143b9878300ee04d4028807311062a941218774810b02cc03b8085192502ce03b820900ee2ea404cc05f0e0a1f8a042c0190caa1e0a03bc0190077224c017c0d30132014406c866b005e01dc3c3812908ca00ec00c80f70d8e021407680f507e202dc3bb80b3034500be09b81b308c6115c00c8099005e00ec3c1858f01b219ac36380510f5a1dc414087f705e6052c0b8835901e624fc29c837d02be1a7c28b83b5076e1b1433f41b381b2014444e813682a31bd44b14137803603da06cc09901b21194203876a81b3006401d802f013203643c1858f02a22e543b940f781321de206cc37f0ef1034e00c803b0d4a00bc3c18099033e014431f80d90cd604dc22b846508c6282c2db838501ee056c0d983410f5619ac63f880301a6057c07941b3858209f40f5413781b2026401d802f00a20ea206cc03b0f06178c00c809913aa0bf43bc403b8076026664a8787013208b415a80f70ee5026609b80d9026e026406dcc550ee5026606d8099192a1e9a06dc019045a036c24780d59606025406a809681b7014406d802f0fee0d643c1858f00321a0c140814b07990546028893081b7026409b8c95102502e64fc80b907c9026609b809901b305443b94099845a1e0c2f1801913aa1d9c06c80db01321daa0a8c051025e0bca09bc22d192603de01787830b1e006435281510d06067c20b863f0736178c07b8e51144a176c24788cf1d4a0d64253851708ea212c36f861f0f860a4a075c07b036500be3b780eb005e04dc00c863f0d8e1af209bc03b01d708b409b81c918aa03ac3b941c99752072209bc1c900a204da07fce1b01fd08b6382878884131c1440a415f83a6197c1938a9b05ad04de0918ba881d700bc13f8782805f1dbc3c380190f06324c341813708ca00bc01383b106ca2e44104815f01d5082609b802f0f0e01441ce877281d71c3c1dd402f805e04dc232822d01d60adc19240eb80321dcc3478774810b04a4042402f826e1194028878704a20ac401785ad004e03ac6b38209076100be09b8017086e0ac402884650f0e0e1412085a3078a0d040174241802e1e0c601877a845b324c3bc41a39006068c19083c6826f324c09b822d00a22eaa116c019045a26540b3422d900a2e1c40d41378f0e324c09b876b00b61de209bc11900a204dc0f5c76b0f1620120d1c80510061f040f540a98ed224f2009c0130edd026e0548d4d06163222009c01907ee068c0c680130136072602880d18e421dca04dc78700a205ec42f876a802706340d187870f060ae40e48013013616341ad85d30ee5026e0e48051100e2f04068401380be0ae4028817b00321a0c3c1839d0b5a009c400809b12ea1b5c003880b05ea004c5fe41c98032078c10641a38efa1e1c00c83f7034607243f187030fa507263c3824500a22eac40241a38ede2e1c00c83f70f0e068c0ddcc230ed5068e0d1805f0e0620aa0d1c70910a1024e02781d305ad0146049863f0f0601f40d1876f03760e94028415390e202543b540518032014435280930c7e01f43c185e502a6063447487671416123c18088050a220a041ac886883770144049863f00fa10fc3c1418d912600620a9c051031a1f4a028c0510126041611b8f2880a31dbc02883a50075) (ReplayFast.packedGroup 6 0x3a20dc41b001d11c6426800e88a7114c00741e183c2003a16fc2df001d08ae115800e88971f84007440f881e003a052c0a5001d004e0098680823b04740074449920e003a109c213001d1116591800e888321f4007443f9c82003a0fdc1fb001d051e0a3800e8877210400744379e06003a0e8c1d1001d05d60ba800e87e70fcc007416982d2003a20ecced001d1056339800e880f3084007417382e6003a169c2d3001d10162a4800e87f31f9400743f78eca003a1f2c405001d05860b0800e87bb110400743db8a4a003a1ecc4e9001d0f4e700800e845308a400743cf8982003a0c7c18f001d0f36799800e836b06d400743c78fde003a08ac115001d0f164db800e86c7004c1b1405580aa003a13dc27b001d00f601e800e877b197400743b98d66003a0f6c1ed001d0b5616a800e8447088c007416582ca003a189c313001d0e9e1d3800e87671f2c00742c38586003a1d8c9ed001d055e0098156867f0cfc00743af92b6003a1d6c723001d0ea656b800e874329e4007439d8b3e003a1cdc55b001d0e3e28e800e8713257c007437d921a003a1bcc7bb001d0dde2ce800e86eb232c007437192ae003a1b7ce9b001d0dae457800e86cf1ee40074187830e003a1b2c59b001d0d861c4800e86bf2244007435b92aa003a1a9c9e1001d0d3e496800e868f233400743458742003a19cc6fd001d0cce294800e865f14b400741a98352003a194c559001d0c9e592800e864b1d2c0074321932e003a14cc299001d0c1e47c800e81fb03f400742f391ce003a172c8b1001d0b6e3a2800e85af1b2400742cb9dc2003a160c9fd001d0106020800e857f16fc00742b78df2003a159c6d5001d0ac670e800e854f251400742a39b7a003a149ce61001d0a3e68a800e8507254c007427f8aee003a138cb21001d09be26a800e84a324540074245802631aa120c8d3001d0886110800e847f27ec00742178c26003a108c013123108262fb800e840317fc00741eb8bfa003a0edc54b001d074e2a0800e82bb0574007416f82de003a0bbc177001d058e0b1800e839b169c00741c986de003a0dfc01306c106ce302800e8363182c00741ab8c1e003a0d3c371001d068e2a1800e831b0ddc00741818a8a003a0bfc547001d05c62a6800e82db153c007415f8a42003a0adc51f001d0566248800e82ab16a400741538c06003a0a7c16d001d050e1b3800e826f0dac00741198b56003a082c00f0b360dac4db846713da1102080c10109e5040e2e186390add03fe007869f0a3a166c42687b909220e144f089e300f6247424483ba81eb003c25984c50dfa0eec22c81dd0a9902ee00783e701de121405d867e81730ffc09780ed0e822a6c01f8039168625b405c800681df102c5d640d9801e06ac1568228803300643c4407d801e14742a6806313f9006600c877301b21dac03e80d110d60eca073cab7001d01f606c80e10eea01f43bc40e1810a1dca06cc77300320a8a06bc45b11f5035600786970a3a166c248862d10fa21341af856680bb04d4232866b01da23ac07a853d00ba1452069c00f0a3a26dc2ce87b90359006600c878881a3003c34b851d0b3618b442684590aca27dc33f8385081a1d4a067c69104de12ac20581588197003c2cd8b1e8147287c430401980321dcc04880a3016f00dc3b740a3833e01e204bcab90ef101f617d828e806f26ac0074019806e1dcc00c807d0d6e028c065829080fb003c03e84ed082901f6148800f1caa105200cc01900fa0414042407d8eea1adc335812f01da02dc35280850206003c335812f01da325403e883c8033003c28e80190b2a025c34b8085046e19c427380d1019e20c2068c00f07ce240414040cf801e312c46540978b2a0214343805909fe025a00cc7750522003c28e86a50dae006404289cb019e21e441e84090d3a19fc62286c304222332067c0cf034e215a067c1a7001e1a74204859b0a3a1e944184019801e0dac4db859d0032176443c80e7079d032e06b80d481771bf42cc40a98d9e1aac3e840a3810a02862f487c8810b1054007407d817e0a62028c00f03da1bf44db403783020092017c59307c62ffa012c33d0f99006600780a109663b4a009c52b001f004c0178019004a20dc007401380261df43bc807d006e014406d8085005e1ecc00c408580321a0c01280130f0610dc6b28ad1070e220c1c5810680a300dc03e80db050a02443c1802500a215e4441881680af017c157845b13a2020c2d082cd00ad01f65d48037005e006403e880510361b5c42380850152053c68280a281531cec204845b08620f44012802f00a213442408a830ffd0216402886b0fa501f604280378ed600943c6802e804b009400c807d0d8e00da03ec02500321ba4017402580261df400c8683005e25dc012802f0e0601f4373877f065e029e1c8877a808b1f6406588348063287c41840258f121e0c01280310b1e2e5406d403180321a0c3c18b9100620114012809100a21dbc0538b5d00a21e645a1834f0ed101160288044814f0ab418a8143066d0096053878900a200945d4804581a21dba012c77500321a0c3c18b9101b21ddc19d803101222ea4054819f00a2009426284b30f0e1f141dd402589d6009408d812b008a013c49e87870be617ec0e981db05ad00963a080ed004a00fc05f82bf0c2a001a054c0190d06)) (q (ReplayFast.packedGroup 6 0x1a7c0fd867f0cc21a441f382c102e226ec0a580d480631a7c1c787e300620fe40fd867f0cc21a441f382c113761f420fdc40b1a2e0acc089c19302c2170c1dd40318bb206c41008b9d077603bc3e84003805200c43b580950226016c01e81fb0ef209040f581ab0e061a7c1c78041014a000c0d2c14d0349000e02d87d50776000c07784fb0fa109061b98231807a131c36c4113805200c434f8113046206ac0f583bb0473102c08a4231807a1152089c029006202361c7808d035607ac47783ba811b00a43b58095007a07ec1e2816700aa1f344028113046a22ec1a484c70119015601e81fb0902103402a83070741059e1c78c550e061f34403829d10260d645fb814b02e1025601e80950566064c0b085c31da2297204ac38f080e0fe434f823880631dac0188019012a1e2402d80b90ef1043e34f838f078a060408783848173221464940958032016c01880290ef20dcc33580b880631dac00c805b0ef2006404a826d00521a7c20b838f01b200c408087e310c205045158897107e0d9423880ef06260eea080c8f106021dbc3bd85e10be234bc1b18380806300c43c440db8812059c0438d4d020201aa018c02901b2006404a80db0bb205640d882010ece123c3c3803108de24a41dd4031819e0064014869f071e102401881670671033e0c68008806317645ce869f0672033c01840db803234b404a80290d3e0e3c1fc80db08de0e141208231081a19fc218842f068a123c5818ab3110220f44068830846308c4081c69f071e001c0e881930205090634f838f06ca11c44f1823f8e1a0eea06dc0290032025406d416791fe001a087c8ff0581036e1c789f701b213e41b284410302052c1a287df0fa20356150883081a70a3c0a587de812b02541e285d911e21e2204ac37506ee0f1400f80290d3e0e3c0698367036208040b081751a2e025443d83bb09b619fc0ca847f072500a60b380cb05ee1dac20b80d5187e043c01480db008209044e340db882e00a434b823f048222e413c881d02960f8c2c980da8483016c0018c57108508fe1c7839d047e06d411c410f8d2e043c140816302ee08e668b8114821f010461f863f01aa0e3c40383e30b26043c0fec7cd03fa0eba087c39d048208e461740d5880e0b4c1e280d50f0e09fc02d8c571086043c1ec427f880e0f1416980d5010a1e1c4038a1f0f99036e1ce838f01b5099e3db889682cf032c15484b902ce099c0b181771a2e09fa133c0cb05520a040b3c2ab051a1dac20b816702960cac133828d878a07b41d481eb0775099e20b82cf0ee6016c13341678ed60dd4146816718510a3620b82cf051a0c4417382678052099c001827485cf1c1440242cf900e016c38288428553032c16782e7061e05dc0b18d170082052c15582a9079a1f3c40e8bf7079e20a4237870318ee22ec40d43cd82ee058c0a5803d0dae0f341e7846f0fb204cc5fb84c710f222ec3818846879f00f41c7869d19760c1a1e6c38f13ee215a187c0cb05ce0aac3ba86d7029600f420b838f13ee0c3c40542e7859e0dd406583a1014a0aac1c783cd0f9e20741738828879b0dd41d080a50dae029c1e642e787c6098c11b835905cd0f361d0803d071e27dc43c43af814a0a7440388130f9a0d6411b83e305cf2fac0b842cf81960aac16780410ed6053c0a5841705ce0cae4008167103a00a4001827885cf052c20b86d705ce0c3e0148b4085cf053c1c7803d13ee202a167c0cb06be0e843c3837505ce2ea416742e787420e9436d42cf805e201a155c407007a1154155817302961dac20383c505a60b3c52984c707b10b3e3e682a1100d0aae203803d08aa0e3c203817102fe15c41d08407078a0d64042829d07b20aac3cd8dff0f4d0aae52984c6853b0a7440342a98d8e032a0aac1550f0d08c60b08006806300c43e8422982e208041dd41ef8e761dfa02ec4650cd60dbc02e41e98602052658d89d4814b02943c34141829a2fda06dcbff03b503462ec88f0819f1b0c1e640cb97520062052cf05059d025e18189d4812b0f141ba81b1040205840ba8d17026e0eec0f68bb9012901ee2168774803300643b980db0f12368c03d80cb0ed60e3c067816303260504068869f012e0524330863113ee02920a4c193071e058c0a480cf0d3e0eec16084b70462029431981e907ce0cac777896c8283170c0a040cf871e1a442058a58819701ec3b580d10d3e0e3c0428097019e0a040bb8d170902032c33084468197120421986610581025e065809682830b041dd81b102e101ee03d86bc81970f141ba837708920f3c0b98d1709022ef42e5861080f71a7c1c7836508e207bc0658d170282120407382ab14ea01ec1c289e30775032e1bc83650d3e0e3c0b1819311c6052406582230c5e03bc0f4414186f20ebc244838f06ca07bc34186a50d3e345c240822902820c1458189d5091e1764217835b0302115c0a58345070a159430f82a10dc2210c187883082830d941c7847106f2105c33583ff068e0e140a089e318ca11cc1dd422984520aa43e982e70fa20dfc1a344898ed6025e04b86ef045308a43b743af871e0d940f78471026e11241d88d1707761204003847f1b8107be0c6817703b5036e06d801880f70ebc245800700f624720cac69f071e15ac2b281950ba218e2007c1ef001d121660c800e8903273c00741dd83ba) (q (ReplayFast.packedGroup 6 0xd640c040a38d2e0e3c1f3867f00060382024c16105e50066051814500920064058869701ae02143bc811105f21fa41a440d7829e0d7c1ac80030efa126c20f80d188020452058c7750006006405181450d321e1c34b8037010a00f43be80d704ba0c3421f80b1014a034406e883111120f8c587861f158a123c26484b50a020eec26b822b0d76089c0f240dd887e00f434b8003071e0cfc140800719760e1406e81ce81a310fc34c825d007a1a5c1c787d5161e0cfc0038ac519760b1c264838501a102c601e838f06ee04542008299058e09440588b6f0711035e02487788147035c00180490efa00643bc80df01ce20ac3e782fb046a0d0c18580ef0f0e03ac25683d7014503be2f48a9881cf035c0248779028a0064073871101d71a5c1c7862d06ca159a073c689095a23843bb83d7087e065a070c43f0532104405f81cf05ba0cb40cb825903cd037e06b80490ef205141bc8b7e81af0514024839d029e21ac001877d071e037c10a40bd8006034a024c01918ae0122051ccdb19790126024814500321dd405e807d010a0a4406b80a30fc5037e0ed817f06b2176404640bd8d121edc3c3807d017a035c140816306e227a206bc689093217a43fe86cc817b0ddc1c7817302ca076c2ec83590f12023624c8b17174101261d281448087049c076874109c2010c01c8323009218c431983bb017a013a024c69708b21aea019c743037d00be2f480328033000c046803d00921df40a2802f01ae2284141815306b21b6400c848f16ce208206bc683000601243be86d7011a0514017803d01aa0a0c1de801906b2123c46f884681ab1df43c380890ef1006601e8003071e0a0c0a98365077a0f4400c81a8805f000c3be838f073a0a4c0a7809303b622843c386d70112211c028802f1085034e3928778809302340a2868300fa15b43818787074a012402880a5014d012601e838f0d3a32ec1d287030f0e0064052877b00920d6418381708197101c12281fd100d0046103822a801b00f436c8003071e05c400883d106f60f1c006835106aa06f432040c385f61de204fc0030efa0de41cc8778812f000c246408d8d06000c046856d051102363c4808d0bb2000c1fa408d811a1e22049c14f07350236352869d028a000c1c7807d1742021472a85e90f0e0d941ad83210302053c0bb875b06e200441bd8cbb076a0edc1e880f1017e1b1203ec0030ef901ee1ac816c8063000c1f9824d0062101202bc301041901562478319156620ca029c0c3041604ac08d893d012501461c783770359010611080318022086a00cc69d071e0ddc1c1856106f9000e00c803d00f601f4018800300a500c600c807d04a20152001c07b0062000c04f809718ae0062001c041003201ec03e869f007a023424784c7001e0a0c001878700a22014747880680a3006403d803d00fa1a7c046800f0506000c3c384c7091e010402887790e0e044406f40038082000c03d8057055e014400c807d0d3e023426381ff022a09442d088b508020b2c003814b032637cc3b988c914aa20d2046c01900f602c403ec69f047101ee03d8019000602340a280e710d60e1406588b7000621ac065869704720b042198f3d081a0c1c0d5807c81a30eec065c38f03d6018a058c03d0db209c40d583ba8153035c003409584e20b0203dc01900f600f404a805384a21152016c327085e014c01680b0812b01ec491800280f701ec046c019007a0e3c4fb404180820062018c019012a00a65d480e0803300a40658031011a0064028877904da2dfc04fc69700060e3c31683650aca027c0828384813f000c22d80d0811b00c401480cb011a025e3c3805109f9023634b838f0c5a0d9423881590882238c2b2845907f20774087800680b7114c1fc81b1077500c601486b70f1200a40658031011a00643db805100b61e1a046c29b0006015c1578697071e03bc1f3839712e201fc0ce82d880631e24065802900320a6c04687b7000615e402880a500620bb418187d1024e093a018c0030af200c445a87770d5607ec69b4031853602343db8051014a000c04f824f00610236001846706ea05840ba8d1707a5016e18085690bd202a2014c0cb00521e2400c81e900a209b402d8097011a03461b2838f08e2014434f80030106102422782d70906088c1dd81790326112a04bc05104da000c22d808d91e20e142ec808c80b7000c09b8467078a3b9c42440518006051c08e40298006032c014809701a21e1c028805a81a3000c232869f01fe020c204844f0a121cea04bc0290dd1016e08e84fc80531e240658019005202e406883010d4a09b4341800300ae017c34f83c5070a016c2b4808d10f2275426d85e10be234bc433408d86b60b441a9405b871e1f64476861f110a0ee42b2402980521764065800300ae03fc00c84f9012e0172014c0cb0006015c07f83c5070a0e3c1fc857900320abc27c80eb01a6040a001c00301aa1dac014805b18b100a600180d505ee00a404680d58ed6006402d87790052036406a80190f12007e00f876f029a2c2450782a1091e19bc3bd8abd1285035600c805b0ef2006400186b70052000c06a81b10402000c1208ed1090200a2133c2ed04f5090634883ba81ab0364018869f082e0e3c1e283f901aa099c430826306b205c452981611a2e10cc33f86611d2903561c783f9078a) (ReplayFast.packedGroup 6 0x6401880d900061a7c3828049012e0ddc01e808d0016064c1a0836b122203e46318029096a307c3ec40978d3e0b4408a837d08260942005c0190062000c382876b009202341bb8703071e1e1c04b82370b2a001c0e4818103b617640d6800b0c9a11b45f4409786ee036401e869f071e1f340038071039213ec0c087d103d61bdc41d408d8e06036400188090fae21b403ec59503f101261bb87050d3e000c2038c5707b20e241be848f06b205843ad81150802104420f88c910c900c600c80311b4600c400c80438006033462a87788063012400c80310006010c06988a90f0e1de40288b708093010c001804901ce018e40a87f51009012600c80310086000c073804880a3047401383a68093000c3be8815100a025c1cc80ef027204a41b287c501fe06e40288049110e001a028c25505aa0fc440585150806135c66040438062006402180510f12046c40a80031012128c3db88131966200c1b6857880a3010c018801900be000c028806310de1f8c03989f30af2333c41f406380c601460018809102a128c71f8003101215e4046404380861adc018801900be010c3db800300fa01443c480b98602040c24c8b1c80fb006401880430f6e000c34f8809102a031c028c019053601f2021c03100321dcc02187890172014202acc950291014600180550ef9010e3c48773008600c4028801900be0354078c499165103561808019050a000c0e188d501aa09a4568883280a3049c00c80030af213e43de810f10661efc0a58a3e808700c400c80510f121adc3db82af024e03c407980430f0e00bc02ac1270255010e02f833b0006040c2bc8055008503ce157812701e2133c3db829b0d3e000c404807d018e03ca078c4611441031e40985e900be1f3414d8127055e2e84177858b0d46200c30f8ad104ad01f609382af01e20d5a00ac1c9003a05d400a40518f1200c40938019018e014464a807d0f0e2214095c33b03aa03c6129893880a3031c01881270032014427c849900be000c0f187bd161221ca028c019055e017c001838f01aa103c04182f500a2040c16f889881ab000c3468864818f1a0c01880190006202407980310032031c064c63f09f1031e00188090f0e103c631880a806300c4001877d01e21dac001876080631e24018877300fa128c0018d8709a502366598802806300c435b8773000602343be85730ed502363b9807d09322acc3bb807b86760b2403240338b2a12642f486870d9a0f8419880330119014e0298055022d00c601887890ee6018e60e807c8063000c06687790062000c00c812f018e1dcc03181bb10dd018e001807b0186018c0ef407b8d4a1a0c00187bf1606123c08b807b0fad031e001865300b206ec3b9405990de202402c8029062a04bc31a83bb01fe0a5a061c0cd0632045c3c780b197621f42031c88506021a9434188f116060f242f084950eaa2f444334059992a040a029c029062a014c31a83bb01fe050c1f482648063025c02c8063006101ee156818e80c7025c03e8063102a01e661187a880c71a9465e807b0ee500c603e87890d4a126400180cd00c632f4018877306320bb43e88797053e045a02cc6830006006402c837700f21df43c484990d4a2e840318c630bb2027c5c680a386ee0e3c40582bd12de0d0430f8007084e1b7a04fc1c902ea05b203cc09706ee0e3c18a807d00f2027c631887b12de0dac1c185bb10760ca40ca409f867218d41a783ba80f31a0c3528cbd1742318c2ec807900f70c04062407986ee0e3c40582bd12de0d0430f86df09ae353400381c90301016600c80970006016403c87890cc601ec5dc880280f71a9436183151caa2e8437885d90c2e060c0638763009e05d42c8407988ee21ba02cc0590f11018e3528499197a317c180880280b3000c00c80290efa0ddc3528cbd1742176402c87a10f2d016624c877315ca01c40a5807b1c8500a618a89128033006401482f7003200a438080030e0a0352014c7890006006402c88a90f0e1df403184a306da00a2031c019028a016404f8079010a02c40318003028a006402c88a90f0e01e415a80850bd21df404883cb0185018e21f81290d2e0e3c1f3833f0502028c00381d319760b1c4438385097e018c1dd40b1828a006402c809f016201e2061c1a1105d02c645482b5010a0ddc048878704fa0a04051814b0bd202c42ca83cb1c2220ba058c6e314321f4203cc019028a016404f86b700f1027e01b814480b301643c44093860a1b4202cc003028a0164042830508321df202cc7750126051400c800300fa030c04f812b02c605dc03c81290272272c41780030272001c44380b1091e01643c340b186ca001c1c780b1110e032434e8411097e06dc1dd413985f609da058c007108e221c24787eb01622d9a095c2810289027e0a280930032027c061c085192a1e1c0618595046e3132061c0850f0e17a40978281060e272c3b387d1091e221a049c789028a0e945d580930bb2030c4ea411b970201f2087c00306ca05ec020c159008100c63b385d9006104162b4878682071f5c2b4886c8103117c04088628093000c1c7804881ff12bc09c4065863201940ea40f1844a2012077c7c104ed03ae18b824681cf1de4070c03504ed037e2f488f10ee5014e19c84af00a5037623e84cc81af00f436c8003071e0e241e881a88163)))) (q (q (ReplayFast.packedGroup 6 0x123c25b83bb01260f6a018c00500610076013800500060074018c46306dd009e00286b6803b123c009c9410ee5001600287888017119c09b8064800b009c15a805b004e000c1c580050016004c181830505e2202c40182430216047c46b84db035d004e24f8b0300262b643be40139012004c148400b826e119c20e800b06060c1417888030486047c4d68616801704dc24f8b030c322b4c36986ab0bb205c40a58645006202ec40140058002000c02d8877004e00cc24f8503083a04dc1818305000a00741f3831b0de2002c66e405b80b61e22032c1cd0875016e0138437056a000c0198053855e2d6c3508083026224d2019c8c500021a1424f89c50516200456c881e804f1dac3c68003804e0ad43c48003004e00cc35b8053192a0414000881300ab08dc0e540338002000c01380530b0604bc19d80330efa1dcc10281d480a71adc0298c95025e00043c386230bd215ec0f48db910fe213a029c001192a1e1c234812f067605a401987cd0fae075403286410fa21adc22187cf055e2a1a013c003004e315419e8c950f0e1adc00085af0ee900ee6d48000804f1e240018027033e00ec3b985690602053464a87a714220054081403b825e00543b9803b00930cec18c8065022d00ee64a8015025e0cec43680530002207c2d786b6804f000c3b980270602015435b4027975204bc19d8049002a008e3c787d700ca02c200ac13708c61c2a001c003056a000c01180150f12105c24c80270076017c3e6830110e61edc05c40278932009c01dcb090ee5009e24c876f0572009c3c385e90da61d9c18081c6804f049c013876e802b000c01d80150f1100ee0018127055e00ec27c86190536011e1ab84290c8100ee157812702f60d5c2858b42802b00545d4801c802b0004093802302d2126402d8047067601943ba88130b5e0f9c00a803a80b71ef43b9404786761f340328b2680470004011886f102a0b0c03387e3112e160c0fc8033824e00ca011c05b000201ec1578069033e049c0468089026e119c4d68d3106de1c3437680af016a17342628a310046011c074408d80fe019c4048a2b1065019e0e6806680ff0abc3db812715a20c5401484ef06ae07c4125407b80d2067c03d808900fe1e1c2b4801c8113040c404407f824e04dc233843719ba26b41b7870d081a13141dd808f1c7a02b4011823a80f707343ba8aa700ce2022034c12700d20a1415781c3026e119c66e8d310dda02bc05a8d1700fe008c44a819116a901a6034878700f6051c3be407b8bd21f5c3e6813708ce0c0477386d280d3049c0e680270fae019e09b846701fa0ec41ee40278002073415c80270f22096c072405b824e1df4019c13708ce10741e982e30e1a103420a82288007007c01980030f1212645c687728093046412683f3055a07046cd818b1686087c19b40338092000c0a280510f1200a41c580f10f9a00cc3c3821100b6019c1dd81b307d601a441d813f0c6e087432d40698cf209ba033c31501f61b0471e8973107608ec31b825e80b700a418a841b07762ad407d8973017e001c0e4816c80a30c540b582ad021a087c3af84f88093000c3c48773018a01ea001c77d003e000a012c40d0531007e1d2826d004a0036140814b073e0002001c003028a1e240068773003e04dc1b0802904ce1dda018c5d90bd20eb4409400d801a007c3b9400d806204dc21b800d091e131425980490c3200641dd82010cc207740b84049800204dc13386a50ece176402183bb106a056c26d83ad182e20f2021c3150c9d00c60008137086e003440584c509660ce41dd815b08a6001c1d686f31026200c1a6861901e90076400826b100500660ad83ba801b10cc33e800b8816016c68b4003828a1e2400181370ee6099c005816b0eed002e1808119026e23c458185d9091e0ac42194003855a06d408c824d07e60a8c0e082a71b36001c0c586751b3d000600c80011b46006402180018002000c018800b0efa2014392819b01120bda005c0bd0ef2038417b40018032002c028800300620a140008067001a1dcc17f801d009209a4071404980e627cc3e8401185fe0122006c01100ce1a7c1ec848f00d2003403980d1084100361ec848f0e0a315c2038703000621544368833101a09a4175886504e6052c006406987b2123c62b840701ae1c1438182af0d3e204c40383e3101a202c041800d0a020b340ba84d7000e35342af8e3880231c143b9801105fe019c142800300932b6400ec8ad0385000601887030032002c028801d00021dcc05281a50edd000600c800b00620074093870507b200042648415080e00641578003071e00340b8846b137a0dea00ec703009200743c3807d00a21dba00ec70500061df40338127055e200c62b86b10d06318c40580a3003a1f9a033c03d0d3e000c1c78ad1062a073a024c2af0f8e24e401c80230155002e00184cb0016000c45e876a80230ea434f80030e0a0f6406e8114801700c400c800b0022036438180030e0a1dac0248c230e0603641c780cb02cd012640488550fae050443640118e0a1c0c3b5800307b2123c25a84c90002044c024400187b2132425a840701ae1a7c001800107760dec08a82e500ce01a460a8ead01d2157400840498092001c0ba83bb05ca0d6414e80710849012642a886d000e0eec131817506b20b92005c03118ae) (ReplayFast.packedGroup 6 0x105c4b4877b06ba00042c0868519b620841e086d0804b1dac62d8010803f00f426382810db200940d18432803b021400c401b8faa0f043ec400985020d1c004816302ee04b40a84019803600463bc8003803e000a004c66b110e10fc0128060800b008c3bf40038006002435b4003801208b40008019003a002464980550002324c0018db90616000409a8583049e2ea2001cc930d4a067c0018807000a214c401801105e200043218030802300040cf80050006201c5cd830b0c86260c0084019801208b4000801d0b060064011c3ef00010066000801d0d4a002400c8db9182e0c2c3b98ba900662214363812f00462304013883511022acc5ce8d1b08ea179c5d34027805218d41194023825e1a94363819f009201643df8286803b002400e80230072324a011c009003a00bc64980df026a1c146498023004e02643f183a30389009e00086230006009c2be87d4804700043e68023102900be00e8009003200bc01cc7050002000c3218860805f006401c801d110a00ba01cc76f0002000c00e801900121c1431180390afa218201cc001003a00640018009005e188c3528c1709ba00e41818d1b094a1d2439481570076000400181230c861e6c5d28830807700043ca881d00da0fec336827480730004311868509c60c2c126812f04060d5a017c0010c46000c2be8806803b00243b980190c7e007409a802f0fb2209c1d181e90e0a21ea017c02f110a000409a87050fc6017c15c882b088620fc0758120805f1c143c4802f00670c0c018c0010d4a305c24b8d1b094a2e9a017c0010e0a04d401787e30c8e0c2c1f6402f8c7e017409a833b004e1f5c0ea80810c81009e00080238c8e0c2c6dc401d8efe000400c86230ee60024011801d05fe1dac03682750cda158a00ec705118200042bd8623110a1ea443780710cce009c00e85d508ea137c254874d0eb1008e3b980090e0a008c01887e30f1e0c0c1ca802f0ef900c601180090e0a1dcc01987890d4a361c18188b90da2128c3ce881f174a00c2019c02300121c143b9878900120c0c017c6a50da2123c1ff402380121c1400c8773067604bc01787e31182008a017c001025e1c14311833b118200bc3d4886f00e2199c2ea8b9b184e0c2c26f83370eb220ac39a8443061222e2017c001025e1a945cd830b066e2ea200cc78700123252009c15d0445002601d80088023049c157804680130a4400080330dce0324004801100321dca008c001001200443b981450026225c15f83d510f62b4441f802f05d62b62017c00115a205ec157805f024e0d5c5a1831d063e00e43068199064a0adc0c44013893213e40f18b028023000400480030022188c2bd877300261dec0fb802f0c9626d43d481f51421004e0008009002215ec3b983910025004600487730022006602b878880231dcc0048417002201e420b8499018a2acc061829f0f2d004e20b800310c210ac06282e08023000c3c3825b00210026004800100661b9a004c77d0192051400480190002000c1c38d6500260f540208bb910f501060008003070e35941ea820f10f228ac03f88348033000400183871aca004c00c8bb907aa21ea00cc00100060e1c6b282af0122049c12184f902f60d5c1858b43063e00e427a8741091e00641ea808a80332c0c7328880802700041ea880a80131dcc00480010026000c4688101034a1f8a004c7870ee600245dc813a801305143b98009003212cc262848f0f122acc02187768033000c237817b019e04cc15982b7047d0026000800302b20e1c350804500121314259801907f20102022c6a1081205640bd815f04260112004c003001101160b081e1056e074410d86c5043e00e424584831686013c64f81088083036c003400980021a842048387019e002400381a701b6021c6a68019090e01aa009c03b00261df201dc0010067000c015c57b014d004e0a280130cae00040a2800300be004c156878702aa096c22e802b07aa061c028877f0eee1fb4134827302961114019848f15663a52019c409019e10cc0d38007010e0eec060806a805700041f9832f042e0564222818d005618f46fd401380020554156878704b6061c3458003070e20541ea880b0136001c199844c80230fcc3c381550081000e001870500260ad40018c570066004c0a2805f050a000c01d877300ca014c03e80110fae0b1456889670089014e00187c700a6016c0398ccf12ce20d2032c00100761a140938b5b0ea1016e0008865069a20ca01dc0030716105c09b84670ee600ec02d807d0002017c3428107069a1f4202dc001055e017c01e8d310b9900ee001841d026e101c16d82df1a2e3372019c6e70005004e00180130e09009e1df82948027000c62b80130ed61e3462a80030e061e1c1d28775000216bc01d87d104fa0a041a580f7060d004e3b58013184a1df200ec00100e215ec57281f31539004e001813700261e343b54013898e08c413881ab1e790016002800080071e2400182b5002500163e685af1001000e0138013003a001400180330f0e000431186a50676305c0508173189e016c2518c910ece177403287b507ed019603787470669016e0008623103e15541d287d68027001400986b68067001464a40138066004c0014033803a000c251877c8063048c419401d800a1adc002801d03da04dc00186a50062)) (q (ReplayFast.packedGroup 5 0x2012009c159039a027a007c129007e06e41d980fe801b000c00280d280171df4002c011000a000400582350e4d00160428004801702dc002c0010012001423289230016067c007803d0e021e7c25c800d064e0ffc21a842f12fe004c17b85b5000e069c160867704a205fc09f813d0bae18ec117804b009a253415283fd013a13da007c00b033e00445b880050022003c33582610f120004247800b0b061a1400a400f801200143c3800b1246004423288eb064e2f5421a897f000e0b04007850504120f9432881d88027000c15d8018801f0004004800508ca10bc20083ff0d0a10f4405400b801200144918465001612e404a843480171dbc0048001001615ec34280051246119416185890ef6004c25b801b077620ac00b864308f2198430c800f0861006e0048001000a123c0088773006a0b0c3bd838706fe1b4417486651256209a009c00100120b0c3bd800512461194475832707fe10d42178007104e0d64160840102ba0e3421c818507be135c211400b8ede000c00480050f0e248c23281550026002c0a5815d02de1dcc39f8d17085e10c424782c1003600744158021049218ac286401d938a283a00dc07500210066004800508ca23ac1ff802c80271e1c0aa8009000a248c232844504460b04493400b80120014232843b07e61114160400580160214002801102220be454780b7001500160028789003e002e00580130ede002c0048001058600aa006c00908ce0dba005c78700161c243b9400b8f120016002800d0015005645186d0801702dc002c0050016004e0cf8b710021002e0028773000215ec01180010012002c1c3820f1751002e0048437028e1f62002c0050016000c00085830ef23bac3b9400b80021a1400285830022002c17e88a315a5002e00080050b06008c00287870022067c005801300321dfa009c009006a2c0c24781ee80170004001800900160e1c4058d650812116c00c8077057610c416b83450dd602a2002c011003600143b982fb15a605f43348a0f03ea0492002c0150ede0024000878700ce0554009877b0b020012009c0010012019c1c3861b0812116c16b84510e1a121400980068037004400d82fd093e04446978ad30692141c353812507861cca00dc01500021e1c00c877f08f600243c3800b0ef50066000800900160e1c0ac861b0812116c16b84510e1a10c400382c10c5219840ec401580061b1c3744009802203343b580110ff2006400f87890002004400c801f003a00943358009047a00541ff84171a76009c00d823507561dea00dc00111a21a1400d894b0fa1009e0088019003e0074012866b001208f400a8d3b07fe) (q (ReplayFast.packedGroup 3 0x1dbc01b8002800b0214001c011000600145b840018b060002002c00b00021a1458a80090ee6005c5d44003800a000c00380150f0d001e0088145003600140088725000e1e1c4548003000a002407080ef00c602fc379812901fe03b2003c00500061e1c00a8011028a006c00280110e4a1e1c00380e11151001e0028787028a0044392800d000e004c0078018802b0054380401b80361f6c3b9401b8002002c00486850df50036006878702b222a4001800502c20384077806303ae1bac36186c10166086200cc00b00020e1c00c868517750066004845f06d1003e0018005001205d407080ef00c6003a00ac7250e12) (ReplayFast.packedGroup 0 0x11000a000c0008cae8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480750 : (runProg 6 (evenMask 217) (s2480750,get4 s2480750 0) p2480750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h74 h89 h94 h122 h124 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480750 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1103,Z2064,Z2788⟩,⟨⟨Z526,Z4148,Z526,Z526⟩,(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R u101 Z2311 101),Z2999⟩,⟨(R u71 Z746 71),Z1518,(R (R (R Z2456 u44 44) u64 64) u176 176),(R u128 Z3304 128)⟩,⟨Z915,(R Z1763 u97 97),(R u60 Z2655 60),(R u3 Z3925 3)⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u71 Z1163 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2808⟩,⟨Z581,(R Z1391 u89 89),Z2346,(R u121 Z3041 121)⟩,⟨Z791,Z1586,(R u121 Z2523 121),Z3420⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),Z1855,Z2679,Z3953⟩⟩,⟨⟨⟨Z291,Z4064,Z291,Z291⟩,Z1209,Z2198,Z2862⟩,⟨Z632,(R Z1445 u124 124),Z2371,(R u121 Z3149 121)⟩,⟨(R u65 Z847 65),Z1620,Z2580,Z3633⟩,⟨Z1018,(R u37 Z1907 37),(R u37 Z2712 37),Z3974⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1229,Z2258,(R u57 Z2921 57)⟩,⟨Z680,Z1501,Z2409,(R (R Z3233 u64 64) u191 191)⟩,⟨Z897,(R (R Z1735 u2 2) u33 33),Z2636,Z3820⟩,⟨Z1064,Z2025,Z2762,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1109,(R u121 Z2093 121),Z2793⟩,⟨⟨Z538,Z4153,Z538,Z538⟩,(R (R (R Z1364 u11 11) u28 28) u155 155),(R u101 Z2320 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z754,Z1524,(R u128 Z2464 128),(R u128 (R Z3311 u124 124) 128)⟩,⟨Z947,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2659,(R u3 Z3935 3)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4046,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u71 Z1171 71),Z2148,Z2834⟩,⟨Z592,Z1422,Z2353,(R u57 Z3111 57)⟩,⟨Z797,Z1591,(R Z2537 u97 97),Z3491⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),Z1866,Z2686,Z3958⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1215,Z2214,(R (R Z2881 u64 64) u184 184)⟩,⟨Z644,(R Z1469 u157 157),Z2375,Z3167⟩,⟨(R Z859 u89 89),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2590,Z3665⟩,⟨Z1022,(R u37 Z1913 37),(R u101 Z2732 101),Z3979⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4134,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1242 57),Z2267,(R u57 Z2925 57)⟩,⟨(R (R Z699 u74 74) u94 94),Z1505,Z2420,(R u128 Z3240 128)⟩,⟨Z903,Z1751,Z2643,Z3868⟩,⟨(R Z1073 u69 69),Z2048,Z2768,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1123 u94 94),(R u121 Z2106 121),Z2797⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1373,Z2330,(R u57 Z3013 57)⟩,⟨Z774,Z1560,(R u128 Z2478 128),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z954,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2663,Z3941⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),Z4053,(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,Z1177,(R (R Z2167 u74 74) u122 122),Z2843⟩,⟨(R Z596 u74 74),Z1428,Z2361,(R u57 Z3118 57)⟩,⟨Z801,Z1597,Z2554,Z3548⟩,⟨Z1000,Z1870,(R Z2695 u124 124),Z3962⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4077,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1221,Z2220,(R u128 Z2890 128)⟩,⟨Z652,Z1487,Z2379,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z879,(R u128 Z1650 128),Z2594,Z3689⟩,⟨Z1050,(R u101 Z1936 101),(R u101 Z2740 101),Z3983⟩⟩,⟨⟨⟨Z456,Z4139,Z456,Z456⟩,Z1305,(R Z2275 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z703 u74 74) u94 94),Z1510,(R Z2430 u103 103),Z3252⟩,⟨Z907,Z1755,Z2647,(R u3 Z3901 3)⟩,⟨Z1077,Z2054,Z2773,Z4008⟩⟩⟩,⟨⟨⟨⟨Z179,Z4034,Z179,Z179⟩,(R Z1127 u94 94),Z2124,Z2802⟩,⟨⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z4164,(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,Z1387,Z2341,(R u121 Z3037 121)⟩,⟨Z785,Z1582,(R u57 Z2490 57),Z3376⟩,⟨(R Z966 u67 67),Z1851,(R u60 Z2667 60),Z3945⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,Z1197,(R (R (R Z2191 u35 35) u44 44) u171 171),(R Z2856 u103 103)⟩,⟨Z626,Z1437,Z2367,(R u121 Z3138 121)⟩,⟨Z808,Z1605,(R (R Z2565 u58 58) u178 178),Z3602⟩,⟨Z1010,(R u101 Z1901 101),Z2700,Z3968⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1225,Z2251,(R u128 Z2903 128)⟩,⟨Z668,(R (R Z1495 u89 89) u94 94),Z2385,(R (R Z3209 u94 94) u122 122)⟩,⟨Z891,Z1712,(R (R (R Z2619 u19 19) u35 35) u179 179),Z3752⟩,⟨Z1056,(R u101 Z1940 101),Z2753,Z3991⟩⟩,⟨⟨⟨Z520,Z4143,Z520,Z520⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R u121 Z2939 121)⟩,⟨(R u71 Z739 71),Z1514,Z2435,(R u128 Z3294 128)⟩,⟨Z911,(R Z1759 u97 97),Z2651,(R u3 Z3909 3)⟩,⟨Z1094,(R Z2058 u103 103),Z2781,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R u57 Z2067 57),Z2790⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2313 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z748 71),Z1519,(R (R (R Z2458 u44 44) u64 64) u176 176),(R u128 Z3305 128)⟩,⟨Z916,Z1799,(R u60 Z2656 60),(R u3 Z3927 3)⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R u71 Z1165 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2811⟩,⟨Z582,Z1392,Z2348,Z3105⟩,⟨Z794,Z1588,(R u121 Z2525 121),Z3470⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z1858,Z2680,Z3954⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,Z1210,Z2201,Z2863⟩,⟨Z635,(R Z1446 u124 124),Z2372,(R u121 Z3150 121)⟩,⟨(R u65 Z849 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3635⟩,⟨Z1019,(R u37 Z1908 37),(R u37 Z2716 37),Z3975⟩⟩,⟨⟨⟨Z386,Z4113,Z386,Z386⟩,Z1231,Z2260,(R u57 Z2922 57)⟩,⟨Z682,Z1502,Z2411,(R (R Z3234 u64 64) u191 191)⟩,⟨Z899,(R (R Z1737 u2 2) u33 33),Z2639,Z3823⟩,⟨Z1067,Z2028,Z2764,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1112,(R u121 Z2096 121),Z2794⟩,⟨⟨(R Z540 u67 67),Z4154,(R Z540 u67 67),(R Z540 u67 67)⟩,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u101 Z2322 101),(R u57 Z3010 57)⟩,⟨Z758,Z1553,(R u128 Z2473 128),(R u128 (R Z3312 u124 124) 128)⟩,⟨Z948,Z1818,Z2660,(R u3 Z3937 3)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4048,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u71 Z1172 71),Z2154,Z2836⟩,⟨(R Z593 u74 74),Z1423,Z2356,(R u57 Z3112 57)⟩,⟨Z798,Z1592,Z2541,Z3521⟩,⟨Z997,Z1867,Z2689,Z3959⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,Z2217,(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z647 u69 69),(R Z1470 u157 157),Z2376,Z3178⟩,⟨Z864,(R u128 Z1639 128),(R Z2591 u122 122),Z3666⟩,⟨Z1023,(R u101 Z1932 101),(R u101 Z2734 101),Z3980⟩⟩,⟨⟨⟨(R (R Z436 u74 74) u89 89),Z4135,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u57 Z1248 57),(R Z2270 u124 124),(R u57 Z2926 57)⟩,⟨(R Z700 u74 74),Z1506,Z2424,(R u128 Z3245 128)⟩,⟨Z904,Z1752,Z2644,(R u3 Z3895 3)⟩,⟨(R Z1074 u69 69),Z2049,Z2769,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1124 u94 94),(R u121 Z2109 121),Z2798⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z4160,(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,Z1384,Z2332,(R u57 Z3014 57)⟩,⟨Z777,Z1566,(R u128 Z2480 128),Z3318⟩,⟨Z958,Z1846,(R u60 Z2664 60),Z3942⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),Z4056,(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,Z1182,(R (R Z2168 u74 74) u122 122),Z2850⟩,⟨Z597,Z1431,Z2362,(R u121 Z3132 121)⟩,⟨Z802,Z1598,Z2560,Z3551⟩,⟨Z1002,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2697 u124 124),Z3963⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4078,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,Z2221,(R u128 Z2893 128)⟩,⟨Z653,Z1489,Z2380,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z882,(R u128 Z1651 128),(R (R Z2615 u35 35) u179 179),Z3690⟩,⟨Z1051,(R u101 Z1937 101),(R u101 Z2742 101),Z3984⟩⟩,⟨⟨⟨Z459,Z4140,Z459,Z459⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,(R u121 Z2935 121)⟩,⟨(R (R Z704 u74 74) u94 94),Z1511,(R Z2432 u103 103),Z3263⟩,⟨Z908,Z1756,Z2648,(R u3 Z3903 3)⟩,⟨Z1087,Z2055,Z2776,Z4009⟩⟩⟩,⟨⟨⟨⟨Z181,Z4035,Z181,Z181⟩,(R Z1128 u94 94),Z2126,Z2803⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,(R Z1388 u89 89),Z2342,(R u121 Z3038 121)⟩,⟨Z787,Z1583,(R u57 Z2493 57),Z3380⟩,⟨(R Z968 u67 67),Z1852,Z2674,Z3948⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,Z1200,(R (R (R Z2193 u11 11) u44 44) u171 171),(R Z2857 u103 103)⟩,⟨Z628,(R Z1442 u124 124),Z2368,(R u121 Z3142 121)⟩,⟨Z809,Z1606,(R (R Z2567 u58 58) u178 178),Z3604⟩,⟨Z1011,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2703 37),Z3971⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1226,Z2253,Z2908⟩,⟨Z671,(R (R Z1496 u89 89) u94 94),Z2388,Z3211⟩,⟨Z892,Z1726,Z2626,Z3756⟩,⟨Z1058,(R u101 Z1941 101),Z2754,Z3992⟩⟩,⟨⟨⟨Z522,Z4145,Z522,Z522⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u101 Z2304 101),(R u121 Z2940 121)⟩,⟨(R u71 Z740 71),Z1515,Z2439,(R u128 Z3298 128)⟩,⟨Z912,(R Z1760 u97 97),(R u60 Z2652 60),(R u3 Z3915 3)⟩,⟨(R Z1097 u150 150),(R Z2059 u103 103),Z2783,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1106,(R u57 Z2070 57),Z2791⟩,⟨⟨Z531,Z4151,Z531,Z531⟩,Z1341,(R u101 Z2316 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z749 71),Z1520,(R (R (R Z2460 u44 44) u64 64) u176 176),(R u128 Z3306 128)⟩,⟨Z944,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2657,(R u3 Z3929 3)⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2829 u23 23) u39 39)⟩,⟨Z589,(R Z1393 u89 89),Z2349,(R u57 Z3106 57)⟩,⟨Z795,Z1589,(R u121 Z2529 121),Z3472⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z1861,Z2683,Z3955⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4070,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1212,Z2203,Z2875⟩,⟨Z637,Z1447,Z2373,Z3155⟩,⟨(R u65 Z853 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3661⟩,⟨Z1020,(R u37 Z1910 37),(R Z2722 u181 181),Z3976⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4132,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1233,Z2262,(R u57 Z2923 57)⟩,⟨Z687,Z1503,Z2414,(R (R Z3235 u64 64) u191 191)⟩,⟨Z901,Z1749,Z2641,Z3854⟩,⟨(R Z1070 u69 69),(R (R Z2034 u8 8) u39 39),Z2766,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1114,(R u121 Z2100 121),Z2795⟩,⟨⟨(R Z541 u67 67),Z4156,(R Z541 u67 67),(R Z541 u67 67)⟩,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2325,(R u57 Z3011 57)⟩,⟨Z770,Z1554,(R u128 Z2475 128),(R u128 (R Z3313 u124 124) 128)⟩,⟨Z950,(R (R (R Z1839 u35 35) u44 44) u164 164),(R u60 Z2661 60),Z3939⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4049,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u71 Z1174 71),(R Z2164 u122 122),Z2837⟩,⟨(R Z594 u74 74),Z1425,Z2358,(R u57 Z3116 57)⟩,⟨Z799,Z1594,Z2547,Z3522⟩,⟨Z998,Z1868,Z2692,Z3960⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,Z2218,(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z649 u69 69),(R Z1471 u157 157),Z2377,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z875,(R u128 Z1641 128),(R Z2592 u122 122),Z3668⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R u101 Z1933 101),(R u101 Z2736 101),Z3981⟩⟩,⟨⟨⟨Z452,Z4136,Z452,Z452⟩,Z1288,(R Z2272 u124 124),(R u57 Z2927 57)⟩,⟨(R (R Z701 u74 74) u94 94),Z1507,Z2427,(R u128 Z3246 128)⟩,⟨Z905,Z1753,Z2645,(R u3 Z3897 3)⟩,⟨(R Z1075 u69 69),Z2050,Z2770,Z4002⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4032,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1125,(R Z2112 u97 97),Z2799⟩,⟨⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z4161,(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,Z1385,Z2335,(R u57 Z3015 57)⟩,⟨(R (R Z780 u8 8) u15 15),Z1580,Z2483,Z3324⟩,⟨Z961,Z1847,(R u60 Z2665 60),Z3943⟩⟩,⟨⟨⟨Z284,Z4057,Z284,Z284⟩,Z1193,(R (R Z2169 u74 74) u122 122),(R Z2853 u103 103)⟩,⟨(R Z598 u74 74),Z1432,Z2365,(R u121 Z3136 121)⟩,⟨Z803,Z1603,(R (R Z2562 u58 58) u178 178),Z3599⟩,⟨Z1008,(R u101 Z1891 101),(R Z2698 u124 124),Z3964⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4105,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1223,Z2222,(R u128 Z2894 128)⟩,⟨Z664,Z1493,Z2381,(R u128 Z3186 128)⟩,⟨(R (R Z885 u2 2) u17 17),(R u128 Z1652 128),(R (R Z2616 u19 19) u179 179),Z3743⟩,⟨Z1053,(R u101 Z1938 101),(R u101 Z2745 101),Z3987⟩⟩,⟨⟨⟨(R (R Z462 u2 2) u9 9),Z4141,(R (R Z462 u2 2) u9 9),(R (R Z462 u2 2) u9 9)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u121 Z2936 121)⟩,⟨(R u71 Z733 71),Z1512,(R Z2433 u103 103),(R u128 Z3292 128)⟩,⟨Z909,Z1757,(R u60 Z2649 60),(R u3 Z3905 3)⟩,⟨Z1089,Z2056,Z2777,Z4010⟩⟩⟩,⟨⟨⟨⟨Z182,Z4038,Z182,Z182⟩,(R u71 Z1158 71),Z2135,Z2805⟩,⟨Z578,(R Z1389 u89 89),Z2343,(R u121 Z3039 121)⟩,⟨Z788,Z1584,(R u121 Z2516 121),Z3415⟩,⟨(R Z969 u67 67),Z1853,Z2676,Z3951⟩⟩,⟨⟨⟨Z289,Z4061,Z289,Z289⟩,(R (R Z1205 u8 8) u23 23),(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R Z2858 u103 103)⟩,⟨Z629,(R Z1443 u124 124),Z2369,(R u121 Z3143 121)⟩,⟨(R u65 Z840 65),Z1609,Z2577,Z3613⟩,⟨Z1014,Z1905,(R u37 Z2706 37),Z3972⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1227,Z2254,(R u57 Z2919 57)⟩,⟨(R Z675 u142 142),(R (R Z1498 u89 89) u94 94),Z2394,Z3231⟩,⟨Z894,Z1729,Z2627,Z3813⟩,⟨Z1060,Z1957,Z2755,Z3993⟩⟩,⟨⟨⟨Z523,Z4146,Z523,Z523⟩,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),(R u101 Z2307 101),(R u121 Z2942 121)⟩,⟨(R u71 Z742 71),Z1516,Z2444,(R u128 Z3299 128)⟩,⟨Z913,(R Z1761 u97 97),Z2653,(R u3 Z3921 3)⟩,⟨(R Z1100 u150 150),(R Z2060 u103 103),Z2784,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4022,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1108,(R u57 Z2076 57),Z2792⟩,⟨⟨Z535,Z4152,Z535,Z535⟩,(R (R (R Z1363 u19 19) u28 28) u155 155),(R u101 Z2317 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z751 71),Z1521,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u128 Z3310 128)⟩,⟨Z945,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 Z2658 60),(R u3 Z3931 3)⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,(R u71 Z1169 71),Z2144,Z2833⟩,⟨Z591,Z1421,Z2351,(R u57 Z3110 57)⟩,⟨Z796,Z1590,(R u121 Z2532 121),Z3475⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z1865,Z2685,Z3956⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,Z2205,(R (R Z2880 u64 64) u184 184)⟩,⟨Z641,Z1450,Z2374,Z3158⟩,⟨(R u65 Z856 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3663⟩,⟨Z1021,(R u37 Z1911 37),(R u101 Z2729 101),Z3978⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4133,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1239 57),Z2264,(R u57 Z2924 57)⟩,⟨Z693,Z1504,Z2415,(R (R Z3236 u64 64) u191 191)⟩,⟨Z902,Z1750,Z2642,Z3866⟩,⟨(R Z1072 u69 69),(R (R Z2035 u8 8) u39 39),Z2767,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1121,(R u121 Z2102 121),Z2796⟩,⟨⟨(R Z545 u67 67),Z4157,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1372,Z2329,(R u57 Z3012 57)⟩,⟨Z771,Z1557,(R u128 Z2477 128),(R u128 (R Z3315 u124 124) 128)⟩,⟨Z952,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u60 Z2662 60),Z3940⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,(R u71 Z1175 71),(R (R Z2166 u74 74) u122 122),Z2839⟩,⟨(R Z595 u74 74),Z1426,Z2359,(R u57 Z3117 57)⟩,⟨Z800,Z1595,Z2548,Z3546⟩,⟨Z999,Z1869,(R Z2694 u124 124),Z3961⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4075,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1220,Z2219,(R u128 Z2887 128)⟩,⟨(R Z651 u69 69),(R Z1473 u157 157),Z2378,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z877,(R u128 Z1642 128),(R Z2593 u122 122),Z3670⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),(R u101 Z1934 101),(R u101 Z2738 101),Z3982⟩⟩,⟨⟨⟨Z453,Z4138,Z453,Z453⟩,Z1296,(R Z2274 u124 124),(R u57 Z2928 57)⟩,⟨(R Z702 u94 94),Z1509,(R Z2429 u103 103),(R u128 Z3247 128)⟩,⟨Z906,Z1754,Z2646,(R u3 Z3899 3)⟩,⟨Z1076,Z2052,Z2771,Z4005⟩⟩⟩,⟨⟨⟨⟨Z178,Z4033,Z178,Z178⟩,(R Z1126 u94 94),Z2117,Z2801⟩,⟨⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z4163,(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,Z1386,Z2339,(R u121 Z3036 121)⟩,⟨(R (R Z782 u8 8) u15 15),Z1581,Z2488,Z3328⟩,⟨(R Z964 u67 67),Z1848,Z2666,Z3944⟩⟩,⟨⟨⟨Z285,Z4058,Z285,Z285⟩,Z1195,Z2170,(R Z2855 u103 103)⟩,⟨Z599,Z1434,Z2366,(R u121 Z3137 121)⟩,⟨Z804,Z1604,(R (R Z2563 u58 58) u178 178),Z3601⟩,⟨Z1009,(R u101 Z1892 101),(R Z2699 u124 124),Z3965⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4106,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,Z2250,(R u128 Z2896 128)⟩,⟨Z665,(R (R Z1494 u89 89) u94 94),Z2382,(R u128 Z3187 128)⟩,⟨(R (R Z887 u2 2) u17 17),(R Z1653 u94 94),(R (R (R Z2618 u19 19) u35 35) u179 179),Z3746⟩,⟨Z1054,(R u101 Z1939 101),Z2748,Z3990⟩⟩,⟨⟨⟨(R (R Z464 u2 2) u9 9),Z4142,(R (R Z464 u2 2) u9 9),(R (R Z464 u2 2) u9 9)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u121 Z2937 121)⟩,⟨(R u71 Z736 71),Z1513,(R Z2434 u103 103),(R u128 Z3293 128)⟩,⟨Z910,Z1758,Z2650,(R u3 Z3907 3)⟩,⟨Z1091,Z2057,Z2780,Z4011⟩⟩⟩,⟨⟨⟨⟨Z183,Z4041,Z183,Z183⟩,(R u71 Z1161 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2806⟩,⟨Z579,(R Z1390 u89 89),Z2345,(R u121 Z3040 121)⟩,⟨Z790,Z1585,(R u121 Z2519 121),Z3417⟩,⟨Z970,Z1854,Z2677,Z3952⟩⟩,⟨⟨⟨Z290,Z4063,Z290,Z290⟩,(R (R Z1206 u8 8) u23 23),(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),Z2859⟩,⟨Z631,(R Z1444 u124 124),Z2370,(R u121 Z3144 121)⟩,⟨(R u65 Z843 65),Z1614,Z2579,Z3632⟩,⟨Z1017,(R u37 Z1906 37),(R u37 Z2710 37),Z3973⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4110,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1228,Z2256,(R u57 Z2920 57)⟩,⟨(R Z676 u142 142),(R Z1499 u89 89),(R (R Z2404 u15 15) u39 39),(R (R Z3232 u64 64) u191 191)⟩,⟨Z895,(R (R Z1734 u2 2) u33 33),Z2630,Z3816⟩,⟨Z1062,Z2011,Z2758,Z3994⟩⟩,⟨⟨⟨Z525,Z4147,Z525,Z525⟩,(R (R (R Z1338 u74 74) u89 89) u122 122),(R u101 Z2310 101),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨(R u71 Z745 71),Z1517,Z2450,(R u128 Z3300 128)⟩,⟨Z914,(R Z1762 u97 97),Z2654,(R u3 Z3923 3)⟩,⟨(R Z1102 u150 150),(R Z2061 u103 103),Z2786,Z4016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480750 ok2480750)
