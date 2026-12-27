import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 10847144907794593103878) (lf 6241755149) (lf 139104396091627)) (node (node (lf 82209907429036952849055752) (lf 123155503644696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953460881) (lf 121510330671253) (lf 3080296)) (node (node (lf 7895918115861830975622) (lf 126456320278586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576148527) (lf 139103053766813) (lf 3375385)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (lf 97926681079912863791333380) (lf 128658297348290) (lf 3178833))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 1695943) (lf 110621361574202983892762670)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (lf 1466517) (lf 972895731106496662) (lf 69827243663455)) (node (node (lf 7969714099905612644488) (lf 139650862661696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911309487) (lf 69825498701915) (lf 3522851)) (node (node (lf 1318945) (lf 2064484) (lf 1318945) (lf 1318945)) (lf 57729796874311) (lf 131407143526567) (lf 3440987))) (node (node (node (lf 1155085) (lf 1597575) (lf 1155085) (lf 1155085)) (lf 11068532865974057410572) (lf 132505178579145) (lf 62129856913457)) (node (node (lf 10268876947) (lf 14362001452) (lf 10268876947) (lf 10268876947)) (lf 104465887019174) (lf 1008925627905540248) (lf 3227907)) (node (node (lf 102815008776339) (lf 2064451) (lf 102815008776339) (lf 102815008776339)) (lf 35738356162593) (lf 8265145767599913156766) (lf 3359035)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 7047258185) (lf 3195235))) (node (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 102157552558725185994768402) (lf 1085498367919587504)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 104466155389082) (lf 999920078253867162) (lf 3178765)) (node (node (lf 85835946946058649289785356) (lf 14362001487) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 581699) (lf 123709890961569) (lf 3227973)) (node (lf 123708011454617) (lf 1679555) (lf 15906726115) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 15503646887) (lf 14832771277) (lf 138554371817676)) (node (node (lf 14027071633) (lf 16912678936) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 990909030104334484) (lf 25233784888)) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705567) (lf 139103322218701) (lf 3522841)) (node (node (lf 86441664369572614550798358) (lf 14362116182) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630279) (lf 1603338648727339076) (lf 3277139))) (node (node (node (lf 1368199) (lf 10469212167) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 34638441930791) (lf 119311441764553) (lf 1720444884832075870)) (node (node (lf 972865490711117960) (lf 14227767363) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551833775) (lf 69825498701855) (lf 3326247)) (node (node (lf 35736342749209) (lf 139653412798566) (lf 35736342749209) (lf 35736342749209)) (lf 12101532530700077023300) (lf 1044962122311188646) (lf 3162463))) (node (node (node (lf 9887797112474236461060) (lf 1695879) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 123709085524113) (lf 62129454063665)) (node (node (lf 10537345173) (lf 16107044908) (lf 10537345173) (lf 10537345173)) (lf 855784546461073558) (lf 8255152219) (lf 3293443)) (node (node (lf 981886983952629915) (lf 13422420040) (lf 981886983952629915) (lf 981886983952629915)) (lf 11806208975238779568160) (lf 53332690051153) (lf 3244349)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 16175145191) (lf 3457381))) (node (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 62125695688749) (lf 14698602707) (lf 1085497268139327664)) (node (node (lf 84023517546408279781031942) (lf 16912924726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33539064438813) (lf 51133398294557) (lf 3244303)) (node (node (lf 85837127663781805736230924) (lf 15435874383) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1630403) (lf 1013431976714698912) (lf 3342663)) (node (lf 8265006124671624773776) (lf 1925327) (lf 15772442795) (lf 3244399)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 1368201) (lf 13758931085) (lf 69826572574823)) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 47834326425623) (lf 8255266875)) (node (node (lf 10330428896601853558792) (lf 13893107776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691405487) (lf 121510330736797) (lf 3522845)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 98531217821735768159698950) (lf 57731273482311) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 12214255623) (lf 40133852274697) (lf 40133852274697)) (lf 15704998059) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 12482723884) (lf 15944596496389) (lf 15944596496389)) (lf 30239992635415) (lf 119311441666201) (lf 14093884496544365527102)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 9371810785588751548574) (lf 105784551419033653416149022) (lf 3522861)) (node (lf 35736342732825) (lf 12101532530700077006856) (lf 62129454243941) (lf 3293535))) (node (node (node (lf 647185) (lf 14362402902) (lf 647185) (lf 647185)) (lf 7449468967) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 954848893111279762) (lf 105565330604086) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362543129) (lf 6107586587) (lf 3449251)) (node (node (lf 18143888236565) (lf 123158724870216) (lf 18143888236565) (lf 18143888236565)) (lf 106115624206496) (lf 1585320401457250336) (lf 3375425)) (node (lf 88521223381137) (lf 745549) (lf 1925227) (lf 3408231))) (node (node (node (lf 2214731789) (lf 102264782405656) (lf 2214731789) (lf 2214731789)) (lf 62125695672337) (lf 46734814781461) (lf 811091)) (node (node (lf 100615985504407) (lf 13087752250) (lf 100615985504407) (lf 100615985504407)) (lf 1564735) (lf 51132995575837) (lf 3490065)) (node (node (lf 990879889489084564) (lf 2064463) (lf 990879889489084564) (lf 990879889489084564)) (lf 46734412161093) (lf 6913040483) (lf 3162443)) (node (lf 6644097059) (lf 1053962173398220994) (lf 59930565189677) (lf 3408241)))) (node (node (node (node (lf 9592613174099549683717) (lf 3383707) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 1908913) (lf 647239) (lf 69826438324271)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (lf 1466515) (lf 1540282755446259734) (lf 2072796)) (node (node (lf 119307280507017) (lf 12885721152) (lf 119307280507017) (lf 119307280507017)) (lf 106115691372703) (lf 9298167940976811278492) (lf 3277089)) (node (node (lf 12819095703) (lf 16913268832) (lf 12819095703) (lf 12819095703)) (lf 8486466157489704943750) (lf 61029808136231) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 12885426183) (lf 110511187435657) (lf 110511187435657)) (lf 11068316686594672508940) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 10182728842672787832836) (lf 13422362668) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11437233557518980268054) (lf 123709622395033) (lf 140203706269886)) (node (node (lf 87421711769747) (lf 15435874371) (lf 87421711769747) (lf 87421711769747)) (lf 1581121) (lf 140202833862871) (lf 3326257)) (node (lf 53330676293661) (lf 128107668906183) (lf 62129454243913) (lf 3408225))) (node (node (node (lf 9961593105864873607174) (lf 1106020) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 6107603027) (lf 132507192107217)) (node (node (lf 47830433718291) (lf 12214460470) (lf 47830433718291) (lf 47830433718291)) (lf 94905178115550791936065562) (lf 14832853147) (lf 3178761)) (node (node (lf 33537319477269) (lf 16913072200) (lf 33537319477269) (lf 33537319477269)) (lf 106115624206496) (lf 123710025212065) (lf 3522881)) (node (lf 123705863938193) (lf 745539) (lf 7449960491) (lf 3228009))) (node (node (node (lf 5435957257) (lf 109961363914776) (lf 5435957257) (lf 5435957257)) (lf 11216124835161333678096) (lf 1531270608053633044) (lf 1859795)) (node (node (lf 118208171532435) (lf 116560715481146) (lf 118208171532435) (lf 118208171532435)) (lf 35738356211743) (lf 139103322218715) (lf 3277077)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 55530236715013) (lf 6913024035) (lf 3293515)) (node (lf 1368103) (lf 7315529805) (lf 59930162339885) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (lf 10847144912193109417990) (lf 7315496973) (lf 139104396091597)) (node (node (lf 10805715085) (lf 10201366552) (lf 10805715085) (lf 10805715085)) (lf 16174817457) (lf 990910679573217476) (lf 25233784888)) (node (node (lf 7896026205551422750854) (lf 131953878499386) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638576148511) (lf 123709890928845) (lf 3408153)) (node (node (lf 4228112407) (lf 16913170516) (lf 4228112407) (lf 4228112407)) (lf 117111747322053) (lf 57731139264581) (lf 3211601))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 1827023) (lf 132507192090855)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (lf 1458324) (lf 999917878962077846) (lf 69827243663423)) (node (node (lf 972865490711134356) (lf 13423370312) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866551) (lf 53332690034719) (lf 3211559)) (node (node (lf 18144022470681) (lf 17046683748) (lf 18144022470681) (lf 18144022470681)) (lf 44535120453641) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 24740957921293) (lf 13422362631) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 15033172012) (lf 117108257235091) (lf 117108257235091)) (lf 104465887019158) (lf 1008925627771322520) (lf 3252619)) (node (node (lf 120409073868947) (lf 2064579) (lf 120409073868947) (lf 120409073868947)) (lf 35738221944865) (lf 9371954918371161129118) (lf 3440955)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 7584161865) (lf 3375461))) (node (node (node (lf 1433735) (lf 2064391) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 47832447049751) (lf 12214632502) (lf 47832447049751) (lf 47832447049751)) (lf 102816283967642) (lf 1810525) (lf 3195149)) (node (node (lf 85837127537679366701088780) (lf 15033172047) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 680003) (lf 123709890896033) (lf 3211591)) (node (lf 123708011454609) (lf 1794253) (lf 15906726059) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 15906513101) (lf 138554573168844)) (node (node (lf 14027202705) (lf 139648178307096) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (lf 69823216672815) (lf 123709890863261) (lf 3195163)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (lf 56630687899719) (lf 1603340847750594628) (lf 3342675))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 16912711708) (lf 15944596496403) (lf 15944596496403)) (lf 34638441930775) (lf 119311441764505) (lf 1720444884832075838)) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 69825364451415) (lf 3195179)) (node (node (lf 53328528793625) (lf 16913399920) (lf 53328528793625) (lf 53328528793625)) (lf 12101424440460528091144) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 9887797121270329483268) (lf 14227767303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 132505178546321) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 2064428) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 6376087635) (lf 3326211)) (node (node (lf 981886983818403986) (lf 13893173320) (lf 981886983818403986) (lf 981886983818403986)) (lf 11806208975238779502624) (lf 1585320401457348688) (lf 3277117)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 15638257865) (lf 3506533))) (node (node (node (lf 927837191354318982) (lf 85772107743256) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 14430134419) (lf 1007715)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 35738221912093) (lf 53332555767885) (lf 3260687)) (node (node (lf 121506572230805) (lf 15436734566) (lf 121506572230805) (lf 121506572230805)) (lf 1728707) (lf 1013431976446263456) (lf 3408201)) (node (lf 8265006124671624741008) (lf 1794243) (lf 1941613) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 1908903) (lf 15906611405) (lf 62129856897071)) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 1540282755446358086) (lf 8255135803)) (node (node (lf 10330428900450345598984) (lf 116561118134336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115691405471) (lf 139103053717661) (lf 3490079)) (node (node (lf 10671579287) (lf 15033204832) (lf 10671579287) (lf 10671579287)) (lf 127008023060679) (lf 61029942616135) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 12214919222) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 33538393350187) (lf 53331750363153) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 12885426220) (lf 46731190542357) (lf 46731190542357)) (lf 34638307581975) (lf 123709622493385) (lf 17114710238)) (node (node (lf 10404224882845128286226) (lf 15033983072) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9371810785588751483038) (lf 105785658228184424664121374) (lf 3178801)) (node (lf 53328528777241) (lf 114912455614661) (lf 7047274597) (lf 3318163))) (node (node (node (lf 385055) (lf 15033171975) (lf 385055) (lf 385055)) (lf 7449600047) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 15944730714125) (lf 13422592072) (lf 15944730714125) (lf 15944730714125)) (lf 12953567408) (lf 1585320401323032608) (lf 3408193)) (node (lf 106113677893785) (lf 876621) (lf 7449976939) (lf 3424615))) (node (node (node (lf 5435957261) (lf 105563317338136) (lf 5435957261) (lf 5435957261)) (lf 62126769446929) (lf 51132995510293) (lf 811059)) (node (node (lf 118208171548823) (lf 109963645616186) (lf 118208171548823) (lf 118208171548823)) (lf 35738356244535) (lf 12839366271999406604316) (lf 3522835)) (node (node (lf 990878240020267148) (lf 2064591) (lf 990878240020267148) (lf 990878240020267148)) (lf 55530505183301) (lf 7181475939) (lf 3195211)) (node (lf 3422904355) (lf 1679437) (lf 62129722662989) (lf 3441009)))) (node (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (lf 1908873) (lf 778319) (lf 69826438291503)) (node (node (lf 10403094675) (lf 10469629980) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 122610110882003) (lf 16980476124)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117047) (lf 9298154428528259072156) (lf 3359011)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (lf 1646665) (lf 13208364209916567371846) (lf 3490135))) (node (node (node (lf 13490069641) (lf 12886007872) (lf 13490069641) (lf 13490069641)) (lf 11068532865974057410602) (lf 101553901283135817486237712) (lf 62129856946281)) (node (node (lf 10182981044251920580612) (lf 647212) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11437260579666835849238) (lf 1008925627905638600) (lf 140203706269886)) (node (node (lf 102815008792731) (lf 15436636262) (lf 102815008792731) (lf 102815008792731)) (lf 35738356260913) (lf 123710025162911) (lf 3359031)) (node (lf 35736342700049) (lf 114912455598217) (lf 7047274569) (lf 3440993))) (node (node (node (lf 1187975) (lf 15435874311) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 5704933395) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 13893025846) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124557991190806554) (lf 14967070931) (lf 3211529)) (node (node (lf 51129505521685) (lf 139651399532616) (lf 51129505521685) (lf 51129505521685)) (lf 12953452704) (lf 123710025179297) (lf 3547567)) (node (lf 123708011454621) (lf 876635) (lf 7181459499) (lf 3359083))) (node (node (node (lf 3288604689) (lf 10201194520) (lf 3288604689) (lf 3288604689)) (lf 12953460911) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (lf 69823350956087) (lf 123709890977949) (lf 3211543)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 55531042086981) (lf 7181459491) (lf 3342667)) (node (lf 56628540137507) (lf 6241755205) (lf 13429734148749317144652) (lf 3391859))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 12282355879) (lf 100344827939109294114897932) (lf 138554573168874)) (node (node (lf 10805715081) (lf 126454038577176) (lf 10805715081) (lf 10805715081)) (lf 16174686353) (lf 990910679573217428) (lf 3080248)) (node (node (lf 1253401) (lf 16912957498) (lf 1253401) (lf 1253401)) (lf 69823216705591) (lf 139103322218709) (lf 3473689)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 112163609419970) (lf 13134568226422340206660) (lf 3342673))) (node (node (node (lf 1122439) (lf 10200743943) (lf 1122439) (lf 1122439)) (lf 58826892337187) (lf 1958095) (lf 140203907735787)) (node (node (lf 14161240211) (lf 10469802012) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 999917328870719638) (lf 69827243532351)) (node (node (lf 972861642219094152) (lf 1597519) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866543) (lf 69825498701911) (lf 3227943)) (node (node (lf 35736342749213) (lf 131956831289446) (lf 35736342749213) (lf 35736342749213)) (lf 44535120437257) (lf 1071984270166999238) (lf 3195229))) (node (node (node (lf 24740957888517) (lf 13422878792) (lf 24740957888517) (lf 24740957888517)) (lf 3288719403) (lf 132505178579089) (lf 62129722695761)) (node (node (lf 10537312403) (lf 819244) (lf 10537312403) (lf 10537312403)) (lf 100617260679318) (lf 6376104027) (lf 3260675)) (node (node (lf 837756402579759250) (lf 17046683715) (lf 837756402579759250) (lf 837756402579759250)) (lf 96716463925156082222497824) (lf 9371950412022486253726) (lf 3522875)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 13282160193960349040712) (lf 3391845))) (node (node (node (lf 1433759) (lf 2064519) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 14698586323) (lf 1085498367919390896)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738222026797) (lf 53332555817045) (lf 3162383)) (node (node (lf 85837127663781805736280084) (lf 819279) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 811075) (lf 1013431976714764496) (lf 3227975)) (node (lf 7084274890716363292816) (lf 1925325) (lf 16040943843) (lf 3162479)))) (node (node (node (node (lf 13020315782) (lf 3506553) (lf 13020315782) (lf 13020315782)) (lf 1035927981531652230) (lf 14832738501) (lf 1957999)) (node (node (lf 1204243) (lf 10469343260) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 1761367) (lf 8523833435)) (node (node (lf 10330320810210796666888) (lf 109964048269376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216672799) (lf 139103322218653) (lf 3326235)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 98530627489893313900199942) (lf 1603340847951945796) (lf 3375445))) (node (node (node (lf 1122313) (lf 360455) (lf 1122313) (lf 1122313)) (lf 10994736881380318601250) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 46730922074131) (lf 139648446742556) (lf 46730922074131) (lf 46730922074131)) (lf 31339772698647) (lf 123709622509769) (lf 1720444884831944766)) (node (node (lf 32437673631771) (lf 14362001475) (lf 32437673631771) (lf 32437673631771)) (lf 7084410014100092207262) (lf 52232909938719) (lf 3309867)) (node (node (lf 53330676293663) (lf 139654083887216) (lf 53330676293663) (lf 53330676293663)) (lf 12101532526851584983048) (lf 1071983720075411622) (lf 3244383))) (node (node (node (lf 13691388045) (lf 14228185172) (lf 13691388045) (lf 13691388045)) (lf 7449468971) (lf 132506252353681) (lf 13577312605488510992432)) (node (node (lf 14295441557) (lf 17046683692) (lf 14295441557) (lf 14295441557)) (lf 4362543159) (lf 8255168603) (lf 3350935)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806208975238511067168) (lf 12986944728738600452128) (lf 3326269)) (node (lf 123705863954585) (lf 647245) (lf 16175145161) (lf 3539301))) (node (node (node (lf 1187857) (lf 10200907800) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 100615582834835) (lf 105565599039546) (lf 100615582834835) (lf 100615582834835)) (lf 1423172670715281436) (lf 53332555767837) (lf 3293455)) (node (node (lf 121506840682645) (lf 16107044943) (lf 121506840682645) (lf 121506840682645)) (lf 1859779) (lf 1013430876934635680) (lf 3457353)) (node (lf 2886000675) (lf 1925315) (lf 62129722712165) (lf 3309935)))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (lf 11879637129) (lf 14832738445) (lf 69826572574767)) (node (node (lf 3422740499) (lf 10469531676) (lf 3422740499) (lf 3422740499)) (lf 1499315) (lf 1540282755446358038) (lf 16980476124)) (node (node (lf 10330428900450345582600) (lf 117660629778496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 140200686117051) (lf 139103053652125) (lf 3522847)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 7896134315035445444742) (lf 57731273252903) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 12482723847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 59927477755949) (lf 62127843385361) (lf 9372026984762365821102)) (node (node (lf 46730922074117) (lf 548908) (lf 46730922074117) (lf 46730922074117)) (lf 11437260579666835947558) (lf 123709622493337) (lf 17114710206)) (node (node (lf 10404368998033204142098) (lf 819267) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9371810785588483047582) (lf 105785658223678075989245982) (lf 3260721)) (node (lf 35736342732817) (lf 119311039013063) (lf 57731273498697) (lf 3342687))) (node (node (node (lf 647199) (lf 15033491552) (lf 647199) (lf 647199)) (lf 12819243183) (lf 1728595) (lf 13577312604388730732592)) (node (node (lf 17044108140563) (lf 13087719478) (lf 17044108140563) (lf 17044108140563)) (lf 94905178124558541550665770) (lf 14967087323) (lf 3522821)) (node (node (lf 51129237069845) (lf 126457259802696) (lf 51129237069845) (lf 51129237069845)) (lf 12953567392) (lf 123710025212121) (lf 3440961)) (node (lf 123705863938201) (lf 745551) (lf 7315742763) (lf 3457383))) (node (node (node (lf 2214731785) (lf 10201096216) (lf 2214731785) (lf 2214731785)) (lf 11215908654132681342992) (lf 1531274456545771588) (lf 679987)) (node (node (lf 118209782161559) (lf 12482895930) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956091) (lf 12839352759550854397980) (lf 3195157)) (node (node (lf 990879889489035404) (lf 17046683727) (lf 990879889489035404) (lf 990879889489035404)) (lf 55531042054213) (lf 6778806307) (lf 3244363)) (node (lf 6644129827) (lf 5436448837) (lf 62129722662957) (lf 3457393)))) (node (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (lf 127555161342088) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 14161191059) (lf 13892812828) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 999917878962176198) (lf 16980476124)) (node (node (lf 119307817394313) (lf 131954281152576) (lf 119307817394313) (lf 119307817394313)) (lf 140200686117039) (lf 1826911) (lf 3391779)) (node (node (lf 14966841503) (lf 15435874404) (lf 14966841503) (lf 14966841503)) (lf 44535120453701) (lf 13208364209916567371814) (lf 3539287))) (node (node (node (lf 13490135177) (lf 1597447) (lf 13490135177) (lf 13490135177)) (lf 11068532859376786292748) (lf 101553901350691461298487312) (lf 62129856946257)) (node (node (lf 10182981046450943836164) (lf 1695788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11437260579116744491030) (lf 1008925627905638552) (lf 3187075)) (node (node (lf 102814874558611) (lf 16107044931) (lf 102814874558611) (lf 102814874558611)) (lf 35738356260897) (lf 140202833862815) (lf 3424567)) (node (lf 53328528744465) (lf 128107668906181) (lf 7584161893) (lf 3490145))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 6107619411) (lf 132507057660081)) (node (node (lf 47830836387863) (lf 116560447045686) (lf 47830836387863) (lf 47830836387863)) (lf 104466155454634) (lf 14967070875) (lf 3227913)) (node (node (lf 51131384602653) (lf 14227767375) (lf 51131384602653) (lf 51131384602653)) (lf 1597507) (lf 123710025113761) (lf 3178821)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 109412288176133265261609002) (lf 3457387))) (node (node (node (lf 5436088337) (lf 116558433779736) (lf 5436088337) (lf 5436088337)) (lf 16174686383) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 118209782210711) (lf 123157785346106) (lf 118209782210711) (lf 118209782210711)) (lf 69823350956079) (lf 139103053766869) (lf 3227927)) (node (node (lf 6375612447) (lf 14227898452) (lf 6375612447) (lf 6375612447)) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3440973)) (node (lf 56628540203047) (lf 5167947789) (lf 13429734148749316948012) (lf 3424627))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503581351) (lf 14027432133) (lf 131957302051020)) (node (node (lf 11879587985) (lf 131951596797976) (lf 11879587985) (lf 11879587985)) (lf 132504104607889) (lf 972894631594852500) (lf 25233784888)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705583) (lf 123709890928797) (lf 3490073)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 116561924366530) (lf 1603340847951945826) (lf 3227987))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 1712209) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796951) (lf 123709622509781) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 1695939) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551866527) (lf 53332690001951) (lf 3309863)) (node (node (lf 53328528793629) (lf 16913317990) (lf 53328528793629) (lf 53328528793629)) (lf 57729796874249) (lf 1071984270166999206) (lf 3277149))) (node (node (node (lf 42334217805837) (lf 1105999) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 14295408787) (lf 15435874348) (lf 14295408787) (lf 14295408787)) (lf 104465886920854) (lf 6241869907) (lf 3285391)) (node (node (lf 981871590655615122) (lf 17047249022) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806208975238779568176) (lf 1843297) (lf 3195197)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 1695903) (lf 17046683655) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 14295916691) (lf 1085498367650955440)) (node (node (lf 84023517438318590189256710) (lf 131953610063926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738222026781) (lf 53332555816989) (lf 3211535)) (node (node (lf 85837127663780156267462668) (lf 1695844) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1614019) (lf 1013431976714764448) (lf 3293511)) (node (lf 8264866511433774596240) (lf 1794255) (lf 16040943787) (lf 3211631)))) (node (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (lf 1450151) (lf 15906480325) (lf 69826572574827)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 52232641470535) (lf 8523833403)) (node (node (lf 10330428900450345598996) (lf 12885549120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115691405495) (lf 139103053717709) (lf 3391773)) (node (node (lf 12819112095) (lf 16913186902) (lf 12819112095) (lf 12819112095)) (lf 98531217785703672605851654) (lf 1892455) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 1105964) (lf 40133852209157) (lf 40133852209157)) (lf 15704899755) (lf 53331750395921) (lf 140203773485231)) (node (node (lf 46731190509587) (lf 12214255660) (lf 46731190509587) (lf 46731190509587)) (lf 34638307680279) (lf 123709622509721) (lf 1720444884026638398)) (node (node (lf 32437539397651) (lf 14362894422) (lf 32437539397651) (lf 32437539397651)) (lf 9371810785588751548590) (lf 69825364418591) (lf 3375405)) (node (node (lf 18143888220177) (lf 17047715966) (lf 18143888220177) (lf 18143888220177)) (lf 12101532530700077023240) (lf 1908841) (lf 3277151))) (node (node (node (lf 253969) (lf 14362001415) (lf 253969) (lf 253969)) (lf 4228243495) (lf 8265082710607389065360) (lf 111225344864161882050265136)) (node (node (lf 14295474325) (lf 102266795671606) (lf 14295474325) (lf 14295474325)) (lf 3825655833) (lf 6376087579) (lf 3416479)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 11806208974138999439392) (lf 1585320401457348640) (lf 3350935)) (node (lf 123708011454623) (lf 630851) (lf 131957033582792) (lf 3359079))) (node (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (lf 62126769446957) (lf 1744981) (lf 1007667)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 1423171021246398492) (lf 53332555702301) (lf 3326223)) (node (node (lf 720662262378037388) (lf 16107823216) (lf 720662262378037388) (lf 720662262378037388)) (lf 1613893) (lf 1859683) (lf 3490121)) (node (lf 3422871587) (lf 1925339) (lf 62129722712109) (lf 3342703)))) (node (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (lf 1450121) (lf 663631) (lf 69826438324327)) (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1532083) (lf 1540278906820018198) (lf 2072812)) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (lf 106115691372719) (lf 8265136760400524181660) (lf 3178785)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 8486430125394151096454) (lf 61029808365639) (lf 3359063))) (node (node (node (lf 10268844169) (lf 12483354682) (lf 10268844169) (lf 10268844169)) (lf 59926672416781) (lf 62128917192721) (lf 9372022478413690945710)) (node (node (lf 46731190509573) (lf 1597484) (lf 46731190509573) (lf 46731190509573)) (lf 11437260579666835947542) (lf 119311307448473) (lf 17114579134)) (node (node (lf 10404369013426366930962) (lf 1597540) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9371806279240076607646) (lf 140202833862875) (lf 3309873)) (node (lf 53328528777233) (lf 114912455614601) (lf 7584161895) (lf 3375457))) (node (node (node (lf 647215) (lf 819207) (lf 647215) (lf 647215)) (lf 16040468655) (lf 5839167571) (lf 132507192107241)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124558541550665754) (lf 14832853203) (lf 3547567)) (node (node (lf 18143888187405) (lf 131954818023496) (lf 18143888187405) (lf 18143888187405)) (lf 106115624206496) (lf 123710025212113) (lf 3506497)) (node (lf 106113677893777) (lf 876623) (lf 7449960547) (lf 3506535))) (node (node (node (lf 3288473609) (lf 13087473688) (lf 3288473609) (lf 3288473609)) (lf 11216124826914795126800) (lf 1531274456545771540) (lf 1666398938913718322)) (node (node (lf 100615985488019) (lf 13893058618) (lf 100615985488019) (lf 100615985488019)) (lf 35738356211759) (lf 123709890978005) (lf 3227925)) (node (node (lf 1302559) (lf 17047347326) (lf 1302559) (lf 1302559)) (lf 46734143692805) (lf 7181492323) (lf 3260747)) (node (lf 10699552943005631823907) (lf 6241787981) (lf 62129722466349) (lf 3482023)))) (node (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (lf 1400875) (lf 1712335) (lf 110621361578709332567638062)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 999917878962176150) (lf 2089087)) (node (node (lf 720660063086346376) (lf 16913006656) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200686117023) (lf 53332690034775) (lf 3457315)) (node (node (lf 8191210140627843104918) (lf 16107044964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 40136939708425) (lf 13208337187768711561254) (lf 3359067))) (node (node (node (lf 900803498022609030) (lf 1105987) (lf 900803498022609030) (lf 900803498022609030)) (lf 11068532865973856059404) (lf 123709085556937) (lf 62129856946225)) (node (node (lf 86321931657363) (lf 14227767340) (lf 86321931657363) (lf 86321931657363)) (lf 855784546461073558) (lf 977398781112287384) (lf 3195139)) (node (node (lf 120409073885339) (lf 16107724912) (lf 120409073885339) (lf 120409073885339)) (lf 35738356228145) (lf 140202699612375) (lf 3506487)) (node (lf 53330676293657) (lf 119311039013001) (lf 62129454227529) (lf 3514795))) (node (node (node (lf 1433745) (lf 16107044871) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 5839151123) (lf 1085498367919587536)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 104466155454618) (lf 14698569883) (lf 3326217)) (node (node (lf 51131384569877) (lf 14228774996) (lf 51131384569877) (lf 51131384569877)) (lf 565315) (lf 123709890961617) (lf 3195205)) (node (lf 123705863905425) (lf 1695949) (lf 16040960235) (lf 3178861))) (node (node (node (lf 5436219409) (lf 117657945423896) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 121510599237843) (lf 15168323762)) (node (node (lf 6715326495144419672198) (lf 12483067962) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823350956063) (lf 121510733455517) (lf 3277079)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 97926090784102505085681668) (lf 15772475619) (lf 3457357)) (node (lf 10846928735012479320070) (lf 7315628109) (lf 13429720636300764741676) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d62373c6e700b12d66168826f16952d5e2b8859a96ab03341514b53819e0a8a0a6c19702992d4602c878110221b925a7c9f706952d3610482c0969706e43ac4b49841e0d6c1a9818f04be0cda5a3c68113ae279a5a2c6710b0d2d0e22b86870ea611da51cca390aa51e3e21885528d9f1e3c36788050d0d2d0607d82c4967f0b9c3e247758eea0f723e2c1b106911e3e3c787c516651c0e381878e967b02a41514a5d8ae216123fcc57108ae11e452e878d10321fe259dc0f509412ce61ba85bf0b192cde0df810e966b13b45964b3394ee1622598c51d0a992cbe1ba8a82965b0dd423e4b2b84de0d3a594c0f505852c9e2dd86868eef0a0c33446c787ba1b1c3bb4b2583f2167a591c689021e20343df8706941b07345064b2181ea0b1258fc01f00420ae23cbc8190f2d2c7604d84d9028d2c6e0ee828106b12c660c8808700d52c5e31286010cbd2c56311857f0b49225e078806a9057225c415800c962711942414b1184fa01aa587c5cd0cd109fe143827f00d52c36225806a8ee3021c12b806a8d7b1af43b883dc961709cc584c4370ca92c1e1cc85cb07292c1603b807506992c0e2e985d70b092c0622b849495ff0eb403c83a895fb15c42ce4afb8d1e0b5257cc66f0d591e46404879095ef0c1415b4af588aa127a579c25f04392bc604d82a295df18443254aed87261292575c77307b92ba6172890495cf0a541514ae581920a8a571c2cd1561235646a800c95c30c94193806a95bf14e435b4aa186222a8256ec5250d5928be0c582df05c6063c5174adb8ade16222eac32305850c861028321057d08b611c82410baa08b256cc0c5054521de413887700192b5e0ea8ad590aa24cc4d94ad385e20d2a495c92b109a26ca568c897105626ca567c447097215b2566c31d063e01aa565c20500d52b2613e821c945f096c0354a27904e21dc5138a2e958f17ac562c4e30d292b0e175886c8da31fcc36888070d012b0619582c2957f103c2068694957b189c35a4abb8ae22ae62c48ab5956a1f1255bc29505892ad636788050d012ace1c984a095630d3c557c755155b1b4440386848eb31d641a74aab86b6063c1a94aa98ae216cc2c44aa786361ad2552c00d15470d9c1b483c695430c4c03547c98f921fdc3c94a9f840a0c5c1634a9d84aa2a6e0c7806a953309ec102821c8e231b5c3884a978f1e20543f849d793ae1f1254ac27b00d52a4e3f88a91902a1f12536ca6d14f52a3e3a98684951b0c5416f4a8b85d22412544c4650909101e1e483c7080e0e1a543c553150b1b443dd4a8388ae11e2540c5bd14ff1a0c3cac9ff06991d663ac87950d0529f61c985a894f713b423e470b90261c2a53cca6710d929de33884789247248c42289b294eb218449f89b294e7242c41d89b294e30a6406082a294df154c51bca370f1d29b63a9868694d71d4c23e4a6991660a0c4644a67916e20bc4d9c00d053226ca532c4b701860492395c8130e551d4e4f788048e1f1d4c3874a6390ee209c4388297145d29862d9868294bf24ac0064a5d88ae19da52dc447079129662db868294af21344af806a8f8f20243e348f191e220dc0064a558972294e0f0812694a30a0c3304a4f819a12dc0924a4d8506199a525ca310f6d29260cb81468e770c1435647018e7620643804a4780b20f743738a4590261dca521c2c1058a06640804a41908a248c0064a3f8a261a6251ec505090928ee2a78a398eae1ef63df87bc946f20543dc4a3588c61282509c299018e0a8a40bca13102d1f4e40487d2946713b40dc854e9463206440b4a2f8546031c0064a2d852a0b0a515c809100d28a63e78802944f0a640064a258326027c07f4a238c221932510c5250a9d287e28e86a8943b207439ec8090e79286e14a8209058216a42d5857f04c218d250cc81d10121e6250bc4650cfd28562f58696942720643a84a1188c61272381c8150e05283e0618467090928360ef806a938b27144ac4a0b8ff219da503c059006a1b9440886d88ddf1da4366c0590d9a1bba4f8c1cf03c601aa3cac6d7101d1b4e36987948ea720543a949ed940a200a4efc571059a276a4e2c9f10d661adc34c86251296248c4e2889913be22e417582e9121a0c5447949df9246252c31289ed12a2271444c86270c56211434b86570cb6180c1f884d7140e243418f831b00d60d6c04289de940f0bc43138625124606e450388d7052a160433f4a098f861f3e40c87ce940f0b345014a0590321cea501c68714030d244ffc80710121d524fec16902ca0114097812d0d87001c02c86bf10261b9a360c0070d861b024fdc7f70f9127e623484a493ef1b5c3ac49f5894a27ce06982b693e31acc31389eb12a927be40a878e93db13e428483f093d716cc4a949e980ba017c19649e78ae2161a4f2c57113b5278e00383dd0d8220043ba49e183ba0d6a4efc20d043927762b885b313b71a0c4ecc8050d9e1f142c349d7902a20124eac05904ee274e37288110e6527462e482090439273e47988ff11f20dd423a49cd845e0fb61f6800c939716744e4c6730569271e06f8496938b140428a83f08c2707f4309859c9387038c29382f91383125433a82b6937f10b42778552937b139c28f854e937723942db88e6937326dc4ce85b7133d26de2de85b3134926d647185bd11cd26ce15180c1001926c641982cd1075) (q (ReplayFast.packedGroup 6 0x10cc04048158c5a1692409c93112c6214c36148118d9a1ed2190c35d0f4a1b0a0a0c0c301da050408f8321006e01aa404c413081e12223fdc7fb05bd200629085250ef61b1c38986cb0fff15d41984141853e119c0758141014d1ff633e84888ff7050c1f547f780161f823fac36709111fae0308a2e801b218400647db90aa1f6a3ecc8650fb11f9641988d48fab20ec3ea47e1909a297a3e0c8510f811efe42e87be8f6721643d947b1905e1ec23eec421160d0fc642483f08f4b211c3d2474f80361d3a1b4c02b06d10d7641f835c873310841cc439588420e521cbc421072d1ea642487a8872310641c8438f88320e3a1c6c41907190e461b08390871f0d841c7438d86c20e321f8c84107e1002e00583f0801b24fc00647db926600323ecc94300191f56485800c8f8324bc00647bf927600323d9c93700191ec645b800c8f53249c00647a5924a00323a7c83d00190fae1f5800c86d30da4006435d86ba00321b5c36b00190f861f0800c86cf0d9c006436d86da0032365c74f0d951d363a7874c8e731d3c39c47298e9e1ca2386c74f0e191b7e3a786de87bb1ecc1ee40598f660162003c7b3000d1e863d987b08ecf1ecc3b346c58fd61b12230c80108c11e7e40087d88e4b200439246fd90021bf237bc8010ded1d9640087648afb204c2be479b90262baa35fc8130d7d1e2e40987e08f13204c3d2475f90261d7a3a3c8130e8d1bd640986f48dc7204c37146d590221b523c3c8110fc91d6e40887a883ef1d6c0fb41898eb6062204bc75b012d00663ad80188e631d6c398472190121c8238fc8150e3d1ba640a86e88dcb1efc37240818f7e02023bfc7bf0f351dbe3df876e8e3b1fdc38e46f38fee1bca376c7f70dd91df63fb87f48ef31fdc3ea476d8fee1db22eec8190bb91c6e40c871a8de3206437846778ffe19da390c7fd0ced1c7e3fd86768bbb1f6c2ee471d8fba17722bec7c10af9134e3d084d28e371e7c26944618f0e118238ac78b08c11c4e3c48460880b1df420246f38efe10121eec77907b907de39081f68de31c6c0fb46ed8e3e07da374c71d03ed062638a81888dcb1c4c0c440978de6025a040c6f10101016637680588dab1b9402c46c98dd2016200cc6d50031001e36480068d8b1b1400346cb8d96001a4fec2e913f92e7e0138ba296e32e5c5cf4b69803e2da23b9c41d0ee52db61b28b6c96b3170c5b84aa385d62d62517c067145d101e5518406940f00745034b8f85360b0a5c6c5cd1719279e2d989e6960f0da4583432185360c8257bc28b15ed07fe01081fe81cb007c072420180420802101c021040511861b184608afb0d942be461f883a187a21dc41708750e061af83808c3b107430e4621883a188229ac41b0a6914c620d85308a67106c299437f86be0dfa01ac01d006900ce00e80328723008c1c8438f80460e3a1c6c023071910e620b8438887b105c21e40e9803e03a2073c01f01cd114e20f84528ee310943b84b1988462c6201fc025007d114620f8450889f107c2274101804e0402081c027020503fe01380fe8c671094319420d805208322a1c4230a8511b61b5846c870b0d9c1c24635884a18d22c0c36d0b01151621185448a83108c2a0439986d20e621cac369072918de2128636872f0da41cb4b1d84ba2e3a4d9c025136505ae0b58b1c944b009c5124bdf8c222bf25eec31b06b12f6e1c985a497b3115c06f8494878f0e4c1e346eb8dd60162522c53107ba29143d546bf8d7e001a5ebc37507592f5628e86ba953b202c4fd858c8e8b1d6c3a2474190321d02043c08715392f4e07d82c2941714e422384ad0ac90cc640c8a0a865f0cc4032832e8ee70f7430e877310261f9a39aca3110051c6639a87eb0e3103f607e82c297a3135435b4bcf804e00a41644bcd81ea128a5c8c8f717212f2e01e8128979316dc3404bc78bbe1ad25e2c5c10d0d2f0e297852b148d2f0623884748e2f1c5c02c4bbf8a960e742494bbd90a2147425141c380b2070c38bc6e510221c5a5ddc05f00ba0cda5dcc62d0d692ede1c984a28dd71fac37544538812114a5d4c4d905bd2e7e5cf8ba8870f0d9c1c34bb58b8e189c333451b829e146a5d9c02d07912ec622b8b810d0911c633884710b112ebe077849e975b115c23b4acb85860b040788aca975703b408f4ba98cce19a420985df07e12e9e26b84d509392e9620684090781287e3068a1e97470d541ad819915292e8618c831700d52e7e1b3836907812e761408a9497370ca4195806a97331e5c4014b97884a107c3334b958cda11d25c9c457092d2e4641b806a971f179c1174b8d850a2e2e01d821c9713117428f84928ec320043b04b87848e0ad25c2c5bd0d012e0e01e821c900f201c40487f28dbb200436e4b818ea611d2542c6270b491e66542879896ff180c34a49b3810a046c01f494790d2251c4d94b7d915a2dee17588cc8ef71dec1ee4b798bbe199a5bbc5eb0d352dd628984848e0f1c1c3df880d0d092dce23184a909092a6e16282c304be2a6a15fc211057d2dc62188689150f2a1c4034b6f88ae0dd423c87c90b090f1e01e83c696db15dc2bc89e296d719b423b4b6981b6035c3614a5d86ea29725b3c0d316cb14742524b6390d2251c0064b61829e03425afc0df056d2d761c5859e93a709d44e980588e1306cc2a946d78dae1c225adc26f05a2) (ReplayFast.packedGroup 6 0xd541a98d2d0ee1339626a8bd119ca1aca6a9c5390d65354631386b3033a1ad203ac07900ea15426a7c5cd0ccd35362e68b709a9700ec1e24d49834204526a3c265043935161d285849a871b5c089470593f61c12299c7ab0a6535060cd80fe9a7f14e424e84a308d603fc0cc86b69a7b0a644784d3b88aa11d269cc675092d292e3568a4b0a9d34de0888d35815a02d435f4d3394622f823b5c5850ed60ea2698c347069e333c17b81c1148d1e663cc854a8ef31de43c94d2f81a60b12658c51d196134b60c886b69a571174295861107162faa694c2fd05fe291a693c36f0911349630a860f148d339e21885b915dd1ee667387b899c333843dc47998f32124a691c5b10c222d5a5efc5b117bd348605484849a3f0e3c5c44d1d859a1a0a569c1a115a5346e21885509a3302a42434d17894212740cd809901fd33be20683868e7f190c497868b0d551cf639f873d0efe20746774a3797e628dc2a74d1598be0a8a689c6d50dc20122688cae7119d310e2758371188628dc23a4d038d16340a687c7690eca1b3460286150d5d343622b84929a172be415a4d0985fa09ac1a64c218bda3082683c463090534163088be10d5e1a2c5754d038d1a291a680c373075133fe06984a299fb19c42cd4cfb8afe19fa67cc29d06d133de27e848499eb1a34354492f886e24ba679c0df16be19d424a4cf18f9e166a12bc6690cbe095c31b4cef892a19b456e4ced87121262675c5f50c9933a627e869899cf27bc23b4ce5863a18ca3e9c59b0fae1f4c3bf881d09262a563368cae94df10c405981b309da29ba181cce506062e840e38a9506a533960eb8ce385020d6a670c9ef139d337e369873e99bb161466dc7c908e9273e22b846f139d31c64208c7099b3031c4784cd78366043a66ac5050d31334e242840d070932c665886b299a3034c28e849e999f0be4666c1ad0691096612c822e99970a7c09e82de99572d7c6558bd896230a145884cc98d1e24125b7c3750ae20e2c5b78a830f1a1e4c3e7876d0b3618f41d44cc784de232a662c2eb1195330e1b783c299830a541604cbf871a32f63b2877494df29bc5964cbb888e0f2a050c0a1020532e633d85cb0b49225e33786aa84172e8416082c30416225a65bc45d08be278a65ac7750a5a1b22659c28d051e1afa658c60d0b3532be29286a8995b1614338847499571dfc39f4ca9911a329e49987b0943b0c141458bf1143a2d7a181cba106a90c0618183010d91329645380c50f7d328e39a86ac994305e40c2854e993f03143f04c9d852215d438f4c9b8526116c38f4c998ae61612636c28b01b631b264bc6710b3d325631286b2992702d43604c918eea15d43604c8f905222545234c8d8f3631846148a469917036c0874c89853221da3f1c3050d550f761ee87e2990f18643554c858c1e1aaa641c31b0585320645180c50fb531fe14c87e498fb0d8c1af8474963f2c7c4184c7b882e10743254c79980e30e45234c77917620b445a8a4698eb259449a8857148d27fe4ff834698e711a433f4c7183622d6a60fc35b183e0d52637c1bb0d9131b618182b69847305461185f30f35035605680d5164531ae14a831b05812d46326865504a22d4421c4c6992e6002c3ec4c67837e0d223fbc95f0fed31964a186031239297e4b7800b0019259e4cf89670c06297a631c0d305853186186830b0dcd317e06288f097c719545f184370dcd317617381b90691316e61a8477187f310461f4c59818a21da62bc24b0d553156616828b11a5314e272854e98a3007c00e8112989f148c2a74c4d882e10743294c4b87ee0fd423e4c498fda1882623c36b06da19fa3ffc77b0d7a1b2c3ae82910ffe0e02622c41708361542621c42d09d6152a620c47707f611e261fc6c70f4e13ca3d1cc350daa1bac3d187af0a62115c541847707f613ca61ec15d08ed1c6e22c813109d230d438d4c3b986a14c261cc36306be11e261bc1a9030a043a61ac459098a11da619c45909ca148438d4c3182f605f43564c2f883a106c3544c2d86c60d941984c118d1e14a46084be38caa19342168be298571a3c1838c298c2a1aaa613c479184b0df435f4c23982a16341bd879a984317cc3ba4c1f863209fa60ec2a3183703143ec4c198c221aa260bc5510c861aba60ac5ed0ae6161a609c45909ca11da608c3090d59303e2b78586967f0bd459f4c0d8c1a1ad2604c9951812262a605c4e908ed250e48889429813115c5f94c07803e00740884c0585fa0bfc3644c0388761af43c0476b95221daa600c7cd0b112ffe34782f515b92ff62ef863297f70b04162819917f302640804bf7837e06c44514bf591b6002c3f24a93952619325f9c0b309da11da5f8c68f15b92fbe3478be097db2b7446f4beb8d5228642494be984ae18ca5f3c4e509d61dea5f2c43308522baa5f1c60f0f352f8630886aa97471b243b2838e960f15c42cf4aeb8a4214a45234579844615e43784ad9917a2324301892694bf002c3d94a2f88b611da4a1c00b0fa924fe2678134927717d459c493780b21fb430e493385322b62497c42d148d249e00587b0924b19e424e490b801623c246ac00b105522de113877290ab14742a746c38a3a1ada110c2210d8521361bb847c8ddf10643778390909309bc32a4841907a22341728890907b0b9c17588b0903317d432a40818086))) (q (q (ReplayFast.packedGroup 6 0x115c29287b8884b0a5c5a9441f81a6126210cc0ed0589019e212841f00ce25bc10c865e9c232abc1a3421980ce25bc20f842504312e5e1798c5c95e30a5c5724219843219924efc1c10d9925ae1ba8aa892bf0a2c708491181a22b9a46dc375153a1a1a210c0d30949019e4b7806704261082211c2d103622ac2210c20f172d019e1f483df00ce18221f3c2d1068d01a63cd826704da1b9a033c96f084225ac03483e707d2259c57880670846236c48885eb0b66277a211c29508460a8a4a5c5b3168d1ea64028a9113cd019e210896b0bd6107c2128a4d050616bc2e6806688470b1404c87a880cf252c2b8869909c60d4c4af82950846019a4afc2a30152161c3d487cb14261b4c596895e95e30a5c1718af10f5101a603483e9045d10862e484209c37060c0874a939526362a70cc81b0d55385e22b89c69c2b2a445544e1393ae2aa25f6cbed11c1020e34b84130d3101360b8817301060132708c3050569383e14b82a29c1b13f42878bf4945f02b451749d993b21a02705c31505b92a4e3088a929c13143434c4e0788aa11da702cc8d0b35102e333840b0cc1380e1ba8d749c031ab412986a89bff01643f64dfd94261f920b7c04d02dd37ee66587e49bf30a0c1ad4df7827e0b7a6fac5e305b937ce18882de9be31a5c6ae85011bdf18045fa4ddb8c021a5a5d7c46b175d1c5e38b81c49b0324cc3ec4d5f85e21ada380c1130e020aea6aac13f09c132de27e8694985b00dc08f4801985a200239fc4170e7d2d460108b5098b730e462d414180120502646c361196d050e0048142947b118c51e460b805200ac2d54421884210942d546058c0a0f943054801883620023ffc35f0ffd30be6178c8c989b105c6c04b51989a2d423d1c41b0f45316e20d8c5a9a5731146af4c71829e31c2692c35f1bb52f9620d8be499cb0fbc6724cbf883a3492497c417125d32d620d8cb49787106c5e1471b8d261c6a190c74f06412bae20d8aea996f106c65f4c9f8d1a34aa647c363196d2dbe2dc8b6e9137226c6474081836e020254dcdbd153515e6148857894bb16d452e4c338d1a30ca377c0230ddd1fae02e87ea98b3171c6aa4927819e327a485c0c918b120562bf8814917b22f449348f791ee242a69ec2971a791f7601587dc873300ac1cc439780560e5a6cac4b919751de62b8845707160dd42cf877908f1040e6b0810299af037c66b497792ee002c5b14d818c8e36023fdc93316c5050e0a1829f07de1fec6ca82e286230b8c188822e9bdb16e41c58cfc8ca301f403d865099fb1e5c3e78cfd092d37a61ba84789b270c3c14d82c094fb172c104839314fa16a4140827b1bd129f610485cb1b2629f265fc5250a4232fa6c9c67b0412172c6c94deb8bea09a43264de98cf6379a521cdbd14850e5601583949bcf2e8407e806a9ab70d4c1aa827b1ab51f4e2dc86110fa537960598b34960f16d458345dd844e17726f1c5810cfd378623580fb0949377e21981c10aa53776219855096bb16d42b88b5c855b0ab42cf4ddb86e60de44f14dd98a4a2b7433684929baf0b140cc82c09bab177c3344dd38cd2361c33346e9851615c40fd82230b3e1ba43e84dd1892e1dfc33b4dcf81f61f626e6c0c70fb1372e3bf87ca9b93371c4c14a178b02285a6e3ca130fb137162fa8d8a9b87009c01482c69b831ad4359819d0a8136fe233836a99a7334c2434dbd804e00a41624dbb840a0ca41604db98bca19fa64bcc97092d35fe10482c4813f027c6bf4d939b260b0410e803b1741287e1c98bdb143e12726dbc2fd0c361aaa3dcc1b909da1ee2644cc89054536d65098b629b6724cc3e04db1860a2fc26d7cb1d0d7536b66c589929b571ecc06288a49b530bc45254da7852e0b7a6d2c88f12661f926d1c4e30d31103e20783869b4324546cfc26f11813676489826f117d366e48d826f118d366648c826f1189365e2428483018e0d9a6cac25b045d364e0128029043936461878352946f149427681b3146d363e18e862b0d69363663086e70a521ab26c5c5710b62161a3dcc7b90a9d3626292879714622c041558adc8847109421186b29b0f177c31b42bd85160c1415e4d85870e0f026c1c26f10d9360649786430bb935fe0c981008773169c1dc85ac947b129c51e4d7d8a6e1ada5a0c29d168123561ce8588913b227446a4beb99b62ce23e9c38b0a4a1f4c335867117d5328e166868505f6328a6bdc5cb072616aa033c06700d20cda6bcc2e905ad27e61f587c106d2009c4fc4d7787e2002c1b583690f8214e4252849d095e03fa6bac4791ae719c42c249db8ce6276a6b8c4e70a42153a6b7c4310a9532462b98c909adb0a0413d8ba100d635ae07882c69ad303d42558a349acf139c290854a9acb0dd43674b0d8c4a2a9a55ecd51157a09fc18e8b0c9ac703c40934d61825206340924d5f8492154c2a7807f030e1b226aec51516fd356e0eb8d5a9aab188c2bf8bda9693188c2bf85a6906f2d2441b4d4991ee14046aa4b499aba210241bc837120216cc47f483791da3524104820711ee20dc10788ff0b7a170448188f3161a2d226a4c8ed0d0a203c36b85af11e223fc14c85bd0546240c05480c1050621c410e835b005a35226aec8f1053234526adc1c700d510560b8816f082a0132586cbb51aa22c326acc5bd11fd355e0e9835a9aab14544854d2d8636) (ReplayFast.packedGroup 6 0x3b6c467868f1496149446f84b111ae238c2e083750d02200c4078805101a28c44fb8a910f7a1aac1a58b030aa6099c5f24a0194021a12781c2971e053c5e0dc82eb06913c562928d6e99a333443564f139552246a782c2dd1e0a0b8a651c525059a0bec3428ca310062034337866d0d161a34502879714621ef415a89c309261abc2a882510b323c46497861d0ee61fbc21786cc87bb0fe41ee4f0f997e340c3554f0d8d5e1ab43468cbe98871abc35686150cda310c6814f0b982e0d32784c45708b6039a783c78d08e93c160ca81469e070a8c06087e49e031a6404186970a023bfe30087f69de3180456c4df19be21a62702cc910b111cfe123824b112e0ad239bc07f00b21cfc39b827682df0cd4778805d02dd17f62b885b30a421a144028a91101e27dc4018a310f9e2aa41ba837b1c0a1aac5f08ea90c2e17f477ec1c104da0d32702c68b0d42381277dc685101a1ef44028a910c2227742fe85eb0bf21a6c3bd84e313be153a664ccc919453be612882b49def1bec07345fd93ba2aa41bd83dd87ba17f272dc4fd1cb505560aa84749d2f0a5c74b82a29deb02a470749df835a277a5cacb950d553bce00f802105753bc60c783349ddf0fd423a4171827e05c2776cadb1dd70a5c33f4ee98016290275cc07b1d713b9e5f283a89dcb18340fc85aa997b123434288030f2e28c47468e8f15ba10641c7868b0d1a32f43b184eb0f353b8e14c867d18fe34f41b4868f094a1474651493799462be4357868b163e107449b4ee18dde340276fc8c506ea22e276ec71f0d461672562cac50a9d3b6e17d82f5119d3b6659383751c253b5e1378ab09987109c6614ed59c523b347674ed39d9a1f52714c03d004a0334714476d8eda202a768c8030d013b3e0668125004e0dac1b384869d9b030407681249d8f2c047634c198d021cd460c4a6594ca0da220fc5bb0716107a765c54f1d933ac43404ec5804a04925bac5bb1d89032e0658b749d8f12641c5894c9d8317347604ec58716149420fc41f0d0138de013802900c2018c6e189730665107e20f88028fa71f4c520441f8f2e107c71b4ec388aa124a760c44b0791350627e8d409d7f03041b44ebd89be11b275dc0f5024a048c0428a9a9d7301fc2a84c538a42314a390c7210e8533e633e8cf916753ade3f3861e9d6b0d241a3807b04ce1c5a759c6bf0e4607fa71bca311c6d3ac63de880c9d5f2b9c06087c093d716ec4f54e378f2e1f3c249866d0ce21ab471b859e9d5b0fb412c47f586d61fd20e8c03703a2047a755cb0117321a12754c6ab1b6e185c5754cdb8ae20dd466d85889d131a1439a8e889d4f0a8c06080cd0fc138662bb86170e3e3862496c6970d32020c4cb86010a02393a1b1c36106c624b429284929d4b38844604ea3803e008c24c4ea18e6a1a1201cc02500713a7e37e8c0482e314040b84e9d81821f5274dc98f1c42260a74cc2951b7a2b9c74bc0c1188d3a565158b849bbb06dc6ee4e93834a06d436447678ece1c9a748c54f07ee13943cd4ccd85fe3332747c5251a192e8e20c8ba29d1b28c43cb83611bb224b2745c01f00462e4c4274cbd901a1ef44018a310f2e149456e8dd91762152c345868d071e0fd465e4e8991422ffc4484e8794622ffa741c0cb1d052f061ba8a9113de2f045964e85835a153a08cc2090b9216a433d82c51bae04647354e83817e1f8240bcc5d102e2ffa740c0c7188d39fe07a8d69072e00f453287be9cfb0eb457f80329583112c5da40f181e22b026b6c2091ad939ee054811e9cf307740e5806a9cef14fc3594e75833a0cb2739c0ef024939c600588769cdf0bdc13583469cdb002c3d940078c42001c3f64e6b96222742045c65f01161982565cdbd17362b2a734c2f10c1a2f5201cc03900d5399e20786629ccb174452347dd8b5a1f742d34e638b92189c2d54925895a172c1c989250b513986316857f0b59397e280851517e9397633d820919f216a272dc50f1c9d396672b899f0b82255a72bc5c30b7a254a27fc46f1c6613fa72ac46b0cfd394e256856a9ca3002c3e04e4f80161f6a726c3f100160d9a725c00b0f7d39262258b709aa7189c6a945d585361752723c4470c4e171c32f4e458dde0eb2632c91d0c023192721c02700561282696cd2d154d39062ef83f09c7f25ec286889e9c7b266c28688ac9c7713543594e398306044a71bc1f905e20b1a6a0c50f12851ed63da853494fb350424e406780ce29f25cec067173935b60338d6c9ab7019c6ad4d7780ce35da6f3c0671bcd0c0e0338302957b019c55e420b80ce082a588c0671621307e0338c1e8017019c005414180ce05025d0c0671741021e03380869737019c5cd4ae180ce2b82566c06715992e7e0338b9e9597019c5654a9b80ce2a6a13fc06704fd28360338a0c93e3019c4f84aa180ce2a8250dc067143501ae033806a9c6b019c5d4800b07e2311a6aac4691aa90fde2a783f70aa113fe4c188ab0a2213fc6344e338a2613f4287889c92e70a6c162473d8a4a1cf2033c97300ce1a5a718c26f1c5f0b94716c2cd05e60d1a715c1bf16b51c761b783c487d3183c38e43df859e2d7a033c0670c720fa41ef86069c5336fc669421b843604a2713c5bd1a3938961c584929c4717ac11e4e218a4a2c02522c68b0d1a0fe45224c3d82b230f270fc0c915cd387622a849492df)) (q (ReplayFast.packedGroup 6 0xcd435587370e1a2baa39bc5d10bae3cc4372c58b08e60df45038114826f1ab4748866b026d15260df834d1e3a138c27284eb0e0e18e439b86ad0d5614a412589d5160a045405a80ad08e622d434d88c50bd632442c540d5846e06fc342880f13ee0d344018a311e3a20145488a010de2139427587070c72053c073839b0986319c77e82e5046a099c06a85290a920cd4372870d86ca04da372c6ab0a4a14a428e8f1d1d52291c37785d10bae3cc41ba85c10ed50cd633581371a050356342880314623c744028a9109c6139427586390d5e1ab4335868b1aba1a6c30081370ee6035477d88fe826f0d7c2c5893481ab0a5c342880314621ab434586af1e3a203427284eb029e06fc3b98a4717ce3bec2dd81770e1a39b406a8137027e1b946d382e301a6096c19a825912e5319e0df8685101e27dc1a6880314623c74406876f0dae280427587070e6e1ab456e86ab0a3a14a42a4824b13aa2c1408a811308e6034c1d883ab0b820e2425189888e6f22d479346f19d4208dc7978aad155e06fc383863904673c940df834d18ce153c29285531886314c78e86851006203c40286d713de28bc63e8f1f07a60fd46258475016a19d433686710d56092c39b86c91e22281c11986fd0d82044c37881fb01d13cbe7978aad955a1eea797c237037e1c1c2a984290a9e149428e8ddf18863c7431c814f14021a14407880513ee27bc790834d18fa3cbc172826717ca1744798c98911fe25bc6ae8e6c9e5f3c9c62bcc5713a93c9e347868b0d1a0bbc3a6877a9d2331142a886ad08761a2c74887829e3f10ec3c187810f361b543458c868e0f1c1c6284d5585fe0bec0df82d10d0a203c4fb8d09101a1ef440289ef0dae153c2a98a2f16b2149421b8c050dfa03a4089810f0022281a60bc34d04e6305a644ca7b022a17f600986de87bb280462989dd0bfa08d42a886af0ba60f724b7c5011aa908de64480e711020b34437829515ce242c43584ed046e0bc478f82c2846f21b405488771216220c43581b905d625bc43f8b41041222142d98681101e20144fb871115220d2c0b4823713cd3226073888119123c9c17882f510e23cb66d3809b10ed3c9e79684ed1e4d3cb60548685100a27bc4018a31140a209443a887b08ee19d4336845711061ab4355887f1e4217f43068879110a35ec0fc8209056a21ba795c685100a2a44794cb7713cd3c9e485886a9e3f026443b4c8981ce32226c1cd83068d3c6e127859c8dbf11f42a9811500f2312c1d2843b006a1b7c3c24f198a2a14044a14ecf80ea044a753c23702c13a3634c80831d193a6602181609d1b2ea428b4e8986f611f2742c4eb085a154a60bcd09069a3c3c2948c169c87357434c86970a0238a63008e709ba31afc36d80349b671cdc3554d318cda1a2c62d4d0b8d1a14843564069999e01a267bcd61162101a60348d3081cf039c4a34ca385321f6a156c38b0b6a15c438f8dd10fa20ab2073cad501ce29ca232c46519ed21262e08b028e2b094468146cb8d961c52073c0e71d32212468588e91282218c4b8898f0a4a328c0dc88ab15e23322685c0cd0956118c2438a131c852ffe0668e291d9e2d5e2338cd29093039c74c8bff10920b3407380cd1c1e2ffc5ab8e991a16212451f8e8905f606e45004b57819a118c24284fd16ae36cc5d78e1c9c87390c1b34e1d9c523b3a6d9c1910a852fb61668a0096af03347148128909303347818da51db6233c0dc868f16ae237c5f6852510922084525803d149e1dfc27180d31c3a12125abc0cd08c612142718f03119e1a3c6d281b91db62d5c5254d0b819a0a8c33e8297019621025ffc0e708de3a6425584b710920bec5ff8d0b1b660b340dc82fb06921d445028a311d1a3bcc78e8ca29b67342c073846f05ce34f47534d0b9d32039c25584b71092342c16680cd1c1e3a22685ca3f01cd2ffe4a782cd1b6622840dc8bff06921d5451586890b8226225ffc8a11d4e0b9c14b88fa9093237c46b8f03119e2ffc424881c997b29c43f24c5d94e21f025caca710fb12d5e28e8f1a909328ac34085c111c516fe2df85f508622122073c0e71255270e5578c5c81cf039c53949378b662d5a073cf19059a3a6417d81050d0a200c4028a0513de342c15b80e701a613b44e1848d1d1a24da4e1ca7110562e546d940e785f61a144018a311e3a2814779880d0f7a20144f7880f13ee32f463e8c431e4a039c78b89c29a170a245728f1e997b24dc1af8bb093870bec7928c43056a039c0dc8d71069a270c2a949378d0a200c5188a0505f6149449b8d0a81cf0ad407382b6988714a47424737869a154c12587369387091c39b493785f61a144018a311e3a281477987970a4a328c65e89c31d1e1abc0e0838b04a2310c49b4f0b89d61abc78e8be70ee6277c7854f2583820d3403f85529cf739ec23b4bc18b821a045e088049e4717043404f218b822f0233bc6d30ced32f6342880314621e5c50282fb0a4a32f474786af15f2166415a4f1f851219d415180a9018211dc771c4ed10552e567718ae481cf3c7407384770cda3c2435586ff04a21baa073cf1d011e039c37d86ff0dea1bac05c8251002e2e5278ec41d08361aba78cce9911a2237478c8f031b4a3b6c46781b909da1a3c525851d0a4a237c78dcbaf0fc93c6674c88af1d32234446988311b4a06e427682eb1e06) (ReplayFast.packedGroup 6 0x14ac1c584570b761a044018797092e28c478e880d0ede201454886ab1b6e185c1c585bb12d624d43d9808d06e2039237fc26d06951bee2dd8681100a2a4455d43718df61bfc3cd86eb06e22bfa52dc5cd14b52aee4b589889437115c712416f80821a7c19c886d02de221455d88871436220a55dc2950412375c16282c11c6e1724735896f17f2383c199805f007e111c55d4a1b852a082416280d30c7228e443c85cb14360e241c9887f170a2e645c94a398b7a1f46340825b900a2a4449d416f910601040b788870d3e0ce42d9857112e621e42e68447147212b471b896f03f2081412d83c919760e241b7859f1c2a1f4251cc041052a05bc443897310f2111c2e685b30b1e1a7c19c83990d02200c40287cf152228e45c68abb9c6e0b046eb8b1100d609843334a398b9a15c40fc859d0c1a197c33385eb042a1c742c2416f90da16dc441826f02dd28661ba858c84b712b401d825b10ed25ce2d98375157525be5a0887684b701ac29d825a9027026406847799dd6383c04e836a8aef0e2c30885b9193e194c326859b07f210d42bb8a468e6f16d43bc422f85f608bc76d8f0310dd08be17a82f10e2a29c44788a711b860a5415180c907da0fac6d382dd028e0194117471590e23cb4707416f8bea2a4a020c69f08de0ce40b7804113311c3e0dd86e6840706fc05984ed04051b962ec877282df1a7c19c846f02dd186614b8c1c8bfb286457c425b88d603ec24f416f8082096c0b743dd85a2222212dc2d101ce22220b7c0e7008205bc17882fb11d21a1414a88030f2e08dc6318e9a846f0a54119cdcf058505be4658889037e1c1c4a089710d0a2804401880f100a203451889f70dae2a443de8efd069a314c1378267046a05bc4d083dd0dc905be1198f2113410106020823705a21a1440789f702de06c459f88fd11860bac1a482f11b4e383c04d87da82df010411b82d10d0a20144f7880314622814429893112c617f438088e105f605bc0dd81a904b61c3435586ad0f46094430c82b50cea316a386c66f0cda34c415a8c410e2a1aba12dc0b5015a041c15b82bb0cde0a343558251102505be47082fb11460b44342880f13ee0d341a4826f05ca265c47e8d5d19020a5c3ed813d19960b8c12d816e8e030a5464082a28de330fc5b545fd8082230a2bdc9fd008605a2217cae7115d0e8e062800c866b2254062835c859309cc21b8a39069903a615180d585321ec2037c5e9045d012600f801d00421c02020c23705a2035411b81bf01ce1c1c19a80e909d613b427182fd05fe0bd417881bf0d0a203c40686d70e621ef46228041067609b436a86e1009204542bd806f044b3b6c2fe889080930bc405480b500920e8c037c29705ba1a6c10f85eb047d0106342880f0e621b5c27684e305ea0bc40df8ab1085e0104054811500de089462f884080830bec17881bf074601b440787310dae0a5c11282dd0d3601040378df50226096411780d300ca07ac0ba82c9111d10be0df8ab10d0a20343de8c45101e1cc436b84eb09da138c17e82ff05ea0bc421781150af6089476d88410bfb0a5468a457b801e344a217c2ff05fa1b5437084e305e202a405a8049044a0e8e5738eda844b0a5c16e869b043e388a074c335046e03a406a420385d60d3c387816481d306fc38382ff05f61a144078805101a1b5c39889ef0f7a31f45178c4518a6153c2a98525040610bc136807900e6045408980e90df61e6c69a8225142a08f2101c1bf0d0a20343de854f0d4e14942a98c45100a27bc5178c7d101e1b5c40187cf10160bf417f82fb180a1b9c37e872501d22cdc08980b51a6a281c1d28be507460e9c23a82250af6080a2a4c29705b9080e2cd867504061bb219acda3046e06fc38380d505fe0bec0df8685101e201440686d713de1ef45178c450a9e154c29283350166043c08a80e900f23a7a19ac1bf0d0a20343de854f0a4a154c40289ef145e203c36b82ff05ea0bec19a807900fe044c55880e905de1d1c37d4335837e1a1440687bd188a0bf417f82f50dd61d2c1778ab11aaa275209bc6d713de1ef408a85fd08f9035606a8237037e0b4450086850e0e200c407880d146227dc3de834d066a152409b82eb04de22a22a4cc531e3a13b42758895182e22a209bc1bf05a21a1440687bd18a6200c5188f1d100a27bc40789f718fa154c09b842d182d0cd611b81bf05a21a1440687bd18a6203c4fb834d100628c478e880515221b5c3838a0101aa0cd4175823504ce09b444a854909c6229479586e58de21a2c2b986ad0b0e14a42e086e48de313ac5758f0a8a9318e41688685100628c440687bd101e27dc40282331e42229219ac639046e06fc168870701aa04dc276888c826f06fc1688685101a1ef4629880314623c7440289ef101e1b5c4fb8c7d026e310c2a98f25016629ec6258115074a3c7a06ac23701aa06fc16887071b4606fc1688685101e27dc1a6880d0f7a20144f78803146228040a78c7d0a9e154c28e8525026e09bc1728267131a08cc4818be51e4225bc2e889670d2d04de1688685101a1ef40df8553188620144f78c7d101e27dc629880314623c745008db318fa19b47778f2681ab08dc16886f109d608dc0df87070c72053c50086851006203c402880d146227dc36b8a910f7a3c741a680d50a923bf4172823504ce04dc28e85290a4a)))) (q (q (q (ReplayFast.packedGroup 6 0xbf420182f510e2387c44842fd85f60bd417e83f990de3c0c46742fd829e0bfc17e82f505e214ac02085470d3e0ce4201887111ea23bc41a829506e22d34458884111f6240413786850b6e1d64401880b036a1f3c3be83f888070bd4178852b08061c521fcc6d50f0218442bb864d0ca60fe421c401588ae2a0c6208161002a012a201c29b169a299c53887b30f7e0e462fa89dc82c71bac3d7839118761aa42698cbf09e2312c0b184030ca9059e37587af072230ec35484d3197e13c40b3847c89a7116427484d287fb09cc0da834e82cf0ff40b343918cda24920f8c6ad186e3552085c52b02aa1a1440289ef101e1b5c4fb880314621e5c50289ab12e225044318dcf1b660e444748a450e1a02d408580df07be27043378cb30a5e1aac30a86e6821714ac431894112e21a144018a05101e27dc6e78a310dae20144f78a450e1a02d46458db30082151c08580db020e0d34684826f0dce2da4375874719661ebc17782b505a61a3c0f88cc906621164298410b8a56218c4a089710d0a203c4fb8db31396200c51886d7100a27bc522870d016a281415d82b703f20a34659810b0e4609ac1004c8b869239bc387810717af32cc15b4a458a5636cc0208547036202cc7028d0901be036c37587af18761ab478684f116d51c362958685101e27dc6d986d70082151c38681a919151c36342880513de200c5188a050e1a35524e5c685100a27bc40187cf140a18442db8c1d139619bc33681fd03f60adc5b480db016a24966208d02872326ac0aa8dcf0a561a1440786d7020a0a546db89a704120b140698e051156331c085848d1266290a085c52b0d0a203c4fb834d0352269c6d9880b0efa20343b7880513de200c51889711282218c020898f124a1ab43578f0d1a1e19b43068c41072235ec08589591cae10ac1d74925931e269c4b889410a8e147449289590b862f5c355864d148a194a5ebc5c310c6185437787a31342042c5eb4db7935614ac342880b0efa36da702c1b10166043a6e7c52b0d0a202c3be82f105ea0bec48288e9052e2d344d38db78c2216dc6db88ca82ab26ac444852b0082373c66288ab1342232c2de85f511b6256425c81549b9f373c2958e050d09385606087d89c0b203c4fb8cc7068d373e444852b05e20bd417d890511d20a6c5a68685134e202c2db877d05362d344d3861114ce36de35089a09b6706ec139834c9ae716f44414155807a0552378c68b0d1a1bc26aac6ab0d5a18543d146f18cda1bc26a3c7c10c0213e40054d338bc21602698c585193215d44e4879b0e460802387c1a90e1d345608583b099ef382445282eb118933ae704888f193f0bac4574c6f85e23b6c14b8da705ba1a6434b808309b2178c5fa4c5b8d2e1a64041860109f239b260dc6970d32020c30084f91ce1300627c889c82fb05f438b4abf835231ba549cc1b1155207e16a87ff83da080231fcef3106116c61af83650b0914ae168814a89bf081410781d4865f2afc1c341d58cce19a43008636827317d42d88a92803301140178019180103de07b8139014d05be2848694829708bc0b7881f182e0b340a5419f834228341a582071a8d052e2958ceb0b920ce44d8804108de238c0a58cbb097200f42238d950fca103c0608cf70cd105560ea80c90251052e2958ceb0b92234c46c8831067226c4020869f0b820dd43408803100a1d0451889ef15223c0c6d2832f119e053c34782e70d561ab40aa860d0a3a30fc2f58661193e2c442578baf039a03cc0cf849f09be052a295cc5b197618e423788d311b220c402088e3136a3c0c6d288cf0d1e0b9c3ff8c9f170a14ac401880f0bda17cc51889f70d561ab4615863f178606d41a547ff807a172c25c8393080d14ae3478457170a200c4028741146227bc54886ab0d5a0554307852b06f60df43ff8293025e0b5a62dc8d311b220c42c78f031b4a233c47185c30d02200c518868f0d5630ac173880d0ede201454889ef101e27dc3a08375187e055431f863d06960ea461881b50ddd05562c28d750ce619c40aa82d688f735cc23d481f82de08bc62d881f19870b34472481f903e33ac020869f08de330c12b8cba99d70b344734257807a17342238d95081e0e1c1f2825699870b344b988e2903f0b34308863911c626d478188cf17de207c3be86a1115d32ee16688d6993f0b3446f4c67859a23a262fca710f65316e0b78c17859a21ba350c26f19d505be0b7869f06720a543508c5b18be0ce434f804106e2216c4b4893912aa0e644c584b9007a296c4ce89b7134a1a04402880b13de2a443be8e1f114e231c6cd8c170bea330c32a4b4f969e203a62dc29500821a7c19c837118b6317e1048e37058a03b46234c5b90b625a449c899d13160dd42e08e1f0d02229c4028c3f93de2a4460bc457150611d405b80af09e213a470246a182de1a8460b4c1d97c21cd45e44c178082163c34f833906e20e6449184b9007a3b3452d89b90d02201454887b317f31ec46e2800c97cf17ac4f34b99807a3b343ec4371852a12bc75d8ebf06e12aee278837b08e91bfe17581b50dfd1bee2c78399134225642d984b9007a1a0452d88031a6626aa350c58f02de08bc020869f06720e6c1cb80e506e30a542578ebb167638dc060836a81cb16ec34088030f9e1e5c1528e8b0df6107c1c580e50cd61a842cd40e58a5e) (ReplayFast.packedGroup 6 0x5678188cf0d1e22bc175800f11ce234c41888d90a8e1a7c3418803101e201451889f715221bfc1a383490496069437580590dce1ebc3f681170c3a005458182930522309208bc58f12d6095c46b40e584ee100c19c869f148a052c13b817d001e267c1178685101e27dc38a8371068e099408b899d04ae03944a94117852a2b9c6bf811713a105f613b8161029608bc52286851836100c406876f101e27dc4018a31100a052c38a8347069209940d0817d12462b3c25c844709f235320bec5c11e3a2a444f7814b001e151c34f833902b605f46288371185131460d281b506ea17044b582671d261bbc36e83a91cfa17a405b8c4a987f1a5c041869902bb1804600415b86ea2cbc0ad8bb082b320144f7880f13ee0d1c1a6815902ba11f2614c3751e3a22d461f88c0983709dc0078ae70e330304006427782c229140078c1b110d071613b871903892cae004887696530d942c44a458d3e0ce4073804110f9289614a8b28944733c440149bb856a0adc0fe81fb16d123be2e6865e8f7302cc3dc45fd81be14942fe43838706393244bc6791b2d1cf6347812d0a522be46bc45fd8e7a2d7c2fe8cf2909f24cc3f0483d8bc60b8a390c94d001e255a371c7971d851b8614a8b528c7f0a2c5af45e98daa1e0421e44d381be28143cb84d2804707e45ef401d804600741d745d7946228143478cd115ed134e69c8b5e885f284c415442381be28142698ee505750cee3018dee85fb00f466942258cfa0a8a0f8c0c9018220aa0bec371109d05865ca88888217008c010859e802b1aac356861d07b617642eb853115f6115c390400f82fa0b443428803140a003c00a8163021602a4573863f02fa0b443428803001e00540b1810b0152203c4fb8ae705fa02d46d98a31140a0584135826f044a07c217ec8ef0d1e3152112c685100628c478e8a05100a02d454888b1118a1a3c57b85bd08e232745b441f184de10ba0b0c0a902c62b9c1a68347020e05841728af7115d058678e88ef02c2233a0b1c2f504490056007817d05a21a1440789f703622cfc458883d1655003e00a800f1dea042a0b0c2b7196619bc614870e821705f41688685100a27bc40786d7180e30e40be82d10d0a203c4fb8db3100628c478e880513de1b5c02085470de207c2007c015001e0a5c17882fb169a37ec4474015801e0a5c0be82d10d0a20144f7880f0dae27dc4018a31036202cc7028c511872034c00a8f1d069a29141378d7f115d00560be82d10d0a203c36b8e0501a606c44fb82f105f6369c0958b8f11b200540b08c9f069d005617d817d05a21a1440786d71c0a034c1788b8f11b2369c09582ff100a27bc05981b118a227dc6848711021609cc19d826f0dce1b8c00a410b993e108a007c10b052e05f4168868510161df440289ef100628c40208547020a11bc00781631e3a0bf219ac13d0f7d0bf615180a9194a0cd43788c1c82c70a5c17882fb1b4e058c0b3888f144a22bc286826f14461a6a0b3c2c31b8603ec6234163852e0b746d382fd1dd6012e2f48580801f05f41688685100a27bc40786d713ee200c51881b10166314461c800f05f63c74522400f82fa0b44342880513de02cc40781b113ee2a440858339001e0d34137804b1b36138c5b58c1c801f003c246817d05a21a1440786d71c0a034c40289ef016630e40d8811518a227dc684829710161df43888803146201042a38a2b0c720bc417f8da702560b0c46c89bb11ca18440b0865300f2058a0b0c2ff02fa0b44342880513de02cc61c880f0dae06c462889f71a121c444018a310082151c51582730676059a007c17d05a21a1440780b30362201454889ef13ee042c19c800f069a09bc648804b918e3ca46cc400f82fa0b44342880f0dae381406981b10166045462889f71a12042c14b871105e20bfc6d382dd02563324139833b04de05840b2800f09c613c434d804b1bea1b8444b88d90da9332608582f102fa0b44342880f0dae381406980b30362202c3be880513de27dc1a782eb14461a6c648c4e3175a2302511c29705ba18e42f58df5112e26ec51188e4912f096416344d3940a28c444b8b5e85fb029475e410b8c72042a01cc039078505f62958aaf1922134c0be82fd0a56332466d8d0f01ab03545724d0f8a560bf4648886d19b709bc1a382e510e229c44784cc9911e2244718888c992333245788c90999332442698ad0998f05e4618866f056d207e40186848be70a2c347881f12bd05fe5188a05030205fc57c82b688f70dec2f9847a82fb05f426984039c3e2b420bec0410a8e0bf42958c91080605f46b9868282fb21c4347887b104a200c4078a3113ee30ac356817d05ca21b20bec349068e01ec0be44039ae6324443882e705fa100a648c4d30aee21aa26fc21309bd00660588018859307041644c8b8d16386263fc5b519b5236e2e088da878f172c1e34c379e3a3c3a26fc20909bd00661bc8018985b1074788436586ca32425d1ca3f1e01205e17a8816878f12c41e340f7853a03da561c02317452a0e01d8ec09397077461649258a0a396a208c41107091c3614a8c7e8aef242c70744d389a60bac53c44d389a60bf46b9852b0aee14ac34244d385fa134c386871585d6299a386c2fd09a614ac3418577901e27dc1a3826f14cd134e56184038a561a0c40789f71b050bf617a82fb07f2)) (q (ReplayFast.packedGroup 6 0x3814390420384060bcc178833904661bfc46f8715131a24fc45081b11b422ac249fc715131a38244c381bf1b3e2ac238ac295179e1adc35a851d0c4a1c54450893f130e2ab4519493f9afa39440b7c60302dd1bfe11986ff04051e8e22c84768e7f18e44da8b5b115d1bfe17882f306e21bfa396cadf01062f4428b47159aba1a6435a8bd10c4a1c1e0058c468dff2b7c47081bf0d6e368c28e8aad0a9d1bee6d1854e8a1722ac28589988467080c1798232846f0bc411b423385e2263c11b88e8840708cc178820311f62b7c47e81bf1ab22d6c458422b80b21cb437587af0d921b7408a8c1309e614d41158d1b000200d204fc09f171d080e119820305e21bea279c6eb0f5e304c08a8c390a6a154468d8a07002611e433686711899080e2798999052e0bc416f812b0c3222ac465826f040513ce1788adf074f0a5c4c780830d2e1a6416e85e309e508ce17883a704662634481829702cd08ce17886ff046614fe48286b70d6a14fc312808311ed08ce14d82f10e2a0bc414d8232874f0bc41d389ab12061bee14b82dd0d6a020c34c85e71c690e9e17886ff0df6241447a8835074e1ad405986251122352434c46fb85e21bfc37d870704ee0e9c05982f1052e1c8438ac6b50d32020c38a472191561c6666587d88e0f214c0df87068dff263c47d82970d32020c34b8ba90c0239421d3c2f10df60e9c47e8905037e1adc35a86850a3a14fc312880d11ee1ef43018ac4874f0bc423786ff074e2a3c61c46ff91d21adc35a8699010614fc3128e5f0a2d0e9e17c82f705e21bfc38c83a70d0a13ac1bd8a6a874f06fc0078ae30d0a203c402880d0dae27bc54887bd022a304c03b86eb0daa291c4ea87af0f0217c429a855108760e9c701471985e20a5c38789a10d6a1a6438ac6251c691c3e04189a08dff266435b86b5010614fc3128e4e8df72b7c4c7898d01061a5c6a3869889e713e4728440382f6386a0c1c183030e3aaa1ecc2d10d090dc614a816684ef258c0e2c1bf155a31120dac4dd1491058e14b8bcf05be0b7470782c101363ab203dc8ad114622a44538d531141003e0da82d10d0a203c4fb81c5069206a40d8834700f6058c4018a31001e25c440289ef0e8201042a38863120a250434786ab0d5a092c1b88abf0e1e02b405a86c10e160a4449f82d6838b058c00782f51209058e00781b505a21a1440789f702c60d240d8886303520d1c03d8803146220144f780410a8e232c1338ef506e1058e17d800f052e058c4748a9315cd058e00781b505a21a1440786d713ee06c4702834901a60bc417d82c311d1003e0e282d10d0a203c36b8803140a09dc0b1800f1de6301c41883cf81522b9a007c1b505a21a1440789f7038a09dc0b18347001e01044018a31069201ec0d485470806099c78e880513de1d04502870f0f120dc408386fb079e0f642798c7c8df702d40548d3517ae3444378c29104462bea1b8cf1d18720dc2201cf1d116220b43478c5684ef07140da82d10d0a203c36b89f7036238141a480d305e228b476d41c5836a0b44342880513de203c4fb8803146201042a3800f038a0574454893d10be25b4464850d0d3609dc1a3834904ce01ec0d48ef506e31bc43d186ac84ef0a5c17882fb05ba37d44738259058107160da82d10d0a203c36b89f7036238141a480d305e20bec5c78c6e82bb1a5c34c80831c1205720dac041001e06d417581c511921a6434b84f91de1071666281b5836a21040208e09034a06d6020800f036a071412bcc3f115108be300889c838b06d47048040836b2a4c70741a595d2232a0cfc01502fb24ac43e41598b7a09bc4ff8682822f03b43f04015802a29144d0800f18b6267a00ac277022e0054533815585ca052e538882b15e223c200ac117002a08bc0a58a450a8e0554342814b001e200c4078a05146227dc7798f1d068e0d2403d81a5198e19bc5c3871682ab045c00a822f029629142a38685100628145188ef31e3a200c4078a05146227dc1a48cc71d69045e13b8715002a08bc0a5800f022e1a14401880f140a28c44fb817c822f055408b8015045e09dc0a58a450a8e0564491869f04ae2abc2e68447097200f41e4802b068e067c13281c482b3052c00785c106ea1a0c0ac8803101e20144068a05146227dc4f78a910ede3bcc78e81b4838b2b3c27c8b7082ab003c464822f04ee052c5228547038a1c8401e84b9001e1a1440789f7069206840aa41c5801e25b442f814b0b820dd43418159101e201440689f713de2a443b781b58692056c62841558e3204a208bc015045e09dc0a58a4502aa045c0da88cb11560b945788904836b052c2a38685101e27dc0a5834910c625c44018a051462331c75a88ca834b01ec3558c310496071208bc1170b5e16cc2e088cb155e0bac1a38265134e256425c8447007a296c10e8d950b46399a08bc117119505f678e8ef3068e0d240da81a50e7e275208bc683100a25044018a311e3a28147798a91101e27dc00782eb0dfe0d1c1a48267034a1bac02c86e70f5e1fb40be81170d5505f63358d0306f617e42c24117928228c42a386ad0a3a045c30e83db0ae62c0c298837d08ae32cc198411792d6256437d84b901cb2ebc3ec4015845e039413b814b148a369478188cf0d1e005475086aa802b003c473860d002a16bc2e088d7088e00f432f840f1b29) (ReplayFast.packedGroup 6 0x11dc06d845918ed08ce30c82eb04ad05c60d2807b030608cc0d481bb037e0d0c704892d11c21a144018a050342230c0b88107056e264c2de85f513b505c6461814f05de32040b842ef925a1a144028a9113de200c50282970e96138c28a84771c9e115433a82b505de33ec0fe89948e97214c4988b77132610e62de843885df214c4b18931052e138c28a84771c9e115422c85d119f6291c4ca85f71b5908ce11981a51c12053c169818305de1d26557834c85df01ec0c1826f04d609cc461882d116a22ec17788af0e921d2c34286eb1006203c06d8a050dae0adc59b828f051a324a119c1a5030613cc342880f13ee0d3477a823289e737c44734233834a382413b8685101e201436b89ef022a043c06d869909c6140434b847d128a1864009837504ce08ca1b8cc9d070108a6342880d0f7a3a141458803140a0ad41238c6d00b21c9c36486e707be20144f7880f0dae304c2798a47045217641b848fd837e060c1a6800f1e4a2c1475c84eb09ca045429a80b50f5a1eac360870b0f3607b409a869105b5204e34389ed07bd0dc63b28803140a0adc06b82b507be20144f7880f0dae1f3c69a86c1040204541b885b700260e3453b859a88731a14405877d0caa201454889ef1006281429f8d7518962d441be8439056a32cc3c146c388aa2d9230ccad90c0223220d2c07b034a01ec30c86c280f70b4403d42e78b821a1c40289ef152223f203dc00f00f626bc1738813133606c470488ac945328a43434a3b94760d2203dc2d100f5296e2258b0e94930b1410983c4948b1794359407b80f606c44094a2d8bbe181a505c087010a08724c3c58118e505166f0814491eb173458b473f95be14e43598261192a354c0b7873f120e0cb447a8199072e129433e84690e0d1cfe0b78539192a2b7c24683270e7e35da1b8cb271006203c50286d706e1204e0c18a0086e3204c08a407b85a201ea101c4eb1d1101ee03d820303062fdc500420380f60dc40c186990d2e14044c382030b7a1a2440789f7068e0d2413781bf1185080e04186970306080c4dace4f0c02265a4c3c501128a264c0df8ed7118925164b38601133d241e0c7832c80f70dc470481830d0a203c4fb807b11520d1c137888c80f70dc47048685100a2a44237807b1132251422385cd114a2c5c19789071c8e19a41cc82170789241e2f5860313ce227445385370c4e1aca03dc00f1c121a144028a9100f6115c342880513de22941ba88db158e11d203dc6390a8e228403d8539192a229452e85eb120e1a524a2c53914163254483c509180123f62e083751c062b1c23e46ed96da16742ec86ec91eb111c29c8e52902700c401789ba8f730c8c16043a39a6a309a1b8cd8111550b9e0c18202846f0e8c5734203837e28020c1c183001e080c5bd82368477204c57342378406003c456823b05ce12344d7846f05e2382434c8083046e1404483897705e6178447582950cfe24cc236423b801e080c4d788690d361454280897712660fb20c1c1830166003c10189af05ce0b4434c84e3151e2eb20c1c203001e26bc456818304762b9c0628b6283070b9c1688203001e22b4342880d0f7a060c4d7894512ea219c1b8869b037e138c28a850115622ec42a7855312ee092428f807f07ea399211dc8ad05a217ac17888eb05e61a14483880f052e37dc39882dd1bea087c4bb8603119a26b4137823a86e338f434d42e78406003c17882e706e226422f3c4470ac914fe2e0868713ae380a173c00f040623ac1798907135e0bc423782e7046f0a5c6d38e8d027e020c11b869685cf003c10188eb05e6241c4d782f1052e1a64041869709f208de6fa8976846701dc503420385a208dc119820305e214fc14b82950bce0b9c44888370f72204605984ed1685179e29f8295046608dc70485e68f731a1440289ef0f72228c17588c28f731a6434b808309c613e45d680b3178e22721e7c3cf17591bfe47e82e5118514fe178893f04650e9e3968698846f003c1198203067a0bc411b83a70dfe0a5c14a82e70a7d1bfe1d382030dfe228417588c08dff0bc40b386fe8e3311545f946ff874e080c37f82e785ce0bcc44746ff874e003c1788203046608dc19e87190a7f23ec47e889111ea20d4467883701660bdc17c86890a7e2014406880b120627bc3de877d182628cc3dc86fe8e33080c11982f1046e0e9c2378e8c874f080c1d382e505e61c3417888c102ce22ba1d3c2f104060e9c47d88370a7e240c69e87188f7310dc5858ac70aa51c663428805152223c445888ff08d617d4607867e874f08cc17882970f7108de56f8e09074e228417388fa846708cc11b46ff902214d211bc2030d861bfc11b898e8dff0bc447482f30e322412361ccc51155080e10186c30dfd1c562de880b0efa1a82361c6c30e2924fe35a869917a21c8604187210d2d1ee635a869901061a5c28087218bbe1c1a38ac7210bcf115c17886b70d6a14742f3863381be3aaa2f3c8e10e2a1ee4447425d8bce0974319473f89f21a62390ce0905e21adc35a8d7d0a3a1c844c3888f127e06c439f498785e6037c5ec88910f3a1b5c702493f91ce18940b78bf48e430a5c6d382dd09ba020c2f3870787e21c1a38ac6990d2e177c72f46ff840608ce11986c385e21bfc3618eaa8dff0a541788c62846723a4179890501be0bc4342880f0dae))) (q (q (ReplayFast.packedGroup 6 0x10447288a7059e25fc4c3870282d70a5c707831302d620f46f94169934e0e8c4ca8169052e383c18986990d2e020c0b584f9107a392a0b4c995074a229c4d3804111ca2c3c16783a305e221744808169034227c4121831d0d3226a417489691272216c27185050a1213e44bf8e4b01661a5c30089b70d06200c40787410e221bc42bd4169932a0e9445389a7161e0e8c42e835b04ca09540b4831f173905a648082e9132a010447282cf05e224e442d833702ee1a6427185050a1213e44bf8e4b01661a5c2f58601134a26dc341880f08721c4402181af02d10e9670489a6870313b416780b30d0a200c4078805101a28c436b89ef0f7a04540878a7b18262dac2a78709074a01e406d801307ea0e043ae875b0daa1af429a830b190d0e8e42e835506a6356c453873d12fe2e740e78995160a22141418265008223941678703134e1a6439683a313511c0e2a3898b18121c0c41647bf834e153a1d1c9a5008223941678685100620144058a3113de2a443be87bf086e269402088e512d224e442d899d1372231c2fa85870c9a19ac33885750c2a36341d18c2309ca28ba3dfc9a5133a26e440c88c68e1313b438441d5859e1a12020c73d160a22140208ae710ba34b44d481d512fe32943df8099153e283450bc35b06aa0c645ce4a0d931621740d089f1132a302427689fd8f2229aa0eacae700820754506890083ab3294054873d12fe010442e87bf02ce2d04178831906362e8418b8b9d0426231c1ad806d0342078c044899509da07546e989b883ab0ba44d4868f12d224e442d86811006203c4d3874114621c440ea86f10d5627f430a89a4941b0c3c0b387be813f0cbc1e1404192361cf44bf800f110a027c0208995052a21746dd8acb141a00dc3df86e181822eaa04fc7bf1236027c007897f018e0b444d486e1114e383c3428901101e27dc59f46e19236027c00786e112fd027e4d48041132a246c442809f033d08de0078014813f12d476a40419236027c34f854701ce2214168804112fe08dc06387be846f0a542a3804112fe2d4c45388c71c1e240417a88a2813f246c2a3829510ba26a44d3809f1c3e08dc565805d006e1efc06080ed1d9a3a5c55b811f065e084c0448a1708d612c40538397029213742524a1787320f1425d42378a8e0a5442e8acb1cfe36fc02e867f046e29142c0409f910a003c4bf86e1114e231c04f89a513722a8a04fc9a9110a027c007897f0dc221040df82d1052a2ab43018601142e392a556c9a910ba1a5465b84e30a1e36fc7258c95155a14741788a3a961f2c14442473d94261efa184c3090e792c1653887be95e30bac4634ae981da0a740e88aca95bf0b343424ad9819e03244bf800f11092b3e231885d1b2d28a616785bb071628a2563c0170701299601e80f514ca35a21f4c68f044e0fa20a6c4dd02992b162e48e5d1699088623580ef094107761ad835303ba2a82096c68f05ae2bec096812f04412afe0638cd2955b36e435a4a8f8d06275c2c2448387e2002c1b3836b09050e1624488090709175e18285d68fc71a3c3f14a7f9c1e23b2426c0b5109929de44986011e3129ae3dd8a209453037c3cb84d319fa39a424c49ed8e06335a12ec2dd04ba1ad24cdc44b0ccd24b62318d9691fb149424c48bb86120b5c0c086ac813f0c8c04f48a3955e3c5a416c0b319ad0c1e2de8682849b0c1c16a824d0d551ff61f183ef0c0d1f261f1874b87de18223a4c0c70fa91c063e48b2e8dff125424980e3158513ce35486af0492340a092c5c91509040e081812488f7009c762441d819e0d0e3fe82a285df119c3ec42c98f7e09de2d987b284d7135424442579c261a12123cf13123108de2a083ef1bc508d61c585bb0b3d08ce0bd8e38845310ac21a8c36837728a45ae41a9846a279a0d2c41d1bfe187a0c1c28b05e60f7a0b8ca130f61059e14e8bd282bb082473141378b5e161a03dc00f1305012614b893316a61f82007c04900f6003c5be800f0ff60126168807b026e2104024814f034a38240ae81bf0e01057603d8137030605740b38ca682bb069403d8049026e057411b4049826e069403d8e09009206fc37f4049834a382409b8049030601ec0b3800f115e230c41688b5117622c4342828b1006203c4028a0513ee31b415a834d1b66091c11486e71a6a231454885bd184611c43498c9c82cf0b94137883714fd01260d2807b1c12053c09b818309e624b4024868504ee200c407880d140a1d044fb86d70f7a0d340ae8903127a0b941458c6d07be0adc15a80d7048e23f44ea415d8d321a5c28086010c320b946a44137826e0c8c082809f85360b7c0b3809e826f069403d818302e204dc0d881a9037606fc1a18bf7111e22943428803140a20a444a815d0d2e22a42f585bd0872041c115c9db056d04de0b882d3046604dc0c18257001e20b4461888d117622bc2768aaf01661a14164834d1006203c402880d04d61b5c4f787bd1c0a335c06d822a84af09bc3a44137846605c40d2807b030604dc12b8748826f230c44684ed01661a144078805026e203212bc26505d608d434288a911462014406869915221ef427188a50aa6279c7908427114e2ed444c4233834a05c403d818319ee1a6434b808319d6138c27c82330b7a2a04713826f04d609cc40788050dae27bc548888d117a02cc70285d108f6) (ReplayFast.packedGroup 6 0x11bc493846300b600ac0138009082a10940a684a4844b00243ed8b2b05e206fc41d81a106a901de39f8b2b059e1a1440786d7024200243ed848d097a11bc03b80a919ae114a03bc0090e7e1f6c59582cf0d0a203c36b8121091a12f406f8077077a044a03bc0090fb61cfc59582cf0d0a200c3cb80df0242123426084bd00ee125428f8527138e2814518822516c611bc1cd880d0f7a09ac5af82bb0ce60a3414782c9091e08cc3058321037a01e43df8552891f0e3c3b3820085930e6c39f802b005209440fe885d071e172c3b187650b561d7c313886107361cfc167868510161df44028a91005600a441f88470b9616a442c856f0b7a308430585850c960fd41bf426b80121f6c39f8b2b059e1a14401879701be048424684c1097a01dc24a851d140a28c41128d5f16c508ce2c78009059101de39f80090fb60b3c3428803140a1e5c518880f0dae08945b1839b01be1234405877d101a1ef422a867507be0ae417882330a4e123c2ca81bd021e044c008807700f2154c135801503f60b24271867108aa20145488803108e006c67e848906de2164581858507fe323a135c12104d61834313885910c216f43294595849e1cfc1678685101e1b5c423801b0daa1b641de810f0226004401a43bd801206cc4158a3f10c908ce39f82cf0d0a200c502867507be037c15c824f08ba117c338845500121f6c3cb8a31100a203c36b822516c60e6c246880d0f7a2a4424c83bd0b2a07ec28882330642182c08880170805182e39f82cf0d0a201454880130807162442c4233907e006c201823300223742288c1bd1d9d0ef6178839b0e7e0b3c34288051522048441f884710ba0e3c3b2826b0c4e218442c85bd1842161a135c0610d76182c2a083bd04d5089639f80df0a4a23f424a86750cda0ae465785990c1a21742e5860a824308943df873f02422cac1678685100a27bc40786d700121f6c288885101521cfc152802b004e002451a8d171c0e1f82288c0a90e7e002466b8bad08a7249c415422588a621440158027044a1282229c05b00c601842298a5702422cac39f80df0f7e0b3c342880d0f7a200c5188797140a00243ed883f003620244348525143a17f447e830d061628842a58495172234f417881b308aa19d4336845d05be20ac24282b9195e1364288859907e21744616480980b6018c030845314ae0484595873f059e1a144028a9110ca00ac01484650d2e1a6428783f110b21804730882f10c2371400a445382422cac39f87bf059e1a1440786d700121f6c02d802b004a20b45d8882b06de1cf443286970a2a14041f8860108a621641e183751089051e0a38da68f7f138c39ec69910c911ee16780db03562c8a090c0090e7a1f843ed802b005200940138121024e11ec0d081d3015220ac27687bf0d0216bc10e8283080e39623dfc02b004e201440689ef0f7a2eb45de854e8243002439e87e10fb61cfc152802b004a009c3ea89b10d0a201440689ef0f7a1efc09080a9019220ac51984ed0a3a2eb425188508f7f018402d81e9019211ea3aec5c110b11d6e42c85bd10c11cfe419870d1b791cf6066847a8e77002411b87e08e5b170c34045e783ba0d541408aa089e70c6c35b43a58862359c78a852509de15446ee81a7197e13cc329433589da1efa143ccbf09e619320bbc51d0e0505be1aa835b050e2a820b4c44b00be17343338d8714b501361418bdd1b1e39e2020c4630956121200ac04102d2246c00a82971986269c0b789950d0a203c4fb804d134a1a640418697118e180472585011752229c1788f16809b05a448d816f132a1cf44bf800f110a005414b804d037205da026c73d12fe05a448d800f110a01340208cc31dae299a0b7c16912361cf44bf800f110a00544d38297074a1a64041869709f2392c2f18a711e0901364d381691236179c026851302dd01362f389a702d2246c42e869b0e5a229c56c804d1b7e2022026c0150e5a229c0b4891b15b20cd4026472d82d22bc448d45e782d2246c4bf800f110a005414b88c705d605de57288a682df2bc44534015934e28540b4891b0082239448089a7059a05dc4ca873b12fe003c442899d002a26a439689a50e7e05bc4c584570eb61a543008e4b0a6e179c46d89548bcf12e42f3475b89c613e4725875b0d0e16bc2e08b17088e25523adc80513de11d41ba8955088e23d2396c169123601044728e27101e27dc396473b82d2246c02088e5134e1414179828b0e760334442875b100628141ef898b094e2b3a3adc04111ca05a456f891a8e7705a448d804111ca269c16682f3051628f44c5873b110a2d7c502881e8e77141425a8a0f1c3905de0b4891b0082239448082cd05e6270c0b4891b0082239448089a7059a229c342880f13ee05dc28085151c96231c7188ddb13491cb671888c68e071a3c39d470180be01940f3457b852e382a0d1c0db0346043a21cc27104810e8e50289f482d305a44ce43138e0224ea0b4c8c702d205de34c89a682d3138c5878169134e010447282cf07460bc44b4885b0d2e020c2f5816b12020a2c0bb83ef0bbe18044d289b7060e200c402880d140a27bc54887bd056e035c18988a70a2625fc2c6858706f60df4338836508ee041c2a78c530a3a1acc4d443138a8e053c39e851682ef269c0418b0f02d22174725850109fa05dc14c83ea82ef)) (q (ReplayFast.packedGroup 6 0x188e3868c468907151c25a89250905182e2e6844b1a95176611982090241173e53e84a08b1f147435841698b1e05a2092c58f17d1012e2c7804a802b049400a425d8b1e09722e5cac50029091e2c782468b93163c5fe415d82ba00522e3cb150029108e21180148b5b163c69945ab9afe00522d4cb4d0029046608c80148b4f33ec00a45a59ada00522d1cac10029168673580148b2b2ee400a43c7878e00522c0c7dd002915fe5db801480cf019c00a457b95da005228fca1f002913c66bd80148937163c672448f97b6005223ccc590029114e5a48014882b354400a4403957a00521f8ccb90029082e1058014877b205400a43b9950a00521cccab30029081e1038014872f168c00a439387260052190c62900290b263188014851f18b400a426b8c460052104c209002908ce2e48014844b172c00a420d8b8e00520dac58f041905de2d6801482ab16ac00a414d8b4e0052090c5a90029041e2d2801481a3163c4db40bd8b1e26e203bc6270029018e2d0801480c3163c2c0405b8afe0052015c58f073100a62c78636804f163c2e740258b1e0e5a00dc9d10029004614b8a8c8013016c03180610012295c0088cd510c90026008802b004e11bc01488510012003c41384af094614e439d8868801320ec00d80110012041a00dc01100522144012801b1a7a11bc004814f01a20a8a012c025004e12bc529401b817a200c518802910a2004439f802b004e219409087030a3a006c25784a280371cfc05e8803146200440148865024221442a3800916560b3c03b84ad108a006c3d8412190a200245b185390829006e174880513de200c059871b0e7e2814636828b14621d0441f884700360c1457b87e30e062bec37880d7187617643d687ab0d821e6c278884c80ef1cfc152802b004e34fc251817710d100a6237800900ee1f5411b88650e7e0a9403b89b10d0a20145488009002200ac0148b630d2e1a6404185eb09f20fc4730860110b200546c5886080ef00440048077020f20ac7048864817b041c3404077817a209c03b8858817b115c39f82cf0d0a02cc40289ef017901de0088025004e078408f8a5501522114597806f8ea63c8a008c02b004a009c00487db0242004403787e100ee13b40aa836f036a041c3408805101a20bc4f787bd044a214425d8bad015202bc00b8859023e06842a989bd029a109c43085cd0789089600487e1096221141ba8858836b002403787e10fb601dc276814f00221cfc152806100b6009401387d5136207a43428805101a27bc3de8a330a3a39ec015802708aa115c252885082ab002403787e10fb601dc276873f054a00ac01381550faa26c43428bb1100a203442889ef0f7a11d43618a3282ab002403787e10fb601dc27681070d0220144f78a9108ea19c42014107805200942d7821d05061d6a03bc00910560044064873f054a01dc4d880090faa1a1440789f70022018c030805b020e0684417815505e6383c5c8415582aa0d22083c011004a009c08f4077801220ac00881d3004a009c064811e80df002400880cd024212ac42884b7108a1f6c39f82a31a7a1d743408803146221946d88b630d3213f434c86970a1e39046e0401180121f6c39f806300c2016c015802716560b3c3428805101a27bc3de807710a2041c144867505162e440088b6300de02f452b8463094a219428e8009036a1f540df86fa836b2a3451f81b4817b1efc23b406f80c2016c031873f020e0a2c5c8800900222d8c03b88511656048405e84a90fc2003c41d857b062a01bc24d8dae80df0a24031806f0cfd02f639f8107001201dc428828f051a19cc59582cf0d0a20343de8805152204843ed802b107e006c0138845098611bc23184a50a3a089436286f9017a06cc3df854e844b005c3ae84028023018402d80630e7e041c147828d0cea19bc03b885116560b3c342880d0f7a1dbc4028a9113de203c36b88031462048400487db044a3804356830d055e14441908233016a004400b8a57095221143ae826b1c8908ce031806100b604440178013108a11e42548a56844b018402d806300ee214401580270a3a089452b84630949089600487db0e7e041c14782891656048423784c3167a003c41d873f059e1a14402880b0efa2a444f78232820f219400487db16561cfc1678685100a08943f081210986041c03b880d0f7a200c51882c911e2368c007883b10a21cfc013854f0aa6147421384150a421a3c3f1860d07722bb400a861107790ee64f78a2f0052211c00d867908aa0ee423b84750e3e005405a83f516d91056428802b004e00245b189f9094a1acc33e8720877b21842e68a4c8593368c00487db165608943f0812109861cfc1678685100a27bc517800f1076202c3be8a911dea08ca112c107044a1cf2135caa910b1089600487db0e7e2cac167868500ee2144231880d0f7a00ac01384e316ca153a0a6c80d0f7a20145488847003617d44df83650b0d041e08381a1165600243ed81b3105604842618077029a2142083cb2b044a041c39f80d700121f6c0df883b00ee2144167868510161df44028a9113de048425487e1046700a40128009046608742e585cd10b22fe400a4233905e304c423801b04ca0a0c430823310b217d459985870caa0fd41be8364846716f442c422596561cfc16786851006281411282b6829b) (ReplayFast.packedGroup 6 0x23f6463890f08de08da1dec8fd118e243c1de895d001e21ec06087a491fb0a8c14c87a4877b25d4463890f120223f40668465077a246c4b043bd8726118c1de89169237231c4878901019a106c20c841715ce23641668685100620343cb87bd0926115424284e30a96141247ec87b11ca231c47e890e922f0e0c2434901896e12cc43d88fd85a20712463c3d707aa0f3402b805500a2231c47e8c74918f231c34c841b082e138c764854a91fb106c46384170d32138c2a587b7146216f44b68403050625d41a982f11e39231e46388f78d32020c27c88a6918f1a5c2f5860112da25944638c7b1d2a1fca47ac5390d6523962828698918f0f5c1ea83cd00ae015402888c691c30f5c1ea83cd00ae0154028880b0efa31ec463c5bd18e9230e035827f0642199a143cc7b050d1bb600286ec902b0ba440a438183660e022f9c3050be50936347824c91771a3c45d488580423aca0ddc5b5037521762e68884905f063c42e456b896220ba2a3c5051c7d12ee2a384ba8987151c26144bd8a8e12f20f3c54703cd07a62a381e883d7151c0f545198a8e146228bc5470a2d13062a384c0889f151c22745438a8e150a2a0c5470a81050e2b581428ad315a40a145678ace050a2b2c565028515b62b6814283bf077c0a141e383c6050a0e4c1c9028507360e68142839f073c0a144fb89f6050a27cc4f9028513de27b81428ac315840a141e183c2050a2adc55b0285129e2538142895f12bc0a144ad895a050a25cc4b90285158e2b181428abf157c0a1444d889a050a2aec55d028511262248142888f111c0a145598ab2050a2abc557028514ee29d81428a7b14f40a145378a6e050a29cc5390285110e22181428a07140c0a145098a12050a21fc43f0285141e283814283b307640a1450d8a1a050a2aac555028512d625a81428a0b14140a141db83b6050a259c4b30285229e00587a4912f0e4c09046d18b861b4463d488585062e0a440cd9d130121a6353854e90cb018463947ad8f5a006a430ca5b17ce168a42ec18d171d0a6e1c98d1684bb0a6c191825c84330a7410c485b8cd6276242cc60d02ed214e14181dc90a312ac5ff451f844a147a15fc295153e272c3618623057e047a423c2950b5521160ae85a1007a0e522e5c209171a188c2e5483f84a6187a206c40d08120f2a41ec2a30cfa0d9c243483b8d2e020c3034317862e072e0e5827e906720144f7880f13ee0d3461e8346905f0e4c110482780ee1aca0a1cad502851f6e1378b4f0d011c0625483988287050c48b8881001e20bc4bd4143933220bc4bd88331902053c56a8881104e265c141835b06a61c040c7806b0112264c3ed82990132050c35d84df0589050e035899705060d4c47082cf107608cc3348a4d0c0626d403b8143066d20ee0da8ed9171a2542413c993104e17d44614827904e238444082cf0b7a1a1c4028a9113de20bc4bd8833190202a46ba837d06f6214c49889630fb630542c3808d0ce215d460589e29067328c151482f94261f6a413cae7052a230c3ed8993013217d42d58b8513ae36b240cc233050618041358660902b1bc409648098d86049a3faca65004a35a23eec0770466022e35a86b30cc2022c0ce848304aa13fc19640ff81fe06640c683568f7f0b2c16f43178c520d4c18b86c28f5b172c01b86228ef31cd452c477181be2bda3b3c38b1726372c52e475d926600323adc7970f9e325a3a9c5eb13b91cfe509800c8013002450b45e78012179a0b7c00902dd0136004804c8e7b002449641dd8012077239dc00914151c8600488968df700243bc46f9801236fa08cc00902311b160048e968b4b00242d246c3801239e22d0c0090b411aee0048d2c8d63002474040678012019a337c0091739194e0048d5a8c6f00246f3430380120c0a201c0090805082e004820a8c630024588462d8012311a314c009183d0d9e004836686db00241b643eb80120faa313c00915490fb600483ec86d700241b543e180120f82311c0091741021e004808689ff00245cd448380122b821ecc00915990e8e004877084ff002413f434f80122c62165c009154101ae004806a853f0a7c006412d85d204b2124c5291862153a0c1c4a90939051e00486228257002423783ed105613fc74187f481cf002419c806510ee1a7c07383e107d60fb4241819e80cb1f640a3812b00c9051e004836b06da0b2c386867e825704ac342406580122d8c00787e107da051c3fa862700c9051e05482490d090196004800f0fc20f841f583ed0fea144c0c188f71a7a3c144e68065064a051a0c1c00907da003c3f08925037e38cc271836b06d2060c3e08c4705121c341798b9714761d4428e83a2849300243d283ed001e1f84407812b0d3224940df84e3101a1ef42a789f70c520d240c3874f069e09242a9807f0dd61ebc719871102ca133c0c1853482571f6409586290012003c3f087f5124e0f6441546298012003c3f083ed0c4f38cc1ecc2eb0f6104ae00487d9001e1f8440789f706d60db41f083eb07da0f6409587f51c662cfc77588f68257002438889f7001e0f841f583ed0152249c41581b1167e05941a488f702560bc46d343d98012003c3f086d713ee0f841f583ed09c61fd40548927105606c459f8349021e23dc17882fb01a62e3c3f2418380120dac1b68eeb11e20f644018a050306))))) (q (q (q (ReplayFast.packedGroup 6 0x63c00c88f903ce0a2c0368930822f056446e811712f20e6c012897d0b6615c40088639059a1a1c4078805101a1b5c54887bd125621f44c1897b09c609744b88697037e17ac6a2855284bb21f431c869712e225d426181bf09aa33fc08941c589f2130c5d34159822e25e414a8159130506ee28e853903723b2a0acc0110d2e25d43008864822f0e6c4be857102b20a5412e8985022e244c641831b01a633040fc82350fae1dfc763851d09e5045e0ac825d052a25f42b880110c7222fc0dd82d110fa045c0fc81c50469045e08b8ab6837726141c5839b0b6615c442581bb164e07e440187b9058a0b043a087970f9e23e406982f109fe166c1728ec7092e01b412886750cda0b5c16a8181044e069212ec159071625f42d98571117e097444089131e46200c40787cf13ee166c4c1897b05a22dd420f85470d4e0bac3e2488182b22dd400886e38c521b8c375425d802221f40cf8317122505664be88dd02b226140be838b073616cc16780df178a200c3cb84d319fa1a9c763415991ba05645938803145205f20dec3790b11056646e82cf02f900464be88bf130206f447c825d11ba00444c289a51226220417d82cd033e0564540898305d606fc4b049a5809226664c187eb8d2e05ac34c4049852e0d4c1aa87eb0cdd00464c085bd117e17d4024891300220c5435b8353032e19ba024c98111ba22fc1378d1d101e202c4fb877d0c9a303446e82cd05e20d1c1758049113d09760de88f904ba1ea61878d9106aa20bc337425d9302244c44081bd11f20a5c4be85bd117e17d412e8985033e0b44341880b0efa19343088e0f0b5602643f0425d852e0c8c12e85a88b2b2f24267c5f50f5105660cf82d102b106f64be81bd0b2a1bac26787a1863e0f6433781e306b5133e4c086eb0be6237414582f10b7a22fc4c2868f125621f4427889f05d20b3c3418803140a1d0451883df18da09345f784cf0d5917ce31181e30011133e145868f0be60b5c39384cf0f4214c24cbc12f026224e2375c35306aa073c3374595837a26044898595125621f44b0807a8b2b25f445f817d05a616f463841bd925626044be85bd117e21f44cb889f1332244c340880d0f7a260c0de8595130a1a6434b808309c6181c2a785df0a3a1ae41ec81d71339165645f85bd1332244c4258929134a16f43408803146230ac608868f10161df450288050bea0a2c18287031b620b3c57b8c1d056a148406b88c704e21bac02c87130e4e327410041bd917e26044be85bd132e227c43e899912261a044028983100628c4502884b035606f42ca868f185601643648727134a0a2c18287031b620b3c57b8c1d056a148406b820108c232724d2c30311b916560d089850d2e020c303899d069e16524cec31f0cde0d6a4ccc2e51c55265e0a78983132b1a6434b80831327181c4c5c3ef0a2d261e2c3856f102925fe0e781e300d51aa639a86a8882f105c344497b8d32260a4bac6031dfd25c64c089558d2e1a64041860112a925b63dd854a92d3111c1e449659746227a1dec5cd0779258e31886668ef31de45f049618a8e1a624aec4f90a121b424aac4f90fed254626e85429187078c0e788c282cb04bc0558164902b0a5433f40cb88c6032a020c041141e040a028c05110290e9602883a4870301441c0494980a23082096c051025924ee0288c028ddb0144376493980a2278a2f4c0510bd124ce0288b28926301444dd492d80a234a2493c0511a61249602889d480d30144034491b80a2340a1b2c05106c9245e02889de838701440e1471780a21c5a487c05113a524060288d2491fb01446c648f780a23412470c0511a2523660288c8e918f01445f1430180a20c02453c0511809226e0288c6090f70144523483380a2308a40bc05118f11af602886bc8d8f0144363479b80a21e6a3bdc0510ef51b3602886cc8dd7014437546e780a21b9a02cc05100b11b5602886d48eeb01443ba46c980a21b223d2c05116d11db60288a068e430b3c5a146e383c6188a368c9430016039a31bc2f118390c5e18b8628878711241e1447988ae20cc342441b90da003c459441985060d4a1a7c69706a60d54141827b069e172435c44179d62153a079c4ad007a0784093835901e619ba1ebc6370c46081466043d5872612b41e043cd89521c841c98479174e0e0a10ac667042a05520e2c7cf10063c8a0c1c4430a061592028c05112e1032e1c9818280af159c044856480a301444b681c501950156284869c80a301446ed88f680a3106443d83d707aa0f3402b805500a2105c3d28a131266257444d87091d62032a20cca710f49032e34080cb07ae0f541e6805700aa01442d98c74877b111c33440cb819625241de80830d2e1a642f584fd114e1804368896c877b032c4a483d707aa0f3402b805500a2257463a8419082e17041ba83a90eda1a020e2ca1511c1032e11288c7121e0ef447e895d1202245c4b0891b038a21ec06582cd1daa2362065c8c7121e23f44ae8901038a21ec23283d707aa0f3402b805500a2106c0658485090e226c2828383102e34f42d3441b88ce38720e2c41b08320b440e286850a0a200c371848492370ef447e895d118e243c06380e6922f231c48783bd11fa2574480869f0726118c2508a110336246c43d8917018e019248bc465122e121248dc0cd0082119448bc5430a09) (q (ReplayFast.packedGroup 6 0xb3c0b082db0d1e03840be845700020b3416785250e9a04d427683f11cb21a0440289ef08ee3bd44e743f185060d6c1a986990d2e06842a7816b19c10b6e070817d00020b34167852515ba362441087b710061dfc3408e8f0e9a3964141835b034215442a783a109da21e46ab889881c30004167817d073611bc292848d044a03843cb8a311b120d8c7478db10d5e1a343458389071e18343b18155026a1e6c27683f307e20a8c0548211175a0e1c1e28791084e25b2070c78d00020b3c0be845701c21a3c09a84ed08ee02a4151829900e104d60a5886b0aee21c2070c001059e05f440186810f6e1e341cd84570a4a123456e8823103620843a2877f06c62c0474780e301c20a9c1c7871f0ec61d7c385858309ca13ac276879b026a176c2b982db0296220a2c1c47708ea152c2c183f5158d1d3653988728db300f425b81288bfb170c7648f1482fb17f400082cf142605f22fec001059e17f440e8a2b0d0217fe0be83770df221dc1b387b3090e170425b8a408bfb36c4038817d06ef033443b40719c1e23c2027cc5f1105000640f85fd0a4a1234502879714623bcc1b189c115ba1abc57c80e30cda1a34345860d056a1a1424981f904a220341c485990ede1ef40aa8c2d0b5e152c02786d500b21bfc48d86d90e4e0fec1d8803300020802027c52514622b74342880d0f7a1a345028ef3091a1e5c1b186af0d1627040718af9056a094433684930b3230b42a5855103f218341c481550b5e202c3be876f101e1cc40708db1009e211403a81b7038201c41d883fb0ef61dcc36386bd0eea1d3432a87a70fbe13d41ba83770bfe1b040f682ed047101ce03880730aa1213e03e854a809f013c292848d0d12200c406880b0f2e28c43de877d06c62b7435788450cda1a343458493185a0e3c2a587630eca1e6c3f483ff0caa1872422c5251d7120be25a8ed48ff71a3c340880314622b7445086ad0a421aac3068c11101a1dbc4148895183a0824615860f186e1bbc61684f11a0222623d7c6bb115a17cc340880b0efa1ebc1a947d7841233023d7c26505060a044548623111a17d432a864d086218343088899041216a4112867b029914c61458c6d060a1c0c3f18b5f0a62183c36387ae8f7f0a6472a463d8f4a34dc37345cf8cfa0a642e743d5872e198a09bc137128e222c00783d4826f1fec4d78921026e0a544a38db512222b9c04e80990b5617cc33f85ad00c21a6c1f2898a8be717cc3754421894e1cf209bc13707ab36d44c24137934626bc4a3888b001e2484417894711161fec45680b30d32138c34b85eb0c7a0df41bd886713de2a4451787a306ca04dc4a3888b001e248431e837512b61a6427187fb115a02cc4f78bad13221f5c40786d711d60b3c23b845515221a5c2f5808306de11bc4f38393084212b41ea85570939108628b81b309aa1084087413b8cde0a0409d87be8c7b251c445800f124226bc31e882f900a1f5e04186990d2e1fec475894711160b3c34385bd0b6626b440c828312ee0d6c1a984f9031e05ac5dd81e68c7b251c44589ef0ff622b4059847d09c61a644d74185871615c41ba8803100a20343cb87cf15221dbc50d8b9316ba166c52e8aff075206141288b030c7a06923e2c5cd088e0f2a3dcc20715911e5614a82091bae16823c9c5c114311d4e3c989fb12d518a6119820908a511c64f78a9108ea11c423e44f393de2a44656441f8b0a02dc0578364857f1e6c75b40f7818203b415f40bf81da02fc0e880f700d50976282869483b316ec593838b144506ee0ec806a82c716ec0dd41178c523644417827e81e314dc4134011822e00444c1816301e2244c4aa892b083d03c616882cd10fa067c46e8985052a03c42d580f51089058e0be898300222554082841f122606fc45f80111306097408b84f3130a1a1440789f706920bc417a82fb11f2058c46e44f38d32209c34b84d512e9107e008811704660a0c20f835b06a6017c02e8085011226642d0866700ee0cda26fc3f5127505660e7853b0285045e495887d02b213cc4898117059e237418d834f1305045e26f8011022e25342e6897d0ea613cc48984df1256045c4a680110896107c22344f382b224ac43e897d0b66004445f82d100f609742798687037e203c40689f70f7a0d241788795084e154c2a884e30a3a1a5432c86b88f2b24ac43e82d1002225f426f8117129a17343a9c7530cd113ce495887d00f6255400844df82b224ac43e8117129a25f42d98011117e0994318828312260b4403d825d0eb206840df81b1088e14f42a3856884bb0bac4b24159925621f408b894d002225f44c2816904ba237416784df04ca0a0c48982fb02b229840df879489bf24ac43e8011022e25340b4825d11ba0b3c4c288bf02b2137c48982fb1306228c4b244df925605640088117129a05a420fc35b109e0d4c16ac18f03cd05a6142816884bb09740acc0110c72056212ec98504ba24ac43e897d0b660044340880d0f7a0b5448981bf130625ec27187e109be28845a0897885ab0b54008425d925621f408b894d12fa16cc0088427088e1a0440687bd04ba244c16ac2830c460d4a12ec1bf0aa6138c4bd40f1852a03c208bc92b002218e408b815992e2260a08bc15911ba21f4167897d178a200c50281171226004414185b30ae222fc494835b109e0d4c44f82f11332) (ReplayFast.packedGroup 6 0x9c01b8acb12b6067c3fa8ed5129e047425a86810282200c74388f2804f290414e8009121a27ac0828027033e256c565894d01da009476680c1023e2ba434081a103be226440684bb09da1ef442a8de0804f284c52040098012085c16d80370c4603d407680d304220494035803d04161f041f68a410b760e2c340880319fa18341318d930461002607b8009004e082c13b8ab50f662fe44b5885d1481002610286c30011009e01380c30099049618c8d6a81870b8425a82ed0186082c3fa83ed0f820a7c1418125001a2a9c153429f85da08740fc80c304161fd43e08a41053e034c06682dc85c30bb4061820b0fea2a6436182e11ac6034c337821d14821f040fc829e85db030c25b8626804f009c1768363896e3b52176c0270b9a26044be820b170a201454889e70bea22fa013c027009b03dc3f040278416030c1768b63009a009a176c0c3041600946b482ed0f8220bc5ba820a866b0dcc2fc876a85db253452080c381da030c16e42e1953e202216eca9f0d86047a16dc211006e188c163412d8de204b2157c03d0972049a155c6810e6a2fc2153c7d316c50a7e1c585bb0eb63b4213cc4d50a81082e2d287ad0412082c02f82950b5203dc590831b07da0db431a858084170a54105425983be0734035423d8d661adc27f848304c2241a10fc50909f2297a0fac4b3088e15b20e1c8ab15a221ac06f82cf0d0a200c5028af7112220144f780730d32138c2a38ef5175905f625c8bca827f111c32f40a5859e18ca03ac87d10e210944354073809e000418282fb05e2247c024890480e309ec361404f80020bc417d8305055e01cc539800105e20bec18280a5055e013c340880d0f7a200c3cb807100e620144f7830b027e14944298075027601f422b8475177e1bfa03ac85300ea22a4276813b8e7e260203ac1d306a20a7c09d407390e601244384071809e1a04405877d101a1ef415780a500020c2c18682fb0a4a0bb4422807d086e138c5bb8654809f0abc0528001060a0bec1788525009e0aac039872f0f1a1edc03a80711b4e383c04d85fe80eb115c03a813f1b4e383c054809b12163b8c5d6413f91da10644814075826a13b42a7854b08ee30f432486450152055c1208e0f116101ce2d785250f2e28c45808495093201c43368389195e18340aa82971b4e383c16e809b07da0962027c2af014a0004185830d060a0bec1788525091a1a14401880f100a2034405879714621cc454887bd0efa0d8c751804f195e19ac336868d0d16124c03a884500e601f409f838f0ec61e6c1fb83fb07fe13bc328858b02fa0a9a09fc07d09c601cc6ee85c10b860a9c0be86bd0fbe17ec09f417d89c60ffc09fc8c5047a087c34d82e1114a04fc4a240759586246c1d081c2809f1494000868510061e5c0be8ea3091a0d8c40687bd140a16bc15780a506160c3417d860d0d460e9415c804f00ea170c0fa8ac317120cd20fac525014a16bc342880300021a8c17d8305061a0c2c3cb817d140a18341d282b9009e01d431d8641101a1ef4407873100e607d441b8241116107d6342880d0f7a149400082fb061a0c2c05288030f2e05f43518a050b5e18341d282b9009e01d4039863b0c8216f417881f5043e15220fac80f0e6208f446240758a4a200c3cb8ea3091a0d8c40687bd101e1cc413c861d0fd21f9c3f787650f3e1e2c3c486cd00e601f41e983f10b8201d424883310afa07d4462823d07fe17ea03ac80d0f7a01f403a876f10061e5c6868b8907560fec16d43f1901a1ef403e88051522200c3cb85c5071e34342498b8905b619c41ff83fb0b150f4e3f786cd0fd21d9461684331a3d01f6427854e809f0004292868510061e5c751880d0f7a0abc185830d07a6183c6d1854f0a9601f436a8781087617040274279908a1b543998278874b07e41598ced02a90bb629288030f2e3a8c2468363101a1ef451882ed15861bfc5c48a95066b183c65f892f03870fdc2a584ef03850bb629288030f2e3a8c246836310161df440687bd14620e940e18d1a85b7152c2a881b709e90abe29280df03aa200c3cb849907122814167800102fa0ae40fc80a5146212543368caf0c1a05542d7830b061a3a8c40687bd101e1b5c28880590fda1c9c44d874715861174338848d06c6202c3be880515221cc418282fb0ffe0abc2fe83a5197e0ffc20088c705da08fc48742af8b5e18742e985870466267a052c0010a4a029416780df0d0a200c5028797146205f424a8499057219b42cc8cae82fb19d41578494814b000418282f102fa200c052868082fb05f422b8001060a0bc429287970f9e28c45808e8f05560abc1598685100a0b6c76e80a58b66029447f42db8cd6165c65742a790e223b448188910506355a0bec001060a0bc403880a5852e369c16e804b0cfe02941b5407191f221c40668a1300e10006000817c82c325f4070ca130f65000600082cf08ae0384292848d02c21e343db88030d022f242dd85b305b6206c410877f06c62c0474782a70b22322c38f868f0d1a04d427684750a96153c03e84de85b7115c2928db115ba1abc09a868d0d16186c2c984ed066a1e6423a854f00fa0fd463a416180020b3c22b80e10a4a12343cb8a311b120d8c7518b011d1e36c435780e3026a186c2c984ed0d02201440689ef0f7a11d42a5854f00fa0fd448d40e18002))) (q (q (ReplayFast.packedGroup 6 0xdcc1c5859b17122d741288483092317c44f344838f361b1c3bd87e70f4e245c30f84f510d2376223ac79b0d8e1dec3f387a7122e187c27a834b084b377c49644158ae2170455c440389ca11d203ac0a700e910061298f1a849f093c0ff43f789ce1704340880d0f7a377c2b888030f9e2014548804d0372154c2a783f706be16221fbc5f90be215c42e088d507eb15c40858b070b360944575861f034a1f9c291879a874f105403b82330fba19bc330430d894e175a183c2e90d1e35e43788996853f1164274847483930dd43a9847c837707240dd41ab930e2a444028b8482e31be44c3411b84e22c22074c88b00e621fa03fc611071a1da43b280e915de193403f842d0d9a0c3447b40e98bde17dc6468cf50ee9004e53c84011196004c0b8829e802722340098171117e232c533886d01660fdc18388c48027004c46540d58d661ad418f8540802703a400988c1023622bc0548a6702e221b445f83f7059e1a6414f84e3111a27b45d6401387ea12a4258886d11960a7c08d88af07ea12c443682cf095222fc256839b116a223427680b30366035446681d51006203c402880d140a036c36b89ef0f7a043c08a8bf314f6153c2a980d30026115433a851d00f215ec3b6830b126103561fa84a9117e12c4436888d0166232c08d88af059e12b406a88b3116a1a5c34c83a7118a020c17883d9062a06ac28b806d11621a1c53687fd0516200c1be8403140a24c21fac8cb0d2e17ac533886d118a0fd4533811b0726173c15187b108d60a6a20dc05b107501c603885e68803046c45782cf14f10ec61038b82835703541d888b281b706ac18680da87ff20144f78a91168a2fca183c8b91dbe1704536429f87ee22fc08d88af059e231434c84e30a02145445e86970c320c1c2de8805101a27bc3b787bd053e22e476f8b2d0f1e10c468a429f823622bc16780d5116623141838805152216f434b85e10bbe17ac1ff829f0ca60bc411543ff93ce231214fc11b115e037c14f88c087f70e4c5b343f7917e046c45782cf118a1a5c2f583f711b622e21fbc0d51166231434b85eb07ea046c45782250dd60bc41fb822b0b7a2324534844711860d6a115c2cf0d0e200c502822a87ef046c45780d301be2304256811d07310fd608d88af07e30b3c4ee43e7859e06cc5ac43d38e061314298419789ba065c2a043b18b6616f420188c881ab0354465437f88c6129c24242f785ee3be218cc2cd035a0be4540429f844a123a0c4c7cf140a184c0fe82f7139105fe17c82b681ab035419c829e81ab035445f40db81b605fc2948188861f0dfc00b80130229035634b80d5116228fc1878297010622f42f18a131e090c3e18786390ff90c3e34b8ce90c31035608d88af01aa1d545158ade81ab035446542a7819a1b6206ac11b115e0b341538b97111a28fc08d88af059a0a9c5cb80d51119023e0078f2519421b2437b86fd1e1211d423b8017011e02e2153c2a704ca0b4c19c869909c613e428485050a1a22f445f8841083608dc466830f118a0c6446486190c4a111c3324319823622bc179828b059a389c1a48803034228144f982ae861f22fc08d88af059a22e44628edf0b820b56343847110090a9e08d88af11960b4c7168841147e035619c88bf01aa106a13bc50d0d31058e39286c8806309442e0884917ca0ec41d480310b321bba096c585193215c431040ad815a24ca08dc3d305aa04b446682950236320a096c16301a604b445c82a704ee1ec440180fb0f2e3a920b1c29505aa1a7c09682a708de0b0c1628319061e23040048209098600940b1430f825a22e45ba8208825b0b5409682a7061e230422b83d305aa046c14a8c83119a28dc654411b82361ec2187c3e705aa049416a831b119a0c3c458868f0c460bc460e816911910f9e0b387b087570d541d5835287a717cc16a43ab839e09fa092c209044a0492011c5a900460b021d2c1f915fa0822176c2ed0c3d0e862b886111a4616141ce864a871f129c68342ed84a6092c1f342e18b36167c12881fe85bb0ffc2c242db86de0d0a16bc6b119a50b5614f82a782e222fa14fca67083509de79188c484c71be466942318ea63792110cbbb05a9082e0ce827883a313f4589412d801221b2022c04500860a2c096419592fe0d620c9c1690c45058e25084a309b6150a0a4c19309c1050610482251982049618c86230cde2e2a08dc09915cd030e2e680c281ef14dc27c856881eb0e246978b928193310461a879b0a65030e01e84b912d102fe339866b05ad029e75780f5023612c40538025108d029e75780c3017e0a745a082050182029a05fc0c31d5e03d409284a5033a046c25580f70fc20fac05f8543105613fc06481d0817f3abc08d84b101ea02fc0138846817f03dc27680bf1d5e046c255823701ea049425282950b56058c09b41259d5e047633e846b0c59046e757811b167608841b5411b9d5e049408e8ebb02363b341b4412599f23aba08ec0c31d5e03d4093803d006e33e459082050412047403540f781863abc07a84af19f22c84102820901ee2a6c03582af023b06740128bcc81ef00dc0ef81268187289475740bf9d5e03d400482950b562adc1618e9d040a3aec25880250faa029e75d84af01ea11ac05f80a71bc2065426e89510baa0522026cbc9100e16fa013ca41053a002448689eb020a) (ReplayFast.packedGroup 6 0xa2c1828afa837b380403e86e681bb037414341a987161e5c3e78cb11435062673781890ea105b612a86b480c71a5c34c841302da018c151867b05320da41f683b90c0d05b60d486bb069e0f6418e81b50e75018e15081a90d3205b435d8697082624fc358862d07b20c7404e81e30e7606d433f851700c638ea0d6c1a51b4906062fa8012806322ac4528181111e06943428803146218e401888ad0d321a5c041842f035206b41a983d91326078a0d6c66f0ffa145c0e741a9933a0d520d2c2cf034900c60188181111e070c45083050d3e0a2c44a88290c720b4c3818bef0fc6147430681a910d60b3c3428803100a202c50289ef0efa0ad40fc84f1113207bc44f81ed0bd61a740de81ac83df118c18641ed8d0a20140dfca91167106f627185470ac20dd469d85d6835b0b3c57b80d718da27bc381851d18560c1434785bd06b6099400985f50caa109c2158435045215a41e986c90996151c4268c9d0d8106a60f084af0ace0d540a18509177611445cf857e806306044478031034b2b44435403183862284182868f0516225441482cf03aa1de4401880f100a20345028a3101b62a443b78af7056a1c0c3f180d703f2183430784f1113200c41ba837906e620020c0c5bd0d7617cc45687af0b7a0bc4311806d0ff502ee35d8136812b1e5c22e8331099a3892019c415012a0de41b9835f04ce09bc1c585710b823c8c401880f100a20343cb87cf13ee2a443b7810b0b36279c0d483af0be202ec019818117860bb40d287e70a5a01320c0c38b1c4a126422e80dd10f502ee2f8837306be1b6c36e804d196a11747124095800a09bc1b9843d0f021e1c3c1835f04ce0e2c2b885c11e46200c40287cf14622a44085859b13ce17a42f8804d0c3e14b434682ff0d5902062678f2280eb15c440187cf021611bc11b8184809b17c42fc879a808717040de40058b8201343408803100a20343e78a910f7a10541af837300ea06e4021826704da001404a808107b608b41ce83f4810315c42e0810b010102562b885c10d02200c3e7810b06e60d7c40687bd100a2a442a784e70101001603a81b90b821a0440687bd000a139c62740058b821a0440789f700ea025478b82d1059a010c13382eb037210541bc837306ea0d7c40687bd100a2a4438888030f9e15c40d6859b0b3a0e742a8818109221e6c3ba87230dee07fc00280bb1d4e279a0d6c5c10d0201d40218267037210541b9835f101a1ef44028a91009a06b41ce85510a52124415f41ad809a17043408805082a0d7c1b9804304ce203c4fb8075012a3c5c16882cd1522200c51887970e8212443cd87e70c3e0c246ec819f07f2029c53140958086099c03a82eb03721704340880f13ee10541b9835f101a1ef44028a9110061f3c0268571067e02540d68ccd030e15441ce859b13ce17c43cd87e7107d02562e08681101a1ef440187cf0ae208b41708094835b15c42e0868110061f3c085841506be010c133826d06e620145488081892221ea021c07505d606e42e08681101e27dc20a857110061f3c085880d0f7a01341a5840100862c1c5ae859d073a0e7c17085510102061c35384a2808717042b8868110061f3c03a82eb0372203c4fb834b08022b8c20a837306be042c40687bd100a2a44398804d13ce17c41fb879b0e461f9c12781ed0472010c43d892d030e20fc2a88095873a166a03ac5c10d02203c4fb841506de0dd4241807504ce15c440187cf080206b40df805306f20d7c0858a0508ea10740538da503fa0aec15a809519663bda0d6c475069901d620a837306ea0d7c2b885c10d02200c3e7810b101a1ef44028a9100ea166c1ce81ad0976154c11684f50f4e124436341ad8b821a0420a88030f9e15c403a859b073a0dcc1af810b101a1ef40f787250e5213743bd822d035a0704364422d884a154a0f7c5c10d0220343de857110061f3c085841506be0dd41b9848300ea166c1ce822d0b3a0de44028a9103de0cc417a84910f3508b63c4822d0f361a2c27a85530a9606b448b87b485eb132c263854a83df07bc65981fe845b1334264854a83e7148467a4075809a1704340841506e6120c1bc837506de15c440187cf021620343de880f0e6228c403a83db08ea0d240d681c109760694470872b0a421a34356833d06820bd43e78571045a08e40f981ed06622c1c263839d0a950d2620a85c10d022014548880f13ee0134170834d03520d2223ac2cd05a23694053841d911221f4435851308390b862e08681101a1ef423a83db0ae2200c3e7810b09421c9426281a50d4e1a8c17d854f0aa2131c1ce8331160e07bc17044c58b821a0440687bd10061f3c2b8852309b6153c2a884c9098e0e7419881ef160d12863f488a70c3d11d66ef8433084b13142a84075809a17043408805082a0d7c1b9848306ea15c440187cf021620343de8a91101e27dc23a82e5035201d4250879b0d8e1f9c25d87a70c3e0d3427a842489bb1a044028a910921136e0c382f90aa20e7417044bb835a070437344a38d9a1ed203ac2cd00e911d602685c10d0210541af837306ea15c440187cf021620343de880f13ee11d4250c5f10b822d1a03ac2d100ea3692249c2cd199d11d63cd86c708ea1f9c3d3826d0c3e13d4621887a890717043408805152201344018797146220343de85710f9e042c20a835f06ea)) (q (ReplayFast.packedGroup 6 0x60213ac26104b1093e217889e82ff0364055810e82df0b2c0f1816e81c7038c0bf4249814e237a03dc07b111108ae43c800f129908a60da821c843f296c207860a8127024c3894203890233ba0f9c2cf1025071622d80af08ed06a64fe8bac82a3234446e800f10dd02f605e897c816b0df405a8b328277031c032412580160196032887681a3115c2b8837503523c1a05ec2291231018e14c87b2800300040a8400d88a2050a000c9ab000204ec48e8e0f052e003404d82e31be6178c34b40018e7e049453a8887059e26044cf80d112ae26ac05e8225024a29d4443875d11522604059800112060a2c0e28063060a1a5c34c84e3043e016c2ef848f131a2eb466f83de81a31d7445480b3178a0dd440289ef0a7e11f42f584e30d3a26aa000c0d1038a02f40928981000226ac031c9ad0eba22a453a8063110e089405982cf133e0b9c4ab40d183e6240a000c12512060c14000868f13021d7445484ed017a0a2c49e885f14ea221c05981b303aa0e045258803100a14843a08a3113de070c12687e304061b9205ec903024a260412489ad060a02f400081510eba22a4276893d10be02cc16781b303aa0e044078805101a034436b89ef0f7a29b41be86de817b240c0928249135a0c14347828b13021d74454893d10be29d444380b3059e26ac34c84e309f2087c34b85d10bd6251430c80bd045615c4174868701ae200c4028741066227bc378845908fa0dec1be893884931d7412489951355092609881c4847702cc3904125847626040e288e7052a04944cf824903f2093c18d834f1355093e2b8875d115207140048887016626b42f984ed03661a045e08803100a20343e789ef0f7a16742cf82030a9e185c64642498eba26040e288e70012244448181c518d626b43478009110e1d744548b41131a2b9c04c85f3058e13b40d985251b5108ee3ae81c511ce0024110c295047616aa0f9c75d11520ba400941259cb202f409285a883bb022455a871d0b11071648e8a75110e04ee007813a837b0a546dd415194ea221a04bc293025e02ac22f80970f3a125a099c1430123159c204845080e301c40ee407d8ad600f41128626802f1164290868d07a2093c3408615100620144068a31186627bc3de8249037a304c2018d6f00fa153c364875f0e16005c0a880910d820dc409940e98d16321206ac6cd0f09013e02780d50d31013e34c80e910e2135434b8883009e0b8444588270ff903a626c83ef052e0c445d440d581aa0a5c04186971ce205ac6fa40d5910621c40418e710d2e17842ef819f05c2222c15d80d4809f220c34b869909aa135c26c804f110e012c438822111161acc32b806280970a5c775804b05c5013e27e806110de067c31c849b111603a402780250389013e1cd828710e607cc030804e83e70a1c43982e110e20a5c37d8e0f10ee016c04d8df2809f16f40cf886f009e0ce44128875179201fe2b886111006202c3e78a310efa348c30981f3071a01fc3b487650e722524325864d086e09d2170c01300c221bc0cf882510ea289c43e82e1110e0886721822085c30c142fa85bd05c21a041bd8a9c84430b4c34f8061033e0a0c1ad822106a50b862fa85bd0d02200c4058a310efa30ac6088d0b186e09c446342a1940a28c44af86ab03f2216213bc28710e50576214833480c3067c412887500c221cc0ae887d0606221c3d4887104ee35cc3408803100a28c454882a1111630ac60888830fae0bc43118d0b00da20cc373427780c221cc13b86bb111509de1818887033e2f244018a3100c221cc3d4887105c22fbc43f82f104ed0c0e441806110e6057443e819f05060c0c43584ed0d760d4c3118169178221e2170c5b70a4a1a3c60c41818302279a0b4c1690b950a8603086bb10e505761868ae6811709bc2de875880c30a1c445806110e2383c1918f2c80c30a1c44582e109fe0cac03088870c62057443c88830b4621842d98ab480c32b9c0cf806105c20bc400982e5052a242c5fd886b041206e4183406185420ce40098287111621dc44187bf168201842d682130bca16540458886860f16dc3ed42e1850e222c14a893e84ef059c43b419f8026011444582ed110e1a5c34c88e504ee220c27182e110fa21ac2ef813110e609bc18382f1033d0c1e022888b0d2e1a645e382e0833f1acc29c887f170a11e440282cd13de0f3c43741318f421baa022c19f10e617cc0cf887311060bb4443886f0dd60bc434c84e30a1a1414170886b10fa174434b8181002605ac43882e905161a3c412887502621f0c3e687c7008a28c4398837b008e1aac1208643080904c62de882510ea16341be837b060e3a543a1404585d20a2c3e187cd0e8228c43988d79117609340228131087230da186c0c706ed0c26145833085ff111c10688c28327064c09242ed8d32376c170c4f905d90576441888905fe05741708873000a004a17fc88902ba0bfc12e897310f90bfe30086031ce20bd627c869885c30c6c58682e11ce22f4434c42e18c061a5a0aec88907360b841ca815c85db142473842e180ee39dc1d386010c0639c215fc20d091d0aee3df8876854308244b7419f911223940cf4287944e067a12ac7490545092e32a824b0c95093e354868083ff13ec0ff423980160da2114c00f110507fe0ff85090a1507fe634850d113907be22385648387) (ReplayFast.packedGroup 6 0x145a0f2c14f0a3105ce0a781e4806305cc018433f8a1a00c20e3c1c70061075e0eb803083a7074c018433d8a2600c2062c0c5006104f609e803086671a7c19943378d3e0cda19dc69f0a8500a634f8028866b1a7c31a432f8d3e151209bc6b3026d0cae35b813686531ad409b43278d7204da192c53d026d0a3e1478136864718bc09b431f864a04da18ec327026d0c6e18f8136862f0c7409b4315865204da188c32b026d0b261648136860f0c5409b4303863604da142c62b026d087e312813680ef01dc09b400380061bb2064cc3901910366142821e812f036404b403384da00ca10ac2330429077634881dc83270c6c0c942ed88ce2afa171c5ef07d102e614280b885c308cc3dc42d7850a296a169c2d105a508de11b801085630ac448f42d3859e2342163c6f905ad061648a8839123224344f581851e450aee166826f13fe389a158c01500010a86306829397aa04da100c537026d058e0b1820084e715ac1b682be84bb27242c3424f8952118c10680cb07260e6428e80d30aa2044c2138bb2847b14e409b407d896e01f2117c03d09621ecc113c0c11ce5005e272801684470b3c0ea8423100508861ba87f882eb05d401841df8642097c0aa40d581aa10ea0eec5f10bb9076e07d84c08383140401841bb838200c20b6c6790d1e0a820a3c07b123d051647f89890ee2238a098c67305260a4400c86c081ef0824521401585ea0052068c223044e24e2061c28b03e500e616786ce802b00e400a81371bb61b44301895d0d3900fe48c823712f900e601c863901a2206407b860312ce002c1b485c11482030c01f40f781a2206414180390b5e01d433484431cda170477440d1807218e42dd85b3128a01d44a940399bb600e2043c0b3175901d614183bc80ab15cc2f88586808b02cc38d40398d2e005409b802f008a015401c803f84660a0c1ad82ff12fe078c01f87b880ab0b3c371833a807318e44b385eb13c900be0f08df8802b04c400a8055002a1a5400a87dd1bb603dc0178943024a002c1b3836900ea14f42ab8015010e00e477484e304ba1fdc29c80d11ca1021e315816d0cc901d66ed80f7002a09744a1882700ea021c774407580ea1fda07bc01509f21a5200acddb002a07bc34c40158c06376c00a82cd05ea002c0a34087801604941b480c2802b00542f589dd0c06376c17a8e6c802b180c6ed88270a6e002c1b68369002900be6ed8639005e14dc043860318ca002c092836d06d212e425a8ee912ea01d400a4087805e155434a402f805e157c34c407592e639b2017c6b71bb601d402f80f703de15a40d081df010e06ec017805d91ca244a017c03105da209c48c85b30ae2242403682f108de02cc02e832302a20b3c3438803101e28143e786d7021e045406f81dd122a1834256859d121a0ac4017893080bb11bc4138ddb03de017431c89e90d2a31940ed84ad08d200940a284e083b700ac10f84be81ef01d44138ddb03fe003c0cf84b9095e077c4e2856901ee138c28481db01a316ec0688e6c80eb01d40ffc8e5002101d627f88271bb60884007819f097212bc4e281ff09f214240ed8bf50b760b3434380751cd908866ed81ef03ff08f42b441ef89f214244a141dd8d6614dc47a81dd03b62dfc72841dd8c021a54300853d0aae18c433241db89f2142472841c1829e07fa0a6c3210cf6081c119814c819f033c01841bd865e0f02078c0f1026d06b61bd8364834b182c035418995ae00c2088c76d02210606258807c82df141c018416983b600c209dc889131e18fc48240b98b9a266a04ec16f0755026e066813a806300c4127408588c61c02018c0311155016602c8c48806300c41698189006202e444982971c1e20ac04e809b0b4e37ca018c1a5035a02e40c08893006222a44488169115a06944478685100628144af81f915a208cc141821d06b60d4c042803f031e079c17f41a58302224c01888a9062e02e42378220806322440c08031112505a605c8169006222a20c0c46f046e22b405c81691152003c43588910302223c56f880f13ee06f20c0c209043220aa0b4c8270d321a5c04184d5045d02e60b48893017221040b48893001e0b4c09a417985f221ea05cc0b902d2224c0c0800f05e604d205cc169112606041668685101e27dc4018a05001e28041a380b9056a0a2c09a40b982d2224c0bc81c1034a18e40c082cd0d0a203c4fb8493105207f425d80b9124906960b4889303020b34342880f13ee22a40d281bd9c62004a0d2c16911260626007813482f305a44498181059a003c0d288a90b6e062409a82cd0d0a203c4fb8803140a20a4179828b1c5a0adc5f6827302f21c5a0d2c1a50bd605a44498181059a1a144028a9108de08dc45688ab001e21ac3008603114a227452e84f90a6e226425c81ee834b1a5c455418182d2224c2378237115a060444781691126003c4358295037a2b2c12c80370dc2051a0c0c88f02d2224c007886b052a11bc11b88ad014e004c2468acb005600dc452882b0b6615c400280c101da086444c811f0426077205cc6f50d0a201454889ef02d2224c0078895114a20ac4ee8aa9011a01341be80b9182505a645581a5030222a414188a50d321aec1a984e30c462f040b48898834b223c0d28685100a2a444528be70d2d06064528031112201c43d4886b111e0b3c34288051522)))) (q (q (q (ReplayFast.packedGroup 6 0x215c40687bd06d603844be8c5f110606cc059878f175a2dac4a989890702238c5738b6100ce059c31b80ba86d713b40b0435783a60d541ad831b04fd0d2618187d6868f01dc333844d05a9078e0f18ce286830a0409343398d321a5c04187fd06810c3e0318dab054502f619c80e118be02f217dc31505810b760d9841685ab049c13e407b9b8e01ea169cb1d064d0b1e21483d8853724e44cb86931af100fe01f860480cb041414c8064850f087c0e8413b82762414179891e84fb01dc194426b87621b0a131c3850d35097658186cd0ef62f9477380ff0dde165c16e414785d63c5c1a3801504de0002073c0e7028d086e19e80cf16e5039e0738236842f12a403e829a81cf284c073420d8952093c243836f04ad081e70789048377095c4ee85f9061d06960678e0e828f371c11b4087802a00fc2378087097201d40a34087802a11bc04383e507de146c223819b007e1734103802b00ea005448f8147046e062411e8142810f11bc223819b002a16cc27181bb0d0e200c40287cf13de069430689370712021c2e68206810f12e42568889010e263a103cba51b09069601f844711dd066e00a803f09c6066c4c1820700ee08dc48f81a500ea2562103c0150336260c01f84e3027e25640d2c5c106ea0b520cdc0150a0613dc634826b041a00540b7819b15160bac04e891e8337005428184f718d209ac01f819b123e08cc528419b802a140c27b8c6904d608cc31488e905f6066c1328e108337198401fc0150bd6104c01f8207034a31a400989a10336247c11b816f05d6085c13b81b113ba18a447482fb1401085e10d80150bd600fc10389a10336247c11b85cd0966111c01e83cb06de085c2d98571151d086e00a8413034a31a44d08207007e17ac0cd801512b2170448f8683100620145028a91043607e412e88e913ce18a212ec2fb04b9086e00a89590b821a0c4028a9113ce08cc2294217807a0a9c1708258842b115c5c08686841f08f409b4207802a268400a84130c12177c01f85eb13ba08320d2c3ef0349066e00a803f033617ac4ee89a0839b03ac101419b8336104c00a828303221d2c28d419b81d6066c06382330506080c131855f0ccd066e1f681a481df13dc25a80cd001620f2075c5df034900fe2098015007e177c304403f834a00fc209801507de178407581230506064428d80ef08fe0fb414c867e832305a41ad40ef807e073417683ec81d7104c01f81cd07de005407581890ac203ba075c41307de00fc0e680eb005e00540c88555041e04da0c8cbff0a3607c410d418598ce247a093c31b062e01aa075c02f01d503be5ff851a81d700fc0e680eb002a03bc2ab855f07da0bb45d78011024e319c0c2412783220042077c0ef07de00fc20980150cce18c40938555096a083c28d83270332085c0f8811e824f050c0cd8217024d07362e68203024603bc0e642038b9a111c52641cd897200f40be82030f89048e1698c1710e503be0e6856312c503ae0d28233007e083410a865d0ac611342af844706b60b4c13b83ed0182048c07580ef00d60e541038154842b08cc00a8667050609f431882d304ee09641078143033614ec1578127072a0852107c2d304ee12d411b891e841b08cc09b83290aae06744b141a5802a104c304411987ba247a01fc6e3007e104c00a811909ee07440d2891f05a20a1a0e8c125128506962ef8329026e0c442ab855506960a541634119807e104c2f580150c1202f44a5862881db084c1078666807f104c00a803f023218243e483ed0a36030407681890245046676a803f814e1234004841309c600542aa84b5097200441ca8457023200fc01341918a56247a01fc01118fe182401f85df026d0526181832a81f3006c03b8329026e0c6c18b827f00d603e434c869709aa180411c800b06da0d2207cc603088a199206cc3b3076a0742065c19b0291006e34b80cb00360a0c1ad8353031e083407c8667076e0b8406c40f986420e5c5c6806a81b3112c32e8aab00d5032e07c80cb0036081c0c880d900d506461418419031e0d6a07fca870d0903e60c8869909aa135c34b83e30196006c106801502aa0c8432d8659037a172c42e84bd0af603fc07c8387034906460c8801b1bb6002c220860307a1064600d836b07da0db41b4836707c20e6415f83210bb2182c141818100d603fc252819d03220d5a1ccc3db0029032e00d801519d21a6428786970c02002c37c836d0196394403988151c19032e042839901950f6e72880730bb22fd21ecc5f909de011c1b986f282d70a0c1e9406f80de2cd200dc2830d321a5c1ad814d06a626cc0c7816b00360b8419b43d383a60d6a0a6c28315ce383c1ad82a306a605340c7833687a308cc3bb43cf809e2d841678099108e238a1e0c20d13350ef62de86a087731f541048b40875f118c253823d093d0eb6258802a827f083409f43ab89ee2a221d3c05b1a810cee2d38d408537118c04280cb0536066c232833a873b183428e81368733066c19d43778a3a0caa1b8c4571586125a1afc7d50132211a1a6c0c50fa904262fa8a5d0f961dbc1ba85b907162dbc1a6810907590d3e1c483931c2e24521a6c5f50ecd0d2e3188d4e869308cc08341d98c1a01dc2b881d88403111c0fa85cd0aca0644100863116f20e0a0f3c5b1124d053e0a781e683d3053c0f44341829e) (ReplayFast.packedGroup 6 0xe440004033859e037c01f83270c1a0d641328283000216f42fa86871006202c3be864f084e050c2b484e30476260c259850309ee25640198c68807f1474192866f06b200fc0d085590ab61a1c401880f0f2e1b5c5808495021e260c22a8d2080af01940f08b1b06b20994141866f00020c9402b85bd0bea0c9c4c7860d01920a9c25c817d1306159c0a180a909c6109c5d68a970c9d0326193860d0bea16f44318959026612d44c1845702b60dd43f8864f084e15a42718bea814f00340f18126813f22244c180b300c635944ac403f8b7a00fc00040339bda00ca048c35506a6073c1d1406582d20d5202bc1e106b20a0c58d84af02b203cc048403f8b5e16cc1a34033851e0ca2006c00d11ca0034064803301c623a2019c0c9014e0b440828063001a004c07782eb036203c402b898f01be00cc25985cd088e00fc2d9802b0d0e0f24407802d1a8500ce4c782d101e201944ac8395178a076440789f7006604241a2403384ca00cc04f40f181160002077c013001a0324053810500c605bc06780ef000203c44ac84b3024a1734223848b043e080432f40f180c6032400680a7020a0b440b780cf06fe2f144018a05034a04ea077c0cf0bea16f471380e5900a2a4416d858c807f111c03b813f069600fc1928564814f029c44440e381362b9a053c00d096a033437c82fd090a04a407782590ab20c8c09b409f81e201dc11985c708161c1a006c0c900c6004400780e5002a067c0008013013e123411e84af014e0cac10982f1067e0bac15d800c813f039400a800100c616f400980c904de17d4008800f033e038c1248b851006203c402880b0f2e27dc3be8e8b0caa1a84213860d02be027c0c184b902860c9c1758ad282bf115c0af81370a3a2c0406988471c4a009a0afcda502b6235a071c015000216f413785f5001e067c713880b0efa195421380e3097231740af8189067e15b20afc5bd1c4e202c3be86a10c1a0b34137847902130bc419440e3802a00042fa8e27100a2a444018797001e067c0af8e8b124616f4713880b0efa1a84306826f0bea19544028a9110062814166800f06ea042421a85850ce60ca407182f705e21c5c540415f8f26253a0adc37508ae27bc5488b2f053e2aec20f400d9e0608540064109859a16f4340880d0ede201454889ef06ea056c0af810915620d842d886470751042616685bd02be04220bcc1fb127103960648011001e0584009801102f208f425780e482f3018c0648179035e256425c8b98835f0e6c1ba8395082a082410c836d0bb205dc000860d0e2a2e120bcc1851c2a05e44ac84b9007a05f46b081a1031209641758ed70002111c142834a82f3263c1cd85c106ea0e543438415100a2a440bc800103b208cc56d810682f3170412d868682e701dc119866682131a1440789f71cde0ff422b880513de2aec2de837503da056c14f85ed02f2280a064c1090192052614a82548213032448f8015021208f4107832b04c2052434a85c90771052648f8109041e07bc2f287bf0fa9042603188b314e603240a48011123e005400085bd0bea21cc0598915052a081408486950ffa0c4c4868173065604dc18885c900d6089410484490e7615a20b9c295040a018c28e832500d600ec2248173005616b433f846d0146103c5244173852a211c07b80d301462c046e58986821324544398015000216f414a84e303de2eb43c687970f9e042409b860d0bca0e9433f82c50146290a084c4e3052a081422b85bd0bea147419285551602343403580d30712211c2b8810919ba24341b7803b078503f618880fc8193247c4728011123e0054000814900c629cc43980b30b7a048c4688687100a27bc45985f5152235d41be837b101e1b5c0d188030f2e005413f890d035e245406f845717b22d0c087851d0192138c0d085d10d2a05cc2b441af91a212b41078699047a02cc2de8687101e1b5c0d1880513de200c3e7883909c607bc51787a3045e17441478365035e184c40b41498292247a13fc91f05ce02cc0a4400d802a08f42578213041e0cac2848261120e27a40064275897200f4769409f88ae00f425c851d1a1a12541c480d3055e157404f4215847a083c1958261120e0cb40cc82ae840b081417d4183831207c40be412589660eac09283830a06122a077c50301dd057e343880513de0dd4597815f042905ce21f860681970c440354057847a0ebc23184a7030609d40e884f70196159c02b817284eb087c107422f901e201436b89ef021e11dc0698af4842708f4107856704ea0caa0b0c19f1111052619f8698828b0c74035410187820b52076c3030012073c4bf8205153e0b0414e8149047a0402060c3590cde0c9419540bd83f615e2031c9a10d2e02f448c89a100c61bac3f581e3024e17cc4718c5f11060b3c17a870f1cda17840ea8803140a05143df87b280c70c3c06089ef100a018c4cf8c5f110603b40ea88e281db2b9c3d980991792211a031c063134202f448c80f90c721a5c34c894509ae16b433f40e184fe2782060c0e100c6268405e891901f224d442b828306b60a8c1a9818f01521ecc06080c70132220c0a7897d00be02242768bad0702238c05d82c501da084c6ea802881c3018c0b08b3d01c2267c5e484ed08de02f448c89a1175a2624396868512a60a8c11783ce81c3267c05e8919126a)) (q (ReplayFast.packedGroup 6 0x4dc0ce86310cc2319426a869880170014031803300062434005800d123e21cc118802a8077116414f86930ced00de1ba84ed0ae2297466e87c30f9a1f2c3e3866d08b2116c3a087310da62cd405b803b01a200da01dc0470852101201bc23f02a60b62001c0050066004c00680630006247c2ca85bd0bea20e45398873036600dc008803b122a2e144078805101a1b5c54887bd02e226fc4de88d1024605fc66b858701620d9201dc46309521cf401d83a7102900ee23184a907261cf42e7833a806f29cc43985950b7a17d401b8123108e1f5405181aa806f02cc27681b310220b743448b23122a147440280d30af627bc38c400f815213b40778587001e26f41b24003800a00040058873000600ec48f800100ee173413e80b9026e0bc40ce851d0c6201ac1a58661062a0c7c12f81df18ca234447684f101b20a2c48a8cab0021000e002891f000a000c015c0910021000e000800500c600cc1cd800b10e600340d985cd08de13b40598003052a081401b8915097a00ac5d681bd15061e44213806b0f7615341888376806f0a54102800501fa01ac3ea82d70b5a1efa001c873016613b42d981b3121220e4468812304761a1c5368803101e2014406880b06f60df43e786d713de1ef408a81a3038a11dc6098675004e1afc3cd81fb0005009e36d87ab006a14d403c854c801f06840db8157023e090411f80d3048a0dc2005ca73000b00cc009800d00c606e4175800b001e16f455180410b7a0bac0dc8005004e0b3401b88d70b7e1fcc515872c806f0a542d482f10fb5009e13785bd05d62d2a002c005004e32ec045400f80160034019801305d606e40318001001e00dc4ac85c1000a08cc03b80610bd617e42f88863128204643448b4b101e2034132826704da27dc3de86631e2e109c2a8822d030e21ea030c119000a170417581b90d12203c402880d101627dc54887bd058e3c5c2d882f110c61f5c47483270a3a153c273805500d100de000800f00160034031803300260bac0dc8061006e00142d98a6113ba210c11588790eb2280c407880d0bd611bc36b87bd0d2a06ec27187611a5500de000800f00c2003401981b9002601dc13e813705e214740ce81470c621d5c0b987bd084e1542007c00d00c6004c005800f046601dc13e81370d8a067431881730816113c01b80f313d1003e002892280170034031803300260bac0dc800f0b7a2a8c005804191120184045400b972a00f40078033002600340318065044a01ec00880cd06c612dc527807d0df211946b08041081a040c05085a7001501ee17581b909da16f43ed868105e2203440587bd0efa153c15083bc80cb1654031400f801a018c0198013001e019403d403b82460a54102803a80cb018c00680130066003c00085cd07360bac0dc803d014e004427680650bf2218c0478795030a23a407f8ab117da0be404d40a7807a173406682a706c612dc6b08041081a18c40f481e5043a017c2258a830f9208a41ea4065807a003c00085cd037213b406580770f2a0614032409b84ce09b406a40658d0a2abc4068f170f7a0bc41498a32801f00042e682eb03720194007801100c2026c2d989dd0eb217ac1328cb70d2a198428782868137173403b827d026e02e404d819d00d603c41a581df01b21502030c2d100c2048a007c2eb037211bc00784ed104a01840a8812317da2b8c07f82f104ca109c13e86690b6617ac06040658b9a00f40328011019a0a9c25b86f908ca12146b086311c9207a2032c03d0b9a13b405385eb0d2a023c03b827300c9023e27685b30d02201440687bd0aa611c4213836f011d029e01e85cd014e18c4065807704fa067409b40cb8b661a04402880d09e61ef41b78553084e023a053c03d0b9a08744a580770412032c13e82e1014d032e03b827d05c202e40a2408f87960eb41e2405995e608a2019c01300c6032c047805910e600cc2fa85bd020e004419e80cf15ce234407281d4820f032c02c8033011e21cc009800d00c6165408388d1021f0d7c57341078b7a17d40ea880b0efa046c08341098eda18f2083c1d510161df44028a9113de200c3cb8a05059e16f42fa890913b628e42c380b5121a15bc2ba8225069e048408381f90c1a0ae46f587a481c711ec0884059811e018c0658013001a0424000803f021e038c0918da504de17d4713831910161df41de8b0b13ba389c4028a91100628144ed8c15163e0162087c109000209bc008800f00c221bc713880f13ee38bc09a41098d32020c34b81c10c020742047c08f14e503ce13e83110b41023e0658013001a07c40a58ae7054629c41728da505120fac3a783e107da0b34179812b0fee1a14401880f100a203450289f713de1ef434c82b71c5a138c133808e8197247c5ca807a80771e543eb803b019503c623184a9057e0f3424340ef9942149c58040ed86f613ca064c4311a360e7432540c185d606e43448b4b101e2014406826704da27dc79084f30f7a051c1bd8a330aa6061c06a405985ee0162053ce75026d024634b8ce918c9019603b827d041604da019c91d0d3229dc34b400d801a00cc0f1812706aa024419385590d31015e34b8083145900fe03185bd000100ce0068033060603b4060403380c6003447480a70026019402b88890066263c11e832a80670b3c06f803f064e00cc4bf82c9050a) (ReplayFast.packedGroup 6 0xc0318031036613b405981a900de0414005846f0b661a04402880d13de1ef45f987090a9e115428e80350986009424e894e806b109c00185cd00530a0c526866906a6177c1308028804f002c03180271112010c07c4027801600c400180630012009c474803500e625644c785cd007a12c41138626804f002414180f900e229c41ad835311e21d3c1ae83ed07d60f843f286c3006e3ba412f885c8017000c23782370062009c082800b0082043c0914041816606cc2768685101e201440686d713de1ef4644400b800611bc11b81b309da018c05981a9122a041401a85710b661a04401880f100a20343e786d713de2a4400387bd14f6153c1be800b024601543ea8c8d164a2d02013c00308de08dc013403589da2f02019c0fb148100c60188dc900820042018c035006200cc0a68002806b000c018803300362a4a019c049008e018c2d980030ae200cc34088030f9e042c4028007152227bc5188a05016a015401a8ae71b4900d64a082cf006a081a024ca93008f018c021ca15129500ee0318b77129500c600180e7123e00cc0188da5069a2b9a018c00300c60754406876f100a2a44167880f1006036c5188a0500e6245441c8909020a00ec00880cf067a086c2318343121a0dbc20885c1006205d40c581a103d601b477688ed060a1c0c3f1895f1a16094412e403b8076000c03181d5100a2a444f7880300e624541678839069a010c48685c117820dd400380b51aca139405640438f2e0d3c53f8a31140a0c143818af702da0fea01dc0630006075440285b3000e15c454889ef100628c45028073122a0b3c41c890900aa02d401a88ed0faa11ac09e804a806b1a3c1828c9b12be342c0bc40338066222434c80830d2e0704714403382d600ae00180e7004f29cc13b400f85060d6c1a987eb031e0cdc02f814e801b0ba4001868f14621d0403187750d8e04c4198824d08c2024c43d812f1d31002e0d984ed01661b7a003c4eb0bf203b2002c00b0e1a2d52001c01300c6010c01a8001007e009c0018005001a003c2fa8349111223a40ea880510162a443be802b12b210c4003402b8bea0754405877d023606cc167894110c60e6c01589830066034c06f8085131d00d6001800500ee08cc14181010cc2102c30485c700b600d41ca400f804e000c00280630086003401d8001007e17d40078011019a011c4ac84310d0220144058a910efa001e125864b1282218c3ec858d00aa161c0468379000d011e11286d90d8609ec135400f8bea13b43408803101e201440687970e6227bc5488f2109e61ef40e2895906de0df41bd83c7131e2eb400783070a920a5c16f819705a5003e4ac803d10c62a2c007403b8076000a013c027000501164448dc91282218c015c2cf03aa200c4078805101a202c50286d713de2a443de877d0055010e0028003001a1a5c34c80f90826106c02b8607065204dc18d8279006b1efc1f640338d122014548880f0dae2c8c08980b1015600d42c386db0aea1afa015c5f50236276c46d858d0b0e02d42ba802b1bd6094412989c880571e9408480e3056e05ec23981870a9d002e00488dc800f15d40034005801a018c0018005005600cc0138889008623a400580491209010e1418303052a3304161820506b206340358089008a0b5c2f58042808b256411880110fb20bb40b384c0808716cc1a5860d13ce28241d2400b804e16cc44482831282218c0d98639054a0b3c14586871006203c40286d71522002c00883f10bd6010c4ac8047131e118c02284e315520dbc6e68488808b17e42d9857100320b3c343880d0f7a203c38886d71006095c05e804480870bbc0214045940a0ba40d98165008a1b04306804d00da10cc093805880170b3c2d9868710062814636880d0f7a20144f7880f0dae002c4ee4027804e0a043378127038e0d52024c307009101665988326809b0a2c1808930808b16d43e78741051615c40ee859d0b360a6c1cf82b30225010e2e686610cd20a14114802d077e0eec68c81148057000c031800d000a00cc015804f0d2e180405d85eb0d320a0c1a98127062e06d45c689dd059e383446b8231002100ae141802786b60d4c0eb8126801706cc2768de5105a02cc53d8045022a0df40268026800b00140328000800b000c00480630b6600140058571001a18e41ab885312b2218c4a088e9120a00dc145801110a2263c1c5815d0dd200ac2f880470f86200c021868711b20ab43498939011a1f62023c5f1071615c43e78095046a24dc02681fd1d6d00ae4a58062800b000c01d802b000900ee023835303960d5201bc28b05d216cc2b884ed06ea00ec01b85f90be2072405780b7127203444b581fb03ee1f32023c31b01c2049a020c33d0d31002e031800b00671654000402b801a1a5c34c84130672284c1f686068017000c01e80090506173402c8352800b074c1aa834107a5000e0068063002600cc0028003121a002c0158f23100a2a44020887314de00440d984310bea17040b888d102460f9c0ea84e309ce13bc401880d101628143de877d0aa2192c125851d0c1a0c9c17881e706de1d241a14041886217d42e088390e5a2014406880b15221ef43be87930236192c12580110c1a033437c80c9026e069c28e86cd0a961fbc2718d27025900ae486808100c5002e002800b123e000403b823304fa))) (q (q (ReplayFast.packedGroup 6 0x24e405f8c9a8017002c6e4800b12b200240038003000218e401f80630bea00340b08b85004a200c40582250f2e1df4007898f01be029400c8022801b078470a817c8017001c0ff8009000e0bd400080030c7200fc03185f503c61bac16582f1001a00540b082cf170a200c4028a0513de2a4477980250836002c47980c312be2bdc4a781f901ae05dc1b4829908d60a8c2d380a9018a08e438d8587016a0fcc1b2400b800218e420d86eb05e20b3c0018063170a200c5028ef3100a2a444f781e3059611bc01f85f5044a002c00f8023859e134c1c48222803f1f0447d808d05320a8c05480c51aea1c6c2c380b5035900560f181e114e22e7c1578a408013001c00180e7123e243400488d1002a07fc14a800301ce000431c8063170a200c40287971522007c3eb8847044a08240cc8023122a2fec07a8e0f02aa09841994023844a225c278805b04c20cd200fc0011b8a018a00ac00301ce09d446840098006039c48f800703fe018c00080030c7200fc152800902461a0c405877d10061e5c003816101ce24342fa8025044a0d3c00a8915014a037c11180198a5e1a9c5c9830b0c9a09c45614015800218e401f8683001f20145488803146200040018639007e018c2fa858710b615bc01340098006039c53940078006039c0008063001e001c48f895911d216540a04007801e001c00080630bea002400a8017052a2b9c00c894b108e026407b40199296211c0338032802f37f446e401580c600042fa8009009e005c00a8da5052a2b9c062894b01ed005e004800100c617d402780151b4a2b9c062894b00ce290200ac0010c7200fc03185f507fe1a02004c0091979001e007800301ce234414a8a7304ee001c12a8010800f000403185f50c7200fc001868110161df408d880314621f3c3cb880501ce20e44848017000e005448a852501ba388200ac2950006039c484800100c6123401182f101d21dd43b2838d1a460ee2007c0010c7200fc031800f12b201140018073131e25044318018801f00bc016800300e6005400f800f12f1007e00f884b14261d3a010c6151bd5007e00080630bea252c1528001000618e401f80630bea013c0ea82cf1006203c402880b140a28c406d8a910efa161c08d856f0aea1bec00f88f3042e23e200fc95f1856058a00ac02f0006000431c803f0d02200c4078a050dae005400f8021104a0af416788351dea301a017ca71000601cc1ae874f14821f0400cc019030100b60018073054a039c0008639007e018c48f89091072243448a8a7304ee075403f8217002a0042015caeb1e1a154417881a106a100a60008639007e1f440314027895a047428f402580ca000200dc0010006018c2b982e2803300040018639007e018c2fa89dd0272362c13482710f861f1c3e78a310fe62f7c57782a9085a23da00ac063000217d431c803f00061a044028a910b62005c405877d0236001c4018a3110b630544198c2f00a623f2007ca130f810036000863900ad002e11284ad0726225c10884068003000400580150006039c15880270016000c07382b10032018c00a800f0022006c4ac85c1013a241400682cf05160c140cd81f30842263a00cc00b002a000c07382b1001e004400d8959001a02741418191151624144a0886300c615c42d98019004a23a400586e2804b1a3c167828b060a1a1c0f98803140a1d040158af70de235e426880d70d95006e00580150006111c1018075039a12cc3e485df03ea15941c181cf071e0cba007c00b0006039c158801505060644006800f00360094013c6e311d10096031895906ea1704059803880370274141844705fe080c03a85cb06b203ac1908569033a0cda007c00b0006039c1588283032200340598015013a2414347894110c6018c2b885b3001e23a414a801b12b2006401283d70c46263c0ca838b04421cdc121809705222212012c06306ea01b402f819505e2009400180630f861f2c3a086d300a219d46f440259552018a00dc283032202cc03a85cd032617ac0ca8359153e2a640d080d3005a043438289e6801f018c2d9846f00061a3c0828015059e0a2c182868703e6200c4c78a31013e111c1018087095a18342c78564801b000c00580e7056200bc0b0400b8002009c082800b0062000c0128035001a006c4c188e90b96211c3ec80c703b62d5a006cdc9000606cc03185b30d0220343de8d710ae2200c3e7810b100a2a4440787111462202c14181050052003c5738011022e0d4c0638cd905e229041ae8c1100aa0aac163800c806b041400182a5001e3722014c5cd050600a41ad83530896063c0a740258016000c0738011004a052446840258006039c48f89090016004401880270366018c167807303aa2454401880f101a202c231874114621b5c3de8035049e2434163802511da0a5c2d38d410d62098a012c2e9004900d600181b300c6075440687bd1ae22014548880f0dae200c502880b00e624541678839121200442b885b3006a00dc48682c70faa091c02a803b011a24043ba84e3051a07ec230854f06621a9415a403788c6083201ac749002100ae3478308804f002c0018011005600165138a13061a1be4002836700e6121c25587c0804b1c0c14581c30fc6148412688b68017018c0188003004e02cc037800b00820b3c012801b12b2172c4744025804e) (ReplayFast.packedGroup 3 0x247c005805c801f00040018639007e0084031400d90161df44028a9110061f3c00080030c7200fc03185f50741002e03180010c7200fc3e880068013000c0738007005200445398149000609dc073891f000218e403185f5000e3c8c405877d19ce106c01f84310c96183c1258655023620343b78803146220e448480290022203c468812300e6036c6d086ef08c60ea4775837311da2bac381400780160024003895911d200940a040078012002c00380010c7200fc00180630bea00542f986eb02c220c44698da5002e0bc43f58b850166233c401880510161a3c174874113de2a4400d86f10e3635d41be837b132e)) (q (ReplayFast.packedGroup 2 0x20343b7801d00c600042fa800700063c8c40281bf0c7200fc548800d000a002c0b88016801b018c00085f5000e3c8c40281bf0021002e03180010bea10c431c803f00063c8c405877d0caa0994325860f001e046c4028a910b6220343de876f100628c4006880f00e60b3c06d8ee10055002600180e70012) (ReplayFast.packedGroup 1 0x98007000200a46e44001800218e401f80030d0220140038063000217d40df81fe8007002400380010c7200fc0318f230862))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h58 h59 h60 h62 h64 h82 h84 h90 h92 h94 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z940 u20 20),(R u37 Z1914 37),Z2781⟩,⟨⟨Z360,Z3953,Z360,Z360⟩,(R u84 Z1225 84),Z2161,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1564,Z2365,Z3432⟩,⟨⟨(R u7 Z720 7),Z4136,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1735,(R (R Z2537 u81 81) u114 114),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,(R u101 (R u71 Z1997 71) 101),Z2832⟩,⟨⟨(R u65 Z427 65),Z3972,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u90 (R u82 Z1322 82) 90),(R Z2220 u123 123),Z3225⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,Z1590,Z2385,Z3486⟩,⟨⟨Z758,(R (R Z4156 u62 62) u114 114),Z758,Z758⟩,Z1824,Z2633,Z3737⟩⟩,⟨⟨⟨Z247,Z3914,Z247,Z247⟩,(R Z1102 u18 18),Z2049,Z2866⟩,⟨⟨(R u90 Z469 90),(R Z4009 u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1389 u92 92) u123 123),(R Z2274 u124 124),Z3321⟩,⟨⟨Z637,(R Z4099 u62 62),Z637,Z637⟩,Z1614,Z2430,Z3589⟩,⟨Z778,Z1865,(R u60 Z2661 60),Z3767⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3932,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2086,(R Z2907 u128 128)⟩,⟨⟨Z509,Z4043,Z509,Z509⟩,(R (R Z1497 u94 94) u125 125),(R Z2325 u125 125),Z3372⟩,⟨⟨Z673,Z4116,Z673,Z673⟩,(R u37 (R u1 Z1672 1) 37),Z2474,Z3635⟩,⟨Z803,(R u101 Z1890 101),(R u101 Z2732 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z952 84),(R u101 Z1933 101),(R (R Z2804 u86 86) u114 114)⟩,⟨⟨(R u71 Z369 71),(R Z3958 u62 62),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,(R Z2168 u122 122),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z548,Z4065,Z548,Z548⟩,Z1569,Z2369,Z3439⟩,⟨⟨Z728,(R Z4141 u114 114),Z728,Z728⟩,Z1765,(R (R Z2565 u18 18) u58 58),Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z2022,Z2839⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,Z1346,Z2251,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4085,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1597,Z2392,Z3506⟩,⟨⟨Z764,Z4161,Z764,Z764⟩,(R Z1839 u44 44),(R Z2644 u123 123),Z3750⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3920,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),Z2055,Z2878⟩,⟨⟨(R u90 Z478 90),(R Z4013 u86 86),(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1393 u123 123),(R u37 Z2284 37),Z3325⟩,⟨⟨(R Z649 u69 69),Z4103,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1629 u64 64),Z2437,Z3601⟩,⟨Z788,Z1869,(R u84 Z2680 84),Z3780⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3938,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1186,(R u121 Z2102 121),(R Z2911 u128 128)⟩,⟨⟨Z519,(R Z4048 u62 62),Z519,Z519⟩,Z1508,Z2336,Z3385⟩,⟨⟨Z678,Z4122,Z678,Z678⟩,(R u101 (R u65 Z1698 65) 101),(R Z2485 u128 128),Z3651⟩,⟨Z808,(R u101 Z1896 101),(R u101 Z2745 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 (R u82 Z999 82) 84),(R u101 Z1938 101),Z2811⟩,⟨⟨(R u1 Z392 1),Z3964,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),Z2185,(R u57 Z3123 57)⟩,⟨⟨(R Z570 u44 44),Z4069,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1581,Z2373,Z3458⟩,⟨⟨(R u71 Z740 71),Z4146,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1791,Z2597,Z3710⟩⟩,⟨⟨⟨Z159,Z3905,Z159,Z159⟩,(R (R (R Z1074 u69 69) u81 81) u86 86),Z2028,Z2850⟩,⟨⟨Z451,(R Z4001 u86 86),Z451,Z451⟩,Z1355,Z2258,(R Z3237 u59 59)⟩,⟨⟨Z609,Z4089,Z609,Z609⟩,Z1602,Z2404,Z3534⟩,⟨Z770,(R Z1844 u44 44),Z2648,Z3755⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3924,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1148 7),Z2060,(R Z2883 u64 64)⟩,⟨⟨(R Z488 u66 66),Z4035,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u60 Z1413 60),(R u37 Z2294 37),Z3333⟩,⟨⟨Z653,Z4107,Z653,Z653⟩,(R (R Z1653 u92 92) u94 94),(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z795,(R u37 Z1875 37),Z2700,Z3786⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3944,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1198,Z2126,(R u57 Z2926 57)⟩,⟨⟨Z525,Z4052,Z525,Z525⟩,Z1553,Z2347,Z3397⟩,⟨⟨(R Z701 u94 94),(R Z4128 u62 62),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1723,(R u57 Z2490 57),Z3661⟩,⟨(R u1 Z827 1),(R u101 (R Z1904 u69 69) 101),Z2760,Z3827⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3881,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u84 (R u82 Z1009 82) 84),(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨(R u65 Z415 65),Z3968,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 (R u90 Z1271 90) 121),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z581,(R Z4073 u114 114),Z581,Z581⟩,Z1585,Z2379,Z3472⟩,⟨⟨(R u71 Z748 71),(R Z4151 u62 62),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1817,Z2613,Z3719⟩⟩,⟨⟨⟨Z185,Z3909,Z185,Z185⟩,(R Z1097 u18 18),Z2033,Z2859⟩,⟨⟨(R Z461 u26 26),(R Z4005 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1365 u59 59),Z2267,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z626,Z4093,Z626,Z626⟩,Z1606,Z2414,Z3551⟩,⟨Z774,Z1852,Z2653,Z3759⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3928 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2888⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,Z1472,(R u101 Z2311 101),Z3351⟩,⟨⟨Z664,(R Z4112 u62 62),Z664,Z664⟩,(R (R Z1657 u92 92) u128 128),Z2465,Z3619⟩,⟨Z799,(R u37 Z1882 37),(R u37 Z2716 37),Z3795⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3948,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1207 u20 20),(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,Z1559,Z2358,Z3417⟩,⟨⟨(R u7 Z710 7),Z4132,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1728,(R u57 Z2503 57),Z3668⟩,⟨Z917,(R u37 Z1908 37),Z2772,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z942 u20 20),(R u37 Z1915 37),Z2793⟩,⟨⟨(R u71 Z362 71),(R Z3954 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1226 84),(R Z2164 u122 122),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z545,Z4061,Z545,Z545⟩,Z1565,Z2366,Z3433⟩,⟨⟨(R u7 Z722 7),(R Z4138 u62 62),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1749,Z2544,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R u65 Z428 65),Z3973,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z2221 u123 123),Z3226⟩,⟨⟨(R Z595 u92 92),Z4080,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1592,Z2386,Z3500⟩,⟨⟨Z759,(R Z4157 u114 114),Z759,Z759⟩,Z1825,Z2639,Z3742⟩⟩,⟨⟨⟨Z261,Z3915,Z261,Z261⟩,Z1129,Z2051,Z2869⟩,⟨⟨Z470,(R Z4010 u86 86),Z470,Z470⟩,(R (R Z1390 u92 92) u123 123),(R Z2275 u124 124),Z3322⟩,⟨⟨Z644,(R Z4100 u62 62),Z644,Z644⟩,Z1620,Z2432,Z3593⟩,⟨Z779,Z1866,(R u60 Z2664 60),Z3775⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3935 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,(R u121 Z2093 121),Z2908⟩,⟨⟨Z512,(R Z4044 u114 114),Z512,Z512⟩,(R (R Z1498 u94 94) u125 125),Z2329,Z3373⟩,⟨⟨Z674,Z4118,Z674,Z674⟩,(R u37 (R u1 Z1677 1) 37),Z2476,Z3644⟩,⟨Z804,(R u101 Z1891 101),(R u101 Z2736 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u101 Z1934 101),(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R u71 Z370 71),Z3959,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),(R Z2169 u122 122),(R u57 Z3116 57)⟩,⟨⟨Z557,Z4066,Z557,Z557⟩,Z1571,Z2370,Z3443⟩,⟨⟨(R u71 Z733 71),Z4142,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1773,(R (R Z2566 u18 18) u58 58),Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1044 u5 5),Z2023,Z2841⟩,⟨⟨Z441,(R Z3978 u62 62),Z441,Z441⟩,Z1347,Z2253,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,Z1598,Z2394,Z3519⟩,⟨⟨Z765,(R Z4163 u62 62),Z765,Z765⟩,(R Z1840 u44 44),(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3921,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),Z2056,(R Z2880 u64 64)⟩,⟨⟨Z479,(R (R Z4015 u62 62) u86 86),Z479,Z479⟩,Z1400,(R u37 Z2287 37),Z3327⟩,⟨⟨(R Z650 u69 69),Z4104,(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1630 u64 64),(R (R Z2456 u44 44) u64 64),Z3602⟩,⟨Z790,Z1870,(R u84 Z2683 84),Z3782⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1191,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨Z520,Z4049,Z520,Z520⟩,Z1514,Z2340,Z3386⟩,⟨⟨Z685,Z4123,Z685,Z685⟩,(R u101 (R u65 Z1703 65) 101),(R Z2486 u128 128),Z3653⟩,⟨Z809,(R u101 Z1898 101),Z2753,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 (R u82 Z1000 82) 84),(R u101 Z1939 101),Z2813⟩,⟨⟨(R u1 Z396 1),Z3965,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1254 57),(R (R Z2191 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R Z571 u44 44),Z4070,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1582,Z2374,Z3465⟩,⟨⟨(R u71 Z742 71),(R Z4147 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1799,Z2600,Z3712⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3906,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1078,Z2029,Z2855⟩,⟨⟨Z453,(R Z4002 u86 86),Z453,Z453⟩,Z1358,Z2260,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z620 u5 5),Z4090,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1603,Z2406,Z3545⟩,⟨Z771,Z1845,(R u60 Z2649 60),Z3756⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3925,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1149 7),Z2061,(R Z2884 u64 64)⟩,⟨⟨Z493,Z4036,Z493,Z493⟩,Z1447,Z2299,Z3337⟩,⟨⟨Z657,(R Z4108 u114 114),Z657,Z657⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨Z796,(R u37 Z1876 37),(R u37 Z2703 37),Z3787⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3945,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1202,Z2135,(R u57 Z2927 57)⟩,⟨⟨Z526,Z4053,Z526,Z526⟩,Z1554,(R Z2353 u62 62),Z3410⟩,⟨⟨(R Z703 u94 94),(R Z4129 u62 62),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1724,(R u57 Z2493 57),Z3663⟩,⟨(R u1 Z828 1),Z1905,Z2765,Z3828⟩⟩⟩,⟨⟨⟨⟨Z88,Z3882,Z88,Z88⟩,(R u84 (R u82 Z1012 82) 84),(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R u65 Z418 65),Z3969,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1274 121),Z2197,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z583,Z4074,Z583,Z583⟩,Z1586,Z2380,Z3477⟩,⟨⟨(R u71 Z749 71),Z4152,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1818,(R Z2615 u59 59),Z3722⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3910,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1098 u18 18),Z2034,Z2860⟩,⟨⟨(R Z464 u26 26),(R Z4006 u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,(R Z1366 u59 59),(R Z2270 u124 124),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z628,Z4094,Z628,Z628⟩,Z1608,Z2415,Z3572⟩,⟨Z775,Z1857,(R u60 Z2655 60),Z3760⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3929,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2889⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,Z1473,(R u101 Z2313 101),Z3352⟩,⟨⟨Z665,Z4113,Z665,Z665⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2468,Z3620⟩,⟨Z800,(R u37 Z1885 37),(R u37 Z2719 37),Z3801⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3949,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1213 84),(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z535,Z4057,Z535,Z535⟩,Z1560,Z2359,Z3424⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1729,(R u57 Z2506 57),Z3670⟩,⟨Z932,(R u37 Z1910 37),(R Z2774 u62 62),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z948 84),Z1931,(R (R Z2801 u86 86) u114 114)⟩,⟨⟨(R u71 Z365 71),Z3955,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1227 84),(R Z2166 u122 122),(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z546,(R Z4063 u62 62),Z546,Z546⟩,Z1566,Z2367,Z3436⟩,⟨⟨(R u7 Z723 7),Z4139,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1761 u66 66) u114 114),(R Z2562 u58 58),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1030,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨(R u65 Z431 65),(R Z3974 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1341,(R Z2222 u123 123),Z3227⟩,⟨⟨(R Z596 u92 92),Z4083,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1594,Z2388,Z3501⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,Z1831,(R Z2641 u123 123),Z3743⟩⟩,⟨⟨⟨Z264,Z3916,Z264,Z264⟩,(R u7 Z1132 7),Z2053,Z2871⟩,⟨⟨(R u90 Z472 90),(R (R Z4011 u86 86) u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2278 37),Z3323⟩,⟨⟨(R Z646 u69 69),Z4101,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1627,Z2434,Z3596⟩,⟨Z780,Z1867,(R Z2670 u20 20),Z3776⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3936 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u121 Z2096 121),(R Z2909 u128 128)⟩,⟨⟨Z514,Z4045,Z514,Z514⟩,Z1502,Z2330,Z3382⟩,⟨⟨Z675,(R Z4120 u114 114),Z675,Z675⟩,(R u37 (R u1 Z1678 1) 37),(R Z2482 u128 128),Z3645⟩,⟨Z805,(R u101 Z1892 101),(R u101 Z2738 101),Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3863,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R Z969 u81 81),(R u101 Z1936 101),Z2806⟩,⟨⟨Z387,(R Z3961 u86 86),Z387,Z387⟩,(R u57 Z1250 57),Z2170,(R u57 Z3117 57)⟩,⟨⟨(R Z568 u44 44),Z4067,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1572,Z2371,Z3449⟩,⟨⟨(R u71 Z736 71),Z4143,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1787,(R (R Z2567 u18 18) u58 58),Z3707⟩⟩,⟨⟨⟨Z141,(R Z3901 u86 86),Z141,Z141⟩,(R Z1049 u5 5),Z2025,Z2843⟩,⟨⟨Z444,Z3979,Z444,Z444⟩,Z1349,Z2254,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z602,Z4087,Z602,Z602⟩,Z1600,Z2395,Z3524⟩,⟨⟨Z768,Z4164,Z768,Z768⟩,(R Z1842 u44 44),(R Z2646 u123 123),Z3753⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3922,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u7 Z1145 7),Z2057,(R Z2881 u64 64)⟩,⟨⟨(R u90 Z482 90),(R Z4016 u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u60 Z1401 60),(R u37 Z2290 37),Z3328⟩,⟨⟨(R Z651 u69 69),Z4105,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1631 u64 64),(R Z2457 u44 44),Z3604⟩,⟨Z791,(R u37 Z1873 37),(R u84 Z2692 84),Z3783⟩⟩,⟨⟨⟨Z334,(R Z3941 u86 86),Z334,Z334⟩,Z1196,Z2112,(R u57 Z2924 57)⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,(R (R Z1523 u26 26) u62 62),Z2342,Z3388⟩,⟨⟨Z691,Z4124,Z691,Z691⟩,(R u101 (R u65 Z1704 65) 101),(R Z2487 u128 128),Z3656⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),Z2754,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1002 84),(R u101 Z1940 101),Z2815⟩,⟨⟨(R u1 Z401 1),Z3966,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 (R u90 Z1265 90) 121),(R (R Z2193 u44 44) u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z572 u44 44),Z4071,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1583,Z2375,Z3467⟩,⟨⟨(R u71 Z745 71),Z4148,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1813,Z2604,Z3713⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3907,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1091,Z2030,Z2856⟩,⟨⟨Z455,(R Z4003 u86 86),Z455,Z455⟩,(R Z1363 u59 59),Z2262,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z621 u5 5),(R Z4091 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1604,Z2408,Z3548⟩,⟨Z772,Z1849,Z2650,Z3757⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3926,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1163 71),Z2064,(R Z2885 u64 64)⟩,⟨⟨Z494,Z4037,Z494,Z494⟩,Z1469,(R u101 Z2304 101),Z3338⟩,⟨⟨Z659,Z4109,Z659,Z659⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2462,Z3616⟩,⟨Z797,(R u37 Z1879 37),(R u37 Z2710 37),Z3789⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3946,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1203 u20 20),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1557,(R Z2354 u62 62),Z3413⟩,⟨⟨(R Z704 u94 94),Z4130,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1726,(R u57 Z2497 57),Z3665⟩,⟨(R u1 Z830 1),(R u37 Z1906 37),Z2766,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨(R u65 Z422 65),Z3970,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1277 121),(R Z2217 u123 123),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z590,Z4075,Z590,Z590⟩,Z1588,Z2382,Z3479⟩,⟨⟨(R u71 Z751 71),(R Z4153 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1819,(R Z2616 u59 59),Z3724⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3912,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1099 u18 18),Z2035,Z2862⟩,⟨⟨(R Z465 u26 26),(R Z4007 u86 86),(R Z465 u26 26),(R Z465 u26 26)⟩,(R Z1367 u59 59),(R Z2272 u124 124),Z3318⟩,⟨⟨Z631,Z4095,Z631,Z631⟩,Z1609,Z2418,Z3575⟩,⟨Z776,Z1858,(R u60 Z2658 60),Z3762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3930,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z2901⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,(R (R Z1495 u94 94) u125 125),(R u101 Z2317 101),Z3353⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,Z1659,Z2470,Z3632⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),Z2722,Z3806⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3951,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1215 84),(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,Z1562,Z2361,Z3425⟩,⟨⟨(R u7 Z714 7),(R Z4134 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1732,Z2511,Z3674⟩,⟨Z935,(R u37 Z1912 37),(R Z2777 u62 62),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z950 84),(R u101 Z1932 101),(R (R Z2802 u86 86) u114 114)⟩,⟨⟨(R u71 Z368 71),Z3956,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1228,(R Z2167 u122 122),(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60)⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,Z1568,Z2368,Z3437⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1763 u66 66) u114 114),(R (R Z2563 u18 18) u58 58),Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,Z2011,Z2837⟩,⟨⟨Z436,Z3975,Z436,Z436⟩,Z1344,Z2250,Z3231⟩,⟨⟨(R Z597 u92 92),Z4084,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1595,Z2389,Z3505⟩,⟨⟨Z762,(R Z4160 u62 62),Z762,Z762⟩,Z1837,(R Z2642 u123 123),Z3746⟩⟩,⟨⟨⟨Z267,Z3919,Z267,Z267⟩,(R u7 Z1135 7),Z2054,Z2875⟩,⟨⟨(R u90 Z476 90),(R Z4012 u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2281 37),Z3324⟩,⟨⟨(R Z647 u69 69),Z4102,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1628 u64 64),Z2435,Z3599⟩,⟨Z787,Z1868,Z2679,Z3778⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3937,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,(R u121 Z2100 121),(R Z2910 u128 128)⟩,⟨⟨Z515,Z4046,Z515,Z515⟩,Z1503,Z2333,Z3384⟩,⟨⟨Z677,(R Z4121 u114 114),Z677,Z677⟩,(R u101 (R u65 Z1692 65) 101),(R Z2484 u128 128),Z3649⟩,⟨Z806,(R u101 Z1895 101),(R u101 Z2742 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 (R u82 Z997 82) 84),(R u101 Z1937 101),Z2808⟩,⟨⟨(R u1 Z389 1),Z3963,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),Z2181,(R u57 Z3118 57)⟩,⟨⟨(R Z569 u44 44),Z4068,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1580,Z2372,Z3452⟩,⟨⟨(R u71 Z739 71),(R Z4145 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1788,Z2594,Z3708⟩⟩,⟨⟨⟨Z156,(R Z3902 u86 86),Z156,Z156⟩,(R (R (R Z1072 u69 69) u81 81) u86 86),Z2026,Z2847⟩,⟨⟨Z447,(R Z4000 u86 86),Z447,Z447⟩,Z1353,Z2256,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z605,Z4088,Z605,Z605⟩,Z1601,Z2401,Z3527⟩,⟨⟨Z769,(R Z4167 u62 62),Z769,Z769⟩,(R Z1843 u44 44),Z2647,Z3754⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3923,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),Z2059,Z2882⟩,⟨⟨(R u90 Z485 90),Z4034,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u60 Z1404 60),(R u37 Z2291 37),Z3331⟩,⟨⟨Z652,Z4106,Z652,Z652⟩,(R Z1632 u64 64),(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨Z794,(R u37 Z1874 37),(R (R Z2694 u114 114) u124 124),Z3784⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3943,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1197,Z2117,(R u57 Z2925 57)⟩,⟨⟨Z523,Z4051,Z523,Z523⟩,(R (R Z1525 u26 26) u62 62),Z2344,Z3390⟩,⟨⟨(R Z699 u94 94),Z4125,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1712,Z2488,Z3658⟩,⟨(R u1 Z825 1),(R u101 Z1901 101),Z2757,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 (R u82 Z1008 82) 84),(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨Z410,Z3967,Z410,Z410⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z574,Z4072,Z574,Z574⟩,Z1584,Z2377,Z3469⟩,⟨⟨(R u71 Z746 71),Z4149,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1814,Z2606,Z3716⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3908,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1092,Z2031,Z2858⟩,⟨⟨Z458,(R Z4004 u86 86),Z458,Z458⟩,(R Z1364 u59 59),Z2264,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z624 u5 5),(R Z4092 u114 114),(R Z624 u5 5),(R Z624 u5 5)⟩,Z1605,Z2411,Z3550⟩,⟨Z773,Z1851,(R u60 Z2652 60),Z3758⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3927 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2886⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,Z1470,(R u101 Z2307 101),Z3339⟩,⟨⟨Z663,Z4110,Z663,Z663⟩,(R (R Z1656 u94 94) u128 128),Z2463,Z3618⟩,⟨Z798,(R u37 Z1880 37),(R u37 Z2712 37),Z3791⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3947,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1205 u20 20),(R (R Z2140 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,Z1558,Z2356,Z3415⟩,⟨⟨Z705,Z4131,Z705,Z705⟩,Z1727,(R u57 Z2499 57),Z3666⟩,⟨(R Z833 u18 18),(R u37 Z1907 37),Z2769,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2830⟩,⟨⟨(R u65 Z424 65),Z3971,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),(R Z2219 u123 123),Z3211⟩,⟨⟨(R Z593 u92 92),(R Z4077 u62 62),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1589,Z2383,Z3483⟩,⟨⟨Z754,(R Z4154 u114 114),Z754,Z754⟩,Z1822,(R Z2618 u59 59),Z3733⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3913,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1101 u18 18),Z2048,Z2863⟩,⟨⟨Z467,(R Z4008 u86 86),Z467,Z467⟩,(R Z1388 u92 92),(R Z2273 u124 124),Z3319⟩,⟨⟨Z635,Z4096,Z635,Z635⟩,Z1611,Z2420,Z3578⟩,⟨Z777,Z1862,Z2659,Z3763⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3931,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R Z2906 u128 128)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R (R Z1496 u94 94) u125 125),(R u101 Z2320 101),Z3359⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3633⟩,⟨Z802,(R u101 Z1889 101),(R u101 Z2729 101),Z3810⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3952,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,Z2144,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z540,(R Z4059 u114 114),Z540,Z540⟩,Z1563,Z2362,Z3427⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1734,(R u121 Z2525 121),Z3675⟩,⟨(R Z938 u20 20),(R u37 Z1913 37),(R Z2778 u62 62),Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
