import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2470728 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 15772459235) (lf 13087637548)) (node (lf 1433745) (lf 106115691405471) (lf 17248886993) (lf 14362001487)) (node (lf 120409073885339) (lf 114912455614601) (lf 3326223) (lf 120409073885339)) (node (lf 335877) (lf 9076798002144061472918) (lf 13422362631) (lf 335877))) (node (node (lf 1122437) (lf 106114751783081) (lf 57181517430822) (lf 14362787926)) (node (lf 10805715085) (lf 1581121) (lf 17114783975) (lf 139653010145376)) (node (lf 10805829787) (lf 1794243) (lf 3350935) (lf 10805829787)) (node (lf 127005875298467) (lf 15101272217) (lf 92369177608216) (lf 127005875298467))) (node (node (lf 22541666230281) (lf 1107989974287311014) (lf 7047028777) (lf 12885450816)) (node (lf 1286277) (lf 9445602264933595480224) (lf 8523595838) (lf 1286277)) (node (lf 18143888220177) (lf 53331750363153) (lf 3342685) (lf 18143888220177)) (node (lf 8560118009301034123400) (lf 191321466421276) (lf 94568469331996) (lf 8560118009301034123400))) (node (node (lf 7379454317793297612932) (lf 1126004373065261210) (lf 1126030764498763946) (lf 14362894422)) (node (lf 48380659310614) (lf 15369609413) (lf 3195139) (lf 48380659310614)) (node (lf 123705863954585) (lf 14430134419) (lf 10469212167) (lf 123705863954585)) (node (lf 96768634470540) (lf 8265145767599913156766) (lf 12483625000) (lf 96768634470540)))) (node (node (node (lf 1204357) (lf 1450033) (lf 15772442787) (lf 117659287601196)) (node (lf 1433759) (lf 140200686117047) (lf 140753462165680) (lf 15301640271)) (node (lf 1286173) (lf 8560262138234951729288) (lf 3326231) (lf 1286173)) (node (lf 827397) (lf 5973401673) (lf 1695879) (lf 827397))) (node (node (lf 1105927) (lf 97318390276241) (lf 8781695141208057757862) (lf 17047142526)) (node (lf 11879587985) (lf 106115691421873) (lf 16577781943) (lf 11879587985)) (node (lf 10671579287) (lf 13758931085) (lf 3342663) (lf 10671579287)) (node (lf 3288670247) (lf 1794139) (lf 105563317338136) (lf 3288670247))) (node (node (lf 79790579942186610048679940) (lf 1107989974220062870) (lf 15638257865) (lf 13893107776)) (node (lf 1252017190694215686) (lf 565315) (lf 9445881521099734106302) (lf 1252017190694215686)) (node (lf 53328528777233) (lf 15101206733) (lf 3318163) (lf 53328528777233)) (node (lf 102815948431523) (lf 53332690001951) (lf 10469531676) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 200118230614060) (lf 15302418532)) (node (lf 10268893321) (lf 1630279) (lf 3293443) (lf 10268893321)) (node (lf 123705863938193) (lf 14497235140) (lf 11543085063) (lf 123705863938193)) (node (lf 3288719399) (lf 6510338129) (lf 109962437656616) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 35737416605713) (lf 127558718603460) (lf 139649520484396)) (node (lf 3288473613) (lf 105015911309471) (lf 140753059315888) (lf 17046683727)) (node (lf 12684861595) (lf 876635) (lf 3211559) (lf 12684861595)) (node (lf 1324083581899038726) (lf 6510288921) (lf 15033491552) (lf 1324083581899038726))) (node (node (lf 581639) (lf 11879686289) (lf 1908841) (lf 13423296584)) (node (lf 1269907) (lf 106115557171377) (lf 17114816699) (lf 1269907)) (node (lf 14966579351) (lf 647239) (lf 3260747) (lf 14966579351)) (node (lf 97318121824393) (lf 14967070875) (lf 10201194520) (lf 97318121824393))) (node (node (lf 110511187370117) (lf 106115288604825) (lf 15638241449) (lf 126456722931776)) (node (lf 100615985504407) (lf 1728707) (lf 9408965512754617893054) (lf 100615985504407)) (node (lf 53330676293657) (lf 123709085524113) (lf 3244399) (lf 53330676293657)) (node (lf 129205167022243) (lf 105784551419033653416149022) (lf 13892812828) (lf 129205167022243))) (node (node (lf 918820095555379332) (lf 105565801250972) (lf 13503516619794991923246) (lf 17047249022)) (node (lf 119307280507017) (lf 7896134315035445444742) (lf 3227913) (lf 119307280507017)) (node (lf 123708011454617) (lf 51682952798230) (lf 1523719) (lf 123708011454617)) (node (lf 7449468967) (lf 123709622460577) (lf 123156577386536) (lf 7449468967)))) (node (node (node (lf 873787397950718084) (lf 11215908654132681342992) (lf 15571132612) (lf 1597622)) (node (lf 3288604689) (lf 140200551833775) (lf 2056419) (lf 126458199326806)) (node (lf 4228128799) (lf 1794253) (lf 3244337) (lf 4228128799)) (node (lf 100617059377319) (lf 14564384921) (lf 15436144742) (lf 100617059377319))) (node (node (lf 1630343) (lf 12953460881) (lf 7047274537) (lf 15033909344)) (node (lf 1286291) (lf 141300197630113) (lf 2089087) (lf 1286291)) (node (lf 35736342749213) (lf 1695943) (lf 3293521) (lf 35736342749213)) (node (lf 828759099802173576) (lf 794715) (lf 125354526933016) (lf 828759099802173576))) (node (node (lf 110512261243017) (lf 105015911211163) (lf 1925227) (lf 1695811)) (node (lf 7895918115861830975622) (lf 13758963909) (lf 17248821441) (lf 7895918115861830975622)) (node (lf 87046201075363972919820304) (lf 1761491) (lf 3187075) (lf 87046201075363972919820304)) (node (lf 401453) (lf 123710025195679) (lf 126454307012636) (lf 401453))) (node (node (lf 385055) (lf 1432179870104141854) (lf 17114718439) (lf 123158724870216)) (node (lf 7969822190145161576584) (lf 3837319128084159971396) (lf 3211535) (lf 7969822190145161576584)) (node (lf 11476983971) (lf 9076798002144061571270) (lf 548871) (lf 11476983971)) (node (lf 16040468655) (lf 1153045214564843680) (lf 12215222316) (lf 16040468655))))) (node (node (node (node (lf 548869) (lf 16040452263) (lf 15369789603) (lf 109962706092076)) (node (lf 1695889) (lf 140200686117051) (lf 17248886961) (lf 14362992726)) (node (lf 120409073901723) (lf 8560262142083443769540) (lf 3211543) (lf 120409073901723)) (node (lf 827433) (lf 9076798001593970114710) (lf 13422878792) (lf 827433))) (node (node (lf 1155205) (lf 11879702697) (lf 495453140528185382) (lf 15033876576)) (node (lf 14026940557) (lf 4362584112) (lf 17114783959) (lf 126459138850916)) (node (lf 10805829783) (lf 1925315) (lf 3178821) (lf 10805829783)) (node (lf 8486285992611741450374) (lf 14564270233) (lf 94568200896536) (lf 8486285992611741450374))) (node (node (lf 40133852274697) (lf 1107989974287310998) (lf 15638257893) (lf 13087801408)) (node (lf 85772108710020) (lf 9445602264933327044768) (lf 141304358756543) (lf 85772108710020)) (node (lf 35736342732825) (lf 1513254010252492816) (lf 3211615) (lf 35736342732825)) (node (lf 1044936280432255112) (lf 1826911) (lf 12215091228) (lf 1044936280432255112))) (node (node (lf 1206988891270258692) (lf 1126003273486385306) (lf 876645) (lf 15033172035)) (node (lf 48380189523976) (lf 13758931077) (lf 3227907) (lf 48380189523976)) (node (lf 123708011454623) (lf 14698569875) (lf 10470088732) (lf 123708011454623)) (node (lf 846773498580123788) (lf 9371954918371161129118) (lf 105564391079976) (lf 846773498580123788)))) (node (node (node (lf 1335429) (lf 35737416622125) (lf 1876069) (lf 123156845821996)) (node (lf 1695903) (lf 140200686117039) (lf 130857454665904) (lf 15302516836)) (node (lf 17594132414476) (lf 8560262142083443769480) (lf 3195163) (lf 17594132414476)) (node (lf 1315106069726691332) (lf 48934106505241) (lf 14362001415) (lf 1315106069726691332))) (node (node (lf 73735) (lf 11879686313) (lf 9076843046387410583718) (lf 12886425664)) (node (lf 14027071633) (lf 141300197744829) (lf 16577650871) (lf 14027071633)) (node (lf 12819095707) (lf 114362968211596) (lf 3162443) (lf 12819095707)) (node (lf 2751782921) (lf 778331) (lf 10201096216) (lf 2751782921))) (node (node (lf 79791760605864921497911300) (lf 106115288719529) (lf 15638257833) (lf 117660629778496)) (node (lf 1252047977422446598) (lf 581699) (lf 9445881521099733975230) (lf 1252047977422446598)) (node (lf 53330676293661) (lf 123709085556881) (lf 3178861) (lf 53330676293661)) (node (lf 129204227498147) (lf 69825498701855) (lf 13087506460) (lf 129204227498147))) (node (node (lf 112711552868493) (lf 103916399599773) (lf 1957999) (lf 15435874371)) (node (lf 88520954929289) (lf 56630687899719) (lf 3326211) (lf 88520954929289)) (node (lf 123708011454621) (lf 1761367) (lf 11543830572) (lf 123708011454621)) (node (lf 4228259887) (lf 6510338081) (lf 11274936360) (lf 4228259887)))) (node (node (node (lf 1335443) (lf 35737416572945) (lf 15571132642) (lf 1523894)) (node (lf 2214731785) (lf 140200551866551) (lf 2056439) (lf 17047347326)) (node (lf 846764701413228684) (lf 1486246157188972610) (lf 3309863) (lf 846764701413228684)) (node (lf 96218610196643) (lf 5973286937) (lf 15301640199) (lf 96218610196643))) (node (node (lf 1122439) (lf 106114751733905) (lf 7047274597) (lf 1523791)) (node (lf 10403111059) (lf 106115557171361) (lf 16846250171) (lf 10403111059)) (node (lf 14966841503) (lf 778319) (lf 3342667) (lf 14966841503)) (node (lf 101716168335497) (lf 14698569883) (lf 13892780056) (lf 101716168335497))) (node (node (lf 92919001391241) (lf 105565532897432) (lf 128108474212521) (lf 139650862661696)) (node (lf 118209782161559) (lf 1859779) (lf 17249067233) (lf 118209782161559)) (node (lf 53330676293649) (lf 14027399313) (lf 3285391) (lf 53330676293649)) (node (lf 1053937981860438178) (lf 105785658228184424664121374) (lf 117658213859356) (lf 1053937981860438178))) (node (node (lf 918828891648401540) (lf 1564735) (lf 13503584176538449985582) (lf 13422420040)) (node (lf 12416393353) (lf 8486430125394151096454) (lf 3293449) (lf 12416393353)) (node (lf 123708011454609) (lf 48384350666774) (lf 1523847) (lf 123708011454609)) (node (lf 7449600047) (lf 1153045214564909264) (lf 125355600674856) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 97318524526761) (lf 1892455) (lf 13423263816)) (node (lf 5436088337) (lf 140200551833759) (lf 2056403) (lf 139652339056726)) (node (lf 6375612447) (lf 1925325) (lf 3309873) (lf 6375612447)) (node (lf 127005338443943) (lf 123709622509769) (lf 17046683655) (lf 127005338443943))) (node (node (lf 1122313) (lf 135802505339063) (lf 57731273269289) (lf 15302344804)) (node (lf 10537345157) (lf 7121298999747529801888) (lf 69826438225983) (lf 10537345157)) (node (lf 35736342749209) (lf 1827023) (lf 3178845) (lf 35736342749209)) (node (lf 1044936280432255142) (lf 6510305309) (lf 126454038577176) (lf 1044936280432255142))) (node (node (lf 6198790635083801870468) (lf 138001528610971) (lf 909419) (lf 1597519)) (node (lf 1253401) (lf 125907840344261) (lf 141304291655872) (lf 1253401)) (node (lf 106113677910173) (lf 1794259) (lf 3219847) (lf 106113677910173)) (node (lf 97318390292621) (lf 140202833862871) (lf 139648446742556) (lf 97318390292621))) (node (node (lf 9961593105864873607174) (lf 1432213954964602910) (lf 17114718383) (lf 125357748158536)) (node (lf 155037179559963) (lf 3837319124235667931144) (lf 3244303) (lf 155037179559963)) (node (lf 15235080355) (lf 8191327264458147414166) (lf 1597447) (lf 15235080355)) (node (lf 11745452199) (lf 9445746397715736690848) (lf 12483657772) (lf 11745452199))))) (node (node (node (node (lf 141841429217284) (lf 16040583343) (lf 15772475619) (lf 11543371820)) (node (lf 1302663) (lf 106115691372719) (lf 15638077617) (lf 15033172047)) (node (lf 120409073868947) (lf 7969930299079227113608) (lf 3227927) (lf 120409073868947)) (node (lf 368645) (lf 1777753) (lf 1695751) (lf 368645))) (node (node (lf 13221601413) (lf 12953460911) (lf 9076870068535266394310) (lf 15302312036)) (node (lf 11879456905) (lf 4362584096) (lf 17114783927) (lf 139653278580836)) (node (lf 12819112095) (lf 1925339) (lf 3227973) (lf 12819112095)) (node (lf 8486322024707295297670) (lf 123709622395033) (lf 12215058456) (lf 8486322024707295297670))) (node (node (lf 40134926016521) (lf 1107986675685179542) (lf 128108608659657) (lf 109964048269376)) (node (lf 1237015) (lf 9445602263833815416992) (lf 140203773386943) (lf 1237015)) (node (lf 53328528777241) (lf 1513262256791076880) (lf 3244383) (lf 53328528777241)) (node (lf 96218878664867) (lf 69825498701915) (lf 12483526684) (lf 96218878664867))) (node (node (lf 86321394720901) (lf 1126004372998013082) (lf 876589) (lf 15033983072)) (node (lf 396334361072549896) (lf 15369543813) (lf 3252619) (lf 396334361072549896)) (node (lf 106113677893785) (lf 1728709) (lf 11274616839) (lf 106113677893785)) (node (lf 103365905588364) (lf 9371950412022486253726) (lf 11274838056) (lf 103365905588364)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 860261) (lf 125355869110316)) (node (lf 927837191354318982) (lf 140200686117023) (lf 140753461969072) (lf 15435874383)) (node (lf 88521223397517) (lf 8560262142083443753096) (lf 3178785) (lf 88521223397517)) (node (lf 1368103) (lf 5973401625) (lf 14362402902) (lf 1368103))) (node (node (lf 188423) (lf 106114751766673) (lf 9076870068535266164902) (lf 1523779)) (node (lf 7674638256168252833928) (lf 106115691389089) (lf 17114816747) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 1695823) (lf 3195211) (lf 14966579355)) (node (lf 3288670217) (lf 14967070931) (lf 13087473688) (lf 3288670217))) (node (node (lf 92918464454789) (lf 106115288719513) (lf 128108608430249) (lf 123158187999296)) (node (lf 100615582834835) (lf 1614019) (lf 9445881521099197104318) (lf 100615582834835)) (node (lf 35736342700049) (lf 14027432081) (lf 3244397) (lf 35736342700049)) (node (lf 129205167038635) (lf 69825364451415) (lf 109961632350236) (lf 129205167038635))) (node (node (lf 95118293049477) (lf 106115557073053) (lf 69826438324327) (lf 15436636262)) (node (lf 119307817394327) (lf 98530627489893313900199942) (lf 3350935) (lf 119307817394327)) (node (lf 106113677861009) (lf 52232641372183) (lf 1490951) (lf 106113677861009)) (node (lf 7449485359) (lf 436900846807679008) (lf 13892911144) (lf 7449485359)))) (node (node (node (lf 1597587) (lf 11215908654132681343016) (lf 127558718603460) (lf 12886392896)) (node (lf 3288473609) (lf 140200551866543) (lf 2023651) (lf 123159664394326)) (node (lf 1302559) (lf 1695949) (lf 3326247) (lf 1302559)) (node (lf 100616656707747) (lf 15101272279) (lf 15301927012) (lf 100616656707747))) (node (node (lf 1237127) (lf 12953460905) (lf 57731273498697) (lf 1695930)) (node (lf 10537345171) (lf 141300197728433) (lf 16846119099) (lf 10537345171)) (node (lf 8191210140627843104918) (lf 909391) (lf 3178833) (lf 8191210140627843104918)) (node (lf 128105521160359) (lf 16846119067) (lf 117657945423896) (lf 128105521160359))) (node (node (lf 110511187435657) (lf 101717040758936) (lf 15638012073) (lf 13422362691)) (node (lf 118209782145171) (lf 1613893) (lf 17249067201) (lf 118209782145171)) (node (lf 87045020344130017658339344) (lf 15101206673) (lf 3342703) (lf 87045020344130017658339344)) (node (lf 1053944579064430763) (lf 123710025195735) (lf 123155772080156) (lf 1053944579064430763))) (node (node (lf 918828892453707908) (lf 69823350956079) (lf 16040943847) (lf 13893173320)) (node (lf 14563877001) (lf 8486466157489704943750) (lf 3244301) (lf 14563877001)) (node (lf 7084274890716363292816) (lf 423386749323493398) (lf 12885426183) (lf 7084274890716363292816)) (node (lf 11879702699) (lf 1013431976446263456) (lf 126455112319016) (lf 11879702699)))) (node (node (node (lf 73733) (lf 106114751783085) (lf 60480119693382) (lf 1491023)) (node (lf 5436219409) (lf 9371810785588483047582) (lf 1859795) (lf 125359358771296)) (node (lf 4228112407) (lf 1794255) (lf 3244351) (lf 4228112407)) (node (lf 127005875314855) (lf 123709622509721) (lf 17046757502) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 105015642742935) (lf 7047258185) (lf 15436562534)) (node (lf 1286297) (lf 9445602264933595545776) (lf 8523726942) (lf 1286297)) (node (lf 53328528793625) (lf 1958095) (lf 3244381) (lf 53328528793625)) (node (lf 1044931881915957384) (lf 745501) (lf 139648178307096) (lf 1044931881915957384))) (node (node (lf 7379382255801213173892) (lf 855787295844155546) (lf 16846282987) (lf 1695939)) (node (lf 18143619768329) (lf 15369576645) (lf 3162371) (lf 18143619768329)) (node (lf 123705863954589) (lf 1728659) (lf 10200743943) (lf 123705863954589)) (node (lf 846773498580123788) (lf 123710025162911) (lf 94569274638376) (lf 846773498580123788))) (node (node (lf 1187975) (lf 106115691405495) (lf 9372022478413690945710) (lf 126457259802696)) (node (lf 102815008792731) (lf 3837319128084159971336) (lf 3260687) (lf 102815008792731)) (node (lf 124256223805603) (lf 9076798002144061571222) (lf 1105987) (lf 124256223805603)) (node (lf 12819226795) (lf 1153045214162190496) (lf 105564659515436) (lf 12819226795))))) (node (node (node (node (lf 1106053) (lf 8781505959783715651750) (lf 15504007331) (lf 13892943916)) (node (lf 1433735) (lf 106115691372703) (lf 140753462165712) (lf 15034081376)) (node (lf 981871590655615122) (lf 8560226109437932765320) (lf 3277079) (lf 981871590655615122)) (node (lf 827437) (lf 6510288983) (lf 1105999) (lf 827437))) (node (node (lf 1613957) (lf 106114751766697) (lf 9076870068535266394278) (lf 15436529766)) (node (lf 14026940553) (lf 4362469408) (lf 16577781975) (lf 139653412798566)) (node (lf 14966595743) (lf 1053962173398220994) (lf 3211591) (lf 14966595743)) (node (lf 1384489) (lf 1008925627905540248) (lf 12483493912) (lf 1384489))) (node (node (lf 40134926082057) (lf 9076653869361651826838) (lf 128108608659625) (lf 12885549120)) (node (lf 47830836387863) (lf 1597507) (lf 9445881521099734106334) (lf 47830836387863)) (node (lf 35736342732817) (lf 14027432137) (lf 3277151) (lf 35736342732817)) (node (lf 102816082665643) (lf 69825498701911) (lf 105563585773596) (lf 102816082665643))) (node (node (lf 95117487743109) (lf 106115557187757) (lf 827437) (lf 15301640259)) (node (lf 48380659310600) (lf 8412634141899923931268) (lf 3285391) (lf 48380659310600)) (node (lf 106113677893777) (lf 1777861) (lf 11275395112) (lf 106113677893777)) (node (lf 1433647) (lf 1843297) (lf 13087604776) (lf 1433647)))) (node (node (node (lf 1204359) (lf 35737416605737) (lf 827461) (lf 126455380754476)) (node (lf 1187857) (lf 105015911309487) (lf 1153052362061512880) (lf 15436734566)) (node (lf 10537361549) (lf 876611) (lf 3178789) (lf 10537361549)) (node (lf 56628003282983) (lf 6510288969) (lf 15033171975) (lf 56628003282983))) (node (node (lf 319495) (lf 12953460909) (lf 9076870067985174806694) (lf 1597626)) (node (lf 1237139) (lf 141300197744817) (lf 17114816731) (lf 1237139)) (node (lf 12819095703) (lf 663631) (lf 3244363) (lf 12819095703)) (node (lf 468400752277372936) (lf 16846151899) (lf 109961363914776) (lf 468400752277372936))) (node (node (lf 92919001325701) (lf 101717107875993) (lf 15638241481) (lf 125357211287616)) (node (lf 118207768879251) (lf 1630403) (lf 9445881518900173848766) (lf 118207768879251)) (node (lf 53328528744465) (lf 15101206729) (lf 3211631) (lf 53328528744465)) (node (lf 102816082649251) (lf 69825364418591) (lf 10469629980) (lf 102816082649251))) (node (node (lf 112711552966797) (lf 103916332482716) (lf 69826438291503) (lf 17046683715)) (node (lf 101715094462601) (lf 127008023060679) (lf 3178761) (lf 101715094462601)) (node (lf 123705863905425) (lf 51682952798278) (lf 1491079) (lf 123705863905425)) (node (lf 4228243495) (lf 123710025113761) (lf 117659019165736) (lf 4228243495)))) (node (node (node (lf 1597603) (lf 11215841098488869093392) (lf 15369781444) (lf 1491011)) (node (lf 5435957257) (lf 140200551866527) (lf 2023635) (lf 125358687682646)) (node (lf 2214846487) (lf 1679555) (lf 3178801) (lf 2214846487)) (node (lf 127004935774371) (lf 14564384969) (lf 15435874311) (lf 127004935774371))) (node (node (lf 1368199) (lf 11879653521) (lf 7047274569) (lf 14362820694)) (node (lf 1253523) (lf 106115288670369) (lf 1144052309766652090) (lf 1253523)) (node (lf 1318945) (lf 1712335) (lf 3244369) (lf 1318945)) (node (lf 128105521160329) (lf 1126021967331868826) (lf 123155503644696) (lf 128105521160329))) (node (node (lf 110512261177481) (lf 105565532782744) (lf 1049465172316979368) (lf 13423370312)) (node (lf 118209782210711) (lf 1459221259480481796) (lf 141304358772929) (lf 118209782210711)) (node (lf 87046200935750735069642768) (lf 8265082710607389065360) (lf 3252619) (lf 87046200935750735069642768)) (node (lf 1417261) (lf 140202833862875) (lf 125354795368476) (lf 1417261))) (node (node (lf 253969) (lf 69823350956063) (lf 17114718443) (lf 117661166649416)) (node (lf 119309428007049) (lf 1646665) (lf 3162383) (lf 119309428007049)) (node (lf 8264866511433774596240) (lf 122609976533143) (lf 12886007872) (lf 8264866511433774596240)) (node (lf 12819243183) (lf 1153045214564909216) (lf 139649252048936) (lf 12819243183)))) (node (node (node (lf 565253) (lf 11879702701) (lf 60480119693350) (lf 1695926)) (node (lf 2951695242168969035784) (lf 9371806279240076607646) (lf 137455464104146) (lf 126458870415456)) (node (lf 6375858207) (lf 1925327) (lf 3277119) (lf 6375858207)) (node (lf 100617059360931) (lf 15101272265) (lf 85772107743256) (lf 100617059360931))) (node (node (lf 40133852209157) (lf 855785096552431766) (lf 7047258153) (lf 17047175294)) (node (lf 1253509) (lf 9445602264933595545760) (lf 8523726910) (lf 1253509)) (node (lf 53330676293663) (lf 1712209) (lf 3277149) (lf 53330676293663)) (node (lf 1044936279962468488) (lf 794653) (lf 92369446043676) (lf 1044936279962468488))) (node (node (lf 7379454313395251101828) (lf 1126004373065261226) (lf 16040943787) (lf 14362001475)) (node (lf 17593863946248) (lf 13490495621) (lf 3187075) (lf 17593863946248)) (node (lf 106113677910169) (lf 14698602707) (lf 10201653272) (lf 106113677910169)) (node (lf 103365905588394) (lf 140202833862815) (lf 12215189544) (lf 103365905588394))) (node (node (lf 1302673) (lf 106115691405487) (lf 16040730801) (lf 139651399532616)) (node (lf 102814874558611) (lf 3837319128084159954952) (lf 3293455) (lf 102814874558611)) (node (lf 368681) (lf 9076770979996205891734) (lf 1597575) (lf 368681)) (node (lf 16040452267) (lf 15504023779) (lf 11543273516) (lf 16040452267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16d2354c2dd06d1 0x19e2355c3870722 0x19da356c6950712 0x1ab63568387071e) (w 0x702191c3230031 0x232357c44b033a 0x78a358c16902ba 0x145a359c26b04b2)) (q (w 0x1ec10b84f70ab2 0x1427684ea8a2f 0xd5411b848e89d7 0x138c2ab852e8d6b) (w 0x138a35bc0050626 0x1242271c00509ca 0x114411b81c3014e 0x1ae60a582a489cb))) (q (q (w 0xa9235dc35507f1 0x14c0e046bd82a2 0x5cc04646bf846e 0x5e40d246c182c6) (w 0x1ec27685008d87 0x792280c52909db 0xe34070452980d2 0x13dc2ac84ee8d8b)) (q (w 0x19f2025c07b0096 0x5bc04644ef8872 0x1b261ac83788d8f 0x1242365c38d0ced) (w 0x1b3611881e50146 0x12f2367c35906f9 0x50c15346d18786 0x1b561ac837e8da7)))) (q (q (q (w 0xc4c27c855b0a59 0x4b408346d780f6 0x1b6e11a848e8db3 0x1b762f484510cf5) (w 0x18be31785730031 0xff236fc0b70031 0x12741b446e1869e 0x1b961a7830a8dc7)) (q (w 0x17f21ecc3d9076d 0x142a373c22b046a 0x3ee07d85030ab6 0x1b7a285c4a306f9) (w 0x88404646df8806 0x1bae142823e8dd3 0x7de0fb81250119 0x1baa376c195047d))) (q (q (w 0xa0404646eb8332 0xa2425284c88503 0x1bc60ca82448ddf 0x982379c2dd0829) (w 0x1bde12186f58926 0x1be617784a706fd 0x6fa132c4b104c9 0xffc20846fb833a)) (q (w 0x1bfe11581c28dfb 0x232380c1990119 0xff2381c28b051a 0x8fa382c34f074a) (w 0x90a383c199051e 0xf1c26047098526 0xa0613f82808e17 0x98a386c101064d))))) (q (q (q (q (w 0xa5c046470f8392 0x12941214297852a 0x1c4e147825e8e23 0x1c4a38ac52d0625) (w 0xa441304713838e 0x1c5e389808d01fa 0x1c6623d8223091d 0x25e17d809705f1)) (q (w 0xbc238dc1ab0321 0x138238ec2f5089a 0x14ac189471f8ab6 0x7e404644df89be) (w 0xd541fd41f98152 0x8e4112808c8e43 0x14416f83088e47 0x1c96200841080a3))) (q (q (w 0xa92111c2230119 0x5c41fe4727826e 0xb9420a472989b2 0x111622284148e57) (w 0xda2396c3ff05ba 0x154c28f472f85c2 0x1ec13d851f89fa 0x8cc12882c284f7)) (q (w 0x9f4130473182da 0x1cd609481068e67 0x38a363c1610d8d 0x79239bc0470726) (w 0x139c298473980de 0x14c629f84e78626 0x90229fc2e1082d 0x3ac0dc473b832a)))) (q (q (q (w 0x1cf6223841281d7 0x1cfe069824f0485 0x90a3a0c04701cd 0x50c152474381a6) (w 0x14be29783128e8b 0x104a3a3c0d50489 0xca420b47498886 0x1d360a582a68e97)) (q (w 0xa9a3a7c19d0481 0x13e403d4751841e 0x1d4e235848c89f3 0x1d56116821d0119) (w 0x1cca3abc2eb0841 0xd0417e47598966 0x14ce29983128eb7 0xdfc1c0835f07c5))) (q (q (w 0x1bae12586ea86bf 0x1d7625084790849 0xdca278c55709e1 0x155c292475f818a) (w 0x156426e80048a4b 0x8dc02b81c08ec3 0x1d8e0e4817c8383 0x74a0eec1c903b9)) (q (w 0x100423e445f88be 0x15cc046476587fe 0x1d9e11a82c28ae7 0x10423b4c3ff0eb9) (w 0x9a4130476b889e 0x133c24984cc8edb 0x133e02980ac899b 0x1dbe14c829b0119)))))) (q (q (q (q (q (w 0x17a2374c2330dd1 0x10dc2fa44ef89de 0x17ca277c4ef0882 0x1dce0c3877182fe) (w 0x17823bac2690b85 0xa14046477784fa 0x3141234779850e 0x664120477b84e6)) (q (w 0x1dfe22884188efb 0x90c12080d10e01 0x1e0601d830a8e03 0xb023c1c2510589) (w 0x11e42474785826e 0xa0c16047878892 0x1e2e13982c08f13 0x18e431f83c70c6d))) (q (q (w 0x1e3e0c1860c8f1b 0x13f23c8c1c704b9 0x147c03d44fd8aa6 0xdec24b83808a3f) (w 0xcec19b83fa86f7 0x20403f829e8703 0x13dc2ac850c853f 0x55603d81550a1b)) (q (w 0x1ea2a9c0c50e6d 0x3f4130450d8a1a 0x12c414182690e46 0xf3c1e686d68f27) (w 0x1e5e12a82c48f2b 0x1e220bdc17b093d 0x12323c4c2690f26 0x16e23ccc23906aa)))) (q (q (q (w 0x13223cdc5a10306 0x73412f479d88ee 0x18d42b9479f8966 0x12ac06b82428ae7) (w 0x14b42ad854e8f43 0x1302296c31308e2 0x12cc12f454f8786 0x1e960e4825e8f47)) (q (w 0x1e9e118821f0119 0xf7c1fc847f0999 0xd3c1cd83f288ff 0x152c234439b87b6) (w 0xc4e189852b0ab2 0x62c26e85590a1d 0x354121418b800a 0x143e24c842689bb))) (q (q (w 0x7da295c40302f9 0x72c0ef40a98152 0x7de27080048397 0x9e2270c495082d) (w 0x604271451f8a3e 0x129425884d08f53 0x1438f85028f57 0x13f627e807a8e3f)) (q (w 0x109625382ef0849 0xb0a3d6c3db07ed 0x2323d7c28909aa 0x1e7c386435186a2) (w 0x9b42c4857f04fa 0x117e0ff845e8e1b 0xbca030c03300c1 0xcf423e42f3859e))))) (q (q (q (q (w 0xbc616782f088fb 0xf8217ac2cf05e9 0xcec1f243e18676 0xb9e16682e687cb) (w 0x6921f1c33b07c5 0xdc0d141a5806e 0x1b0e0fd86c28347 0xd5a06cc03501b1)) (q (w 0xcc02e4357866e 0x16e019805a80bb 0x7e202fc03300bd 0xa4c3d541f9867a) (w 0x1d9619e87648f57 0xd12065c02d0195 0xc41764345865e 0x126015804885db))) (q (q (w 0xf4a16bc2c905ad 0xccc1e843d38666 0x11c619a847087a3 0x11ca1a1c32f0685) (w 0xb40644473866a 0x64601781908193 0x1c723d8c4510dfd 0xac38d471d859e)) (q (w 0x1461d180508e37 0x1db20e0c4550381 0xac025476d84fa 0x1b7e16986de8097) (w 0x1c02296c3350a59 0x13a40024701849e 0x13a627d807a800b 0x1ea27bc4f700f5)))) (q (q (q (w 0x156427b407b89fe 0x7de2ad81f689ef 0x141227dc55b0e29 0x152427944ff8aae) (w 0x14162a4853889e7 0x1ea002c5490009 0x1484284407b8a92 0x145629085148a13)) (q (w 0x62169c2d30031 0xc5c00c42cd859a 0xb461688018862f 0x62163c2c70031) (w 0xc8400c42cf859e 0x14862bd80188643 0x6229cc65b0031 0x195c00c45498cba))) (q (q (w 0x156630080188aaf 0x622adc5e70031 0x19a400c457b8ce2 0x172e2e580188bcf) (w 0x62300c66d0031 0x190c00c46578cc2 0x186630c80188c87 0x622d6c5ad0031)) (q (w 0x5419340198cca 0x360068326802b 0xc9a00bc017064d 0xb2c17643278afe) (w 0x16242a442ed8662 0xbce19c82f28a93 0xbd2178c33905e1 0xdc36142f58672))))))) (q (q (q (q (q (q (w 0xb1e2be82c68aff 0x1482167c039059d 0x161c29c45218052 0xc9e2c483268a73) (w 0x155a32dc3390e39 0x15ac2ac45578b06 0x156e2b3855a8ab3 0x179a2b5c59d0af5)) (q (w 0x158c2e5457b8b2a 0x16562cc86008ac7 0x190a2e5c58d0cad 0x15bc30c45778aee) (w 0x16b62af85ac8bcf 0x1c5a00cc5910031 0x13543c4460184d6 0x9601280708c33))) (q (q (w 0x71c0e485490119 0x41608283208a93 0x10a621484950859 0x16fc216c1830bad) (w 0x23407e825c8c87 0x87411686578502 0x40c1ec465d84ce 0x2b21ecc35b096a)) (q (w 0x1254124404d809a 0x40425a876c8cc3 0x99614982648ccb 0xbca334c401093d) (w 0x19b61bd837d094e 0x19c61c8838f0b5d 0x19c42db83930cf1 0xe241c985b48d87)))) (q (q (q (w 0x1c5436585ae8e2b 0x16f41c9867e8d97 0x186c1c985a48e2b 0x1c7625a83b68e2f) (w 0x1e2633a838f0d0d 0x5a3d9c79f0029 0x68a3d1c1c90f46 0x124c254825f0392)) (q (w 0xdf23dac23f0486 0x12ac08380d7025a 0x89c12882ba8f6f 0x1d5406887b48f73) (w 0x9343dc82bb043a 0x6e210ec27d04ce 0xa3c04680530452 0x1254122824101a2))) (q (q (w 0x1ed60e4819502fa 0x1ee61fe84c307e9 0x1242294c26b0a51 0x6ea3ddc35509a6) (w 0xf423dec1bd01e6 0x542b145478a8e 0x5431747bf802e 0x83c15147c1802e)) (q (w 0x5400685768f87 0x53c07347c5802e 0xf2c36b47c78082 0x343e043c5878a) (w 0x3400a85e68f83 0x17523e4c61f002e 0x38a3e5c1510286 0x137c29a47cd818a))))) (q (q (q (q (w 0x9dc27447cf8686 0xac07147d184ea 0x5fc3c747d3805a 0x1efe00687be8f1f) (w 0x11123e2c6490f89 0xb6c3b5444585b6 0x1416282851285b7 0x156a3b5c18d083d)) (q (w 0x17b40068017002a 0xcd419984bc8fab 0x56628681588faf 0x1f6608c811b0981) (w 0xf4238fc71f0195 0xccc1f647db8a86 0xb4c24f47dd865e 0xac07247df85a2))) (q (q (w 0x47407047e1805a 0xa9a09ec13d0fc7 0xd3c1fc47e582a2 0x1040a080e68fcf) (w 0x1fae037832a8fd3 0x13a23f6c403082d 0x11fc39147ef829a 0x17fc36b447f8582)) (q (w 0xbf23f8c6050ad2 0xa2438847f3808e 0x14c629883c08e23 0x1a923fac04705f5) (w 0xa9a3fbc69d09a6 0x1fee10987f9829a 0x12a420381a1084d 0x9d415141a18892)))) (q (q (q (w 0x12b426347fd841a 0x11b420e47ff88ee 0x200e0f6852c9003 0x1332402c46b0979) (w 0xf1c25e480784e6 0x8bc13682c09013 0xa4c252879c9017 0x1b223cec4b309a6)) (q (w 0xd34246480d87b6 0xf4073480f8462 0xff41ef8350807b 0xd241fe435187ee) (w 0xb9e01382e69023 0x10740c7850105d9 0x8dc1114501883e 0x204e07f82608447))) (q (q (w 0x10aa40ac13f0549 0xbac20e481787fe 0x206e10481b89033 0x1e8240ec35906d1) (w 0xd7e1bd835f0266 0x9ea1bdc3c307d9 0x1b2240fc3c70792 0x63421148218786)) (q (w 0xa943bd80e49047 0x2096231852e8ef7 0xa9a413c4e309d1 0x14ba414c21302a6) (w 0x150c1e9482b8772 0x150e175837487a7 0x1222416c465042d 0x4cc264482f8456)))))) (q (q (q (q (q (w 0x20c623c84a1098e 0x20ce1ed84d3098d 0x1b223b4c4430ed1 0x56c0464835872e) (w 0x20e61158738906f 0x109623a84050849 0x85a41bc167106d 0x138a41dc183030e)) (q (w 0x7a420f483d8312 0x93c357483f83da 0x210e08f83ec9083 0x209237dc24f0df5) (w 0x20960c484e3077a 0x21162b8862d0c66 0x34c25583990da9 0x2340688246908f))) (q (q (w 0x94411982210ef2 0x9e608f8278848f 0xeda370c39f0dc1 0x5f21b1c3630162) (w 0x1efa0fec1fd0402 0x2940df42018ba2 0x8407c40a58376 0x1efe02f80f88ba3)) (q (w 0x21261eb84af0995 0x36201fc03f01cd 0x15c0e1484b8252 0x213e02c81c2909b) (w 0x1322428c3cb0981 0x2156145885388f6 0x215e13488370575 0x216613a846f097d)))) (q (q (q (w 0x195c094875903a5 0x215c1138233011a 0x90c1208199032a 0x212a3acc27d04d2) (w 0xa64120484b8166 0xdc12248578332 0xa4c264485b806a 0x4bc120485d8962)) (q (w 0x118c415412f848a 0x1d5e21a875690bf 0xe0a430c34107d9 0x1082431c36101aa) (w 0x2bc1694435886a 0x902432c369004e 0x232433c199051e 0xbc23d0c7790f42))) (q (q (w 0x8840dd42f18072 0x111c40b48698332 0x21ae255884a902f 0x205a436c27d0481) (w 0x104a437c19d0952 0x542b54871892a 0x98a439c693002e 0x5e40d14875839a)) (q (w 0x1a4c006887290ef 0xbce01c82f290e7 0x196a17ac03905e9 0xca4012465b8072) (w 0x1f0631a87c0804b 0x218a212c4490849 0x12ac3a348638956 0x11161ff84448e8f))))) (q (q (q (q (w 0x20ca3a4c3ff0e91 0x129442b48338946 0x215626a885490af 0x195a434c24b10d1) (w 0x93c3da465784d2 0x1d6612587588f6b 0xf12432c49d10c9 0xe4409e43c58666)) (q (w 0xd461c08350827b 0x207a1c0c3330f29 0x136423f47958666 0x1ed600887b488ff) (w 0x1c7240fc49d0821 0x11d4230471d8202 0x101c3b14475839a 0x55e286815690f3))) (q (q (w 0x982286c24d0485 0x98a43dc4b50202 0x8e4381487d8966 0x39243fc2c5057e) (w 0x22060a780418082 0x220e26081f30979 0x1332442c06d03c9 0xaea443c4d508ee)) (q (w 0x222614080fd0e46 0xca420c84670c49 0x44c241802300e6 0xa0444482bb057e) (w 0x17e42b7861f0c26 0xca43f681d29113 0x44c01180730636 0x1c8c11280fd0cae)))) (q (q (q (w 0x44c3a580728653 0x1042039c4030016 0x1f24170832b0902 0x2340e7825f0966) (w 0x1cc08780fd0202 0x1ce201856f0c3e 0x2ec013877f04a9 0xb0403980b90bce)) (q (w 0xa040c386250652 0x22242fc856f0c3e 0xca605a825480e7 0xca42f380bb04a9) (w 0x1ce03986128653 0x15bc30f86190c25 0xca40e8887c8caf 0x1244221845108fa))) (q (q (w 0x28c0c38625091a 0xa7c2fc8081021e 0x195c03982390582 0x100c0d9817c83a3) (w 0x8431285e704aa 0x8e4056818701e6 0x6ce0c284e281e7 0x11ac25f43299056)) (q (w 0x189420084610e97 0x3cc1a687c908ce 0x2c4080825904b6 0x9cc14f81d10226) (w 0x17e403982390582 0xca2079c6570c52 0x136431181d188ca 0x18742b6861701e6)))))))) (q (q (q (q (q (q (q (w 0x185c0e840f38bf2 0x966311861d0ada 0x17e407982c509b2 0x44a039c0730472) (w 0x187c14080690d66 0x184c039822f0ade 0x2e40ee85e681e7 0x72412e429f8182)) (q (w 0x1b405c810f0bce 0x8bc30980f3053e 0x4340f1407380e6 0x207a079c1c704ba) (w 0x9642fc410d889e 0x56c391883701e6 0x1cc0b5861f0ade 0xa0430940f38c26))) (q (q (w 0x187c039816701e6 0x9fc12e40738ade 0x43e04a80e681e7 0x9ac08084b50e1d) (w 0xa7e022875a84b3 0x4ac30081fd0539 0xa5c204887d0966 0x1bc03480170502)) (q (w 0x724008825904d6 0xa76135811283fb 0x7f400887a703c5 0x9ac12f82630256) (w 0x2a40f143298392 0x9ac00881c903fa 0xa7412d8328869b 0x1a8a0fec1fd069a)))) (q (q (q (w 0x1bc0ee425b8306 0x9ac12c81fd0f46 0x7f412e80fd0f4e 0x1be0e4801104d6) (w 0x2320cbc19710f1 0x8020eec12f10ce 0x5c40b28687077e 0x7f618e831f062a)) (q (w 0xa8a02dc02100b5 0x84436b425984e6 0xca625586c8853b 0xa24266434d8d06) (w 0x118619d833d0813 0xaea32bc339108d 0x1ace385827303fa 0x18d610082690c69))) (q (q (w 0x195c34186b3077e 0xc5424184d50d26 0x1a1c126831d063e 0xefc31a82be8d67) (w 0xc54385827303fa 0x1a1c126831d063e 0x1a0a0fec4610d26 0x7f635981fd0cae)) (q (w 0x7f426c817107f1 0x181a0fec3370676 0x1364246822f02fe 0xd32230c337067a) (w 0xce419d8385071a 0x31439b8674869b 0xd643648383072e 0x16cc25583390676))))) (q (q (q (q (w 0x102231ac64903fa 0x102619d833d09aa 0xcb43e3813d0a3d 0xf1c38588830b0a) (w 0x18d434184090d26 0x16cc1a684610d0e 0x4f630f864903fa 0x161419684e310bd)) (q (w 0x1a1c0fec1890cb2 0x8d4345848d09b2 0x192409e85ed08a2 0x41a09ec337067a) (w 0x54c27644098162 0x1334104825888c3 0xcec19e84d3091a 0x4dc1fc4259866e))) (q (q (w 0xcec1048483054e 0x20643474483866e 0x1a2c22784430cea 0x18d6218845b08c6) (w 0x110c32bc1830d15 0x544023877a8d67 0x211c25585b304ae 0x107c341818d0c3e)) (q (w 0x102c189845b0c6a 0xcb433a878908ae 0xa8421886590672 0x115e34781a70d0e) (w 0x1acc22b844f0cad 0x115e09e86870772 0x17b422881fd0d15 0x7f60eb868708ae)))) (q (q (q (w 0x12fc25e827707a1 0xcb4297845b0c6a 0x1a0a1e8c5450cb2 0x19d4175854910c6) (w 0x79422a842100da 0x11c42f6819103be 0x220c25e818304d6 0xef41d584690402)) (q (w 0x154428983d10622 0x1f0427180050a9a 0x20c18f833b062a 0x161419c831d0116) (w 0x75c21886590b12 0x1a4c30f848307ce 0xe54194400584b2 0x39a041c3390676))) (q (q (w 0x11442f6408b803a 0x140c481810d16 0x17b2002c13d03fa 0x1a2c228813d82fe) (w 0x160028607030e 0x8020fec4ab0e85 0xc7c18a83bf017a 0xfd212cc687063a)) (q (w 0xcdc19d82a7026e 0xe843248209062b 0x121c245825909b2 0x96619e8337000a) (w 0x12f41b782eb08e1 0xc441d586830cea 0xf9c1e08083073e 0x187c27685410aaa)))))) (q (q (q (q (q (w 0xc761a6861e8107 0x4ec15182750105 0xc541538143029a 0x134c3248693063a) (w 0x8242c2832d09b2 0xcdc00284870916 0x20e12c85b3067a 0x4f218ac2090fc9)) (q (w 0x181c18a8649046a 0x8bc3f28648827b 0x4f434385b30412 0x1424580830d0e) (w 0x9642d9833d066e 0x9340b282ba800b 0x904435823e8107 0x966175836e827b))) (q (q (w 0x1aa218ac4ab0e7d 0x12cc23a431d872e 0xebc24f431f880a 0x9e0138368865b) (w 0x1ac219bc0210379 0x140464339800a 0xa060028280811b 0x1b0219dc0050c01)) (q (w 0x14363433d800a 0xebe0028722869b 0x1c021e8c0050f4d 0x1430c4457800a) (w 0x120e002879288eb 0xa5a243c0050e05 0x143b74297800a 0x2a600280a88a83)))) (q (q (q (w 0x8722a2c0050ef1 0x1400b421d800a 0x1526002865c802f 0x1d522c2c0050f69) (w 0x143d94589800a 0x5600280148b67 0x11fa006c0050019 0x14111447f800a)) (q (w 0x17b600288368447 0x1e821afc00506bd 0x143ac4601800a 0x91e00282468c0f) (w 0x21fa037c00500dd 0x143744619800a 0x1600281dc8c3f 0x158a0eec3590639))) (q (q (w 0x1e3c2ee431d85ca 0xb341b446358ee6 0x195e23c84268c93 0xa9232cc1eb104d) (w 0x474072465d84e6 0xd401b823e8ceb 0xce619c83508d07 0xdfa1a8c47b0119)) (q (w 0x155a343c0350072 0x12c424f468b802e 0x1a4e06280e48d1f 0x20ca358c0af0185) (w 0x1f3436a46b388f2 0x1b1e201849e8d83 0x5400b800d0b29 0x1c06405860e8dd3))))) (q (q (q (q (w 0x1c0e00a80170599 0x1c3e17282e1064e 0x1052391c3bf0bb1 0xa4c124473f8e1e) (w 0x181c01b886c8e87 0x143c41946078496 0x112c23c84288a1f 0x10bc32d84268eab)) (q (w 0x11e4225850e884f 0x196e22d88028a1f 0x13c2e880a90371 0x15602a808c8153) (w 0x115a3acc6690e1d 0x1aba3adc85b0a82 0x5c2bd476f8446 0x16b23b9c00d002a))) (q (q (w 0x66c0464779802a 0x1e26225882e8ef7 0x2323c7c33f05fd 0x105a0afc16d02be) (w 0xddc268479385ca 0x91e0ce824689a3 0x1e86127819d047d 0x122a3d1c33f05f1)) (q (w 0x5c3bc47a7814e 0x1cc2e14779801a 0x1ece05f82ce80e7 0x1223dac1870c15) (w 0x1652024c2fb012e 0x34c05b80bf0de2 0x14b425e47c9849e 0x3c43b748039106)))) (q (q (q (w 0x116c401482f825e 0x52c3a848338772 0xee422d852c906f 0x17241cc85d31012) (w 0x14b620d87fd077e 0x14b4431c3bf0b7d 0x21ae1df85da8a5b 0x2052296c0bd0a5a)) (q (w 0x51c274481584ee 0x84c3e8486d8272 0x21b415382a510f3 0x2f42ea87a910fb) (w 0x163c2f887fd10ff 0x14b435086850cc6 0x193c1ff842e8a5b 0x1140d78183031a))) (q (q (w 0x552022c8050132 0x191c02287d91106 0x11622083c70aea 0x324283888309f9) (w 0x55408e870a82ab 0x1141f6834106e2 0xbc43258645078e 0x36c08483990746)) (q (w 0xe142ba86470952 0x14b432686530bc6 0x5260a48860808b 0x5563d4888309d1) (w 0x1141a0c3bf0b8d 0x1bea022c52d0c9a 0xa8a217c059089a 0x211431d44fd9036))))))) (q (q (q (q (q (q (w 0x91442d882e8a0f 0x114127819d0952 0x14b6233864e808b 0xa94107814b0b81) (w 0x51c276481b8546 0x11943a885330272 0x8142134139877a 0x97c0fd81a2828f)) (q (w 0x5e412f41a38492 0xcc02a41798492 0x174c41b860880ab 0x18140a48154884f) (w 0xf1c2ff85c10c06 0xc41ba415582fe 0x109c1e38155005a 0x21e20aac81b04ee))) (q (q (w 0x52c3a682a50f52 0x162c340865f0ba6 0x206e17585cc884f 0x5e40d1482f8bb2) (w 0x68e049815682f3 0x5561c283a302a9 0xdba41bc3c704b1 0x21e6165865f078e)) (q (w 0x12f423681830625 0x222e249833a9113 0x108a446c8190ce5 0x22242ec442383e6) (w 0x22261e383bf0772 0x222419a888d0d19 0x21e4213815503ae 0xe141d184ef0732)))) (q (q (q (w 0x11405e886b10c6 0xa94109815682ab 0x216443f44278546 0x1a14331858f0be2) (w 0x1140aa86a10d3e 0x192c41b864482ab 0x193432883990746 0x1141c281550ca6)) (q (w 0x21ae0fd887682ab 0x79243bc25f0482 0xbac17d487f87a2 0x12f423685329113) (w 0x162c2e984ed0776 0x1dac11f43bb8fba 0x52c15282730976 0x1a6433b85d3086e))) (q (q (w 0x13b61e3824f0732 0x18f431885430c6d 0x9d41dd45438f1a 0x52c0a48815054a) (w 0xdc40a4c6770ba6 0xdc434c43bb90f2 0x11b441543bb8776 0x32427f88090fae)) (q (w 0x36c43c88150292 0x52605e83bb0e46 0xe640a480bd09d9 0x5260aa8045070a) (w 0x11b436b815310c1 0x12f442c88150772 0xdc4340858b0cee 0x20cc25e415390f2))))) (q (q (q (q (w 0x20b20a9c87902a6 0xccc03d83c50a36 0x222c304407b8796 0x1ec047821108ae) (w 0xa9c152885904e6 0x197c1df83eb0ba6 0x54c1e386990b16 0x31401a80d30a86)) (q (w 0x1141c283a30292 0x191203dc155034e 0xe6432583a304b2 0x1ec0228651070a) (w 0xf1c1cc864a8293 0x6203dc07b0292 0x14440c840b5816a 0x208c11f414983ee))) (q (q (w 0x13f20a9c2730976 0xdbc00c8153032a 0x10dc17580bf016e 0x1a541c2824f0cf2) (w 0x70404643bb81ea 0x16440ca86ed0522 0x2d20e0c24f0e0e 0xe8c1dd40b58176)) (q (w 0xdca1ddc69f0732 0xe1433c83c585d6 0x31406983a30d2a 0x11434f81550776) (w 0x23203dc07b0c9a 0x86e0dc821b0452 0x19fc114c2eb0ebd 0xeee1c286a70746)))) (q (q (q (w 0x15ac0a5865d0dd9 0x2f405f80b70bb6 0xe6434d824f0776 0x194c350804502aa) (w 0x84c274404580f6 0x7dc41484f880f7 0x17242b085cf0302 0x2f43fe8815077e)) (q (w 0x27604e83ec82ab 0x5560aa80bd10c5 0x5560aa80bd0681 0xe1c1a0c3bf0ba5) (w 0xb7422783028777 0x1ea43fe887c89db 0x2d4037860a89f3 0x1a1427c85d502fe))) (q (q (w 0x19342f8858f0cc6 0x2d60aa863902aa 0xd7a0aac11d06e1 0x114c184435f81a6) (w 0x13fe02c84fd85ba 0x16422a82230385 0x1bc405482ce8a37 0x34c1af87470f42)) (q (w 0x2a60ce84a9049e 0x1bea0a3c407028d 0x2fc2bb4543888e 0x1bc405b87b28cbb) (w 0x12ac069835f0df7 0xd7e05a824f008a 0x90c37684970c91 0x2dc26082730d06)))))) (q (q (q (q (q (w 0xdc2324c24f017e 0xd041e38649018a 0x1141af80bd0776 0x70431c435f816a) (w 0x86e10d87b48383 0x54c1b8c72701f1 0x96417584370ebe 0x107423686b682a7)) (q (w 0x54c01d82fb003e 0x10dc1758259079a 0x2fc0e0801882a7 0x211c34a41c1816e) (w 0x1a1433c82f302a6 0x54e34f858f0cc6 0x54c0e080d10a35 0x164405a824f008a))) (q (q (w 0x2fc00c41538c9a 0x12ac06986f1016e 0x115437f41c1849e 0x13f434e84670c16) (w 0x70417a86ad00b2 0x2d4127804502a6 0x12a4122415386be 0x2340a3873a8383)) (q (w 0x70406680d10032 0x1644127804f00a6 0x86a0a3c19d0952 0x205c34e824501a2) (w 0x12a4127842f05e2 0x16440548147033a 0x2d4022835f02a6 0x1bc0bf8610808b)))) (q (q (q (w 0xefc35040a98c7e 0x2d405e85da816b 0x1bec4234045808a 0x2d612784ab01a6) (w 0x55a04ec0990139 0x4fc23041478136 0x3fc43a8014827f 0x41e095810682a7)) (q (w 0x4ae1df80bd0b85 0x41e12f810704c5 0x1bc1ae80c105a1 0x86e05b865c8383) (w 0x20721afc83d09d1 0x11409542e785ce 0x4ac02286228257 0xa9c3d4807a808b))) (q (q (w 0x4ae05f86de80f7 0xeee04a801d104d 0x6f2217c4010825 0x14a2230c18d0076) (w 0xa72118c33b0462 0x11ac245429d88ca 0x146e0f7841e89fb 0xdf61b080d506f9)) (q (w 0x1d3a14ec20b0539 0x9c412f45298952 0x1926165841c8b23 0x23232ec4550dc9) (w 0x1b9622a8223109a 0x88c37281990375 0x46c21346e588aa 0x52213c7fd054a))))) (q (q (q (q (w 0x6ba0a9c1530966 0x4ec3f746f1808e 0x55e08d81568df7 0x1a2e00a800d0d15) (w 0x1302015c02b0345 0x35c04641a3884e 0x14c0dc40d7806a 0x1bfe2528708884f)) (q (w 0xdf2384c4a50e85 0x13643cc437d8956 0x1c9e01a88648e47 0x1a3a29fc4030a7d) (w 0x9ac0a9468f894a 0x186626a861882a7 0x143a3a1c4ab0f91 0x12a4123450f8946))) (q (q (w 0x1d1e127875a848f 0x123a7c00710fd 0xcbc0a3400590b6 0x1d1e2528746828f) (w 0xa94151809902ad 0x15602a830482af 0xc1600680170fbd 0x1d6e254819d0491)) (q (w 0x10822aac5150aa9 0x16b23afc031005e 0xda23b5c0b90182 0x126c25984b50e1e) (w 0xb4429f80168f1b 0x1bca29fc35b017e 0xdba095c4530256 0x2e416644538756)))) (q (q (q (w 0x1bc379c369004e 0x2e406080188f33 0x7060e087988f43 0x1c3a3ccc45b0839) (w 0x12cc33447b3896a 0x1ed61aa83f48cd3 0x14c23e4c4650a65 0xee43e447df88ca)) (q (w 0x205e1d4870e8fdf 0xeac32d48238832 0x172413585fe8cb7 0xb641a387ea905b) (w 0xc0c053805a868f 0x200a02dc2dd0612 0x29e3eb84fb0fb6 0x1f6e00780070b59))) (q (q (w 0x145a3f5c4fd0979 0x64c0be4833812a 0x20ce41980e68327 0x1322426c10f054d) (w 0xec436c485b88be 0x21860a887dc8db3 0x119414e87f90dad 0x13241ef83508daf)) (q (w 0x1f8a1a8c4d30996 0x47c0aa47e38232 0x4b41d883e08ff3 0xc9c00a830490c7) (w 0x219612b8242860b 0x90243ac4d30c45 0x1ea428b42418526 0x134c1cd487d89d2))))))))) (q (q (q (q (q (q (q (q (w 0x15e02b83068737 0xc1e252854106a1 0xd46046829710a5 0xce20f4c1e90545) (w 0xe5440643398e32 0x1da435982f08e33 0xdd641783748d67 0x1723aac19d0ea9)) (q (w 0x1ec4272841905ca 0xb7420c44e588a2 0xce2406c4550ed3 0xce622a834f073e) (w 0x1d8a3d6c3950f59 0xdd42e94763893a 0x1e740e9826486eb 0x9920e9c6ff1096))) (q (q (w 0x20be25284b110b6 0x82c35e87e304f5 0xe440a882a70422 0xd543bd850e9097) (w 0xe6c1f9812305e6 0x128c34387190f5a 0xe541ed83590a16 0x82c3fc827a8737)) (q (w 0xe3415382a50422 0xa8c0f784228a1f 0xbac0d986fb0416 0x186c3598627086e) (w 0x143c0a185c30672 0x184c0c384b10c4a 0x185c2b6861d0c42 0xe6c2fc84b90ade)))) (q (q (q (w 0x17e442586228673 0xce425c856d0c3a 0x12e442588748673 0xce42fc861d0ada) (w 0x108e08c86748673 0x143e17584370841 0x19d60b7815f0089 0x362343c4510385)) (q (w 0xe442dd40d98246 0x1654219857a8d67 0xd542a783fa8e33 0x1eb622884908ef7) (w 0x1fe606080b90aed 0x195a425c3951039 0x21ac38446578942 0x2e42d6426584ca))) (q (q (w 0x138c2cf801b00de 0x168c2d3885f077e 0x16c42d5855d030e 0xdbc04b83808037) (w 0x71c079438185d6 0x78a079c26b0bda 0xc4a0f1c1cd0a92 0x46401547998f32)) (q (w 0x46625282408057 0xa7440183eb054d 0x9061dc881508ca 0x214e2d1806f0ed5) (w 0x130425f865b0545 0x127c1ac86ca8cb7 0x16e41ff878d0e5a 0x7042d1818710b7))))) (q (q (q (q (w 0x169c25483850abe 0x209442d41c18b4a 0x15742d381c10b3e 0x12a41c285b10b56) (w 0x12cc24f41c18b4a 0x1ece25987b290b7 0x1bc2435c0b104c1 0x53c072443b8876)) (q (w 0x11e442e46f18086 0xb34168836890eb 0xc9c00b800d002a 0x222e16e841690ff) (w 0x1c0a446c6d904b9 0x16ea381c2df05b2 0xebc16141c18382 0x17443df488f81a2))) (q (q (w 0x151444780f88f7f 0x33c1bf405f80be 0xffc39e40cf86c2 0x16422681be86c3) (w 0x1fe4037862a8e7b 0x1fe40bf85fc8ff3 0x50c426835e8ff3 0x224641e885e911f)) (q (w 0x224e2cb866b0d1a 0x12f4238883d0aa1 0x224c23185310756 0x1a343358597111e) (w 0x8c2447c27504ee 0x183c22884190f66 0x165c3d481b30bea 0x11a244ac66b0b32)))) (q (q (q (w 0xf04153831103b2 0x225429e854d0df6 0x424205868d0b2e 0x189c31e827507ce) (w 0x19f244ac66b0cb6 0xe341c9869903ba 0x13e436b8832912f 0x9d444b82a7077a)) (q (w 0x17640a1874504ee 0x1a343358597112a 0x9d41dd80e68daf 0x50c3a282a704ee) (w 0x225624e84169067 0x126420b87b30c79 0x165244dc25b1133 0x12cc374489d8172))) (q (q (w 0x12b4374489f896a 0x3cc08948a1895e 0x209435140f384d6 0x19ac2cb88990227) (w 0x11435948a38d1a 0x109c3a346b38d3e 0x2252213c24f032a 0x153c1c1436586ca)) (q (w 0xafc112833c8a9f 0xa1c30f4895857a 0x1a7a452c2c5057e 0x128c26448a789b2) (w 0x1060a080409153 0x5061a7839f09d9 0xcfc242878507d9 0x122424684cd0786)))))) (q (q (q (q (q (w 0x1e1616085ed08f6 0x18f2455c18d0a55 0x2f405b86d904ca 0x34c3a183590a16) (w 0xe441c385bb0d32 0x992456c627070a 0xe6405b850b0db2 0x142e1ac80d30e86)) (q (w 0x16ec07387e30775 0x52c35c81eb0a16 0x19ac2cb85d90e9a 0x19621ddc63d0d1a) (w 0xa9c08e8095003a 0x54407080e7054a 0x99408881788a17 0x12941dd80d3062a))) (q (q (w 0x16ec31e82930962 0x165c335868d0a16 0x1ec3ca81548223 0x165421385f51052) (w 0x8240f580bf016e 0x17643a6814b0d72 0x16ec0888699017a 0x1a3433585970a16)) (q (w 0x1ee35388ad0c4e 0x226412082310c1d 0x176431e86270b32 0x165c335868d1066) (w 0x16ec35e888f0d46 0xa8425c86b3008a 0x18f203dc07b07ce 0x19442cc87850906)))) (q (q (q (w 0xa24313411180f6 0x176403d86510222 0x19f401f84e28223 0xfac22d81dd0a5e) (w 0x1c2c26084bf0d32 0x1a8c346866b0b2e 0x12ac12a414b8772 0x31410a8383034e)) (q (w 0x18c02186f1013e 0x138c27a851909d2 0xd64179867d007e 0xf2c1f4869903ba) (w 0x12f440481e70786 0x116c15e81370bda 0x183c189822f1016 0x1a9c0a5827303a2))) (q (q (w 0x19ac2cc85970222 0x16ec1c883b90d1a 0x194435183bf0bb2 0x9a431e406380f6) (w 0x204c0608594813f 0x183c139863d00de 0x135435381d10296 0x1a34335859700c6)) (q (w 0x16ec04f83911132 0x19441df85d90d46 0xefc2ec80bd00f6 0x1ee0ca81ba80c7) (w 0x1d1a04fc04f0385 0x18a088c4d50e62 0x30444e40639126 0x8e4140414b80de))))) (q (q (q (q (w 0xa020f3c2bf058a 0x85616282bf045a 0x13fa120c83d0a5d 0x3b437543158746) (w 0x9f412f40ed82be 0xeee03188a68707 0x31425586c50d31 0x4dc19e86eb10ce)) (q (w 0x16ec031869f0b32 0x9f43b3863d0c4e 0xeee1dd86270c7a 0x1a9c18382370f75) (w 0x166444c84510dae 0x8de2dd80630d3e 0x183c0a588250bb1 0x1a34335859708ce))) (q (q (w 0x1cec0e943cb8c7a 0xce414984a510ae 0xe6c17a814109ca 0x1a8c36b86a709a6) (w 0xeec32885bb0796 0x74e31e80630d3e 0x96e0e9825b0be9 0x183c13e82671129)) (q (w 0x136431e817f0c4e 0x1a7c0e985f50b32 0x225c07343bb80c6 0x16ec0a182a7035a) (w 0x5fc0a5860e8797 0xeec32883cb0bb2 0x18f40e985f504b6 0x5fc12585f483a7)))) (q (q (q (w 0x1294313425b8c4e 0xeee031869f1092 0x221c1fc83490dd1 0xf2e031869f09b2) (w 0x2b417181b700c1 0x96c30740618656 0x11ec046806100d6 0x16641a48491091a)) (q (w 0x1a7c26c86e103a6 0x1bbc313406180c6 0x18445086e908ee 0x13641dd83cb07be) (w 0x1a7c2cc847f0562 0x189a030c1d300c6 0x5cc31e84b1060e 0x18c34f859900c2))) (q (q (w 0xa0c144861280c3 0x81423e406180c2 0x9fc142861280d7 0x1ac391808c815b) (w 0x166409983e5064a 0x2b403080630d3e 0x1514140861280d7 0x13642cc806b0d76)) (q (w 0x189a035c0630d3e 0xff41aa80ad8a8a 0x13642cc806b072a 0x1f32035c0630d3e) (w 0x12ac2fa837f008e 0xe541ac86270496 0x19f41c982f303a6 0x18c34f84d90dc2))))))) (q (q (q (q (q (q (w 0x6cc38041338b76 0x11c41de85510bb2 0x220c25e845b1006 0x1a7c26c866b0b2e) (w 0x18603086a700c6 0xcfc17e836d0e6d 0x11c03083c307f2 0x19f41c985f509de)) (q (w 0x18c34f84d90dc2 0x4cc34c806b0b76 0x184125862680c3 0x1c4c307406183a6) (w 0x17d444d863d02fe 0x166419e82b30496 0x18c34f806103a6 0x52c31e40618c4e))) (q (q (w 0x1a8a035c1870c1e 0x94c12b806b046e 0x1ae030865103a6 0x74c129823704ad) (w 0x176408980610ca2 0x1a34335859700d6 0x1ae0b7872080c3 0xa5c089c65b0d4d)) (q (w 0x19ac2cc813384e6 0x1841d0806b0297 0x97a035c0630d3e 0x1a7c2cc834d038e) (w 0x1ac1fb806100c6 0x184031869f0742 0x734446406b913e 0x2320dbc6e90b66)))) (q (q (q (w 0x6dc1ec83b10f22 0x736031869f0b32 0x19ac2cc83550266 0x4ce03580630d3e) (w 0x52c0e9c16f07f9 0x184031869f0742 0x52c0e981cc8297 0x1a7c1d0806b0266)) (q (w 0x982035c06100c6 0x4ce44f81b70762 0x4cc13984c30225 0x44a099c06b0cd6) (w 0x18c34f84d30cd6 0x1ed4046414b84e6 0x9841a686e90206 0xe8431387130f3e))) (q (q (w 0x227c03581330296 0x184031869f0b32 0x2fc05b859480d7 0x4ca0dbc0610267) (w 0x4ce03088a30f4a 0xa5c0b7834b0f71 0x4cc13983a10226 0x1a7c335859900d6)) (q (w 0x1ae2ec806100c6 0x189a089c66b0cb5 0x9cc08986a70526 0x4ce0c386a28227) (w 0xfdc1fa84810825 0x100c0e786d9069a 0x6dc12f8261016e 0xe842cc81331132))))) (q (q (q (q (w 0x44c03080630d3e 0x982035c06b0c1e 0x97a089c0130db2 0x1324265811308be) (w 0x204418241138962 0xc1c3ce884902de 0x165c27c41338742 0x4ca0e6c68d0cd6)) (q (w 0x16640e686a7094a 0x176403080630d3e 0x73435341339136 0x18c34f813309a6) (w 0x16140db41338bb2 0x9c403081330bea 0x1ae31382a100d6 0x2340a583a10ef5))) (q (q (w 0xa3c14886a7069a 0x1ac13986270526 0x184031869f0b32 0x1ae31e8061017a) (w 0x18403183a10d3d 0x8d405682c28267 0x1ca41aa859904a2 0x19440b884d90266)) (q (w 0x184031869f00d6 0x189c126805e815b 0x1c141aa80ad017e 0x5c42cc84d90e52) (w 0x1a7c030806b0ca2 0x1c3202fc13300c6 0x1db40e88559068e 0x1c00783bf0ac6)))) (q (q (q (w 0x15f42c380290022 0x1f404385730926 0x1f92030c56f010a 0x11b41dc87cf013a) (w 0x15f42c384bd07da 0x15dc0a883c7070e 0x184008800f000e 0x12a402f83a705ee)) (q (w 0x21c2b987090b3a 0xd401b808500fa 0x44003800f0032 0x36c2b784ab0b1a) (w 0x160c38c838080c3 0xda416c82e105aa 0x9ac3cf887b064e 0x11b42b181d10ab2))) (q (q (w 0x18425e8883077e 0x125c2be85870052 0xf1c1c384a900be 0x44003800f0032) (w 0x21c2b987090b3a 0xd401b808500fa 0x1862b784ab0b1a 0x1842af824d0089)) (q (w 0x1f404385730e12 0x1a0c01a8037010a 0x2f42b140618ade 0x93c2bb856709f2) (w 0x1c007855f049a 0x15f42c380290022 0xd401b87090b3a 0x200429840638d06)))))) (q (q (q (q (q (w 0x161c21b82eb08a6 0xe7c32e406b8afa 0xcc084806b0b06 0x1ae1c683e70072) (w 0x95c03588330ac5 0x36c2be85870052 0x3c0038577071a 0xdc384859d0022)) (q (w 0x1a0c254805f006a 0x1ae255858d00c6 0xbf419f84d907f1 0x2b60b582eb008e) (w 0x2b42c184d90fcd 0x10e42c68063071a 0x17c341824b0ace 0x19941f2816b0952))) (q (q (w 0x12ac01a80370e12 0x15cc030856f00d6 0x30c042807d010e 0x1c007806301b6) (w 0x21403e80870ae6 0xe841b840618ade 0x14c2019c033006a 0x130425f83cd08da)) (q (w 0xf9c2c6857d0b0e 0x1d143ed40638212 0x158c019806b8022 0x44003800f00c6) (w 0x1c2c00c403380be 0x9f411d85770066 0x12ac2c6806104e6 0x44003800f0952)))) (q (q (q (w 0x21c2b987090b3a 0xd401b808500fa 0x42429840338ade 0xf34385857d0b0e) (w 0x9cc25f846d0982 0xdc384859d0492 0x1ac2b1865b006a 0x15dc2c682730afa)) (q (w 0x3c003824904fa 0xdc384859d0022 0x13e40d14061806a 0x11412783e70ace) (w 0x161c014806101b6 0x15dc13982450afa 0x3c003824904fa 0xdc384859d0022))) (q (q (w 0xd642a74007806a 0xcc1248273000e 0xd42b987090b3a 0x21403e8039006e) (w 0x952003c56f010e 0x3e16082bf044e 0x4614184b11151 0x17a014c44300bd)) (q (w 0x106c17940338d5e 0xde20d847c806b 0x17a01cc41b05e9 0x101402f406187fe) (w 0x1ae23c805e80c7 0x17a03ec42b00bd 0x106c0d240858852 0x2b620d857e810f))))) (q (q (q (q (w 0x17a099c44900bd 0x113402f414b8952 0x696223805e8347 0x17a0dbc44b00bd) (w 0x128402f41cd894e 0x6760ce805e83a7 0x17a11bc40700bd 0x66c02f423b85de)) (q (w 0x94e37c805e8337 0x17a12dc72d00bd 0x1e1c02f427f8eba 0xac620d84ee850b) (w 0x17a0d0c1a100bd 0x20c402f42b3888a 0xb8e3a4805e85b3 0x17a177c42500bd))) (q (q (w 0xc7c02f4197832e 0xbd637e805e85e7 0x17a17ec76f00bd 0x91c02f43078f12) (w 0x5e620d8178848f 0x21da18fc54300bd 0x21bc02f43278836 0xcf6294805e8657)) (q (w 0x17a1a3c75b00bd 0x106c1ba434b9082 0xdc63aa805e869b 0x17a1bac65700bd) (w 0x106c13243818e7a 0xd861b0805e84cb 0x133202fc87500bd 0xdba1c3c47b0516)))) (q (q (q (w 0x114c29843bb8976 0x107423683bb0e8a 0xf9c29c82c705d6 0x67403e43bb887a) (w 0x15a03ec1b70296 0x179a02bc45506a6 0x1f0416882d30d1e 0x1c19183170642)) (q (w 0xeec03e43538ad6 0x155c2bd81830ab6 0x142c00c839f082e 0xc8c16785e710fe) (w 0x148416382cd0642 0x1c16983170a72 0x212c285801880fb 0xb1c166807d0b96))) (q (q (w 0xd4c00385390a42 0x1f41c2887e80fb 0x1c18b83210646 0xc8e1cb837880fb) (w 0x1c7a1a9c0730c29 0x1c046402d805a 0xeee00386de811b 0xcea140c0070501)) (q (w 0x1c1d7433b800e 0x7e600381f8875f 0x115a1e5c00707a1 0x1c23a43d1800e) (w 0xf96003848687b3 0x150214bc007052d 0x1c2a243e9800e 0x876003821c87d7)))))))) (q (q (q (q (q (q (q (w 0xc5a1ffc0070cd9 0x1c2a44317800e 0xb4600382d0880b 0xb4a190c0070641) (w 0x1c16642d3800e 0x101e0038588859b 0x88a082c0070209 0x1c2f64223800e)) (q (w 0x109600386008837 0x187a213c0070c31 0x1c17e4429800e 0x57e003815e85fb) (w 0x8c2123c007048d 0x1c3724231800e 0x110e003853e8857 0x1bca095c0070255))) (q (q (w 0x1c1a84445800e 0x111e003870286a3 0x19d20f1c00703c5 0x1c0794449800e) (w 0x79e00381e681e7 0x3b210ac0070429 0x1c45240ed800e 0x7240378106800f)) (q (w 0x8cc26741078026 0x64e0e781928467 0xe06127819d0701 0x10a2225c24f0679) (w 0x113615d826101fa 0x10a422bc0d1047d 0x1eba157c251055e 0xa240884475849a)))) (q (q (q (w 0x11e61f582c28223 0x11f619e805307d5 0x1f3223fc28104c1 0x52c01982450076) (w 0x129442e4483833a 0x8dc0a5849e890f 0x125e02980f8846f 0x1efa250c06b098d)) (q (w 0x3f407944a781a2 0x76e202840703b6 0x10162ea806f0f41 0x101e0e9806b0991) (w 0xdd6014806106e9 0x11ca254c40305a5 0x208c3e444c383e6 0x13960c284eb085e))) (q (q (w 0x1392275c451085d 0x182c34286630b1e 0x61c34e44e588a2 0x17c2272c60b09ca) (w 0x139630584e502fe 0x14241e780c90789 0xf921e2c3cd0f92 0xf9621382bd02da)) (q (w 0x36c40686c301c1 0x203436180e6884f 0x7ac08e8517012a 0x13940eb82a7054a) (w 0x1a7421380db034e 0x163c3318685104a 0x6208ec7cb0baa 0x18e4272806f0172))))) (q (q (q (q (w 0x47608e84278182 0x1bfa277c455109d 0x1d5c34a44f5819a 0x4640fe844b031a) (w 0x13bc33c86230526 0x114272822b0c72 0x13fe150811d0b6e 0x13fc284c24f0c45)) (q (w 0x13fe08e85b70d3a 0x10dc34a86ad1111 0x1d8c16845218cf2 0xd4290837f019e) (w 0x13c02c80f701de 0x6ec1ba81bd0076 0x16dc022822b0c72 0x106416a82a1023a))) (q (q (w 0x139427f845110e2 0x72401281e081df 0x13c029801900de 0x14243d8401989ca) (w 0x16dc11586390032 0x13fc2288419023a 0x93c27a401989ca 0x204135802481ef)) (q (w 0x2b404381df03c2 0x6400982e301ee 0x16dc022822b0c72 0x114420c82a1023a) (w 0x6607784e509fe 0x1222022c4050c71 0x3be22881df03fe 0x64326827d0c45)))) (q (q (q (w 0xaec125862281ef 0x1394133822701ee 0x79207bc0190c9a 0x139400c864d044e) (w 0x193427282670142 0x48437b411d8032 0x124c38941218246 0x4840bb808d07a2)) (q (w 0x188c13e824b023a 0x1394133842701ee 0x6631c80190c9a 0x1baa019c47d0065) (w 0x3ae0af819901d6 0x17c207bc4d507c9 0x47634e80190306 0x7fe2f881830d39))) (q (q (w 0x148a1bac44f0ed1 0xbec00f82d70ec2 0x1ab420586630b1e 0x10e41ba867905d6) (w 0x4741b580190be2 0xdd42878678803f 0x6ac00f43d1823a 0x7e1e880190be2)) (q (w 0x7c34a88470c45 0x841dd43d1806a 0xb74445830900b6 0x13843604021889e) (w 0xc26235841e80b7 0xb5417f833f091a 0x11c21d820900b6 0x19e41e885b70d86)))))) (q (q (q (q (q (w 0x108417486950042 0x17c408e801f0872 0xe1407140218032 0x19e41cc85b7008e) (w 0x642f88021072e 0x13a202dc01f0d2a 0x39c04c81170f52 0x198c2c7805b107e)) (q (w 0x10e41c2843b0d0a 0x19e41cc85b7008e 0x7c34a8021072e 0x13a2010c0190be2) (w 0x1fa407380e3022e 0xe642db80450f52 0x139434286630b1e 0x11634a80190be2))) (q (q (w 0x211c36a87cd0b6d 0x188c25582dd006a 0x840c780450d2a 0x47400f80190be2) (w 0x63c34a8045103a 0x642f8801f0042 0x642f880210356 0xd442386c28043)) (q (w 0x1a54311802103ba 0x86200fc11d003e 0x1e403b8423054a 0x862010c0e5005a) (w 0x11604c85190df6 0x107c2a6845b08d1 0x60c0c0843909c6 0x163c32682a70352)))) (q (q (q (w 0x17c427281d70cc6 0x63c13c405b8032 0x116c20f84bd097e 0x1ea428e854d08d2) (w 0x10e40eb86630b1e 0x7c26a86a10542 0x139400c85f10306 0xa8c0f9841e803f)) (q (w 0x1ea4436820d031e 0x193402d84270baa 0x1a14331858f003e 0xb8c00c85f10872) (w 0xc4a00cc01903fe 0x205414e401f8482 0x1f8c428405b8772 0x1f843ee850a80f3))) (q (q (w 0xb1a08ec1510722 0x20b40378153110a 0x1724192831b0bfe 0xcc419a841c831f) (w 0x6ae1c482588353 0x6a20ffc3930fe5 0x77401c42418872 0xe4443041418282)) (q (w 0x173c1ec863284f3 0xcbc1f68137028a 0x1a442d880190666 0x16c41c882790c8e) (w 0x1f5c0a080190256 0x17ac0d484370ce6 0x10cc0d441418482 0x7fa0a0c1410d12))))) (q (q (q (q (w 0x1f5c34841a98882 0xffc069861c83ff 0x906340835907b6 0xe3c1c4801903fe) (w 0x6a42d882f7070a 0x173a14ec32f0662 0x90219ac3bf017a 0xcd400c83a106de)) (q (w 0xccc19887d70d22 0xcbc0d485b1053a 0x1c22120c2f70662 0x6741b887ab06ee) (w 0xdbc319861d0d02 0x50403583330662 0x1a441c782410bd6 0x134c1cd429d8fae))) (q (q (w 0x66c16c808c865f 0xbc413f80850932 0x1ac26986b5065e 0x5040db87d70d22) (w 0x6412085eb05ee 0x3429c4085853a 0x218a0cdc017002a 0x59c23f847b0022)) (q (w 0x106c1c384b104d2 0x461ec816b09aa 0x62120c39f0031 0x135c00c416b82d6) (w 0xa761d0801884ff 0x6216cc4d90031 0x134c00c416982d2 0xd261a48018865f)))) (q (q (q (w 0x621bbc3db0031 0xf7c00c438787ae 0xe6e1ee80188733 0x621a7c34f0031) (w 0xd5400c439f87de 0xe861f8801886ab 0x621d2c3a50031 0xe5400c439d873a)) (q (w 0x5c60b88018872b 0x621ddc3d50031 0x58400c416382c6 0x5760ae801882c3) (w 0x620b9c1730031 0xff400c416f82de 0xf561f9801887a3 0x621ebc3f70031))) (q (q (w 0xfd400c43d987f2 0x661fd801887b7 0xf8a1eec3e707c1 0xf9c1ab43df87ce) (w 0xe9e1f383a686af 0x136a0bbc3e702ed 0x20422443e187ce 0x1e125800687c7)) (q (w 0x4820b6c16d0465 0xa4c4174121824a 0xce1288032824b 0x1cfa075c25101d5) (w 0xbc0a442338632 0xc661a784908293 0xcc6199833106dd 0x2ae1eb80ab07a9))))))) (q (q (q (q (q (q (w 0x1a02199c23b0645 0xf961c283950662 0x19ca1f3c34907a9 0xd3c1ea43ef810a) (w 0xcc21f2c3e507de 0x1a441bb86810712 0xda2198c3e50fae 0x1b8c16d43ef875a)) (q (w 0x113c39283ef0336 0x19ca0cdc24105ba 0x66e1f2819b0662 0x8ec17784470605) (w 0xb6e1a782410776 0xbbe11584670c09 0x17ac177828503fd 0x504339834f0306))) (q (q (w 0x2160cd8689010a 0x2143eb832f0d21 0x18ca0a0c335010b 0x191c1df85cf0022) (w 0x1f5c348808504f2 0x2140a085b0810b 0x5061a78302810b 0x66e1d983b5093d)) (q (w 0x30a0ffc3ad0659 0xd241e842798212 0x12e042804a85df 0x1ada13dc08504f5) (w 0x214274432d810a 0xcd6042852e8663 0x14ca1d6c08509ed 0x21427d43b3810a)))) (q (q (q (w 0xfbe04284e687cb 0x14c21f8c08509bd 0x21418943f3810a 0xfd604287d08627) (w 0x14020acc08502b1 0x21441343f7810a 0xfee042882a87f3 0x21b21fec08510bd)) (q (w 0x21428f4405810a 0x4fe042813e884f 0x4e221dc08509f1 0x21428b4139810a) (w 0xd7e042835e8893 0x1bea0abc08502ad 0x2143ef447d810a 0xae042802a89a7))) (q (q (w 0x142a26bc0850f31 0x2140e844d9810a 0x136e042889083a3 0x21f226fc0851065) (w 0x2143f744e1810a 0xf1604283c489cb 0x112273c0851049 0x21400f4045810a)) (q (w 0x16e042805a803f 0x201a042c09302b1 0x8241e582a30732 0x149419a4093865e) (w 0x7341ac833282b3 0x12860e984a08667 0x8ec191813305b5 0x1aa20e6c359039a))))) (q (q (q (q (w 0x10bc39f42db86b6 0x1fe03f84a68647 0xa02253c45b0625 0x99c10a82bd02e6) (w 0x128c1bb84ca842b 0xc6622a831889d3 0xe861aa83a108f1 0xc2a00cc3550031)) (q (w 0x5cc04644f5869e 0xf2c24644f782c6 0x13ee035830689f3 0x132a1bdc33f06f5) (w 0x1a14dc29b0732 0x20da27fc3eb02e6 0xe1c25045018712 0x1426140825e8943))) (q (q (w 0x13e2285c1690119 0x145e23b87ff0732 0xfa228ec4371031 0x5021f4c4c906aa) (w 0xd3c186414188aa 0xb641d0430d88aa 0xfac3be84248743 0x116c28e44258956)) (q (w 0x1ccc041813c8a3f 0x16433f408384fa 0x118c1de801e8a43 0x19bc2cd84e68a47) (w 0x3cc034847e8a4b 0x1ce443984b50202 0x78a079c26703b6 0xc940a9856b00da)))) (q (q (q (w 0x99c03780f30636 0x3ce1f7854680db 0x216070808501c5 0xaf2071c2d909fd) (w 0x92c11a80e305b2 0xb640b882c281c7 0x76e110815e82a7 0x171a0f1c2350575)) (q (w 0x214c2cf42218ff2 0x9440f1431b8b4e 0x9041a783d0864b 0x13fe271840487df) (w 0x14a6108820b0661 0xc7a168c35d05a1 0x16405a83150072 0x5bc0b0808c862b))) (q (q (w 0x14be0c2832c863f 0xe4426c453188ca 0x3ac02984788a67 0xca29cc24f0372) (w 0x3d40e14033848e 0x3d615a824f08a2 0x172c2ab85010ad5 0x2fc29fc0b7048f)) (q (w 0x1bb40fe8033053a 0x150612787110556 0x150e3ab85010d49 0x19ec2a2c4670c05) (w 0x19403383410a86 0x11d424084cf048e 0x6640ca8153011a 0x3c40dc81c3031a)))))) (q (q (q (q (q (w 0x3d42a080cd01a2 0x7f415a803301da 0x1961d1824f0556 0x3c6127823509dd) (w 0x3d601a88470a7d 0x65424084cf0046 0xfac02981b90386 0x93c11a832501ee)) (q (w 0x3c4032803301da 0x65405f80f480cb 0x196032829c81db 0x14c1f580e9047d) (w 0x3c612782af0372 0x70c01184810099 0x3a4214808d0b96 0x93c06680d101a6))) (q (q (w 0x3c40cc815f032a 0x109405b85ca809b 0x13407c85d100a6 0x6640af8195049e) (w 0xb62026c06501e2 0x3d602680330a02 0x3d407bc0b70aad 0x93c07c85d100b2)) (q (w 0x3c40cc815f032a 0x15c2ab40f580ca 0x2fc1b58039059a 0x33402681950066) (w 0x66407a80d1011a 0xe241b9405781e2 0x15c157c2eb048f 0xcc02680f5018a)))) (q (q (q (w 0x174405b856a809b 0x93c15780c50e22 0x3c40cc815f032a 0x15e026803300ca) (w 0x93c388852101f1 0x34421484ee81eb 0x13402b80f5049e 0x194078819902be)) (q (w 0xad605f8556855f 0x15c07a80cd055e 0x3c40cc815f032a 0x109202bc04d00ca) (w 0x3d612780d3092e 0x13402b84d50d35 0x3c40cc815f01ea 0x76c075404d80ca))) (q (q (w 0x8f4398808c80af 0x3b4019406581a2 0xaa422b40338222 0x1c12785390852) (w 0x192075c04d00ae 0x1960758199009a 0x3e2019c03301d5 0x93c01980590746)) (q (w 0x11e2019c06500ae 0x13412780530362 0xa72026c0eb00ae 0x93c02680f90066) (w 0x172a019c05700ca 0xf42026c0b7017e 0x75202bc3eb06aa 0x34411f8291085e))))) (q (q (q (q (w 0x1ec0fa82230456 0x19612781950a56 0xad2075c04f01ee 0x10cc33d8065016e) (w 0x1732076c431086e 0x27c104874d0176 0x191412780650aae 0x8ac2a240bb8066)) (q (w 0x27c03d855681e3 0x2ec33d824f01e2 0x180c11587bc8177 0x155c33d8195030e) (w 0x3e2027c04f01d6 0x88c0688161053a 0x93c05d804f0386 0x180c2c28630809f))) (q (q (w 0x1b7405f8557030e 0x13e05b81a7009e 0x52205dc2910119 0x216427f40eb83e2) (w 0x114403d40f1830a 0x82c13b835f0d2e 0xa9c15282090422 0x93c2c2860901e2)) (q (w 0x13431b865f0b16 0x2f41a0407b8d36 0x14c1f180f9053a 0x1343768291011a) (w 0x3c612786ff0e0e 0xbf4019807b0c95 0x3a40ca85d30232 0x344127804d017a)))) (q (q (q (w 0x672026c63701e2 0x2d4026407b8072 0x1641d284f4809b 0x3d628a83b281e3) (w 0x13ba07bc1ef0545 0x115407840f98456 0x4460cd83b681e3 0x9ba094c129076d)) (q (w 0x58616182bd02d6 0x240dc842b00b9 0xb0c06c81730246 0x1242004c24b047e) (w 0xb6422880d986aa 0x4f609e86f48247 0x1b520cdc0270d61 0x6e606a81b1872a))) (q (q (w 0x75616c84f70585 0x9641f280c707a5 0xe2c175845306e6 0x2e40608316818f) (w 0x18e031885a83b7 0x5e20fac32f080d 0x108c13d41798526 0x88e0f580470426)) (q (w 0x3ae3ab80eb0a39 0x14097805305f9 0x624075814b033a 0x13412785fb0bfe) (w 0x115402840eb8bba 0xdac01c81950ab2 0x6fa028c0b7009a 0x164127805108aa)))))))))) (q (q (q (q (w 0x1462ee80eb0c06 0x6740d186bf0009 0x3ac30180510296 0x1462ee824f0bf6) (w 0x674002c0a50009 0x296127814b034a 0x1afa002c24f0009 0x8fa075c5dd049e)) (q (w 0x156205dc7070176 0x344066808d0326 0x125439580eb0176 0x177412785fb000a) (w 0x183422880510c1a 0x132002c5dd00a2 0x14430680a50a1e 0x1774002818d0bf6))) (q (q (w 0x1418a8602800b 0x16028860d0bba 0xefc028c32f0225 0x2ee06085c104e2) (w 0x142d185ff0239 0x3fc2c840cd8bfa 0xcbc42e812508be 0x2ec03e84b1019a)) (q (w 0x17ec30884a50526 0x2ee00285a30bfa 0x100c347835b0645 0x17ec2ee84510176) (w 0x100c22240bb8c22 0xd642558395093e 0x100c05c8558819b 0x11440608871093e)))) (q (w 0x168c26f85c10bba 0x2ec2b485ff0bfa 0x13ac38740bb800a 0x3ae228835b103e) (w 0x2ec24c87b30821 0x17ec2ee845101d6 0x177 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,824253300076806184),(3,9445602263833748250784),(4,42539636778674775283282089069593690208),(6,128657491853445),(7,633883637795520631412775714968),(8,140200686084253),(10,128657491853459),(11,128657491853475),(12,9445732883614561083488),(13,83569662500888),(15,477431042954067974),(16,50512448904817560358430119513802473476),(18,108312365498509),(19,14497235077),(20,15638241382),(21,29016544167688114276597769),(22,387345853851033604),(25,106115154387097),(26,13423403111),(27,1144045712696524903),(28,14362927207),(30,396339309344661509),(31,396356901530705925),(32,3246811620502199779345),(34,119685464129957286161620998),(36,5354813653491273922465216791248900),(37,21762362033678585266511876),(38,100616656592982),(39,900820542130692168),(40,631423775984059767448254251104),(42,534852968530387177594783252633),(43,77379222318075853432684640),(45,38386973738388088772993030),(46,900803498022609028),(47,9445881518896750977126),(48,15369789542),(49,1108014715043799142),(50,8560320675132556468377),(53,17114718310),(54,9371815286988483043454),(55,102815948365981),(57,106115490037788),(60,572010484895834137),(61,963879733946556583),(62,729663412841750553),(63,534850550051491080441796223129),(65,5071080302594495195707011029581981),(66,1947329218741984937039550105174022),(67,819750800901554279),(69,48380659310597),(70,11678236816),(73,9408911431621575180353),(75,3837319124235667931153),(78,436900846807425041),(79,8560118009301034016901),(82,8449451059505949515878),(83,314468810276274563582278516766),(84,1144003926086893609),(85,1153043564894232672),(86,100067035111527),(90,118209782292633),(93,69218087546915120434479144),(99,311992930234597289529759514649),(100,152834129723415),(101,152837887868951),(102,9224403479379225845856),(103,9076770979995400216723),(107,968374536876777616),(108,1153049059768016992),(113,869298094457823328),(117,15369658537),(118,7379521881134630510695),(119,77379701910895524870201513),(120,905332388095271008),(121,32040076422541273758973982),(122,162185079373890),(123,35737349513255),(124,905324691782443161),(125,153387912118299),(130,986391133604241540),(131,9224353924940186362019),(134,125908242997444),(135,396343707391172625),(136,9224480046622822850770),(137,633902378211769004919182688412),(140,1148520721666203814),(142,53330743664665),(144,6936818046012461686943),(145,8449478077255422976096),(148,9224371956382669463703),(149,125907571646617),(153,15638012006),(156,19949674307561288246730758),(158,611599810320227596698427637912),(159,15089873537195483340806),(160,7969898772232433639520),(163,237708969987889299084955287558),(164,297262866858565636),(165,16577388646),(169,7121298997547969486944),(170,423386749323436063),(171,237713201929364838273316487174),(172,178677753790530),(174,88521357631584),(175,106114550341785),(176,633883637795511625313234026592),(177,106113677910112),(180,88521223315552),(181,106113677893728),(182,7674714822310257369228),(183,88520954880096),(184,106113677860960),(185,106113677795424),(187,5940563246247708852321),(188,5172633493306693372589154583625831),(189,1126035160867070115),(197,3689646076509256990724),(199,8670811984535327440924),(200,161631296618535),(203,842268249416818790),(205,972892978703171735),(206,100616656707686),(208,1071967224515027046),(212,360328107062009881),(213,56631157776457),(216,1108003719121911904),(217,218257487667206),(219,15637749862),(220,9076766467048917327968),(224,83569729544216),(229,1058449278337654947),(230,118210989703264),(232,53330743500806),(233,17114783846),(234,7121298997547969658976),(237,13758644381),(238,15369691337),(241,7121298999747529744544),(243,9445602263834016809120),(244,35738289037351),(250,1148555356684468320),(251,216058464092164),(252,131403519107230),(254,968378385838825625),(255,135255098646747),(256,1053962173263609884),(266,77378373740823016268734560),(269,105563989155904),(270,7121285486199130292377),(272,105557411569692),(273,2555801509572319268796017898889222),(276,680100174488068169),(280,1126002723462160541),(281,1053969871523299533),(283,1126015367845797990),(285,118210990497894),(288,14564270176),(291,47833655328790),(297,7969961829224621981798),(300,463922444571959369),(301,15369576550),(306,77075920906967278381351015),(316,83572682686493),(317,4648863258642112184326),(319,141304358510688),(320,106115691405456),(322,9445881498006969516134),(331,140200551866512),(333,77380661420849018107584608),(334,14563876960),(335,31435650374687562276347921),(344,109962437927015),(345,125907840344166),(355,89070240825411),(358,108312768168068),(359,109412279795844),(360,14161297540),(361,124805442584708),(363,178127595151364),(364,17248559200),(365,125908779991241),(369,1876070),(371,1026939476726350024),(374,179226167279687),(375,1153040265621274720),(376,14362935495),(377,129205167038566),(378,127558718357606),(382,6789226070776260657254),(386,1126035162478100684),(387,1153052358101770342),(388,131398619684902),(390,7969898771131109802080),(393,477436542122999852),(394,1031434827868741785),(395,112710814679172),(396,1153032017337983072),(397,83565836730392),(398,8449496083956478656540),(399,95668317397088),(400,120407396073604),(401,127558718603482),(403,5071211524843159262822961450909799),(404,999917878962077879),(405,1031433178601300070),(406,477431042953756676),(407,17249067104),(408,1783450743219552262),(409,122060220735590),(410,217710416576578),(411,1044931881915957381),(412,9408659227293394673689),(413,9224214310602019152016),(414,855785096552456294),(417,184723389874192),(418,184724396580880),(419,855784545856962662),(420,14027432032),(421,6752301057431114416230),(422,529898788860971562557512056854),(423,14027399264),(424,77380661420849018376011920),(425,103366307348508),(426,14026940512),(427,941364485729419361),(432,15369314406),(433,137453853434003),(434,1876179),(440,1148526768912932966),(442,1876169),(443,140202699579488),(445,1004417622379003936),(446,999917878961954963),(448,905324141758062694),(449,9224241334949502181546),(451,140202699612256),(458,14564384864),(460,140202699120736),(461,122609976205408),(462,119311441272928),(463,122609573568608),(464,65591937322412338755010656),(466,119310501748832),(467,977398780306587745),(470,1751925545827958790),(471,12953460894),(477,122610245099616),(482,2576121064027090166835650098470936),(485,11879686302),(488,1153040265822601312),(490,1153043564894748768),(491,1153043564894355552),(492,1153043564357484640),(493,999917878492004448),(494,1004422578033639521),(495,1144036915529629793),(496,141304291393633),(499,1153043564894724192),(500,633902378359595186577259028576),(501,106115691372688),(503,140750978547808),(504,213862125879362),(505,477434343099744284),(506,14610393299268996825094),(507,2231322579062868125070471123304454),(508,2435177399806268063748),(509,217710416633922),(510,217710081089602),(511,8191327264458147430550),(514,14610114065644726231046),(515,1153061709118160998),(516,119857371906203),(525,106114550341789),(530,7932969247590541762704),(531,2361466993502127783942),(532,106114751733918),(534,125354794885148),(535,15772483813),(538,463926291855884326),(541,4685770268034512166918),(545,1053968221047300242),(546,118761349988509),(547,128657491828933),(548,14811038588914364519153670),(549,855784545856987238),(550,5071080303198995012513821204152477),(553,50033685356614),(559,131403183644834),(560,1044931881914916873),(568,1648378493627318318),(569,1648386740300103726),(574,14610114065644726198278),(575,9224241334949501943952),(577,55617340003330369727954969),(579,1153061708312830135),(592,9445881521097921052768),(595,499954540259852332),(596,125909316288644),(609,1648386740300103743),(614,1153061708313116862),(616,631424986976139913709242269847),(617,432395046680371228),(619,31435871789668988168454188),(620,3579064703355107614726),(621,55531847303174),(622,9076766462650938220691),(623,38386641696994760658722822),(624,19949084011750379046961158),(625,218257487347716),(626,224306882166829),(627,55529766625286),(628,9445881521097653338208),(629,15772459177),(630,1031443075883933894),(632,3252489),(633,3318025),(635,106114550341728),(636,1153052360450613406),(637,1153061703950606438),(638,127557308907631),(640,572013784035156041),(642,2760999),(643,15302344733),(644,9224241334949502075024),(645,783714856452989024),(646,9076667383459068715158),(647,56630687899686),(651,77380661402828573961986144),(653,495453140528128047),(654,60480052453449),(655,58830785011785),(657,454899849201164294),(658,139646433271837),(660,14610114067294798987270),(661,125905491247267),(662,125357210992685),(663,477431042954076166),(664,49482452803590),(665,436885452100935686),(681,83018027180057),(682,3006759),(683,900808995714924616),(684,774708206148550700),(685,756693807639068712),(689,729668911339962396),(693,1144003375592931454),(699,864780198695960640),(701,1026909785281298532),(706,6899906537418279641241),(726,729666712316706840),(741,963859390498111574),(755,100066430959748),(771,9076667381809801404573),(791,102265454215300),(794,15302230184),(801,125355601133596),(804,60480119693379),(813,572013232198787134),(816,1022421581300023446),(820,1108014716319056059),(824,109961364119641),(835,1031425481550143624),(837,1053962173263970376),(839,1148542163887808695),(841,680091924392255496),(852,125908578615497),(853,117657945514073),(862,53330676531225),(867,1126035162142490787),(868,1108007568621101254),(869,117661167190105),(870,1153049060573552785),(871,1108007568621101206),(872,14966317166),(873,35737349365785),(874,1108004270018969750),(877,9445804950007913652393),(878,1049448671051579432),(883,97318120980524),(887,9445881521099196866743),(890,1112493574183149722),(895,1148520721666203798),(900,1148520721598955670),(901,69825498636350),(903,128658230165701),(905,9224218816401341014189),(906,1144024266716463193),(907,109963377836121),(909,161631296610313),(910,999919527893885085),(914,129208187396292),(915,124809066594455),(919,125908578615501),(922,981870491076845714),(923,40134926082070),(925,9076653869361651851427),(928,396356902134743065),(930,35738288889881),(933,16040058942),(934,53330676416541),(935,846771848305803397),(936,35737148137504),(937,140751448440943),(939,463926292795432998),(940,9224480048271821783237),(943,6980165639),(946,1144045712361414830),(949,89070979186712),(952,125355600674861),(953,1053967671761666148),(954,869298644482179100),(955,869299743725256744),(956,1053962173263577112),(958,9076653869361651900585),(959,15369535657),(960,8560262142083443769353),(961,77378373745322217379725465),(965,9445602263833278414911),(966,138004078985403),(967,7711207445555250233352),(969,15369781381),(971,633883637721706630221302857880),(973,125355601100824),(975,1058450378654703789),(977,7711207445555250249796),(978,9224227824150619988131),(979,1071984266475348105),(980,218257487634438),(982,1153047412648313001),(984,1031425481348817032),(985,138004078829755),(987,539807147055730798064091488402),(993,35738289020969),(994,1053962173263904832),(995,436897545118228497),(1001,5905784839),(1002,1053962173263708200),(1004,8523096095),(1008,48380659310599),(1009,48382739734553),(1010,53330676416537),(1012,396339309143334929),(1013,1044949474571444318),(1014,15369535651),(1016,51987721358521939121127440),(1018,31435318265738591692202009),(1019,1157550457016320096),(1021,35736879570961),(1022,69823350825001),(1026,16040058974),(1028,69826371133527),(1030,15369576617),(1031,1153052360249286801),(1035,128658229993563),(1037,7379400247656378327068),(1038,14497276100),(1039,127558718480580),(1040,1108004270018969695),(1044,53330676359185),(1046,851283138406875164),(1050,1108007568553877702),(1052,923341289315180701),(1053,1369149815346544656),(1054,218259836649478),(1055,57181517258799),(1057,3579064711051554848799),(1058,12483076125),(1059,118210789040281),(1062,396352503484194833),(1066,1148555360443310255),(1068,69825901109295),(1074,74356022311808544502120598),(1075,9076640358562769789097),(1076,1044941228704391337),(1077,1126004373065261203),(1080,16577790181),(1081,1144042962843959422),(1084,963840145755930691),(1088,3579064689608527888401),(1089,8523595823),(1093,15369781449),(1109,125905491222567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470728,get4 s2470728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c30481dd0c05 0x142d180bb071a 0x4960f881908177 0x7dc20e84210a22) (w 0x10740928420825f 0x149c28882ed024b 0xe340c9c18903ee 0x7340cac4330726)) (q (w 0xe442ff85690347 0xe4c301838d0c12 0x142d180bb0c1a 0x6440f781e8834b) (w 0x7cc0f682a2837f 0x8241a7848a83d3 0x7a423e82a709b6 0x14440df841f08d6))) (q (q (w 0x20f4219818903ee 0x2543498248837f 0xa9c152821704e6 0x168c2fe856908fa) (w 0x8f628c81a5000a 0xd3c308832f0509 0x8240f586bd0cb6 0x12c40fa423f8bfe)) (q (w 0x9cc13a861103eb 0x8f411f82a30fca 0x20f40df814b033a 0x17f42ff856908aa) (w 0x142d185fb0bba 0x20720dfc0bb0c1a 0x254010423f872a 0xfd412c82a7007e)))) (q (q (q (w 0x220c260847108fa 0x136c1e083ab097a 0x14f428c84630a46 0x17fc2b4883d0aa2) (w 0xa160f484728043 0xa460c6841f0339 0x3de20f883f01ed 0xdc403584d105e1)) (q (w 0xa44384823d01ee 0x118c21e85dd050a 0x17fc2b4883d0aa2 0x18442588293094a) (w 0x6940df86030042 0x142d180bb0c1a 0x112002c5fb0bfa 0xa9415187a9041a))) (q (q (w 0xc22010c5ff0ad2 0x129402f84870872 0x210a022c119031a 0x83411184e10686) (w 0xcbc1c881510fca 0x14dc1fa8611008a 0x15a401087fb0f52 0x69c06d82570bfe)) (q (w 0x862fd85fd000a 0x842d180bd0b81 0x129414980508043 0xefc21d82710c22) (w 0x17fc2b480210212 0x1600285fb0bfa 0xfbc304851d0c05 0x4600885fa8043))))) (q (q (q (q (w 0x101c27484f70041 0x442e083bf09aa 0xa2442a86ef08d6 0x4600284d5094a) (w 0x4600884b10bf5 0x10e4301825b0c19 0x922010c441087e 0xdba022c18d0aa6)) (q (w 0xbac28f8313079a 0x107a028c5ff0712 0x116255845b008a 0x11423487a90a99) (w 0x14430488470b46 0x17fc2b48603006a 0xb8c1ba840b0042 0x4430886350bba))) (q (q (w 0x53c3ec87f08043 0x122c19f83ed0772 0xf1c235845b08de 0xc62022c38d1012) (w 0x181c2fd40bb85b2 0x170402286090956 0x168c22a80bb077e 0x1b9c125833d0066)) (q (w 0x1702022c0050542 0x2ee2ac83bf0182 0xb640ea886702c1 0x12ac26e873b0176) (w 0x2205dc0050496 0x140421a82d9031a 0x2ec30482eb00a2 0x92c19e80450c06)))) (q (q (q (w 0xa8401080330dce 0x460088611000a 0x17ea010c3930e81 0x16008800504fa) (w 0xae420d81fb0105 0x58c1d740118706 0x11616c82bf057a 0x17e2028c3af0f15)) (q (w 0x129c25e4005800a 0x2ee12082da8107 0x3de1d8812d07b9 0x113208cc4ab0d8d) (w 0x46125801104fa 0x144a096c15d0a15 0x53e092804909e6 0x146a0aec1ef0321))) (q (q (w 0xfd423941a583e6 0x1342d541bf8aa2 0x16d20f7c5e50c2e 0x211c2d041fb872a) (w 0xe5436442238bde 0xb240ac82d6847b 0x96e05c856a82b3 0x145a148c2670009)) (q (w 0x12157c47707d2 0xcbc1ea42b5845e 0xf240aa42b9869e 0x3400a82ce82ab) (w 0x99c16042d7802e 0x2e42bd422f845e 0x114443842678182 0xbb6366800485b7)))))) (q (q (q (q (q (w 0xc262ae85ab0875 0x502192c4ab0479 0xe1436580390d56 0x16ac291831a8283) (w 0x1de21a0c4670aba 0x12ac36483bb085e 0x16bc3658035071e 0x11441c282dd05c2)) (q (w 0x5041c2881c8687 0x16e40e085a50686 0x43436541418682 0x4361c2881d06d2) (w 0xeec3bc86690b4d 0xd642d284ab0d92 0x16bc3658035071e 0xe1408682dd05c2))) (q (q (w 0x4360a0879b0382 0xcb20a0c2410d51 0xda40c2842f102e 0xcac1e282588383) (w 0x7041ca81fb05e2 0x3ac22881410b5e 0x16e4232855d0b56 0x1daa075c10d08ce)) (q (w 0x110417f82d50fda 0x119c2dc81410b5e 0xac13b81470b3e 0x1d442d5855d0272) (w 0xae08687c30ffa 0x16d417182590b5d 0xac24e83591116 0x1ff409c84d30756)))) (q (q (q (w 0x15742d580eb0b42 0x169408684670b72 0xd8428f85ae8057 0x7ec41040eb901a) (w 0x3ac25e80350b6a 0x129c40682db06c2 0x148c2d585b90626 0xac1de83090b42)) (q (w 0x196a075c5ab0aba 0xc6a086c85904ea 0xa9a015c02b01d6 0x43402d84e5027e) (w 0x15742d583bf0636 0x203c002402b8056 0x3ae235851c80b7 0x41404680670e9d))) (q (q (w 0x19e25882610206 0x109a081c02b0b51 0xddc15c4105834a 0x4fe40d85d28273) (w 0x10820a3c31f05dd 0x14426041c18596 0x14616c83c30736 0x181a0e3c1c70009)) (q (w 0x4613480110926 0x9d616e881f0281 0xae623283bd0a5d 0x12138c1d704e1) (w 0x9b4002426b84d6 0x8b6116800484db 0x9ba115c22b0009 0x794002426f83ae))))) (q (q (q (q (w 0x77e0ef800483cb 0x120f0c1e10009 0x7240024227844e 0x1d60eb80748393) (w 0x1210fc21f0009 0x1a400241c5838a 0xc2619d800480d3 0x1218fc7b10009)) (q (w 0x1e7c002433b8e26 0xd7e1e580048687 0x121b0c1d708bd 0x1614002421d843a) (w 0xdc641c800486df 0x121c1c7a50009 0x1bc00241cb8396 0x8c6118800480df))) (q (q (w 0x44a19cc1d70671 0x3c002411383ae 0xc1e1838004801f 0x12179c2f30009) (w 0x3bc0024197832e 0x41e083800481df 0x121d1c4fb0009 0x85400240938126)) (q (w 0xec627c8004842b 0x12036c06d0009 0x75c0b040f981f2 0x75e157800482c3) (w 0x12117c22f0009 0x1f42d6400580ce 0x184a006c015001a 0x12b426481d7052e)))) (q (q (q (w 0x11dc049848d06aa 0x3600b800c802b 0x19e261815d083d 0xa9441f80991075) (w 0x1444033807d8546 0x138c0fb85190aa2 0x60c0c484330ebe 0x1f6219807c80cf)) (q (w 0x1854309829106a5 0x75e02686208133 0x1fc1d7805702a5 0x1d94245405782e2) (w 0xa040b981e680ff 0x184c3ba835283cf 0x65435242978542 0x734337859b03ba))) (q (q (w 0x36c38a838d0d36 0x50435242af8722 0x1c541c882af0306 0xe3434d835901b6) (w 0x85412585f68283 0x141c0c386290306 0xe415942af8d4a 0x2ec0ee872510e6)) (q (w 0xd3c22782dd09da 0x1ec0de42b38482 0xec2fb822b0616 0x18a40738183030e) (w 0x1a94120834f0282 0x60c2fb407b8566 0x64a1a9c4550617 0xdac0e684330306))))))) (q (q (q (q (q (q (w 0xacc352835300f6 0x1ee337859b05ee 0xa940f5810f042d 0x14640c38183054e) (w 0x43e337859b107a 0x18fc2ed826901c5 0x64e16c82af0c52 0x43c2fb822b0ca6)) (q (w 0x102c0a08183030e 0x1f8c0218448821f 0x10e0f5874101ce 0x77a011c0230185) (w 0x8bc27b8291038e 0x18fc314821784fa 0xa92157c2d9056a 0x194c15383538086))) (q (q (w 0x19fc0a0859b055e 0x166c1fc42af80f6 0xa9401f87e30cde 0x50415382110416) (w 0xece157807b0cfe 0x17dc01d824b0d0d 0x504314874101ce 0x92c43481d4876f)) (q (w 0xeda1e2c23508a2 0x19fc0bf85f7046a 0xabc08786a500f6 0x124203dc3b30ca6) (w 0x1b431f410f8692 0xfea157c17f00db 0x176a1d9c46509c6 0x1362157c3bf055e)))) (q (q (q (w 0x50403d866f0b36 0x166c1d9806c876f 0xedc329808b0cde 0x50403d83bf0bb6) (w 0x1ee04d834480db 0x22e11a824b0905 0x8fc1e882d50f1d 0x3741b9409b872a)) (q (w 0xcac21b82eb05f6 0x1c5433f869b05e2 0x12d431f40dd81b6 0xb5438780dd019a) (w 0xb4a066c1430bb6 0x33420a84030172 0x176c06082b309d6 0x18a4228806d0286))) (q (q (w 0x2e4054856a819b 0x3342fb80a98182 0x33603681430bb6 0x5fc31f827d045d) (w 0xb64314806d026e 0xfaa06ec0cd0ca6 0x17dc11a83c50246 0x18a4066865301ba)) (q (w 0x37611a8193019b 0x61c03780c104b5 0x194c0a185db0c7e 0x334352806d01ba) (w 0x2a605485da81bb 0x33435280dd0615 0x9a40088006819b 0x194c09b863f0c52))))) (q (q (q (q (w 0x3340a285db02a2 0xabc2fb401180da 0x1b40a886530022 0xdb40164011819a) (w 0x1b613e85c2805b 0xc62066c4a50535 0x5c410e40dd8456 0x5061d584bc8247)) (q (w 0xcb20a2c14b0b85 0x50608684710282 0x5042ed829303e9 0x15440c4846309b6) (w 0x17142e48561107a 0x170c2e382e30bae 0x64e0d985288283 0x4ac2e683890699))) (q (q (w 0x46c2cf804d016a 0x170c0c9813b022e 0x16fc0a085c90ac2 0x44a08bc5c7041e) (w 0x170c2ed832f094a 0x9cc13b811b8b8a 0x158c03285c28257 0x64a0fac0bf016e)) (q (w 0x158415282a70256 0x4ae13885c70b92 0x7d210ec1b30661 0x5fc0fac5bf08a2) (w 0xfd408d425b8b3e 0x9cc12d81b3029a 0x158409581170546 0x45e13885c70b92)))) (q (q (q (w 0x45c08e81f50b3d 0x45e0bf85c90b8e 0x1cd208dc45307e5 0x9840bc80050166) (w 0x12c4252833b0706 0x2ce09d84e0800b 0x4762e6881b048d 0x4ae2e283650d1d)) (q (w 0xd436a850f0ba5 0x106416e83670b9a 0x1c24132818d036a 0x129405880af0dfe) (w 0x173428f80c682f3 0x13641ca82410ba6 0x2fc2cf8027070a 0x100c2e281790ac6))) (q (q (w 0x158425c812b093a 0x4ae2e381410b92 0xf0425f882907e9 0x1534234831108b6) (w 0x135a0bcc7a90a7a 0xea421b86d5027e 0x1c3c2e680350e4e 0x16fc3bf880d06ce)) (q (w 0x1254200840302f2 0x102c0a085c90ac2 0x4fe2ed81170b8e 0x5e420984510b7d) (w 0x171c20585c90ac2 0x45e09f85db022e 0x12fc26083ab094d 0x170c0958116827f)))))) (q (q (q (q (q (w 0x4ae23e884c822f 0xfd40868183032a 0x158441e851900fa 0x171c2e4846300ce) (w 0x5e60a081170bae 0x32402680f10239 0x9dc17481790b3e 0x140c288807d024a)) (q (w 0x7dc033851907f6 0x190c0c18189107a 0x17242b084630b86 0x45c2eb81410866) (w 0x119c2eb407d8b8e 0x17242b081d08193 0x18c1198200822f 0x18e0a280610052))) (q (q (w 0xd743f687930ac5 0x1bd4124411d893a 0x274016829e8283 0x12fc2ed402d9102) (w 0x7b40f582e3000a 0x1f413e8291034e 0xb60168330800b 0x1401680770431)) (q (w 0x6bc0c087a90a32 0x1f415085c90ac2 0x170c0238441071e 0x2c40578140800b) (w 0x170c13e8005031a 0x1f414883750b9a 0x1982002c59f022e 0x30c39b8793018a)))) (q (q (q (w 0xb603e827d0b3e 0x6bc104802303c9 0xa44220802d031a 0x170c2cf804700fa) (w 0xdd42e68117000a 0x142411681de800b 0xa443f681c90f66 0x2fc05b85628047)) (q (w 0x45c03e80050046 0x135403f40058b8a 0x9417684130146 0x89c0f2877f08a2) (w 0x89c0ef81c7004b 0x171414880050b7e 0x18a002c11700fa 0xb624d85c5096a))) (q (q (w 0x1860308145093d 0xd7408e81070639 0xb6016806106b6 0xa417a842f0e1d) (w 0xb4014c4d30752 0xb600285c90b8a 0xb42e280290521 0xa6002807d0b92)) (q (w 0xd6424f84ab052d 0x1c3c0d584010ba6 0x134c3d983a90756 0x1403e85c904de) (w 0xb616e85cd0052 0x1f401682910b89 0x1862278274805b 0x134c1d581ab0b9a))))) (q (q (q (q (w 0x8fc2e985c50522 0x1403e85c9005a 0x79c022402d8052 0x13042ed404585b2) (w 0x18e03e82730506 0x21ac14b87b704c1 0x174c1ac83950f1a 0x18c03085cd0356)) (q (w 0x1f41f983a90756 0x11942e2802d0052 0xdf2014c5c9000a 0x12d42044063872a) (w 0x9540e3833b04ba 0x8bc0b884f702c6 0x1f402282d900da 0xa4002802d0b8a))) (q (q (w 0x1140778024808b 0xb401482d9056a 0x324002c07d000a 0x1f42338290804b) (w 0xa62e280050bae 0x1f2002c0050859 0x792016c5c500da 0x78c09081770142)) (q (w 0x170c071824b0066 0x171400285bf005a 0x1f401282b50052 0xb6427b822e800b) (w 0xa600885bc804b 0x107a016c16b0009 0x11040e482371156 0x2dc33f856b0886)))) (q (q (q (w 0xa7415980bf0f1a 0x11622c80110b7a 0x18fc19a83bf094e 0x149435284050ea2) (w 0x19bc2cd87a9077a 0xcd40bf804480db 0x7cc337859b0f52 0x8343a682a30c7e)) (q (w 0xef429286a500da 0xfbc14e8056808b 0x9341df82d902e2 0x442de80450ca6) (w 0x460548629034e 0x14aa022c0bd0009 0x11202bc19f038a 0x114c07a406d8a4a))) (q (q (w 0x3b4175851f024a 0x18fc03686a5014a 0x134337867f0712 0x1de31480110bee) (w 0x17dc03b83150c51 0x1b435240118022 0x9ea008c0290022 0x1d1436987e303d6)) (q (w 0x1b6139833c8053 0x1203bc2030379 0xb44222407d84da 0x1284008407f800a) (w 0x28616e87ec813b 0x1a2a051c2210bc5 0x29617783d1069e 0x51a054c1710f05)))))))) (q (q (q (q (q (q (q (w 0xd1c43240b1853a 0x5a41e840bd8296 0x1e4c2e540c986aa 0x774050849d06ba) (w 0x13dc00740ed8d52 0x12cc318400f838e 0x6540db40ef8726 0x60c2f487eb0306)) (q (w 0x1604233835f0692 0xd64397867b0caa 0x441cd83c3070a 0xe4406d86cb06ee) (w 0x4761258424822f 0xe1408b819b07fd 0x48606d86cb06b2 0xb3c092c06f0c61))) (q (q (w 0x186c2558063047a 0x19ec09080c108ce 0x1b2c1ac83910e5e 0x45e08b838501b6) (w 0xeec34580ef0eb1 0x9c1b4855700c6 0xd641c8838505ce 0x36c36584ab022e)) (q (w 0x30c0c3812480c7 0x18c005801301b6 0xda43d986308027 0xe14009867b0232) (w 0x18c06d86cb06b2 0x12009c0db0e2e 0xaa406c40638182 0xb6405440c387d6)))) (q (q (q (w 0xddc00840a9846a 0x12341a487d481b3 0x1ac1d180150126 0x12e4197806703a6) (w 0x560c18463030e 0x434260812b07e9 0xea41d580150022 0x6243e9883d065a)) (q (w 0x12d4006401588c6 0x20b40c7823106e2 0x1122033c22b000a 0x39c3f181eb012a) (w 0x19c0a18745054e 0x185c31681830bca 0x36c0c380150af2 0x115427e8648802b))) (q (q (w 0x10cc0c185e50456 0x197c0e6834f030e 0xeac20f80a680cf 0x12fc25e82770292) (w 0xcbc2358011021a 0x8ac22a80dd0916 0x60c0c3838d00ce 0xe4c009834f0312)) (q (w 0x24e2068463002a 0x24c2f785650345 0xe341c9801300ce 0x136a00ac183002a) (w 0x540a883910fc2 0x39419f878080cf 0x94c1e180c507da 0xd6409983330476))))) (q (q (q (q (w 0x128c4104093872e 0xcfc1f0830107da 0x11542458489037a 0x60c235818d0bca) (w 0x24c21986490382 0x642049c391072e 0x7040c184c30aaa 0x2f418784330c92)) (q (w 0x21e41b980c50c2e 0xe4416580db0cbe 0x10c32a40a784e6 0x7ac0c380a70126) (w 0x5441c882a70412 0x19c2bc80150d7a 0x192403540158542 0x1794228848b08d6))) (q (q (w 0xbec17c8047067e 0xb8a033c2c90596 0x543338067086e 0xe440a882a70412) (w 0x1c7438782f480cf 0xfb417c83c3086e 0x1792049c491067e 0x10c422882fb008e)) (q (w 0x18b425586690126 0x195403383e10c2e 0xb2c150835903ba 0x1400a86670592) (w 0x5441538209077e 0x84418440678722 0x18b413d84b1011e 0x21e40aa80110c2e)))) (q (q (q (w 0x142bc80670cbe 0x54415381eb077e 0xb5a033c3910d7a 0xd6427687250e5e) (w 0x2ec16e834f089e 0xe4c1c680130cbe 0x14141a2408f870a 0xbec17c81e90e36)) (q (w 0x10dc04b86490382 0x23c16482cb05c6 0x199c03380610caa 0x8742704067802a) (w 0x24e1888468811f 0xa9204bc32f0021 0x1fec3d4847d07ea 0x4ec10e40a7821a))) (q (q (w 0xf0205dc2a5027e 0x152c15380930286 0xeb404781b30a76 0x23e05d827707ea) (w 0x44a049c26b0009 0x1a5a05dc4a50526 0xe3400980150272 0xe1407683850726)) (q (w 0x3961c98013071a 0x42c06583bd01f5 0x1124048809501be 0xa9413b80a703d6) (w 0x24615380110286 0x18ec00887f70175 0x199c2c984df0c4a 0xefc08482a104e2)))))) (q (q (q (q (q (w 0x9dc0c940bb802a 0x4e400882a5054e 0xe4c1c680130d2e 0x50c1df80bb070a) (w 0x2ee00a86670b26 0x6b400e80950095 0x7ac07380430fc6 0xefc07282a70e8a)) (q (w 0x5405d85930286 0x199c0a18090803b 0x4426f838d0b26 0x164c33380bb003a) (w 0x1bc133401d802a 0x74021c0050c76 0x12941a8404b802a 0x12c4037c0cd0192))) (q (q (w 0xfd400887f70c4a 0x6cc2c982a7029a 0x164c025801d000a 0x246151863b0cce) (w 0x8443338593011d 0x25602580910416 0x1fdc258806f0671 0x83c2f980950022)) (q (w 0x1431d804b0122 0x17c312406f803a 0xcbc142851d03a6 0x1a5c120867b0c76) (w 0x6cc2a88465072a 0x164c333806f0096 0x8440df405f8972 0xeac15382a5097a)))) (q (q (q (w 0x4408684d308fa 0x740d9846500be 0x14cc33385930096 0x5600a85930cce) (w 0xe4c1c880610025 0x18400a401d802a 0x4405386dc8097 0x160420584130d1e)) (q (w 0x1be1c3801080bf 0xb34002836309be 0x12542018759088a 0xd94013836900be) (w 0x1e3430d858100ce 0x7400a804b0c62 0x1426f801080bf 0x741b180b9070e))) (q (q (w 0xa410986dc8123 0xa600284df0da6 0x102c04883210182 0x1fb4025858100ce) (w 0xd9c20b84990832 0x24600e801500be 0x24434581db0051 0x1fb420c84170802)) (q (w 0x54205805f06ce 0x12c2c0801d00ce 0x7643e983530053 0x534059404b803a) (w 0x19c0ec883f0096 0x5417184370fa6 0x9ea025c029003a 0x53409d81a5011e))))) (q (q (q (q (w 0x10dc02582a70546 0x102c01487d305c6 0x5600e8067002a 0x5443f0806709b1) (w 0x1200ac015003a 0xe4c009401d825a 0xa620087928027 0x192025c22b0f59)) (q (w 0xaac061405f88a2 0x19e3af83f680cb 0x1b3a042c7d30109 0x12c4008408f872e) (w 0x25625280108123 0x42053c4a30021 0x12bc00840b3895a 0x30626a80108177))) (q (q (w 0x42061c2930021 0x1ac00840c9898a 0x32e23b801080d7 0x42066c47b0021) (w 0xa0c00840df8512 0x39e14c801081cb 0x42076c28b0021 0xa5400840ef851a)) (q (w 0x42e13f801081f7 0x42086c3990021 0x13240084113899a 0x4862658010822f) (w 0xda008c4c70021 0x12e41ef40378972 0x4ae25c84b6824b 0x12096c4b907c1)))) (q (q (q (w 0x3f400240ff81fe 0x406080800481fb 0x1205cc0b90009 0x594002413384d2) (w 0x4ee0b380048273 0x12034c0690009 0x424038400582b6 0x1d6084807480e3)) (q (w 0x5d209fc10904dd 0x147432541098212 0x33408b414188d6 0x51624c817c8287) (w 0x51e04980c3064d 0x4961bf81310249 0x724083810104c5 0x30c08b41018126))) (q (q (w 0x5260318576820f 0xe2c17d414d8172 0x23c1ff415185d6 0xd641ca80a701b2) (w 0x86c1b7862a811f 0x86c02f852c82ab 0x514080405f82aa 0x4e416241458392)) (q (w 0x4c4094413984a2 0x25406f81208253 0x2ec05987728263 0x3600687c482ab) (w 0x11541a782d90db5 0x3bc076808c82b7 0xdc0e1805301db 0x2540834053840a))))))) (q (q (q (q (q (q (w 0x364053823c820f 0x364053801082cb 0x2ec059868a82cf 0x254073811682d3) (w 0xa041aa816c81cf 0x219a03ac13f00ea 0xb0a09ec199027a 0xb0a0b5c0df0216)) (q (w 0x192a0b6c2390182 0x25408b4175802a 0x10ec022417781be 0xbcc31d41798be6) (w 0x30c225877082fb 0x542dc863b0c4a 0x1dcc02d808c8303 0x4404e80e7021a))) (q (q (w 0x4604b814b02fa 0xd24246821f0161 0x16e404b801102aa 0x112c0bc4011802a) (w 0x164c008865b04e6 0x189400a85b90cce 0x25406182428023 0x4841f3815480b7)) (q (w 0x4ec046409d8fee 0x11fc07e808c8163 0x2143ec80e081cf 0x45c05380f6810b) (w 0x45a053c0910226 0x1142dc40e181ca 0x92c15d40f7802a 0x30c1a14117844e)))) (q (q (q (w 0x3de07b864e82ab 0x16a0bcc7710085 0x4cc31d405b8452 0x5e431280f701c6) (w 0x10c333859303a2 0x4603580108087 0x59434b851f0625 0x19ec1de8011006a)) (q (w 0x23a07bc6670086 0x111c02a40d381a6 0x334065810d00de 0x24406181070242) (w 0x18ec1a783a5012a 0x16e400880d30072 0x5fc07b87f7002a 0x462f9864f0c4a))) (q (q (w 0x15608582b50919 0x8ba0bcc24d02a5 0x19ec2838021026e 0x13dc052417d8086) (w 0x15403780cd0196 0xbdc120834f013a 0xad40bc85b902fa 0x189406f810b012a)) (q (w 0x17cc0bf85f30022 0x60402d863a8023 0x134127838901ee 0x189400880150b72) (w 0x85428340558cf6 0x10c085824b044e 0x189400880550c9e 0x7544338160813b))))) (q (q (q (q (w 0x42c06f809d046a 0x4402a864f0496 0x15ea02ac625012a 0xe416f806b0342) (w 0xdac05b80f1061a 0x16e40268059074a 0x1543128011002a 0x2543be84f680ab)) (q (w 0x4c204ec0df0496 0x10a409f810d0122 0x2740b58007044e 0x154327824b0216) (w 0x1e02180110c4a 0x193c31281230c75 0x10c00385f30876 0x5f2008c5930cce))) (q (q (w 0x16e416c863b04fa 0x10ec32786250022 0x199c02180070be6 0x462f9817f0b26) (w 0xc4c25f851f00d9 0x93c1de8531094e 0x164c00a85b9009a 0x189400380430cce)) (q (w 0xfa02ac0110cf6 0xa440c58117026e 0x18ec298827d034e 0xcc2dc8013077a) (w 0x19ec00880550c9e 0x189402186670b26 0x164c21d864e8023 0xfe00380430cce)))) (q (q (q (w 0xf541e183bd0105 0x199c1a7803f05b2 0x10c00385f30482 0x1e2f9817f0022) (w 0x67417e80d10489 0x2d407880390296 0x542dc824f00b2 0x1c00886250c9e)) (q (w 0x45c09e84f68073 0x92c019827d0522 0x20408e8008807f 0xb640ad81d50406) (w 0x92c31d827d046a 0x4400380390066 0xefc02140078c4a 0x3ec0a14007800e))) (q (q (w 0x24408340098122 0xe606683b08023 0x1682021c183000d 0x11402185e3002a) (w 0x2cc065816680ab 0xf5c055810880b3 0x16400680bb0252 0x23c1ac839507ce)) (q (w 0x1794273400d81b2 0x1c02180550aca 0x166035830680ab 0x30c13080ff0291) (w 0x18ac04881010126 0x15d432084e70c2a 0x17c30a406b800e 0x1c233806a80db)))))) (q (q (q (q (q (w 0x20e233800680d7 0x53a00cc16f0031 0xc16486550712 0x10cc3af84e70596) (w 0x69c0eb80590007 0x15b42734059812e 0x1641b580d303de 0x1c04b804501ba)) (q (w 0x1c0c38055034e 0x1ac00a80070682 0x16615a879680ab 0x184a047c0d10a19) (w 0xb02052c0e501be 0x2112055c02d00fa 0x3241d840b5845e 0xe7c01c40c386aa))) (q (q (w 0xd541d8403989ee 0x42c06180ec8197 0x42c01c40c3821a 0x30c05580b5021a) (w 0x15415a810b000e 0x15407285e08073 0x33401285e0816b 0x10c01c80b50226)) (q (w 0x1c23380550216 0x42c1aa848c8073 0x3b401c80ef0852 0xf62021c0550192) (w 0x3b40b9810b06aa 0x97a021c04300aa 0x2440858291001e 0x2d61138214801f)))) (q (q (q (w 0x3e1288467001d 0x42c00784670169 0xd40b286ca801f 0x42c28380aa816b) (w 0x1c0078055046a 0xe4021846700aa 0x8d40b5400f800e 0x3c021c24b013a)) (q (w 0x2aa007c03900aa 0x139c0224039844e 0x2761df80a280ab 0x178a061c3bf001d) (w 0x103c02440c9802a 0x136c27880310002 0x112024c38f07fa 0x6e00d80d1877e))) (q (q (w 0x15b42c0875f0701 0x1a069c3fd107a 0x5400dc00f0036 0x542d2406b80d6) (w 0x5b4047808c81bb 0x93406f809502be 0xb0a077c0cd011f 0x49c05840f1844a)) (q (w 0x4cc00482c10242 0x3de060809101ca 0xafc15e812703f1 0x39409980e10242) (w 0x73c1b040e18122 0x4ec12f80a701ce 0x4cc07b82c10dea 0x29e06080e50122))))) (q (q (q (q (w 0xaf4162813b01d9 0x2ec0fe83dc81cb 0x2c600280b081cf 0x3de03e82270271) (w 0x44a07dc0cd0911 0x3bc044817701ce 0xad40724089811e 0xb02072c07d0182)) (q (w 0xad4060807d014a 0xad4060848c814b 0x4ec002808d019a 0x44c1e183ed067e) (w 0x4ec156808d019a 0x3040528137000a 0x6c041806b0722 0x20c03580e5001e))) (q (q (w 0x3f41d740058186 0x2c2007c2c104c2 0xb41f7401b827a 0x4941bc406b85b2) (w 0xfc283807c814b 0x139c04c403f81c6 0x20c00386170ada 0xfe1508083007e)) (q (w 0x1408180150c55 0x30e0e382068133 0x46a065c46b0195 0x139c175851d08da) (w 0x5d400a86410c8a 0x30e14780c281cf 0x5432084e70109 0xca406283c31106)))) (q (q (q (w 0xd41ca84ab0daa 0x1408180130ebe 0x1d7c07380070866 0x40c00980070866) (w 0x2e42bb4085800a 0x2642738197066e 0x1c00a86410aea 0x6dc00281030456)) (q (w 0xfc042819d0106 0x31606e8614810b 0x39e08180150c29 0x21601f80850189) (w 0x20d418183bb088d 0x66406140c58482 0x11ac1e183db003a 0x1404184bf0982))) (q (q (w 0x3540a282ce803b 0x10840c68249066e 0x9cc1a180c505d2 0x139c3158093003a) (w 0x20c11586410aea 0x12ac22a8241069e 0x5400381cd0866 0x572049c0050206)) (q (w 0x107c25e83cd01ea 0x118c245846b097e 0x30e00280070866 0x2f2062c4e7000d) (w 0xcdc1398577015e 0x2640cb80c5003a 0x15d432580c3033a 0xd3c041822b0c82))))))))) (q (q (q (q (q (q (q (w 0x21404984550482 0xfc0818015007e 0x1401f80e7000a 0x7c425d8156803b) (w 0xc3ab851d005e 0x14003804f0356 0x912001c04d01b6 0x52c1a5819d01d2)) (q (w 0xfc115805f0006 0x3e400e824f0106 0xe00e8083049e 0x1c30b856d00a9) (w 0x2aa001c003003a 0x179400384e70eee 0x20c15a80030aca 0x32400185df05b2))) (q (q (w 0x11200ec0030b42 0x742b285e5018a 0x18c2f340038006 0x60c001401d8172) (w 0xa041174003800e 0xf603d803c805f 0xfe02280830635 0x13603180b90b59)) (q (w 0x13e041807d00e5 0x1f413e801b022d 0xe44045401b8496 0x136c00340558006) (w 0x1542b2405f8006 0xfe01f804f00be 0x1c219875f00bd 0xfe0038183007e)))) (q (q (q (w 0x18b202ac1830bc9 0x20c02780330036 0xfc0038055007e 0x6c2ba805e8037) (w 0x13e2068006807f 0x17c02480d30ac9 0x60c002801b0206 0x13c0038003002a)) (q (w 0x540154007807e 0x1400d80070c82 0xefc0014005808a 0x162058003800a) (w 0x442003c0b3002d 0x5e05d806f06b6 0xa00dc2e30005 0x100c001402b88a2))) (q (q (w 0x12620c8002807f 0xa027c4170005 0xb9400140558826 0x1be170800280bf) (w 0xc4a039c31f0005 0x2034001407b800a 0x2163bf80028107 0x135a025c04b0005)) (q (w 0x14ac001408b800a 0x2661b280028127 0x129a057c3230005 0x140ac40b3800a) (w 0x2ee3638002800b 0xa05ec2db0005 0xf14001405780ae 0x28605080028187))))) (q (q (q (q (w 0xa062c4eb0005 0x46400140238046 0x18603080028193 0xa014c0290005) (w 0x12a400140d38e5e 0x39e22087f48007 0x160423283b9000a 0x74401880010aca)) (q (w 0x195400980e68003 0x1592073c2c90596 0x1f2074c1d102fe 0xb6402c40ef877e) (w 0x54c04f807480b3 0xb6411a810f0152 0x4cc007407584a2 0xe4402640a984fa))) (q (q (w 0x18b42b881d081eb 0x76050801c81f3 0x2540aa80910609 0x6c082870a81fb) (w 0x12ac1cb80a481ff 0x3f403c80ff0b96 0x18bc16784390f8e 0xb4418b855b0642)) (q (w 0x18c05c831b0fa6 0x6c07a82a100fa 0x2e416380e880f3 0x74050807900c6) (w 0x2c40f1401d8106 0x9f4099824b027a 0x3e15b800e80f3 0x2861d780fb0119)))) (q (q (q (w 0x93404780c101e1 0x11400e408f81be 0x244054401d80d6 0x1841df801c80d7) (w 0xebc402848e803b 0xf541e883c302c6 0x1740de40a585b2 0x17c0ef8069015a)) (q (w 0x7403e808503ca 0xa5a054c01b046a 0xdc3d340f1877e 0x1cc062805f00ba) (w 0x3e207ac01b010a 0x8d443480f500f2 0x74019824b0056 0x152019c3bf01e2))) (q (q (w 0x35c09a4079807e 0xed40ff83eb011a 0x79409580b100d2 0x32606481cb00ae) (w 0x35e03180b90ab5 0x35e06b80230bc1 0x2e41668003009d 0x8c06440b980c6)) (q (w 0x12ac1ac82b5007e 0x18da05cc0ef0172 0xa843e987c701fe 0x1a404681150636) (w 0x1fc011805703ca 0x3bc33882b500c6 0x35c05c801d074e 0x3c4019801d0562)))))) (q (q (q (q (q (w 0x2011c3bf0036 0x19c40bf85a10bca 0x3440118033003a 0x8e12c801a8003) (w 0x39412a802b0151 0x44a019c3bf0002 0x2c4066848d06f6 0x30415a82c1026e)) (q (w 0x37c00e867100fa 0xce1df80010066 0x8d416188690161 0x38202bc24b0056) (w 0x2440538133001e 0x3e060809501be 0x3c02b862d01d1 0xcc00080df0182))) (q (q (w 0x222007c3bf01e2 0x3c406f824d0182 0x2a2000c001001e 0xac07b803907d6) (w 0x3e16c804b06aa 0x14a019c3c30479 0xfc0574039818a 0x9c1eb807f0776)) (q (w 0x16201fc39506b2 0x3c055807d0eee 0xad400082d9005a 0xd5408e861a801f) (w 0xb6400e85e90096 0x784005807080af 0x92c0568203010e 0xbfc01d8073037a)))) (q (q (q (w 0x43c16a833f06aa 0xac042804b0912 0x2e00d82b505b2 0xe5401dc6d10651) (w 0x17941de85df0166 0xd402b84370016 0x6c0078001003a 0x17bc21b800a80af)) (q (w 0x400e80570cee 0x1de2005c01b001e 0x43c11e80c50776 0x1b2c2d0802b017a) (w 0x7401a800b0026 0x6c15a800105b2 0xd6422e817a8017 0xb0c0dd8053059a))) (q (q (w 0x944244809f019e 0xd40158085017a 0x14e00d82b5003a 0xa4401780510031) (w 0xb641ce80530bc2 0xe4161401982e2 0x17bc01582510912 0xad400581710032)) (q (w 0x2e00d800105b2 0x12fc1d5811f01e5 0x1194244846b097a 0xb64015803e8033) (w 0x4cc0284039805a 0xe41ca85e107ae 0xe600082d9005a 0xfe32a85810571))))) (q (q (q (q (w 0xb2c16487a30149 0x7401f84370032 0x38a01fc01b05b2 0xfa028c0c300ca) (w 0x400e83950e2e 0x4015823500a2 0x15942f282b8807f 0xe60058039007e)) (q (w 0x17bc01582350031 0xb6401c80198cbe 0x1d201cc00b0002 0x211c2ef403f8056) (w 0x7401a8045007e 0x2c01c80190036 0xda005c00105b2 0x17c062805d00ee))) (q (q (w 0x12c24483550036 0xb6400e802b010a 0x1ea00cc2b50002 0x17a42f2851f077a) (w 0x74005800f0032 0x147430d400f8036 0x74244846b0036 0xac11a805105b2)) (q (w 0x114c29840198002 0x15942f2803985d6 0xdac36580190bd2 0x6c007801d0016) (w 0x9cc3a58488801f 0xac11a825102a6 0xb54024401985b2 0xcfc1d082f9090a)))) (q (q (q (w 0x6ac1e183d707b2 0xe2417585df049a 0x7400c82b10bd2 0x3c00d82d902e2) (w 0x1302005c0010016 0x12ac00e80350066 0x10e404d400f8036 0x4dc01040198036)) (q (w 0x85431840218032 0xce00e800104aa 0x1f8c3f480b300cd 0x3c13980ab077a) (w 0x19dc16c82b50066 0x400e85af0caa 0x6c00581a70872 0xad410a8612801f))) (q (q (w 0x412a82d90067 0x16aa01fc00b034e 0xb6410b404981ce 0x32c25f4051856a) (w 0xb64139828707d6 0x86023802080a7 0x8405981fb0075 0x14c05583bd0c6e)) (q (w 0xd416c82b500a2 0x8600d801d0092 0x3a01dc5530361 0xfc00580010042) (w 0x1de40148278801f 0x34c1dd80d50156 0x6c416c82b500a6 0x1b2c25583590652))))))) (q (q (q (q (q (q (w 0xfc00783850026 0x6c000801d006a 0x18dc0238018801f 0x3a00cc5a70c62) (w 0x162007c00b02fe 0x2aa010c07d005a 0x8416c82b500a6 0x8600581a70002)) (q (w 0xf3c1b680410661 0x12f42d781a50f52 0x2cc28f8031097e 0x841de807b0116) (w 0x1b2c00580490872 0x6c00e800f06d6 0x5e2007c00b02fe 0x1d4c25f402180a6))) (q (q (w 0x8bc017827306aa 0x184a014c2b505b2 0x5c415a80290042 0x3c005800102fe) (w 0x7401a81648017 0x126402a400f8036 0x3b4050810d0242 0xac02580bd06aa)) (q (w 0x2c2ef80218216 0x2401240298002 0x37c04a85e10013 0x2c08580210052) (w 0x7430d40218002 0xa605a801a804b 0x18841758185025d 0x6c21b856d0c2e)))) (q (q (q (w 0x7401a802502ca 0x6c000800b0042 0x2c00080430043 0x460758010804b) (w 0x8400785ef0bc2 0x2c08580250bd2 0x3e00d801d0002 0x9540bf810b0065)) (q (w 0x4005800f034e 0x9615a80aa8043 0x18c423280c70031 0x42c012806b0b4e) (w 0x37c00e80290092 0x4007801b005a 0x2200cc00b0042 0x2604a80df0216))) (q (q (w 0xef431b851f003d 0x169c00d87d302ca 0x12401a80090c62 0x5fc00d801d0052) (w 0x2c00780210032 0xa741eb40098002 0x18841c48022801f 0x186c00783c301b2)) (q (w 0x2c00e81710216 0x23a007c0010012 0x2c004800f02e2 0x14d401e40018002) (w 0x11941de83f1000a 0x400a8644800b 0x37400086148013 0xd5c04080368017))))) (q (q (q (q (w 0x20c03780c50912 0xac02580850456 0x15d40e8400f8036 0x5400cc0010c82) (w 0x7e000809c803b 0x4b400e800f002a 0x143a007c0010206 0x6e40ba815108c2)) (q (w 0x1e416a805f059a 0xd404280bd0456 0xac0308009086e 0x2ba00ec0010036) (w 0x6e401383bb0006 0x12ac1ac8325072a 0x8600d8061006a 0x15d4010803902e9))) (q (q (w 0x2400e802b0c82 0x400d80610026 0x40c007800b002a 0x12ac01d401d8002) (w 0x4320808a8043 0x1426940238036 0x5440d483cd0046 0x840ba82eb0356)) (q (w 0xd432085e3008e 0x1840098009086e 0x7400a80010036 0x40058103001e) (w 0xac03c814c800b 0x16c31540098002 0x400480a28017 0x5940a084888013)))) (q (q (q (w 0xd432283bf012e 0xac00480050106 0x3e000801b0456 0x95c005401d803e) (w 0x6c0008615000a 0x3400986450c96 0x1400e809700c2 0x400780090b52)) (q (w 0x4431540098032 0x192c30a80010036 0x18401a864502ca 0x40028009012e) (w 0x2e00a80098036 0x3e01580790099 0x6c04a8091028d 0x3c12b80dd0b4e))) (q (q (w 0x400480050016 0x22a008c3bf001f 0x10dc2da82eb077a 0x18404b85af001a) (w 0x16ac0078011000a 0x36000801b0016 0x16ac006855d03a1 0x119408d400f8016)) (q (w 0x16bc0b285b505d6 0x16ac03080350052 0x340048005002a 0xae2002c01b001e) (w 0x1400585ab0aba 0x2606d8005801a 0x178a005c0d10009 0x36002800100da)))))) (q (q (q (w 0x3e0e4818d0125 0xbac0bf862b0842 0x191430a88470c96 0x10e40058061006a) (w 0x400d821b001a 0xc02a4001800a 0x1401580b7017e 0xbac298808a801b)) (q (w 0x17a42ef83bd0446 0x342b285e50562 0x1140058061006a 0x2600280090036) (w 0x18b40e0800f058d 0x6c21c875f0876 0x5a404a849e801b 0xbac045400f8c36))) (q (q (w 0x4600d86170c42 0x25400b80070175 0x14005829d01a6 0x1c1de8010800f) (w 0x13c06982cd001e 0x10e4001829d0132 0x2dc004800d02ca 0xd40008045017e)) (w 0x1400d800b00c2 0x902fe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h28 h30 h56 h58 h60 h62 h64 h74 h106 h120 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u25 := (R (R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u18 := (R (R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u17 := (R u25 (R u18 (R u1 Z819 1) 18) 25)
  have u82 := (R u18 Z864 18)
  have u89 := (R u25 Z1235 25)
  have u27 := (R u57 (R u26 (R u25 Z1239 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1242 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1245 25) 26) 57)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2470728 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u71 Z1172 71),(R u121 Z2519 121),Z4004⟩,⟨(R u71 Z321 71),Z1582,(R u120 Z2902 120),Z4116⟩,⟨Z635,Z1851,Z3390,Z635⟩,⟨(R u26 (R u18 Z878 18) 26),Z2221,Z3915,(R u26 (R u18 Z878 18) 26)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1213,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4042 u27 27)⟩,⟨(R u71 Z362 71),Z1606,(R u121 Z3036 121),Z4152⟩,⟨(R u71 Z733 71),(R u101 Z1898 101),Z3613,(R u71 Z733 71)⟩,⟨Z958,(R u106 Z2262 106),Z3940,Z958⟩⟩,⟨⟨Z158,(R Z1389 u89 89),(R u60 Z2667 60),Z4065⟩,⟨(R u106 (R u74 Z484 74) 106),Z1656,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u106 (R u74 Z484 74) 106)⟩,⟨Z769,Z2029,Z3749,Z769⟩,⟨Z1021,(R u46 (R (R Z2351 u38 38) u42 42) 46),Z3961,Z1021⟩⟩,⟨⟨Z191,(R Z1496 u89 89),(R Z2748 u118 118),Z4088⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u106 Z1755 106),Z3319,(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z791,(R u121 Z2106 121),Z3897,Z791⟩,⟨(R (R Z1125 u82 82) u118 118),Z2430,(R Z3983 u29 29),(R (R Z1125 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,(R u121 Z2532 121),Z4009⟩,⟨(R u71 Z330 71),Z1586,(R u120 (R Z2907 u118 118) 120),Z4120⟩,⟨Z652,Z1868,Z3430,Z652⟩,⟨(R u26 (R u18 Z884 18) 26),(R u60 Z2231 60),Z3920,(R u26 (R u18 Z884 18) 26)⟩⟩,⟨⟨Z88,Z1220,Z2643,(R Z4049 u27 27)⟩,⟨(R u71 Z368 71),Z1634,(R u121 Z3040 121),(R u71 Z368 71)⟩,⟨(R u71 Z742 71),(R u101 Z1938 101),Z3651,(R u71 Z742 71)⟩,⟨(R u18 Z971 18),Z2276,Z3945,(R u18 Z971 18)⟩⟩,⟨⟨Z162,(R Z1393 u89 89),(R u120 Z2679 120),Z4069⟩,⟨(R (R Z514 u9 9) u27 27),(R u37 (R u1 Z1666 1) 37),Z3259,(R (R Z514 u9 9) u27 27)⟩,⟨Z773,(R u120 Z2051 120),Z3756,Z773⟩,⟨Z1054,Z2389,Z3966,Z1054⟩⟩,⟨⟨Z287,Z1529,(R (R u54 (R Z2776 u38 38) 54) u56 56),Z4092⟩,⟨(R u74 Z574 74),Z1765,Z3325,(R u74 Z574 74)⟩,⟨Z799,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3901,Z799⟩,⟨(R u7 Z1135 7),(R u46 Z2437 46),Z3987,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1196,(R (R Z2588 u118 118) u122 122),Z4016⟩,⟨(R u7 Z337 7),Z1591,(R u120 (R Z2911 u118 118) 120),Z4130⟩,⟨(R u74 Z684 74),(R u37 Z1885 37),Z3500,(R u74 Z684 74)⟩,⟨(R (R Z938 u17 17) u27 27),(R u60 Z2242 60),Z3926,(R (R Z938 u17 17) u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1224 120),Z2647,(R Z4053 u29 29)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1643,(R u121 Z3144 121),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z3666,(R u71 Z749 71)⟩,⟨Z1002,(R u101 Z2317 101),Z3949,Z1002⟩⟩,⟨⟨Z182,Z1437,(R u120 Z2686 120),Z4074⟩,⟨Z525,(R u101 (R u65 Z1703 65) 101),Z3263,Z525⟩,⟨Z777,Z2055,Z3821,Z777⟩,⟨Z1067,Z2404,Z3970,Z1067⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1552 u90 90) u126 126),(R Z2829 u56 56),Z4102⟩,⟨Z581,Z1813,Z3353,Z581⟩,⟨Z803,(R (R (R Z2193 u41 41) u59 59) u171 171),(R Z3907 u29 29),Z803⟩,⟨(R u7 Z1148 7),Z2479,Z3992,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1206 u56 56),(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z4037 u27 27)⟩,⟨(R u7 Z342 7),Z1597,(R u121 Z2939 121),Z4142⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z3547,(R u7 Z713 7)⟩,⟨Z948,(R u106 Z2253 106),Z3930,Z948⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z1228 120),(R u60 Z2656 60),(R Z4058 u29 29)⟩,⟨(R u106 (R u74 Z473 74) 106),Z1652,Z3211,(R u106 (R u74 Z473 74) 106)⟩,⟨Z761,(R u101 (R u71 Z1997 71) 101),Z3694,Z761⟩,⟨(R Z1017 u82 82),(R u62 (R u46 Z2332 46) 62),Z3954,(R Z1017 u82 82)⟩⟩,⟨⟨Z187,Z1487,Z2700,Z4082⟩,⟨Z541,(R u106 Z1749 106),(R u120 Z3310 120),Z541⟩,⟨Z782,(R u121 (R u106 Z2093 106) 121),Z3866,Z782⟩,⟨(R u54 (R u18 Z1089 18) 54),Z2412,Z3975,(R u54 (R u18 Z1089 18) 54)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1574 u27 27) u29 29),(R u120 Z2837 120),Z4107⟩,⟨Z597,(R Z1839 u164 164),Z3384,Z597⟩,⟨(R u65 Z849 65),Z2217,Z3911,(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),(R Z2485 u110 110),(R Z4000 u27 27),(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1174 71),(R u121 Z2523 121),Z4005⟩,⟨(R u71 Z322 71),Z1583,(R u120 Z2903 120),Z4117⟩,⟨Z641,Z1865,Z3424,Z641⟩,⟨(R u26 (R u18 Z879 18) 26),Z2222,Z3916,(R u26 (R u18 Z879 18) 26)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u120 Z1215 120),(R (R Z2619 u59 59) u179 179),(R Z4043 u27 27)⟩,⟨(R u71 Z364 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3037 121),Z4153⟩,⟨(R u71 Z736 71),(R u101 Z1899 101),Z3632,(R u71 Z736 71)⟩,⟨Z966,(R u106 Z2264 106),Z3941,Z966⟩⟩,⟨⟨Z159,(R Z1390 u89 89),(R u120 Z2674 120),Z4066⟩,⟨(R (R u74 Z487 74) u90 90),Z1657,Z3247,(R (R u74 Z487 74) u90 90)⟩,⟨Z770,(R (R Z2034 u38 38) u56 56),Z3752,Z770⟩,⟨(R Z1022 u82 82),Z2382,(R Z3963 u27 27),(R Z1022 u82 82)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z1498 u89 89),(R u62 (R u54 Z2758 54) 62),Z4089⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u106 Z1756 106),Z3321,(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z794,(R u121 Z2109 121),Z3898,Z794⟩,⟨(R Z1126 u118 118),Z2432,Z3984,(R Z1126 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1184,Z2541,Z4010⟩,⟨(R u71 Z331 71),Z1588,(R u120 (R Z2908 u118 118) 120),Z4121⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1869,Z3443,(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R u18 (R Z887 u17 17) 18),Z2232,Z3923,(R u18 (R Z887 u17 17) 18)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1221 120),Z2644,(R Z4050 u29 29)⟩,⟨(R u71 Z369 71),Z1636,(R u121 Z3041 121),(R u71 Z369 71)⟩,⟨(R u71 Z745 71),(R (R Z1957 u110 110) u118 118),Z3661,(R u71 Z745 71)⟩,⟨(R u18 Z973 18),(R u46 (R u37 Z2278 37) 46),Z3946,(R u18 Z973 18)⟩⟩,⟨⟨Z164,Z1425,(R u120 Z2680 120),Z4071⟩,⟨(R (R Z519 u9 9) u27 27),(R u37 (R u1 Z1672 1) 37),Z3260,(R (R Z519 u9 9) u27 27)⟩,⟨Z774,Z2052,Z3810,Z774⟩,⟨Z1056,Z2392,Z3967,Z1056⟩⟩,⟨⟨Z289,Z1534,Z2806,Z4093⟩,⟨Z577,Z1773,Z3327,Z577⟩,⟨Z800,Z2170,Z3902,Z800⟩,⟨(R u7 Z1137 7),(R u46 Z2439 46),Z3988,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1199,(R (R (R Z2589 u82 82) u118 118) u122 122),(R (R Z4034 u27 27) u29 29)⟩,⟨(R u7 Z339 7),Z1592,(R u121 Z2935 121),Z4131⟩,⟨(R Z702 u110 110),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3505,(R Z702 u110 110)⟩,⟨Z944,(R u60 Z2243 60),Z3927,Z944⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1225,(R u60 Z2649 60),(R Z4054 u29 29)⟩,⟨(R u65 Z424 65),Z1644,(R u121 Z3149 121),(R u65 Z424 65)⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),Z3670,(R u71 Z751 71)⟩,⟨Z1004,(R u101 Z2320 101),Z3950,Z1004⟩⟩,⟨⟨Z184,(R (R Z1443 u90 90) u124 124),Z2689,Z4078⟩,⟨Z529,(R u101 (R u65 Z1704 65) 101),(R u120 Z3298 120),Z529⟩,⟨Z778,(R u120 Z2056 120),Z3823,Z778⟩,⟨(R Z1072 u69 69),Z2406,Z3972,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R Z2830 u56 56),Z4103⟩,⟨(R u74 Z586 74),Z1814,Z3357,(R u74 Z586 74)⟩,⟨Z804,(R (R (R Z2194 u41 41) u59 59) u171 171),(R Z3908 u29 29),Z804⟩,⟨(R u7 Z1149 7),(R Z2482 u110 110),Z3993,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z35,Z1209,Z2594,(R Z4038 u27 27)⟩,⟨(R u7 Z343 7),Z1598,(R u121 Z2940 121),Z4146⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),Z3550,(R u7 Z714 7)⟩,⟨Z950,Z2254,Z3937,Z950⟩⟩,⟨⟨Z141,Z1374,Z2657,(R Z4059 u29 29)⟩,⟨(R u74 Z477 74),Z1653,Z3231,(R u74 Z477 74)⟩,⟨Z764,(R u101 (R u71 Z1999 71) 101),Z3742,Z764⟩,⟨(R Z1018 u82 82),(R u46 Z2333 46),Z3955,(R Z1018 u82 82)⟩⟩,⟨⟨Z188,Z1489,(R u54 (R u37 Z2703 37) 54),Z4083⟩,⟨Z546,Z1750,(R (R Z3313 u124 124) u126 126),Z546⟩,⟨Z787,(R u121 (R u106 Z2096 106) 121),Z3868,Z787⟩,⟨Z1105,Z2414,Z3979,Z1105⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1579 u27 27) u29 29),(R u120 Z2841 120),Z4108⟩,⟨(R (R (R Z625 u5 5) u9 9) u29 29),(R Z1842 u164 164),Z3385,(R (R (R Z625 u5 5) u9 9) u29 29)⟩,⟨(R u65 Z853 65),Z2218,Z3912,(R u65 Z853 65)⟩,⟨(R u71 Z1167 71),Z2486,(R Z4001 u29 29),(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R u71 Z1175 71),(R u121 Z2525 121),Z4006⟩,⟨(R u71 Z327 71),Z1584,(R u120 Z2904 120),Z4118⟩,⟨Z644,Z1866,Z3425,Z644⟩,⟨(R u26 (R u18 Z881 18) 26),Z2223,Z3918,(R u26 (R u18 Z881 18) 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1217 120),Z2641,(R Z4044 u27 27)⟩,⟨(R u71 Z366 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3038 121),Z4157⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z3635,(R u71 Z739 71)⟩,⟨Z969,Z2267,(R Z3943 u27 27),Z969⟩⟩,⟨⟨Z160,(R Z1391 u89 89),Z2676,Z4067⟩,⟨Z493,Z1658,Z3257,Z493⟩,⟨Z771,(R (R Z2035 u38 38) u56 56),Z3753,Z771⟩,⟨Z1050,Z2385,(R Z3964 u29 29),Z1050⟩⟩,⟨⟨Z284,(R Z1499 u89 89),(R u62 (R u54 Z2762 54) 62),Z4090⟩,⟨(R (R Z571 u28 28) u140 140),(R u106 Z1758 106),Z3322,(R (R Z571 u28 28) u140 140)⟩,⟨Z796,(R u106 (R u74 Z2152 74) 106),Z3899,Z796⟩,⟨(R (R Z1128 u82 82) u118 118),Z2434,Z3985,(R (R Z1128 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,(R u54 (R u18 Z2554 18) 54),Z4011⟩,⟨(R u71 (R Z333 u69 69) 71),Z1589,(R u120 (R Z2909 u118 118) 120),Z4122⟩,⟨Z680,Z1870,Z3469,Z680⟩,⟨Z917,(R u60 Z2233 60),Z3924,Z917⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1222,Z2645,(R Z4051 u29 29)⟩,⟨Z386,Z1638,(R u121 Z3142 121),Z386⟩,⟨(R u71 Z746 71),Z1958,Z3663,(R u71 Z746 71)⟩,⟨(R u18 Z982 18),(R u101 Z2313 101),Z3947,(R u18 Z982 18)⟩⟩,⟨⟨Z179,Z1426,Z2683,Z4072⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),Z3261,Z522⟩,⟨Z775,(R u120 Z2053 120),Z3813,Z775⟩,⟨Z1058,Z2394,Z3968,Z1058⟩⟩,⟨⟨Z290,Z1540,Z2817,Z4094⟩,⟨Z579,Z1787,Z3328,Z579⟩,⟨Z801,Z2188,(R Z3905 u27 27),Z801⟩,⟨(R u7 Z1139 7),(R (R Z2460 u64 64) u176 176),Z3989,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1204 u56 56),(R (R Z2591 u82 82) u122 122),(R Z4035 u27 27)⟩,⟨(R u7 Z340 7),Z1594,(R u121 Z2936 121),Z4140⟩,⟨Z705,(R u101 Z1889 101),Z3506,Z705⟩,⟨Z945,(R u106 Z2250 106),Z3928,Z945⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z1226 120),Z2650,(R Z4055 u29 29)⟩,⟨(R u74 Z467 74),Z1647,(R u121 Z3150 121),(R u74 Z467 74)⟩,⟨Z754,(R u37 (R u7 Z1974 7) 37),Z3689,Z754⟩,⟨Z1005,(R u101 Z2322 101),Z3952,Z1005⟩⟩,⟨⟨Z185,(R (R Z1444 u90 90) u124 124),(R u120 Z2692 120),Z4079⟩,⟨Z535,Z1712,(R u120 Z3299 120),Z535⟩,⟨Z779,(R u120 Z2057 120),Z3825,Z779⟩,⟨(R Z1073 u69 69),Z2409,Z3973,(R Z1073 u69 69)⟩⟩,⟨⟨(R Z298 u69 69),Z1562,(R u120 Z2833 120),Z4104⟩,⟨(R u74 Z587 74),Z1817,Z3375,(R u74 Z587 74)⟩,⟨Z805,(R (R Z2195 u59 59) u171 171),Z3909,Z805⟩,⟨(R u71 Z1158 71),(R Z2483 u110 110),Z3994,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z1210,(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z4039 u27 27)⟩,⟨(R u7 Z344 7),Z1604,(R u121 Z2942 121),Z4147⟩,⟨(R u7 Z722 7),(R u101 Z1895 101),Z3609,(R u7 Z722 7)⟩,⟨Z952,Z2256,Z3938,Z952⟩⟩,⟨⟨Z155,Z1384,(R u60 Z2661 60),(R Z4060 u29 29)⟩,⟨(R u106 (R u74 Z479 74) 106),Z1654,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u106 (R u74 Z479 74) 106)⟩,⟨Z765,(R u101 (R u71 Z2000 71) 101),Z3745,Z765⟩,⟨(R Z1019 u82 82),(R u62 (R u46 Z2339 46) 62),Z3959,(R Z1019 u82 82)⟩⟩,⟨⟨Z189,(R Z1494 u89 89),(R u101 Z2740 101),Z4084⟩,⟨Z551,(R u106 Z1752 106),Z3317,Z551⟩,⟨Z788,(R u121 (R u106 Z2100 106) 121),Z3895,Z788⟩,⟨(R Z1123 u82 82),Z2415,Z3980,(R Z1123 u82 82)⟩⟩,⟨⟨(R u71 Z319 71),Z1580,Z2858,Z4109⟩,⟨Z628,(R Z1843 u164 164),Z3386,Z628⟩,⟨(R (R Z859 u82 82) u89 89),Z2219,Z3913,(R (R Z859 u82 82) u89 89)⟩,⟨(R u71 Z1169 71),(R Z2487 u110 110),Z4002,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1177,(R u121 Z2529 121),Z4007⟩,⟨(R u71 Z328 71),Z1585,(R u120 (R Z2906 u118 118) 120),Z4119⟩,⟨(R Z647 u69 69),Z1867,Z3427,(R Z647 u69 69)⟩,⟨(R u26 (R u18 Z882 18) 26),(R u60 Z2229 60),Z3919,(R u26 (R u18 Z882 18) 26)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1219,Z2642,(R Z4045 u27 27)⟩,⟨(R u71 Z367 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z3039 121),Z4161⟩,⟨(R u71 Z740 71),(R u101 (R Z1904 u69 69) 101),Z3644,(R u71 Z740 71)⟩,⟨Z970,(R Z2274 u124 124),(R Z3944 u29 29),Z970⟩⟩,⟨⟨Z161,Z1392,Z2677,Z4068⟩,⟨Z500,Z1659,Z3258,Z500⟩,⟨Z772,(R u120 Z2049 120),Z3754,Z772⟩,⟨Z1051,Z2388,Z3965,Z1051⟩⟩,⟨⟨Z285,Z1528,(R u62 (R u54 Z2771 54) 62),Z4091⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1761,Z3324,(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z798,(R u106 (R u74 Z2158 74) 106),Z3900,Z798⟩,⟨Z1129,Z2435,Z3986,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1193,(R u54 (R u18 Z2560 18) 54),Z4012⟩,⟨Z334,Z1590,(R u120 Z2910 120),Z4123⟩,⟨(R u74 Z683 74),(R u37 Z1883 37),Z3488,(R u74 Z683 74)⟩,⟨Z924,(R u60 Z2240 60),Z3925,Z924⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1223 120),Z2646,(R Z4052 u29 29)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1641,(R u121 Z3143 121),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z3665,(R u71 Z748 71)⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2316 101),Z3948,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z181,Z1428,(R u120 Z2685 120),Z4073⟩,⟨Z523,(R u101 (R u65 Z1698 65) 101),Z3262,Z523⟩,⟨Z776,(R u120 Z2054 120),Z3820,Z776⟩,⟨Z1060,Z2401,Z3969,Z1060⟩⟩,⟨⟨Z293,(R (R Z1551 u90 90) u126 126),Z2824,Z4101⟩,⟨Z580,Z1799,Z3351,Z580⟩,⟨Z802,(R (R (R Z2191 u41 41) u59 59) u171 171),(R Z3906 u27 27),Z802⟩,⟨(R u7 Z1146 7),Z2470,Z3991,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1205 u56 56),(R (R (R Z2592 u82 82) u118 118) u122 122),(R Z4036 u27 27)⟩,⟨(R u7 Z341 7),Z1595,(R u121 Z2937 121),Z4141⟩,⟨(R u7 Z710 7),(R u101 Z1890 101),Z3545,(R u7 Z710 7)⟩,⟨Z947,(R u106 Z2251 106),Z3929,Z947⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1227 120),(R u60 Z2655 60),(R Z4057 u29 29)⟩,⟨(R u106 (R u74 Z470 74) 106),Z1649,(R Z3155 u126 126),(R u106 (R u74 Z470 74) 106)⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),Z3691,Z758⟩,⟨Z1016,(R Z2325 u110 110),Z3953,Z1016⟩⟩,⟨⟨Z186,(R (R Z1446 u90 90) u124 124),(R Z2697 u124 124),Z4080⟩,⟨Z538,(R (R Z1737 u38 38) u42 42),Z3300,Z538⟩,⟨Z780,Z2059,Z3854,Z780⟩,⟨Z1076,Z2411,Z3974,Z1076⟩⟩,⟨⟨(R u7 Z304 7),Z1563,(R u120 Z2834 120),Z4106⟩,⟨Z592,Z1818,Z3382,Z592⟩,⟨Z806,Z2214,Z3910,Z806⟩,⟨(R u71 Z1163 71),(R Z2484 u110 110),Z3998,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u120 Z1212 120),(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z4040 u27 27)⟩,⟨(R Z360 u136 136),Z1605,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4148⟩,⟨(R u7 Z725 7),(R u101 Z1896 101),Z3610,(R u7 Z725 7)⟩,⟨Z954,(R u106 Z2260 106),Z3939,Z954⟩⟩,⟨⟨Z156,(R Z1388 u89 89),(R u60 Z2662 60),(R Z4064 u29 29)⟩,⟨(R u106 (R u74 Z481 74) 106),Z1655,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u106 (R u74 Z481 74) 106)⟩,⟨Z768,Z2011,Z3746,Z768⟩,⟨(R Z1020 u82 82),(R u62 (R u46 Z2345 46) 62),Z3960,(R Z1020 u82 82)⟩⟩,⟨⟨Z190,(R Z1495 u89 89),(R u101 Z2742 101),Z4087⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u106 Z1753 106),Z3318,(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨Z790,(R u121 Z2102 121),Z3896,Z790⟩,⟨(R (R Z1124 u82 82) u118 118),Z2418,(R Z3982 u27 27),(R (R Z1124 u82 82) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),Z1581,(R u120 Z2895 120),Z4113⟩,⟨Z631,(R Z1844 u164 164),Z3388,Z631⟩,⟨(R u26 (R u18 Z875 18) 26),Z2220,Z3914,(R u26 (R u18 Z875 18) 26)⟩,⟨(R u71 Z1171 71),(R u121 Z2516 121),Z4003,(R u71 Z1171 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
