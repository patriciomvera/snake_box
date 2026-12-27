import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2456067 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 69823350956079) (lf 9445818464107210014928) (lf 109963242962996)) (node (lf 53330676293661) (lf 128657491869900) (lf 141304358772929) (lf 138553901154406)) (node (lf 11745468587) (lf 6913040483) (lf 3342663) (lf 11745468587)) (node (lf 132503030833297) (lf 15906726115) (lf 16107044871) (lf 132503030833297))) (node (node (lf 253969) (lf 1581121) (lf 974951) (lf 126456320278586)) (node (lf 124256223805604) (lf 1958095) (lf 3350935) (lf 124256223805604)) (node (lf 8707709976289488486540) (lf 1062977070778040484) (lf 3457381) (lf 8707709976289488486540)) (node (lf 12685058213) (lf 68726792429613) (lf 16107044888) (lf 12685058213))) (node (node (lf 11879456905) (lf 7121298999747529801888) (lf 16846250171) (lf 15301640259)) (node (lf 15369412773) (lf 598041) (lf 3391773) (lf 15369412773)) (node (lf 12819226791) (lf 62129454243941) (lf 3391859) (lf 12819226791)) (node (lf 138001528627387) (lf 139104127590573) (lf 138548935098396) (lf 138001528627387))) (node (node (lf 1279072873855819788) (lf 1646665) (lf 14093884496544902529118) (lf 16107044943)) (node (lf 1384489) (lf 12913153249393756454942) (lf 3391797) (lf 1384489)) (node (lf 62126769446953) (lf 7047028777) (lf 3539325) (lf 62126769446953)) (node (lf 139100906021021) (lf 140203907735783) (lf 98967589650476) (lf 139100906021021)))) (node (node (node (lf 581639) (lf 11732417495893935505438) (lf 9445818464106941382832) (lf 125356405981236)) (node (lf 106113677893777) (lf 7315628109) (lf 141303419248833) (lf 139654889193596)) (node (lf 129205167038635) (lf 15772459235) (lf 3293515) (lf 129205167038635)) (node (lf 132504104607889) (lf 16846282987) (lf 11274616856) (lf 132504104607889))) (node (node (lf 647215) (lf 175926223028256) (lf 8523849851) (lf 12885450816)) (node (lf 29139809902597) (lf 132506252353741) (lf 3211529) (lf 29139809902597)) (node (lf 4228259887) (lf 108203214755541699262988326) (lf 3309933) (lf 4228259887)) (node (lf 1564839) (lf 139104396091627) (lf 94568469331996) (lf 1564839))) (node (node (lf 14027202705) (lf 9445602264933327044768) (lf 1711436586065690716) (lf 17046683715)) (node (lf 125906229502117) (lf 6241869851) (lf 3227943) (lf 125906229502117)) (node (lf 1450033) (lf 62129454243881) (lf 3424633) (lf 1450033)) (node (lf 1126004373065261210) (lf 9298226494919463764140) (lf 102265856147496) (lf 1126004373065261210))) (node (node (lf 846764701413228684) (lf 128107132035271) (lf 141304358985919) (lf 17046683727)) (node (lf 10920940892388331913224) (lf 17114587355) (lf 3359035) (lf 10920940892388331913224)) (node (lf 91882494582086001678942224) (lf 132506789404873) (lf 3441023) (lf 91882494582086001678942224)) (node (lf 106115557073053) (lf 140203773485231) (lf 109962706092076) (lf 106115557073053)))) (node (node (node (lf 110512261177481) (lf 12953575599) (lf 974899) (lf 139650057355316)) (node (lf 105563922071696) (lf 1679501) (lf 1157563658807279808) (lf 105563922071696)) (node (lf 59926672416805) (lf 1925347) (lf 3277149) (lf 59926672416805)) (node (lf 1482805) (lf 68726792478821) (lf 12885426200) (lf 1482805))) (node (node (lf 1187857) (lf 106115691421873) (lf 8523833403) (lf 123158187999296)) (node (lf 55528357404677) (lf 132505178546321) (lf 3260687) (lf 55528357404677)) (node (lf 7449468967) (lf 131407143526599) (lf 3309935) (lf 7449468967)) (node (lf 12953526441) (lf 139104127639725) (lf 10469531676) (lf 12953526441))) (node (node (lf 1269787) (lf 1679561) (lf 139105067180221) (lf 126457259802696)) (node (lf 1384615) (lf 137453853434010) (lf 3522857) (lf 1384615)) (node (lf 62126769446959) (lf 62129454227529) (lf 3539321) (lf 62126769446959)) (node (lf 106115557187757) (lf 69826572574767) (lf 11274936360) (lf 106115557187757))) (node (node (lf 6375858207) (lf 745549) (lf 1153061709118423230) (lf 131956428636256)) (node (lf 8560118009301034123428) (lf 53332555735073) (lf 3375425) (lf 8560118009301034123428)) (node (lf 106114751783081) (lf 128108474212521) (lf 11274616839) (lf 106114751783081)) (node (lf 139100905971885) (lf 9372022478413690945710) (lf 125355869110316) (lf 139100905971885)))) (node (node (node (lf 95118293082253) (lf 17114325179) (lf 13651140118577370775602) (lf 12482895930)) (node (lf 1859749) (lf 909391) (lf 3252619) (lf 1859749)) (node (lf 130304812884133) (lf 1603340847951945826) (lf 3514795) (lf 130304812884133)) (node (lf 169328347856932) (lf 62129722662957) (lf 1695768) (lf 169328347856932))) (node (node (lf 5436219409) (lf 106115557171361) (lf 16980598971) (lf 138551351017536)) (node (lf 12148088997) (lf 1818822) (lf 3424537) (lf 12148088997)) (node (lf 16040468655) (lf 1044962122311188646) (lf 3441009) (lf 16040468655)) (node (lf 11585104751532957909034) (lf 139104396091597) (lf 123155772080156) (lf 11585104751532957909034))) (node (node (lf 14631010459) (lf 1630279) (lf 140754468946108) (lf 15033172047)) (node (lf 15503532199) (lf 68725987057693) (lf 3178801) (lf 15503532199)) (node (lf 35737416605713) (lf 57731139051561) (lf 3391869) (lf 35737416605713)) (node (lf 103916399665309) (lf 110621361578709332567638062) (lf 126455112319016) (lf 103916399665309))) (node (node (lf 53330676293663) (lf 12175328519692063703106) (lf 141304359002337) (lf 131956697071716)) (node (lf 8560118009301034107016) (lf 1153045214564843680) (lf 3522881) (lf 8560118009301034107016)) (node (lf 97318390276241) (lf 1080992019110232232) (lf 12885426183) (lf 97318390276241)) (node (lf 1564735) (lf 13577312605488510992432) (lf 139649520484396) (lf 1564735))))) (node (node (node (node (lf 2483101701) (lf 69823350956063) (lf 9445818464107210014896) (lf 12080242740)) (node (lf 35736342700049) (lf 6241787981) (lf 141304224686305) (lf 139653412798566)) (node (lf 102816082665643) (lf 7181475939) (lf 3195211) (lf 102816082665643)) (node (lf 106114751733905) (lf 16846266603) (lf 16912449543) (lf 106114751733905))) (node (node (lf 385041) (lf 35738356162593) (lf 8523800679) (lf 131953878499386)) (node (lf 1351717) (lf 62128917192777) (lf 3449251) (lf 1351717)) (node (lf 8707709974640019669132) (lf 1892455) (lf 3539301) (lf 8707709974640019669132)) (node (lf 103366442524836) (lf 68726792233005) (lf 16912449560) (lf 103366442524836))) (node (node (lf 14026940553) (lf 9445602264933595545776) (lf 16846119099) (lf 15435874371)) (node (lf 99517413531813) (lf 1794139) (lf 3522845) (lf 99517413531813)) (node (lf 16040452263) (lf 7047274597) (lf 3252619) (lf 16040452263)) (node (lf 138001528610971) (lf 139104127393965) (lf 139648446742556) (lf 138001528610971))) (node (node (lf 103914654638235) (lf 14027399367) (lf 14093884496544902529086) (lf 16107823216)) (node (lf 26940786663461) (lf 15101321435) (lf 3424565) (lf 26940786663461)) (node (lf 62125695639569) (lf 132506789404901) (lf 3359103) (lf 62125695639569)) (node (lf 106115557138605) (lf 132507192058031) (lf 102266124582956) (lf 106115557138605)))) (node (node (node (lf 1122313) (lf 12953575611) (lf 9445818463007429755056) (lf 126455917625396)) (node (lf 123705863938193) (lf 1712333) (lf 1157564759124345056) (lf 123705863938193)) (node (lf 15772115115) (lf 1876195) (lf 3342667) (lf 15772115115)) (node (lf 8855301943827497320592) (lf 16846250155) (lf 11543085080) (lf 8855301943827497320592))) (node (node (lf 9961593105864873607174) (lf 1441187619047604256) (lf 8389615723) (lf 109964048269376)) (node (lf 55528894308389) (lf 132505178579089) (lf 3162383) (lf 55528894308389)) (node (lf 7449485359) (lf 108203214782563847118569510) (lf 3211631) (lf 7449485359)) (node (lf 12752191654) (lf 132507057873069) (lf 98966515908636) (lf 12752191654))) (node (node (lf 1482909) (lf 9445602263833815416992) (lf 208915598884972) (lf 13422420040)) (node (lf 1368103) (lf 16846151899) (lf 3326247) (lf 1368103)) (node (lf 35737416622125) (lf 7047274569) (lf 3449251) (lf 35737416622125)) (node (lf 1126003273486385306) (lf 1957999) (lf 105564391079976) (lf 1126003273486385306))) (node (node (lf 4228128799) (lf 128106595147913) (lf 140204578824383) (lf 17047347326)) (node (lf 128104447402149) (lf 1144037465621479630) (lf 3440955) (lf 128104447402149)) (node (lf 97318524526761) (lf 132506789404841) (lf 3539327) (lf 97318524526761)) (node (lf 139101174472877) (lf 140203773452463) (lf 11543371820) (lf 139101174472877)))) (node (node (node (lf 13422952585) (lf 17114341567) (lf 1007715) (lf 105565599039546)) (node (lf 123156108116112) (lf 663631) (lf 3162371) (lf 123156108116112)) (node (lf 11068532859376786292772) (lf 1876069) (lf 3211615) (lf 11068532859376786292772)) (node (lf 169328347856932) (lf 59930565189677) (lf 548888) (lf 169328347856932))) (node (node (lf 3288473613) (lf 106115691421857) (lf 17114833147) (lf 125357211287616)) (node (lf 55528894275589) (lf 132506252353681) (lf 3293455) (lf 55528894275589)) (node (lf 7449600047) (lf 131407143526567) (lf 3342703) (lf 7449600047)) (node (lf 106115288703145) (lf 139104396091621) (lf 109961632350236) (lf 106115288703145))) (node (node (lf 10404369013426501148690) (lf 1876169) (lf 141304224653501) (lf 131954818023496)) (node (lf 15503532199) (lf 68725987057755) (lf 3309867) (lf 15503532199)) (node (lf 35737416605737) (lf 62129454227497) (lf 3187075) (lf 35737416605737)) (node (lf 106115557187741) (lf 69826438324327) (lf 13892911144) (lf 106115557187741))) (node (node (lf 1318945) (lf 745551) (lf 1153061708313116862) (lf 138553498501216)) (node (lf 8560081976655523119240) (lf 140752589668560) (lf 3408193) (lf 8560081976655523119240)) (node (lf 132503030849705) (lf 132506789159081) (lf 11543085063) (lf 132503030849705)) (node (lf 139100905971869) (lf 1974385) (lf 126455380754476) (lf 139100905971869)))) (node (node (node (lf 112711552868493) (lf 140200551866543) (lf 2056419) (lf 13893058618)) (node (lf 1400999) (lf 1712335) (lf 3285391) (lf 1400999)) (node (lf 6936768500368374268044) (lf 13134568226422340206628) (lf 3375461) (lf 6936768500368374268044)) (node (lf 20669964324) (lf 68727060930637) (lf 15033171992) (lf 20669964324))) (node (node (lf 10805715085) (lf 141300197728441) (lf 17114816747) (lf 139650862661696)) (node (lf 15369314469) (lf 794697) (lf 3490073) (lf 15369314469)) (node (lf 11745452199) (lf 1071984270166769830) (lf 3457393) (lf 11745452199)) (node (lf 11585104751532957909018) (lf 139104396091565) (lf 125354795368476) (lf 11585104751532957909018))) (node (node (lf 1286173) (lf 12027628456416746422278) (lf 139105000063164) (lf 15301640271)) (node (lf 1433767) (lf 68725718491165) (lf 3211569) (lf 1433767)) (node (lf 62126769446957) (lf 7584161865) (lf 3416479) (lf 62126769446957)) (node (lf 139100906021045) (lf 110621361574202983892762670) (lf 131952670539816) (lf 139100906021045))) (node (node (lf 35736342732825) (lf 1794253) (lf 141304359002305) (lf 138553766936676)) (node (lf 1400875) (lf 1153045214564843680) (lf 3547567) (lf 1400875)) (node (lf 132503030833321) (lf 1080992018976014504) (lf 15033171975) (lf 132503030833321)) (node (lf 35738356244527) (lf 13577312605488242360368) (lf 102266661453876) (lf 35738356244527))))) (node (node (node (node (lf 73735) (lf 69823216705583) (lf 8892402629997261095088) (lf 13893009460)) (node (lf 53330676293657) (lf 7315529805) (lf 141304224686273) (lf 138554572243056)) (node (lf 12550774955) (lf 7181492323) (lf 3244363) (lf 12550774955)) (node (lf 132504104607913) (lf 15906726059) (lf 17046683655) (lf 132504104607913))) (node (node (lf 647185) (lf 1441187619047604256) (lf 25233899624) (lf 138550948364346)) (node (lf 29140078370853) (lf 101553310987325458780586000) (lf 3482023) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 108203214782563847118798918) (lf 3359079) (lf 8707709976289488437388)) (node (lf 12819308711) (lf 110016382146554406048989228) (lf 17046683672) (lf 12819308711))) (node (node (lf 11879587985) (lf 9445602264933595545760) (lf 9372081034554964132026) (lf 16107044931)) (node (lf 125905692598437) (lf 6376104027) (lf 3178789) (lf 125905692598437)) (node (lf 16040583343) (lf 57731273498665) (lf 3375481) (lf 16040583343)) (node (lf 855787295844155546) (lf 8855504637150434525356) (lf 94569274638376) (lf 855787295844155546))) (node (node (lf 10805813389) (lf 15638012103) (lf 14093884496544902398014) (lf 16912449615)) (node (lf 10920940892388331929636) (lf 140202833862875) (lf 3473717) (lf 10920940892388331929636)) (node (lf 62126769446929) (lf 128108608659657) (lf 3383707) (lf 62126769446929)) (node (lf 106115557138589) (lf 140203907735727) (lf 105564659515436) (lf 106115557138589)))) (node (node (node (lf 40134926082057) (lf 106115691405487) (lf 1007735) (lf 131953475846196)) (node (lf 123708011454621) (lf 15906513101) (lf 1157564759124213952) (lf 123708011454621)) (node (lf 1053944579064430763) (lf 15772475619) (lf 3178833) (lf 1053944579064430763)) (node (lf 3959857203) (lf 1941613) (lf 12080021528) (lf 3959857203))) (node (node (lf 1433745) (lf 1441187619047604256) (lf 8389615707) (lf 12885549120)) (node (lf 29140078338053) (lf 132506252353737) (lf 3211535) (lf 29140078338053)) (node (lf 7449468971) (lf 128108608643271) (lf 3244399) (lf 7449468971)) (node (lf 12953526453) (lf 139104127639781) (lf 102265050841116) (lf 12953526453))) (node (node (lf 1474716) (lf 581699) (lf 208915598884956) (lf 123158724870216)) (node (lf 1324083581899038726) (lf 14967070875) (lf 3408169) (lf 1324083581899038726)) (node (lf 35737416622121) (lf 7047274537) (lf 3473785) (lf 35737416622121)) (node (lf 1126004372998013082) (lf 62129856929895) (lf 11274838056) (lf 1126004372998013082))) (node (node (lf 6375612447) (lf 1044949476249747592) (lf 1153061709118554334) (lf 125359358771296)) (node (lf 97318121824393) (lf 1843297) (lf 3277119) (lf 97318121824393)) (node (lf 106114751783085) (lf 128108608430249) (lf 196615) (lf 106114751783085)) (node (lf 139101174472861) (lf 8855513644349823500462) (lf 13892943916) (lf 139101174472861)))) (node (node (node (lf 24740957921293) (lf 140200686117039) (lf 1007667) (lf 12482797626)) (node (lf 1368229) (lf 647239) (lf 3195139) (lf 1368229)) (node (lf 11068532859376786243596) (lf 59930162520101) (lf 3277151) (lf 11068532859376786243596)) (node (lf 20669964338) (lf 68726792478765) (lf 13422362648) (lf 20669964338))) (node (node (lf 3288604689) (lf 141300197744829) (lf 16980599019) (lf 126456722931776)) (node (lf 10773348923201055662084) (lf 8265082710607389065360) (lf 3326223) (lf 10773348923201055662084)) (node (lf 11879702695) (lf 1071984270166999238) (lf 3375473) (lf 11879702695)) (node (lf 105565532881064) (lf 132507057823949) (lf 10469629980) (lf 105565532881064))) (node (node (lf 120409073885339) (lf 1876173) (lf 140754468946156) (lf 138551887888456)) (node (lf 11745435815) (lf 68725718605853) (lf 3440941) (lf 11745435815)) (node (lf 26941055115281) (lf 7047258185) (lf 3219847) (lf 26941055115281)) (node (lf 139101174472891) (lf 69826438291503) (lf 123156577386536) (lf 139101174472891))) (node (node (lf 35736342749213) (lf 876623) (lf 1148555359906676926) (lf 139653010145376)) (node (lf 8560118005452542083208) (lf 123709957996704) (lf 3440961) (lf 8560118005452542083208)) (node (lf 132504104607919) (lf 1080992019110461608) (lf 12080021511) (lf 132504104607919)) (node (lf 139100905906333) (lf 62129856946225) (lf 131952938975276) (lf 139100905906333)))) (node (node (node (lf 112711552966797) (lf 17114325167) (lf 2048226) (lf 123157785346106)) (node (lf 1859751) (lf 1695943) (lf 3293443) (lf 1859751)) (node (lf 8707709976289488486564) (lf 1603338648727339044) (lf 3391845) (lf 8707709976289488486564)) (node (lf 12685090997) (lf 68727060930605) (lf 15301640216) (lf 12685090997))) (node (node (lf 14026940557) (lf 106115557105825) (lf 17114816731) (lf 13422362691)) (node (lf 12148121765) (lf 6510157849) (lf 3522841) (lf 12148121765)) (node (lf 12819226795) (lf 1071983720075411622) (lf 3482023) (lf 12819226795)) (node (lf 11585104749883086422042) (lf 132507057627309) (lf 126454307012636) (lf 11585104749883086422042))) (node (node (lf 1279039888305635340) (lf 15503794375) (lf 140754468831420) (lf 15302516836)) (node (lf 1892519) (lf 12839366271999406604316) (lf 3244337) (lf 1892519)) (node (lf 62125695672337) (lf 7584161833) (lf 3441021) (lf 62125695672337)) (node (lf 103916399599773) (lf 132507192090855) (lf 138549740404776) (lf 103916399599773))) (node (node (lf 53328528777241) (lf 1925325) (lf 141304358904033) (lf 139653278580836)) (node (lf 58827831877675) (lf 140752589553824) (lf 3211591) (lf 58827831877675)) (node (lf 106114751766673) (lf 7449976939) (lf 15301640199) (lf 106114751766673)) (node (lf 35738356244511) (lf 13577312604388730732592) (lf 105565196386356) (lf 35738356244511))))) (node (node (node (node (lf 319495) (lf 69823216705567) (lf 9445818464107209818288) (lf 123157382692916)) (node (lf 53330676293649) (lf 5436448781) (lf 141304224555201) (lf 139654083887216)) (node (lf 15772000427) (lf 15504023779) (lf 3260747) (lf 15772000427)) (node (lf 132503030800529) (lf 16040943843) (lf 10469212184) (lf 132503030800529))) (node (node (lf 647199) (lf 175926223028272) (lf 2056315) (lf 139650460008506)) (node (lf 55528357437477) (lf 123709085556937) (lf 3547567) (lf 55528357437477)) (node (lf 3288719399) (lf 108203214782563847118798886) (lf 3178861) (lf 3288719399)) (node (lf 1564857) (lf 132507057873125) (lf 92369446043676) (lf 1564857))) (node (node (lf 14027071633) (lf 9445602264933595480224) (lf 2072701) (lf 16912449603)) (node (lf 125906229469349) (lf 6241869907) (lf 3211559) (lf 125906229469349)) (node (lf 8781505959783715651750) (lf 7584161895) (lf 3408249) (lf 8781505959783715651750)) (node (lf 1126004373065261226) (lf 9298240007368015970476) (lf 98967321215016) (lf 1126004373065261226))) (node (node (lf 12684894365) (lf 13490512009) (lf 141304358985967) (lf 16913129596)) (node (lf 10920940892388331929608) (lf 17114603743) (lf 3522869) (lf 10920940892388331929608)) (node (lf 91880723694654925561987088) (lf 128108608659625) (lf 3408255) (lf 91880723694654925561987088)) (node (lf 139101174472885) (lf 140203773485287) (lf 11543273516) (lf 139101174472885)))) (node (node (node (lf 79791760605864921497911300) (lf 140200686117051) (lf 974947) (lf 138550545711156)) (node (lf 123708011454609) (lf 1941709) (lf 1157564758318907584) (lf 123708011454609)) (node (lf 1417261) (lf 1892579) (lf 3178845) (lf 1417261)) (node (lf 3557187603) (lf 68727060930667) (lf 12482723864) (lf 3557187603))) (node (node (lf 13825851536) (lf 175926222913568) (lf 8389615675) (lf 13893107776)) (node (lf 55528894341157) (lf 123709085524113) (lf 3244303) (lf 55528894341157)) (node (lf 4228243495) (lf 131407277777063) (lf 3285391) (lf 4228243495)) (node (lf 12416622761) (lf 130307900350637) (lf 105563585773596) (lf 12416622761))) (node (node (lf 153933775577096) (lf 811075) (lf 208915598770268) (lf 125357748158536)) (node (lf 1324114368627269638) (lf 16846119067) (lf 3457321) (lf 1324114368627269638)) (node (lf 62125695688745) (lf 7584161893) (lf 3506553) (lf 62125695688745)) (node (lf 106115557187765) (lf 69826572574823) (lf 109962437656616) (lf 106115557187765))) (node (node (lf 4228112411) (lf 647245) (lf 1153061709118554302) (lf 126458870415456)) (node (lf 6789194545579406164104) (lf 6510321745) (lf 3350935) (lf 6789194545579406164104)) (node (lf 132503030849709) (lf 132506789388457) (lf 10469212167) (lf 132503030849709)) (node (lf 103915996946589) (lf 9372026984762365821102) (lf 123156845821996) (lf 103915996946589)))) (node (node (node (lf 42334217805837) (lf 12819325103) (lf 811059) (lf 109963645616186)) (node (lf 1400997) (lf 778319) (lf 3227907) (lf 1400997)) (node (lf 103915728511147) (lf 59930430971941) (lf 3318163) (lf 103915728511147)) (node (lf 169328347856932) (lf 68727060930661) (lf 647192) (lf 169328347856932))) (node (node (lf 5436088337) (lf 106115557171377) (lf 16980599003) (lf 131954281152576)) (node (lf 11611218085) (lf 8855378520966094717072) (lf 3408153) (lf 11611218085)) (node (lf 12819243183) (lf 1071984270166999206) (lf 3408241) (lf 12819243183)) (node (lf 1531963) (lf 132507057823917) (lf 13892812828) (lf 1531963))) (node (node (lf 12483526811) (lf 15302492360) (lf 1153060609606910140) (lf 139651399532616)) (node (lf 127005338443943) (lf 68725987057741) (lf 3522861) (lf 127005338443943)) (node (lf 62125695672361) (lf 7047258153) (lf 3375485) (lf 62125695672361)) (node (lf 103916399665325) (lf 110620845065368920025317422) (lf 125355600674856) (lf 103916399665325))) (node (node (lf 35736342749209) (lf 876635) (lf 141304359002353) (lf 126459138850916)) (node (lf 8560118009301034123400) (lf 140752589668512) (lf 3473729) (lf 8560118009301034123400)) (node (lf 106114751766697) (lf 1049465172316979368) (lf 12482723847) (lf 106114751766697)) (node (lf 9298023808194401632412) (lf 13577312605488510992464) (lf 138550008840236) (lf 9298023808194401632412)))) (node (node (node (lf 112160656195725) (lf 1144019871287689390) (lf 1040503) (lf 125356808634426)) (node (lf 1859755) (lf 1827023) (lf 3326211) (lf 1859755)) (node (lf 8707655931444491223180) (lf 1603340847951945764) (lf 3424613) (lf 8707655931444491223180)) (node (lf 12416622757) (lf 68726792429645) (lf 15435874328) (lf 12416622757))) (node (node (lf 10805715081) (lf 106115288670369) (lf 17114816699) (lf 15033172035)) (node (lf 15369347237) (lf 794649) (lf 3244315) (lf 15369347237)) (node (lf 16040452267) (lf 1908841) (lf 3359091) (lf 16040452267)) (node (lf 105016045559979) (lf 139104127590605) (lf 131951865233436) (lf 105016045559979))) (node (node (lf 1279072873855819802) (lf 126457663258823) (lf 2089087) (lf 15435874383)) (node (lf 15503581351) (lf 1826911) (lf 3375413) (lf 15503581351)) (node (lf 35737416572945) (lf 62129453998121) (lf 3473789) (lf 35737416572945)) (node (lf 139100906021037) (lf 140203907735787) (lf 139649252048936) (lf 139100906021037))) (node (node (lf 35736342732817) (lf 1925339) (lf 141304358904001) (lf 131956831289446)) (node (lf 1342130966160048171) (lf 1859683) (lf 3227975) (lf 1342130966160048171)) (node (lf 132504104607917) (lf 16040960235) (lf 15435874311) (lf 132504104607917)) (node (lf 69823350956091) (lf 132507192107217) (lf 12080144436) (lf 69823350956091))))))
set_option maxRecDepth 524288 in
private def p2456067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xada15ac29b05690fb615083ec85d70a7c17543ef85420fba1f8c2a107e120a6157802e904f0f3c18083268daf084c24082488963120419ac2e705ed082612e833482c7063c0548496829f118c1fc814f08c20fe403881630962082224ac495000115262a486d708c520961ab835d0cf1041e083811c8acb137c274c56509d104de02281369047106c19b4821882e0c6a249c001016a124c2a984c4903f0b9c40ec2ad05e512d62b284b4903704140e3452b8882071a281c27907ae140c2aa852a90331f4c40bc6db0a89205616f82b890271adc0cd481186ba1d72407c4410212071a406c3df08dd202e2c480ab0b3920261098674900f02ac33c417982d605e40174805830205bc017480387ce11ba400c29f05360bea3ffc429089912c6258802a8ffb02ac2f847fb877a101a3fcc36907c210223fbc0d503551fd61a3835b0ca11fce1ad85948fe307e41e584628fdf03643c3859c8f23107c3c846cd87961b323f6c211005d1fae05780a50bad1fa63f48361069617623f4c5cf069a194237fc1830dfd1f9e10e802e8fcb02bc2ce47e383a607223f0c183005d1f7e1d0839d0cf11f761ae84248f9f0c1c3e747db830a09220bac40b080206240ba82a1005d1f6608280a08faf061c3eac01101ed1f4e21484648fa3154c24980008a9715242a585388f9f0f8419a47cd807e004a3e5c42f0f930b64226450b8a1609e23e3c20b03551a5e290831a899f1a5c267470b82fa05b4017416782ce136626c802a8a431c2c29047c583c6068a3e1c3970895144621985108f471e8c32b4773886619ac3b944bd80ce0132253c4a709791f0621985a50a230b0428886568f7f13cc11444ad895a00aa3dec2bf0b491eee18083248f7307e412447b785160bf23dac01d0245129625284ce8f6706bc3d8c0d903551ebe0f887ad81861e7a3d5c1ad03451ea606387a78366068a3d2c36306411e8e16085a48a0b141413c47a180f608a23cfc1af03451e7607d81b88f370c7c37e84cc8f330c0418c4797819603923cac161045d1e4e06283208f231084341478f86ce0c823c6c373081514661e1845c8a2310cc33582510e69141e06881aa8977144424dc2790936141a25cc5190975126624c84b88f1706343614789860e0d9c3b74787860e09741b283388f0b0d9c07846af8d5e089a3c1c31b0826112a0e2c1c7038a110c02c47818d2a064a297c20b039113b60e781a2896312c429784ec8eff1a64225477d808a00ba3bdc1e708b11dce21a843704aa0a023b0c7610ecb1d942d9477185c60bca3b0c7610eb216e419f85b70ee609743b885bf0ef31ddc128828107ba0c3419a477785c60ae23b8c34f0ee11dd603982288ee716f41a1877184a616ea3b7c0bb064105ce0b9802e8edb0f843b5c0d9066d1da61098335083611ba3b3c3e10e091d863b087590b711c5e21987168ec31d8421247658582161a3b1c18902ea00ba3b0c75d0b8610842de82e70b0e0b042d9875f84ba0ae23aec41f08491d6e0228139005d1d6615f85868eaf0c0418d475583920b3423a47538852112a0ccc1990ea31adc225474f86fe0fbc0a2813f038d1d36208841508c91d2e2098415032d1d2635381928e8f0f940b984088e8b1054226473d82061cf23a1c47b0dc11d0618583208e7f140c13c473d842e071a10dc21b005d1cee17384708e7309743054737820a072a106c20d005d1cd621a843705011cce0f684588e6316e42e085c308f21c3238ac7150e111cbe36d85568a6b085401745258a6a1492396c10502391cae0bd80c501f11ca634a84248e4f0f041904725884209742ec44c18ab61302391c22f0e431bcc0cd471f871a101238ec09105f91c6e14784548e3310cc22a471787c211ba38ac521084a12942a646a98d5208ba389c4290742112a388c4f9045d1c3e217844c8e1b10cc22c470b8a7a157a384c30106860c72383c47b08661c16109846e832f065c381c6a7063904de09b802e8e0305c406a80f68d2f129427244c3894e130a28ec6970a391bfe0b8802e8a6f14dc37ec55b0a391bee10781c88d770ab4244840a89f313e435d84248df3097419c46f78dee05dc0bd86368def17940c285f48deb0f0422b46f389c213ca378c0c30be11bbe1a184248ddb0d1c21246eb855a0bf228fc54b0a3d1ba623c86308dcf0614204422b8ac608aa372c311083914d62b285348dc700ac13c84ad0aaa140a370c43308ad1b7e357822e8dbb156429b46c98db614d22b1c6c90ac51b6e2b285628db302e40d146d78a9615a236ac43908391b4e2a585488da30c1c1b383368d9f01ec11746cd85be1182365c0d903560ce419d830d028a0fba364c56509e11b1e0ca84e7894e139a29fc21308e112d629f8418894300ac25084b48d8b006401746c3814a064a360c0af03251afe044802e8d7b023c01746bb894e154235cc3b701920c8235bc4a30ab91ad60c681948d67049404b81208d6308a4357c4f30ab3156c2ac46ad8aca1492355c2290d53152424cc54b09e9125e0008499092d1a9e27286a58a7a1482351c18d03251a8625384f889c7000413c84970a861412251c4a309c51a7e217844a8d3b112c34dc4250d33156434bc55b0a8d1a562a384e18ab6138226cc4ab0aa61362349c08b005d1a461b580d901ed1a3e3468677068e19e2346c34f068619fa345c15b044d) (q (ReplayFast.packedGroup 6 0x17240028621123e0db4019819509c2151c254c4250e0624a2019c0610156172405780050c4201ec114822f0252052448f836d0166028c2bb8615031e145c25f84dd01b203cc005804f096e12e4260854f006610941a78168800b018405580b3123e09842bb861508420d0c21285510d42139c25384c30b1e01ec0ca822f031e145c24a84bf095200cc002804e80c3066c030891f067e0d0c1a786210c46163c3818779857e1872381c61b04ba1de2030c4e10e52151c02ec42112421882029c703033500ce010807f0066017403082c900a5049e0958127064d1c5e23b87168f03103c20b835701561e0421249378166240a49ac193082e0c72499c0ab015e05a2498c0ab063d1ae61b186b8925f0f741868208925b06140d980f092570f74186833692530d3c311492784ba0cea492c489055a10223c9c307076e1e4a15bc213048a0adc12147cf86c61f3a491c90708952486212841f0c4e246c30e82e70572097448fc617123b0b042c7491b857e163a48cc2e708fa11b248bc421069a109248ac2e708e5244e21583950895214e429846290530e5c414491190760f3c429490f815e178a486c2d3121710b42264909889a112c14482d30a0923ae0af88ea920f104c18c4905893a240e28b8194920320840c948ff87221412440c3cb1101231e055874b863e1d2c46348fd8146066a47dc20104061b8a47cc38f11f11d6e0a8875b0dc623e6215844a91ef1b6c2304163832a058c0cd48f588c21cbc3a948f38682108c1e787ba904f0d0441345218a42113a478c3cf119523be0f187aa91db08040a8822c91d7021c11748e9861a1072473c25f10812396205840102720fc2471c52507f50a8e151835f07f523861cc83f889a7134c2f145258a4a0c9246fc61b08ba0ea41dc88910501237604481830495236e057819a91b310d41e24797894a1e5a46bc16102a923563e0888691a701e41144173830e05ca414c53706311fee06181d703450e4e3948194860720a417e42ab87260c0a0c0c18105561fea468c2e70571233e0f4824a919b07942d648cb8ea61b7636e83f89193230c1d088c78d4a157c22548c588961b741fb4199872e02ac0cc48c38742211a460c5ab03d21782367c1610d9d22fe1e584609153196445448bd84ba193235cc3070d710c0e1818846917704c409580e4917304ac28148b786060c6245ac3df087611b2459c56f0b621b8a458c153109122be0a68201044d22b61b487c5861e037419b452981921f1213cc3a504f214a2455c5850c921b8a454c57b0c7e1b8a453c15f010608ba452c6790cda11f433e44bb89760b72451c1e503c616a2450c0c10345227e32d86410afa1b8a44ec2130e75226e0ad85c4913306b43b1824a912f020c24e40e7819e039a44ac1ad042606aa333c6670501224e16f8464912310dc22c488f8da61d72446c7c108b1222e0ff888982c2089a443c3b308a91976415865c910b18bc1dc863691070eec1e1866290570ecc1df86638cc60a0232ec6790cba20aa435c3bb10d52206065832690ff17d41d985f090fb17841e183b10c091cd60ab81610bc916662cc873490f702041144879884a1544350822690ef07fc416487583ce07cc2d7487388f6121c33a46e98dd218ea438c8710d0e120c33a487188f211dc338486f85260a641fd486d83e207cc2d4486b878219e2434c66908f618b2433c487090a19c2432c07703fa08a2431c65909061982430c14d03f6089a289c3c108b5003e289800e90bf0a6414b846087a310c410283d108c52176160862a8ba7174c140485b83fe119242cc1ff107d215e1e7842308c12156174846c90a71b241fc4851886a0eb422d484f83fe1e82426c1f308b118be31782808ffb1ad40ff884c899f02943fe40e9899e03a2426c6f30451212e100820309392126042822e8c0b18141404847814e0c6a422c37f07d9210e042807b0b7114de29b83f890830bac15c483f886220ea41ec43103fe158e11385631077108c1e784629073026420e483783d6134a41ac1eb10670eec22e4155801a0d7c074401582aa005408a48318bda17d4415c3b90501134e30d882a81ff02f40d140018002134c07f482f82c208b2416c153044d20ae22c845d086a10dc1e182808a2b145400747e382ae0ff202fc2d90102017a3e8c66d06ae17523adc151071e1b8a295c1050a560a0239fc44305a11bee16086568ab7150c2aac59b0aa70b043264543857e150615d85948a7b0c2420e453b80aa110c3ad4517831e125a284c219087e071a27fc43f0df513162d380ab0b7502d63e88497098a14141cf80b489df10dc168425f853a097a12dc295049a096a24fc4ef093d132e27784ca84f3145c13c402b8a2e00aa000c517000113262a184c889f7150c27f44d78aaa1cfa24ac555092912ae2a984aa89a313ec26844b389f6135a20cc55b083112be29e853a8833150420c42798a1209e2015c4b3005512ae255802a893b12bc0154001893a000224fc49f00011b2e0d786ca8e9f0c1c20e45038532140a150c2a10e9d1d5622187548faf108437646ef88421bba3adc20b0fc51d5e1b987d68e570d0c3ab470186de1caa1edc1b10e01033e00380ce819b001c06643d985320f621ebc29907ad0b8614c83da801f0a5c1704005800a003a12dc00904b50a9614982a4856f0a843ad429b8536) (ReplayFast.packedGroup 6 0x6444df89bd88f226f24e0c4b70cfd26fe25b8680937b10cc1738459097a0bda4d8c199136126b615f8630833326ec21089ad134e103420882bf0ce619b433781990ce20f8416088ad0c9926ee129855a937310fc20e49b783ea144a4d6c9ad0ab5221631b83a9110926d61b0835d0ca526ce23b8886935b26b44d8c2bf0ba926b621089ad135f0afc33749ad934e097412989ad057e19b40558196935b0cfc412871707c206a419d49a7883e177c3d1841f134d26ae129867c9353220c128866a934f094c4d2c67d01560d5c0cb49a38fce11bc1f2802e8eeb1dd417d49a1881a1f0a181c69306050ade15b870492ff0e5c4bf499f87c20cda4cec43d0ba525fe4a386c70ac11fae208897e899f1fac26785c48f9315644a3438b8716028214ec40d0f9105c614e817092db0a744b640e9853a03a207bc29d01ed0d6614e83588efb0a743be47e1853a1f82260c29d09811afe14e86be82e70a740b94899853a22620bcc29d02f10a0614e82808fdb0a743f64137853a04da3f3c29d0fcd086e14e821a8a6b0a7429a4805853a20123b1c29d0ec51af614e86bc841b0a7410646cb853a1b2a017c29d005d1a4e14e86928f0b02ec3c243ef86ce0fba4cdc1e109991bfe14e86fe8e371c6c12b4999872e23121f7c0bb129d04fe09f83ee9303077c4c04997859610720cbc40f0822065a4c9c40f132526561a9831a93270e641a988468e170a74385486b90d617dc1db8684932310342088198931f1324425498d872e0d3c403498b884210924c4c39b05b6113a4c3c397100d26161ce844a93071e0418d49818872116a115c1ff045620fa4bfc4e1032925f6052819a92f70e8434e429f83ce117214ec29d053e0ae2295c4210a5525e60ff822892ef06bc3fd497582b21b8a4aac95509c925ce27386a28e931d2418d452b868614aa4b8c0590a5d00ce019842492df1a9c35148dd88421a723bfc77f122d14de0d986d883a7056c1cc894b068214da0b8c1d311ba08340b8496d929a00ba4b5c8250bb525a630483570b8d152e3ae854b07f125663ae8682924f256449349678cee02ac30549658d5a1b6c479885712c7096440a48d7882a064a3ecc0d30fb1201e019875c8f6b10943cdc0ab097d1cde090811b071a028c18d46c58bb6201c306452b884a147439544cd887211621d7c2bf0b450d661e183b1050103a639b80e904a20a041888441083903a6082873703ba03a41ac80bf0616050412a8281075e1b14091435981d204140ee8257051e0a443da8121013204dc03481c3083903a6082873703ba206c2958439003a012c14782550f6a048405180b702922014385879b01d217742d186550c1e19ec342835911ae133427083518dfa24d2074c0e90b8e173c2eb85db06a225844a8c6a7033503a6074835986b20d4c1af864e86b319e41ac865281d303a42c6859d12a21682074c9630c1a194c00680e90335258e4b184cd11ae18044a8864e92c7138437e8961033618224b0c397063d1e6e31b85910c5618e431985cb06b20e5c3cd815492bf094c326472380f61c8a4aec4e10ab21d140ca473783ba0154221873692b70d7428f86d30636103c3ee4959879e14da4abc409051a100a4aac6a50e55254e0fc87d2927311940998460925f00ac298480d88762032190c3a706412306221805503910b5e1cf82d7089d04f60d580a1027a087a3ecc30f016e1f62459c3e508051cfe02a873e90031f0422a461b887e10ec21e861a829f217c0a7475b82ca1d6a181c801060503de0d880f68fc306c43f048ab8cd222aa2dac5b51165041e1d78106914711fc49c47a5860e1e92418c8731061220e1b4892e90ff228c46048738762220a415c3ad10551ba643986e890d721ac43f4835890a20d22f6c5ed0501186e30d828091ff110447f4107817e041a335c66b050125461cb88c681ef1bfc06c836d01ed0f6e12c825d11e6182a009c02d00260f6a4a7c041002603d24a6c0d5042e06aa4a5c0af0732249a0b8c243048a05c435f472f8e5e20fa3b5c30f0ed5242634b8908929310fc10c846e928f103422545258a4a0fda4a2c1a908e9250e0fc8506831703c4020818a9283035410e81aa927f0e1c20e493d873a1d4a07bc1ab01ee00443f647e1841606ac06a87e112791b3612e82090d9a0ae21eac42304020f5423148cb872e232a49ec1d30d7e090249dc20b048524e610a892987ca11ba493c30106820c6a492c423104d24861bf83f0923f004407c491d85ca10f4238404181e2010407a491b80b2072a487c4290f9116de2db828092170db449348ff8872110c3334141827a05040504837887a1072381c3ab020d1a5e2158391089513060c281b101b21d5c3f680930491001600284b99236187202ec6970e25001626084b9000a184c30d805d067e0d541a1834f0c2e188431182ad0912061449283e30d7a0bf202ec05d084913062bb86150c3215442a384e70ab21304312819b01661c0c0ca477985aa242a381c4150e8a145c22582d505b623fa2a7c0af0742064c20a844a8983001430984870aa2139c41b890f033512e62c787790b9202ac1ab891d0c2e12fc21289170972188225fc5510953139c0cd406187be1c12019c6990ea500162c7877900c202ac2e480050c42247c1b684b9006613d436984a88973107c31384b784ba2342019c0610156))) (q (ReplayFast.packedGroup 6 0x287412b828f023d1ede21c87b69457120c4434a2982be01fa513c441088626fa512c459104f0ee42cc44238846209a299c009000e0ca2265c4cb0a65226e03d86cf113608ba511c4170631286e1b38a1a837f02ec0df434982ae0d224adc39712b5277600889dc8e5b075c39646678866199a3c9c3630f2528860cb87dc90d70c4c4354a1f83ce14da50ec29104ad286e183872693f30d742c449df83b6277a4ecc35b0fdd0a964ed89d8850b0fe41fd8285054921be0b2807f80fe08ba0b5c16b005d1e7e06181ef0f3d1526214842510de15224c7c15b0d5e24f2437c4250aa21a84437869c8fdf167c3f7859491970eec4c848c58d42139c113822902ca05444fc482786820f3c1cb84290ea6232c462855702ca054414986ad0db6209c2318007131d286621a84370b6d285e1c68752912f01dc44b492789ea089a437c3f5044d093e12783188f2f000c02746c990be1b2443743498692249a390c1530e4202940fc819b03561e5c272498f931e03322b1c1610ac52856204840b07520fc2509c37302e6247c06a80f0923f0dcc0b9891f005d284606880f091c3056c4704a0f871a1caa126c24d049e0c92506c0d906d605cc05c80f091970f3c1a088ca924f029c1cc8926908f0c041a2884693a7274c31281f10bc5274e0ed89d2941702e405e85c492eb052c4ba474181821d02504c1af0bb903260eb80c90345281e1db840a8e3f0f2c38f44d388b210e42694a0587721172501c1af0db128061e5840493ff0efc22d4975922625d226cc4d902d127f61e1845a93f7145c0c949cb8d42139c1178163139527e603a89f293ef056c41e49f58d821adc389476983be1da24f9c49d126e066a3ddc3430f7527c637e831e93df0c4436a49ed8e1218d24f5c28f078927a618786d493cf0d5c21249e583ea20ca396c0bd0e5909ae135825e93c71ad431380e912fa17e20dfc0d10a0e0c2c09e81bf014127861a7866c83a70f3c0e949dd86e627723a4c41508261d224efc1df0bc12776158826c93b71a8427389188e430294390882c93b3154421249d78aa2275627386b493a7075c2fb491982c624624e8c18f03292466457889d0452246411748c386020d1446149cf83b6068a4e6c1f50ed1272e0af849c8de71bcc4bc49c7816e05e407749bd892a131c06649af8862216a4c8c4391379142e0e3809b035512863bc891312fe142c03a807f094125fe0a9822e9273001430f491d83ea223248cc15f1095227603a807f09391ede0ef85128ee7080c469476988b2116c1dd848e8e3710e422b45039272140c23046f38de61a8a386c0a50d461bcc43b4705835e036418780b902790f9e21a88e883330c3c48c4197833210840cb859e854710cc23c871a832f2734151819701b21dd40cc85a1033210441f3859d0e0a25fc2d14705854626bc4e643e7832e273406c86d107ce272a0cbc19703321622151c199032e22742c44197832e2734151848104262474240877304260a04173847307d61eda151c2a3032e27340cc859b0b4626ec2ce89910b421da42a046f583d61bd2151c9cd0866065c23d81990822166c38687670e0a07ac2d083cb0b160d7405281570d86139425286a5095e03944c982a3019616743c385948e1b27340cb847b0e191fae21d843d0501065e3f581990b3a0d5c070880b032d1fae0cc89cd0b2203840c881b50fd616841f083630f891fae3f584f3111207e44e349cd883e06642d247f985621fe23bbc43d0eed200e21d8802939310f41748474938f03740d54855887a215206bc0d7005d1c9e0628726853b020436f829c937b077c22b49a982e61a424d2c9a30093100402484029233037419c46dd8dba112a45cc37d1171208e21b89be8eef0ba42384199833226943c882e70572097c4e38199134a1e442108191137a1a043bb8677082225fc33f4777833226943c882e70572094c12f477587c20dac41141998eea26a40cc8777139227341f383e11232272e4e5874e939b066406c86d10f8a0dac48cc2c10c9e246432949c9858219524d8c36b07c20cea48cc41112fd208e41189188eeb107c0cc80d90eea1e8a4d7c191137926a620f87c1134f0c3c20e42b788f610cc15b49a5934a10844d747518d820e843a849a5833222762ad877781b21dd612e836d061e0ce2333c47708b112de258867906aa194a258c35b069e193a0ccc41f0332177c3ba89b0833312dc0cc8667032212c4046804c8ee710ec4d346678ee6199c0cc841f0cfa107c3c8889d0eee09743d1489d883e1e444c8868713521e8a3b9c773139a12dc0cc889d0ee7107c39dc2530f45199e0cc84b70ee6120421089c90d02084c173873b123a11cc21d83eb0cce1ede35e87b68ee712dc0cc8773083e26923b9c773113a273621d89cb887a26fa44ec48111391dce20f87910d120c1c3b9841c93931204219889c93830d841ab864e937f095414049a787ce1c123b3c47f0ecd1da623f825d07c20da43b444b7896e26c44d3877585ce0ae439282c10b9d12de21089b1134e0b043ba8635096e18aa3bac2c1084226c44d389bf1382194417389c90ca611f41f0847303f21f9c3f582b309e61dd24e4c9910c9e0c1c4e2c255083a20dc21d82809383269c4d889bf08420b9c4e289c1138f11f440e49c5932212dc4e1c2530ced26fe1608191137e26f432a49bf8842) (q (ReplayFast.packedGroup 6 0x151c27386fd0d6a24d431380ab015e177c2fc8981071a0c6418087d90d051c86129827f04f61c843e0845508b20f140f8891d00991c863e0848308aa29ac1d4828109060ab43b840e5814a0392365c3e1129107660ec85ae896310ac1c8844889430ac4204413f83fe22e2069c41f0b2e164c2b684a101a610942a886a109621624365858713b61634187841d0daa10dc2cc858f052207fc43b858b044e052409f46cb8962034c2c4841f084a15442738221009616340da86b50e42163c349c0e90b1512c620f80d3084a154427384a10962012c4f4858d0d6a163a258c4a10442117c18786d50e0a0132069ca9b0942117c19f80d30b1a2a5c34984b10f891a4e2ca8a0b06aa28fc2ce44b184a616741a785a109060f8c34986ea81a72a4c19f8a0d0b421b2c069825d0961282e2ca83550e9e1672250ca0b1526036419f830f0ed612842ca835b06aa16842ce874f07ba0f8c05d8a270f26043405044a19536282c549833f1542161c3b583cb0b4612842c68429083e094c2ce834f0b420f8c156869305ea0b7c230856b0ace139c2ac8a5303352a862d184a115321632505c5a309421634191841f0b2e164c2b684250aa2151c45c84e703fe163c550858713b6282c05a819a9543164c19185a3094222e40ff858f0a8e15642a884e70b1a03a42c5854f141716741838a94894312844bac04b0b0d128620f842912ea07e410081ff0b1e1ecc2c4805b0b2e164c2b680dd035606740e281050b162a4c212869d0aa2151c1d186a10ab212824bac4290646107c2cb85930ada22e4212833f1542118c2b585670d42156411382290ef21ffc0a4807505b62a4c4ba80e1035e036450580f09543107c2c983231172109419f83cb0f8922e6214841f0a8a15442a386db0d4215643e98463044e1d4c1fa88b881a7031c1b380d28fe71fcc2d04a9f89be155c5298192953b10941a8c5510a8e139c1a84a9b8ab6117c165c25d05720bac16589a68ed310e43b44a9980b62a5e0c8804c952b289c20e4a938b120d5c1b0859d1523094c2ca430588961134144830504f11c6e0ea871a93db079c3d54961831a1b024a8c081045d22161a789608e2b0d0c38a47458a8e15642a884e70b36153c35a858b0b1e0f9c3a282d90e9303a42c343e78d8e15421acc1ab0eae1f9a085c10b038d04fe0f880bd06b20492069c30f07ce1dac069813f014113561cc899309aa044a37cc0a3110a17f40cb86f90b96066c27085470e92279c3194749910a17f405186f90b96066c2708547032e10941b082530c551be644285fd014602ec05b86330bca1be40cd833f09ca1a943a4863707320c7a3a4c70906d618d237cc8850bfa02ec04c8095014625442c882c10c561be44f64205872e1d22096c205037204b423148d184be2342547c253151b18ac16085909517117422c843706b12a260cb8a87869e10923a4c197069e1d2434e4a858e52066a540c197084929ce1a989f193e21092442c0b9017a028c0d080c1012e179444283f30c66012c5398613150218e4527843912362a0e13d827f07892a065408a490a1218ea539c0a30172030405e81a10bca22145398a830c6527c61cc835313e12a0e1cc85cb06a6164454189f193e2151a541c75d0a220afc374845893270d4c28f86d313261092540c3990b960d4c53fc55d0a3e0c7a539c1b70c6618e42e5895b0aba29ca442c885135929f615f8590910b221431c86330742172c1ab831f0a3e1bf453dc55d0a8e251c2124a7984f609fc1e448858c6e120c22e8459086e2212531c15714c526b64d6859094ef03444e34a0786de281a3b6c36b0ed929d650587aa86430d5c20f84250a8e15642a886a1085228a43bc83210d3929ce31986390bca184c1d0869e8f070e843c14a718cde29be15f859e93db27b431948e9887623a2536c095035524be0d681aa92070a6449783d88eeb240c056819a81af0b9c468881f05e6097c15980d70ee90c0e1b982ad060505ae020816b01e126c606c89b09367099415c46b78d6e1ad24b7c2e705e60bdc023809091c702bc4b7894a90e7104c4714283850612ea3a3c43313650c0e3a38302892f02cc24b483190e620c41d485f4925300bc10d89288f1b0ac43c64a6b8772115232ec82b0cba0ea433c481f88fa207a534c21903551ac6358844a94cf07cc5014a6588ee2792531c353014e0392530c805080d297e0e4847114bb0b3402c47558eaa016252dc85f0852199252cc1af142529062208a4094af120c4f24a55885215842b587530e3e118a500c17314021182529c3170ea521e620f834f02b621e22a4c41f069e1522413c82708b928360d78a0c854b107c1ab82a490df107c1a784250aa21a84273886f13e5140e42f84d7001e140a528c0ab0f020c721a0c3411495293e21c81db08b52936128828094970f3c47048a9873e22a2524c4290f85291e101820109b1291651f8a4386161072115c15b045529061c281ca947f10d44114a3d81561a8a419c1f11065134e0ef84d291731d4c3ff8289058a22e251dc7530ffe244c14484ba9473110429e4a37815e0172409c713015e204a182c37d060a0c9251ac07b0ff928ce2798a3189c21ad240ac6db102a215a517c0cb124902d605980af09c215640ca87530d2e1de40c780b486430e7c47d415182a2225a02ec3a100b90c261848320945b) (ReplayFast.packedGroup 6 0xbec31a850b0d0203243058a6f0cde03842cf81970cbe190c2bf8751073e0e841c885f301d216f403d8a7109be128c36d84f50aba08a41178779058204a426b865109b605a440f80210a061a0a538c391073e065c4e8819b01660c5c271842505aa28ce4ae85468ea313e431082fb0c6a142c34080c90c16167c0cb844b0d3a158419f84e7094e1d4405180af0be605ec07c800b146603a42de4a3380f6013a3a8c0c90336182a27cc50b0d020324305818d085e13e44c387510ced261e4d3859e89f3142c340842f0192182c0c6898709f219fa515c0c90c16063421784f8930f038417d86350a161a04537866f025a1526341847d01ad04b621780c90c1606342cf81970cbe190c2bf813f134e28cc0ff84250cee21944bc82270a922a7c04184d909d21b6c096450b8192182c3ed855109ce142c462c6b50c41142e17d8635103a1f6c2a886a114de19bc241867f08f21a0c2cf80c90c16197c321857f0a1617cc3db867701d216f403d88c511da21be101886e8a1710e417d8635103a1f6c2a886a114de19bc241867f0b3e056c345822f03f201ec2de81e10a152076537866f0192182c26987db0aa2139c40e8621099a10e40ef8a2b0be6236c33b47db8192182c0cb87db0849134e2cf89a70cfe032430586770d1e2a242a8854709ce1bf441085f3103a134c310481d81921ad430542fb930e29bc337881d02ee0bec31081d10496090c047820c85f70324305819705f61ad240ec5f30192182c0cb8a71032a0bee26f84e10db6151c17d84248fb7167c160865114de19bc4d3881d0d1d0bee2cf82c10ca2261c537866f0fb6188437f82fb0d7a1b5e108850685f729bc33780c90c16065c12486d70fda1a0c157843105f51f6e2cf898714de19bc4d3820b129a1a3c35e87da94e3261c064860b082a0634310820b15260924122818503aa19fc538868095270324305818d0c4229bc337894d0d7929c6064860b0b3e065c1f9839d0d3a269c34749878b3e29bc3378487091212043408683130e106227cc0c90c16167c0ca84a30582157427c865093bf248c31049c583d61162410c6c1015e0e6441049c38416071a4bbc1f508b5144e0f5851292df1bfc1204959892e1412491c1d5099924860cb8545153e1092473c2b1005a0dcc20489210f1923460ea893a837b06340de482f89b2058c24e47e388ee1c62390c39d0fc51a361288a7089f31f0c4e142a5886e10d4140429f8dfe092a064c2a50192012c2de81ad034603fc36c88a114da02642f985d90cee082c109841d06ae18843c8842712f61a0421b84350502094414f88e6854b167c152825105450a9606482a50d06084c3f5892f013a1072152c0c903c617cc0f38681039e18840d0859f134e19dc12b82a50d1e0d5c52c85d8854b107c217897a834b0e8449140c9819218d402585bd054a13e4340896f0bb206bc4a080b9034603440178a69034a004453b81f689f3032422f8a6f0cde1c8446842a581920c2c4e240c98c6a1a0c3c8804b0b7a167c06481af017206941298677054a1094509868c854b1544350884f0c42273c4bb8680834b0a8c2cf40c98c6a167c02585bd00f61a0c3c88a6f0cde06442ec84f9054a032427a86d315261092064c30b00f6213c4bf86210be6075c12a80c9020a29c405081a5038d0a9603d86830f2219dc4b783570d0210942a886a1109e25fc31085f313be10e440d82a503f220bc33f44f98f2202f406085f30cee25fc1ab84f8853f0a7c5228676853f167c189829f0aa20a8c390881d08be1a3c4ac429f8b3e1a8414f88d9903a0a8e1608650853f167c46c825705460a3c341884f0c6a121c14f48d98e4209444278635090e079c3bd845d1516236240ec483103a0b8c550ca4d14d710d41d4845492ef151c2ac871312ee17ca4c3c67f0d1a261a3fac2530fe9295e0708a5714d62a4e12987e894e3110c220828094d7295c3dc8a270c41295e0cb867714a70d5c3da42f1882e0652141c4250a9a12bc2a38559073a23e434e844f07fa10b417882828f07156437e80a70f0525be52985610d42295c0b0896e94af295c1174a5394a6295e03d859e94a719dc529896f92de29c2529c35702c22684388496f8cee167c03d8a0d12de17ca506c357014e25fc27986fd0ab21e0a4b7c967044219fc506805b14a61e4423e896e94a719dc1ab8967141a197c321857f084a15442a386a10ab228a434b877914a618840eb859f00f6041411483210a121a0a529c67706ae10942a385590d2e1544350865f0c8615fc21788610d3a0e7c37188650b3d283602585bc92cf19dc1ab860b12ce282e0cb8a84854b197c321857f14ae120c1dd85bd1066115430582a50f8110664d38676858f0b1c20c49db81d218824d3c2c104a619420a8c84b0452054411346998d32113a49fc35d032e02941ce8193082a1a7225ac5470ab21514217818d032e1c3c34b844b051212ec18a82c709691e3e183878e8f7306341c9c1970725034e069859e8e4f0dbc39342fb85f60b7c23286ff0f711d6e21d893f08dd01fe47c877913121b8c3ad807e929321dc050491d8a3a0c6243bc31114991c8639087c10ee3094437282808e431f0417682530e421ba443884790cfa0d3c3b88611009616942e1807b10ee10942a886a10d9e08bc2ef87af02b617e243bc9a70f211dc60cb84250aa2)))) (q (q (ReplayFast.packedGroup 6 0x116a01bc673006e1c9c3d247cf937619b2393c7270bde156c2478729832e0d0c39488da8e4f0eec4c087270b720eec30e87e30f7d1f161b985548f7f19d451a859a8e4f0eec4bb898108361874393818d0cda1ece1a183928f4b00dc1b587a48f63182c52647a58ab60a1e12e8198806f19cc3388197006e18743d289d50aa20a1c21247a58ce219b4345c34f0f7100de01b8671032e0f342a8854709ce1bf434587a50cda208432f85ee8f4b10e4285468b8ce20d6c1a784a98c9a123e129866c879b19c43c884250cda0a1e1ad895e806f19c40cb86ed0aa2139c01b8287091e0f342dc448f93360ff21e6c1970ce21bb42a886a100b60f344c885ef02b608bc421859a879b19c40cb86ed0aa2139c1fe4287806e065c33886ed0aa2139c110848f050e17bc1e681df07fb1ad430e407583fa01d411443cd8866116a143c433032e19c4376855109ce1a840ad868b045e01ac25480ad050e16e422d81e10c3a07ec1e680830b350f362bd863f0cb22412143c07b0b3500de0cb86710dda153425785470dfa154425984e70d420d1c2bd863f0cb20e343d285ef1042056c345866d045e0fe41fe806b075a0efc1e68133006e0a0416186e3050e045405689048f4b0e340cb86710dda151c37e834707821e6433645098a12027c4dc479382e61a3a3c8ca870ce11e3e3ee867081cb055c0724789902e1bb23bec0dd0a321fc40d5466389ce258209ac245026a1df21c1c6230f120e0a1e3c10501d2246a1c1c63707060a3c33183c7088604144e147898c4618dc3c2878887070e0c1c289c28f13219c2664787815e14aa3c2c2bf0b41035e0cb84d301ad1db60ed84cc8d970f9410a847286470c8c47340b58d9602d23b5c78f01690b2e16580b48ecf2a6c05a475f8eda02d23a8c8e901691d3e4cf80b48e3b0c8c4224717936202d2382c32314291bae3af80b48da31dac05a46cd8f6602d235ec7b101691aee50d80b48d7327a405a426b864609aa34ac70501691a4636880b48d1f1fe405a468d8f2602d2341c9a901691a0619187908cff200c05a46778ece02d20ccc199016919be3c280b487df0fbc05a40f781ee02d232fc7d90169194636680b48c87242c05a44c1898202d231ac6b90169188619188e48413082405a460b910602d22f9c92b016917663d280b48b7b1c5c05a459f8f9e02d22bfc8bd0169152645680b48a331f1405a450b8e9e02d227cc7890169136e3c380b481bf037c05a40dd81ba02d212ec25d01690f8e1f180b4865f0cbc05a43eb87d602d21eec3dd01690cc619880b4861f0c3c05a40d981b202d21b5c36b01690d9e1b380b486db0db405a437786460dda1b2c36501690da61b480b487db0c8c1f6433d867a02d219dc33b01690cde19b80b486730ce405a44d386461a3a1f0c3e101690cb619680b486670ccc05a430d861a02d2183c30701690fc619183f086eb0c8c1ba425f8646097a265c69101690d8e1b180b486f30c8c1bc441989d206e21fdc34f07f50c0e23f847085470b7c40c423f868e23720e6ca210d2a24fa0b7c4cb05c105a61cb869c825b1de447c898909c2106206bc72912c103260b788b2816b032430580b50d021f6c2a884e7118a04b406b85bd016a1a0411f8635103a1f6c2a886a114de19bc241867f03c210e43db89ff10a217cc140868b03f22302096c0b50d0229bc33780c9103a120c347867701ae16f43ed85470dfa1544273867f0c1620842f980e90f72188206bc0b50d02032411f8635103a1f6c2a886a114de19bc241867f08f21a0c2cf860b0cbe190c2bf807b134e08a4476886f0ced02d60648169047e06d407086350c16167c537866f032e197c321857f09a619fc09685bd00f6261c33b80d708fa1a0c3fe88130c420b042f9865102e60ab41b9868d039a00c405a84a309ce13d452a8a47045d02d603d89d10336125c05a884b0f7d0736048802f042e040c0e68a5d05e9035e064859f047e04b4537866f09a619fc0b481b501ae0b043288173055a239c38e412d89b613e42f989db09f2134c33f80c9047e18d40b481b501c2167c537866f025a1a0c23e8303054513e6269867f0192182c11f8169036a29bc3378813015e0e84341874b08fa0c0c1aa865089a7032426985470ab2182c2a884e7032a10543e184db930e19da269c3f30192182c0cb84250fea1a3a11fc169047e19fc26984f8866b10bc4c2423f94de19bc28c8169047e1af411c83350d06032430581b10bb2136c340842914ae152425184e10aba151c225850b071a0cfc35d87e88a93032430586b503361884052873d0be514662cf8a6f0cde122437582a2866b084c537866f09120cd435e83e512290cd6537866f09120cd227cc1b10bb105a64c380c902d2259c2ec44db8bb2134c33f859f14de236433744d38192182c537866f0cbe190c2bf83f306ba136c340850b0aa21a8427384f90c6a134c23c86831232222c2de862101d225f42f944f98192182c537866f090e13e42f9878b13bd142e0648a810c1513e6537866f090e27140f585190549136e064860b0cbe190c2bf8a210aa2151c2738559127e23e42f98a2b0c4203a42de8779131210660b1850482d3032430581970a161a040b483f3130e19dc3478a89072e0bee2a3869d0dfa241a0b4c59f083219fc285868114de19bc0b484290a9105a633f84f90c42) (q (ReplayFast.packedGroup 6 0x14fc31880a50c0e17bc13f803703121874217859b0bde13cc2ac844b05820e84254418980921cac01b853f0c62166c2f7818910860ad42ea8a0d0cda136c2a942b5814a181c3958359056a19d21acc04906ea0dac39580a50c0e19cc33680c704a606bc4a740498b3614fc31880a50c0e17bc02485d5070e245a024c72b014a181c01b85ef009219b41d083430eb6237433a842f0c3a0ad60d78a6880930294303853f06ea00dc22380c706de0c241ac8675091a1da41c6862104a6095415a802d07e201221acc37506de029430380c70e5606bc1ac894e8ed3108401b80330696257a3adc42908420d0c4bd472b8ab6123c06e80370bde0e8429580a701a21752339c0370bde0e8422f841f00660d54165864c8a7f14fc01b85ef07421f3a29fc9bb06ea0294303866d0a7e19d420f872b0ce61d3e05c80d906d624b2395c037014a181c3a9855d0a3e0dd42f788c30e5617540518a590ab51d0e187875e8e67037444a453f86ea156c23f82510fd6107443b82e90a7d13561aa850b0c990dd62ad80a50c0e00dc33885ef06ea030405c866d09aa17521bac375031216e22bfc1b309d90626052818886eb098401b85ef0ce20e74129866d06ea13542ea857f0e470d3c17d84248aff108418780d90afe0ce226ac34f073a1e0c4c98a7a86eb094c33685ef0ce21c8c2ea8375014e055c26a830f01f61c9e06e80a08e4717bc1a7859b06da10843918631084a056c03d86a88e47029430380370bde06cc276861d085e26142ab80d1125e25944044673806e10a42f7866d0fa225ea337c343060228da321c781119113061d080af06861d2a052c5ef0ab6130412980370baa029433687d107421d2a260c0370c8619c426087ce8c87156c32184e50d4a123c01b83a1015e1cac12e8717102619d2321c25311b619b2285c0d903621d5c3f686bc87b304cc1ec44f7906e26fa260c0af040912960cb86ec846f0d8c183874e80a70f842374037894a00dc3038673046e18c40f38435086e0a0426080530f55130633888671409014e33984a50866028c02985d5046e18c401b86070cea107c0f3819f01fe22842f78a730cd9129611b86310ce600dc30381e710721eaa11bc55b0982187402984a50aa21a8411b85d50b3600dc30386730bde07c402585b91516213c3678870898300dc3038673046e17bc0f882210872206c10c8768894b19cc02985d5094a19d42198456894b014c391875c87fb166c160895e846f08dc3e742698766176211bc59b07fa08dc339843300a6175413484f50da6115e48b86ba87fb014c2ea8357006e181c33a841f084a166c1c3c5510d4209fe0258269908625fa0aac3e108d9014e01b86070ce6014c3d785ee80a705544dd866d069e014c31883f30b36056c11b88430ab608bc27a84f70da612bc3c888e108420f2c11dc0d90c8508de01b81898096181a0aac0370c0e06bc33880370c0e02e4084ca130ab5014e01b8607143e19ca01bc673006e014c08484370bde18c40aa81890476116c0ea861d031a0e4c1a782370cd908ee2f781550c62062413d83f304fe26ec1e24237886e0d1c28541898baa10dc338886708b21154443873303aa0e34336861d015e258427286a50e560c7c1aa84c10c99055621b85ef0c6203840aa867110ce116422a888703aa0e3433687d10c3a1e2c27286a5126105562f7835d014a065c2ad825313e219b2084c053006e19cc2f7863102aa1754084855109ce06242dc87e107f9062602d86b50c3a10e40ea8970821306c40cb81890ce2219c0c288d10c3a1ad426f86ad0ab6293407b8373086a0ea412981090f1a100c33689a307960c044208259064906260cb855b0dda03da0aac63103121c9c0aa867110ce156c526843507521d6c20e845710820e1c11b840704d2100a0aac631031202942cd8157047619bc27284e1094a151c0aa88110c9a19d43ad8a4c84770d7431881890e4e166c0cb823b084a0b042a8864d09ce1e2c30e84390daa116c1c08a4c8e4f065c393835d084a06ac2a880cb09a20392393c1910ce2219c3b182430e0b07b402641898b36084c10582110fda19d430e82eb0f160b04270864d0a8e2044338886703120ac415c857f04ca1c1204ec09d03551c8e12987d08cdf1e2c491861c8a270364337410986960d0c25440538ce600dc0848631106a014c2ea867103d6144c336872708b21c8c37447278ce6065c01b8631106a19c408485130cda0d3c212855109ce10e41fe45139046144a391c1b1151215142a886ad09ce1ad430e820b0d871af451781aa8d770c3c20e46a785fe1072084c63103d610d4084883500a61754338861d032e1ad427085470dda109435d89e080a707ac33880530e8619d4408855109ce1a9c1fe843503d6042608489c28d4f07ac4c0861d031a064c22d8437015626fc336405386ba065c1c683c10cda10942a386fd126100de33980370baa014c338835d032e1e3c2a886a109ce25f42f7888903f20e4c0c6861d0872105e0ef881a80a71754391838d07760ecc2f7866d0fa2133c029841712621a9c36147238baa1c8c2ea872707e6260430e87a50cea21c421983e1134a0da42ad47a588be06343df85b912ee10dc21a8281072609543e847278e46245c2a884e713020ff2391c5ef0e461f8c33a4723814a054c386859b0c3a1c8c21c85b903c2) (ReplayFast.packedGroup 6 0x9d40128029004e09bc139828704fe180c02585b50b2e01ec0f881db0bd608ac30c459b88b211745458435147e27aa2bfc3fd050e09fc30181e7090e12a42ad864a87ff0ffc236457b855a102a143c597050e0ac22aac899011e1d8c246c7ed04850fee254864a850f1234316829905260a1c19f836906da0d9433085d10cb60fec29c86d30eba19a412e82b90b2e0afc173448d8aaa123430181e70ab712d422c455587fa121a2a9c369055a152617e808f005e1d8c29fc3e3081114961cb872289d710a44bd4007800e26f226ac27b137d12460d8829e891711fc3654065890a0192176c2ed0915024e176809285eb0bb424842eb85da0baa01bc2f5006d0be617c803685ef0bdc01b42f385e600da17ec2fd006d023e047803685c70b8c01b42b3856600da157c2af006d0ab6156803685cb0b9401b42e785ce00da154c2a9006d0a9e153803688fb11f401b408b811600da244c489006d120e241803688f311e401b4481890200da046c08d006d121e2438036891b123426a85d1032e0d5c21285450db614942758293053218b42a684af07f6198403284ff832e0d5c21285470dfa02ac27f406588ee120c03243fb82c20fea275c4d50ba2065c1a2865b06ae10942a286db09d6149614b8299084e10cc230866889d7065c26a85d106ae10942a386fd015613ac27fc455071a260a275c19709aa17441ab84250aa2139c2a286db0156088443488d710bd135613f84a90c9612e61b68286896b10d421b8a4c8673097419c44a98582165a247c3970602149213fc27f060212361a2865a84ff065c1a2865b068609fc356854508490ff615f859686a7094c32543458b2e094c158c2c10c9509fe14a8299064901964d68037057e01942d185a50ab609fc2c38253006e1d9c2cb856d0b261674377855113ae1a8427384b90ee621ec4a8843903f204a436a89f3013e05640e381df0b1509fe2d2855b00ca168c3b3825104a616642ce8729139a162a032c0650b4a1d9c4dd859d0e8a1bba032c2bf006d01264ac8278807b094c2ce4037807a0ff43e8866d0baa00dc30381970f6900de01b861d0562012418780bd020a1c9a01bc2b100ca19c401b867507c215242ad4037806e0d14303803d07fa1f44158863f0eba04fc13f434587fa00f40c687d1072502fe05f85d88563156c01e85d5122e094c33685470dfa012438480a30156181c4778631084200f42ea8345006e10942a385590aa21a8402486590c7e15ec02585b90b3601ec1178697045205340fc8321056219d430e843f03ae206a158c037084200f42ea8345084a151c2ac86970ef215443508a29085e01d4454877e821302ac0cd406580ca181c084827f8c6201240f181b9817a1eaa032c03d0baa00dc32c863f0af606e430e827f00c904b61cb8353118d01962dc812d00c906e601e85d5014b029435a4109807a17540dc804b0c0e0194084861d0372012c5188606837300dc084861d085e00f42ea85b90b361b3c27985590ab61f0c247412d8ab204b2084c22107e600f42ea8049006e111c248810909ea1b4c51088110c0e19d402581d7087e086452f4109807a175413f85b90d9e166a052c4e100cb151c510403d806e019430e842f014a18c401e86710ab626ec3368397047e03da01ec049016e00f2064c78d141e1a3a01ec1b90cda0424052863108fe019430e804902ee00f406481b30c0e166c0cb86b50582137c32686ad06e60044158868f081203cc1a183011101032601e802d123e155201ec109007a0294318804907560ef4140843d114600ba01ec7c502120294318847f009205dc064803d081506e608480a50c6211fc0248177018a0edc1b78a07019200f6017803d0086047c04d80f28213019430e804903720424303848d031a19b4129864d0d1a0d2c1c9448d814a18c40708049079a181c0dc80650c3a029431887b9068613521e6c10f03c629d20dcc67500ca187433881090c0e1adc01b80650c3a065c024869f14920e3433680c50ed61ad427085470dd9042602480a50c62078c06187a680cb0294318804900ca181c061857e80cb01940848093014a18c402481d1036205dc10582430d7a203c032802d007e00ec0dc867508fe13fc1f68754837300dc0cb8049014a18c40bb844708be122c380866d06861d740198551071a139c47e812482130294318804903a205dc1c380a5041618c2032c06504fe1872032c0650212181a032c06509d6128c35a4065806e0124052863103d205dc35a84a30aba1a7c1c681b9079a019405b8124879b0124052863103d205dc1c3c1b1048106e61c6818d006e10bc02481e903f206e407d812100321fb2052c0a50b350dd634e8359882a0e4a17dc19706aa0ad421242cb8136047a052c0a50096181c0cb89bb0cda016c01b86590c7e09fc30e82b5084a156c19f8343050d0ad62a884b512e509fe074804883130d3c1cb819705f62a22084c79f0091029601b85b9014a181c084857b0c7e19643e78197068610941c98551082a139c538869c82130124084865f0c3904262dc80a50c0e065c3df86b509c2151c3a183cc814b088402480c3014a04240d780d90ff60c3c09e4109814a19d402480c30b7206bc3fd861d109e13c436d8859021219c2052c049035e141c3f38a770022156a024c375009202942ea874300920b2c2ad40a58b36))) (q (ReplayFast.packedGroup 6 0x1e462c88a1f0b111aa635487608f1f1b4c3b0478d80ca232a355c1b1090e1b2435545158362061428a84890485145624486c88937126c28a46578742195a3c4c1b101b21f1a32bc0af0e95019e03380650767012c30840679002195c308806707660eec33e85f9111a0784313818d015e064c2708547032e0d5421246578f822132033c6570f821e2403384588f131ef43b4c2ad05f90d9e1a788208317111c0cb86890c9216140c583670a2612fc2f584250bbe0cfc1aa8343040a195a289c39f07220e5c0cb8317084a151c2ac8779004a0dd60c7839286cf1a240cb83750cae14941b3868686eb065c1aa837486cf1a241b385130b49062e05783a10315144e129867d06860afc2e84367832e19242c284250aa2139c0ca8253082a19f42cb869c840b036418783388317066c3a583550cae14ac10286870946157422782d90ba104e606c82b106ce144c09c817302f202ec0c541bf835e1da411086d9037e1da42d280d1035e1b640d087890ee61a2453385c300f61ebc2fc868106861c440a4815b01e21a1c1b987a28f131da40d787730d121d9c11086948ee702e40d787690db208843b981bf837e19f23b9c7690b4a012c2e1807b035e1e8c28381f9142608a434384f3072e1f2429247698ed218ea3b5c7ed0fee00ba3b4c1450f451d9e05c89ce8eab01cc38843dd86d60f723a2c35711aa19f2169c2d3095105960cb834f092e13dc19d81650e211d0e159802e8e5710942a886a100d6089a391c39d100d1c76045802e8e030b9c17b46f185161002371c41f09d50f7618683dd01b20cda18ec2e704120c720c3c18706451b8615d82e6863b122c01740b181620c72365c6ff04911b263f6808f09211a9e1a786a708491ade1a7875d0d4f151c37e86a68d571bfc12146a787321a6e053831e8d2307fc43c468f87c60f8410f468d818606bc06c836b02f603c233ac1fd11a519ce17382b88ce307c4370431b8d4e0c6a336c25d06f519a6358866583f21b32330c5ef0f41196e35584248cb3107c3e9451d811e00ba224c39712b61574224840d08262a1c28e89948c9b0b8c179464b947e221a31fc47908b118c61d0852a8c5b083c30c461d8d361f2a2bdc3730af51866173847081e70044079460782c60d1213cc28906fa09e2301c4290be71e2441d45ef8d2e0c822f5c5a5017f17ac16082bf122e1cec20f84290eba0cfc12980bf0d761d04513804b071a185c3b0844b0aae158436d86a1109e1df40d6862a817f2044329875d067e02fc4df8309012a17ca05fc6010c7a0b0c171804d00b61cfc30b86b5094615743a98567071a02fc2f445eb922e0a0c3ee82bf0baa1d7441285d1138117563d186870ba309742f782b885070afc20f87a304ba0ae417186bb061e03745268389067901b63e9822704520b14036815f095101ae117806b073a151c2a68559095e251c1fc8283026601fa024c02d07e2101a012c02500910bee01282fa856b009415a4597804a29c22b5c025105d05460128150850700941414305804a0c1203fc02500fd0c86012832089c700942714567804a28ea282c02511f513de012889689b3009426c44d7804a272a25dc0251139059e0128166895b009448444ab804a212a254c0250dc509e60128278893b009425d449b804a126a1fec02509ad0fee01284ac805700940154353804a12aa1a2c0250a090cee012849c859f0aa417e42b181b21a4214cc2bf0b110a5e243845c852b023c3f6429380b6013213fc2510b3109d6385824a84e70b9c0aa426f859e1072063c0c70de10826157808f05f105160d780b901a2141c3f686ff002203ba076c369041100a61b483e1041100961fe80ed004a120424486690cc2107c15885d4804b051433280ed05320a4c13f866908fa19841588025081a108401389990cb5009e3a8830709ed0096076827f0cd211f433082b1084a03b413f866908fa198413a827304de00a401380250a9a12bc14a8345113d0a560a2866505320a4c1cb834f07ed09fe3168295028a107c52d85670ab21b6c33282970c0612a413f864b04a6196c3898357153e17ac2e8818d0cbe186214bc29504ea09cc1378029004e009414b85d106ae0d4c44f4297835e09d40128029004e09bc1398145083e296c2cb82c10c960a542b586a1009616d403d82530452196c0fc83430d790a560a2829681db0d1432d83fb067e0ac41ab8355068619842e8864b055a03b41ee829481db0ab4076829582e61022076c0ed052a0cc44cb8a4c84db004401740ed855a277413680ed07c600ba076c40901da0cea2f7c2e30f610fee14a83fb05ce19a42eac1450ad2296a1fdc41f05ce19a214ac29507f50d4e1b08352852b0a542dcc2ad05e515fe12b848f85520bca158c2b1069e196a158c25306b6192a14ac66104ea09cc1378029004e009415c82b10afe097c210829504a6227a14ac1450cca0a6414a8293091d15fe12e83fa852f199414b82990852107c2308569911e15a2158c34706b60974325428785ee011c179422b85ce22d20a2c3fd04560b8c0a288630cc2165c55082b084570ff40a288630afe0a1c13f860305ee0bcc023804b0121051614383fd07e608ac334843308f20b9c238846d028a1c7438c422b850e0d1c2bf862d084209fc301822b0b72058450185d08b730a6414a829310e61b22115c57f0c5a) (q (ReplayFast.packedGroup 6 0x1bdc2fa858b071a0afc164c4890af506f603081290aa2139c3ed84cf0b8a17c42a386fd029e24d20b3c489011a1da20a7c36106ae1fa42f4403980c2000401c833f029e178c34f85610aba139c36986a3014604a42fa828304421bdc0d8858b01e20afc06a8796829f17e421485f505060884225855d0da604a437b81b10b160afc4a687968253171405f858a81530a0c3e78514807301842fc81970065000603085f90506065c0de85450aa2151c2a686db09ce1bf42ac84af015217dc00085f1069e0e5c34f85e300721e2449885c4807310a414182210ae6180c1e7885700e200e2000c061000100e60a783f907ee04a401c8166800317e40008a42837b0a0c40886ed0b8a03640d881aa81530a0c3e7848712461ad42f140a5890e1162000c283000228fc2f8834f0eba15142a886ad09ce029426781b10d85029620d86d50d46178a000c427032e179c2b985f7014a171440885450aa2151c27486db09ce156417883d10d461c3c34f88f901520e6c30382c9037a274400042f18b16178c22184410fe10296141819703621af40d58347079e129406585450aa21ab427382f1064d0186141821300c20a0c0d8850680c319dc03085f50506179c2b985c5014a178c30d88030bee288429e85510a8e17b427385590a7616a43fac9890fe9200e23d81d508b114f633b8061014a186c29e85f10bea04b42e240a58b8a02942fa467780c217d413d827d0cee10fc2f1880910061712404c283042606c43e7873f92821cfa33bc7cf0ced200e0cb835d084a154427386a3137e133a3fac77902c623e41a2473f8dfe1d2a33bc2830902084c30c40618e7e0a0c0308677137e17c233bc28308fe1fd433b80b50836178c3af85c506ae1ee2030c47f087601823fac343100610fc3fa48038506084c3e7847f0c311fd63dc85e28e7f0a0c23f82130eed0a0e2c587f505061cfc3fcc19714a51f4605589348f6710fc3e84133855a1012095c1330256089a39fc58b0f660a0c0c882bf0ff20b8c39f804c8ff31fe42c587db0be21ecc14188030bea06244f785f690070b042f482bf0bce15cc400c5d10ffb0c041a182c1032e109438a85450aa202cc35684e713a2125427e84c704b604c6192813106511fe62c587f1858229342f44131826203323edc7f10b151ece2c587db0fea0a0c2f1818d058217a425a87b30d751fd62f887f18582094c2f447db850617dc16082bf0bd2178c3ed87e984a617c23edc5e9032e06242fa89d70fb310943bfc3430ba10a0e2c58283058217a239ac5e907a70b042c542838bc20a0c1e9858b057e12d41298251083a0674188845908b6120c1e243d38b16012c1e989cf0bcb0afc25a841d10ee015c17184ee87a712d441c430583fe196a141c5e10bee0a0c0d78a03060a094c2f881a101a229a42fc841f0a4a29642fa43058bc20a0c501804b03ed0a0e2f285f70b1617143ec85a9057e01ec14185e307a610bc2f285e70ae60b9c15c825904ba108448b834d0efe15142a3865b0e221ab42ac81fd03f61cd40af8779089a0c141fd82db07220ff2141c2830b891f6602585e087a717dc05f85470ab2154435085450db617e4214841f0bca179c2b985e303fe04fc4308865114e1d4c3ff846308ca0fec162828907a60ff2141c253057e17c43ec85d104ba17d415c852505ce0a0a3ecc35700f60afc2f385730842245c292865b0aa2151c2fa81f90d42156433085f90fab10fc23e86188bdf1ffc2f788af00d91f4623e80528f9f0afc2c542eb84ba0bac15c40e381c60fe23d8c14303550dc640885eb0d1103e61b880f88e9712043a5479789121d2e28e82488e5f1fb411a81868d8b090412182ed0a39197e39783348cbb079c355438b86220e2c20e463f83621fb437f87d48b2f09bc168411982f6122428a8119081513e643685c085970e7c254401b851e006c16541c7887e086404d81c681eb034405c80f485430b6422740d7800a16b2013c5a10542124c01386850582194c12984b50cf2035c35d42a18c462a5c3c280270d0a10e40f0845b071a13e432e882b0c7e0a8424980af0a56065c25f8425067e1b444b544f98f0a0b8c39f449389f2065c21285470dfa124c33c85f5004e1a144eb862313020e34511839289f30814249c5f5004e1a143c28a3f10d626dc3db84550b7e188c4388a350b410ad60da81aa804f1e14013879702230b042d04027804e04442df81970c8a19e426984c1084a17d415a80e90c45009e0c884930bb613e40138679104a1b143a54027860e009c54a8622804f124c2ed80270b4113e624985db0b4213e43118597004f009c3228687027e02fa2cbc111032e191433c8825056a109227cc1110b7e168407485f50f7e1f7a249c1110b42065c32287cf0aa2151c2738559092619e415a854f0c46197c2fa4493860e13e41c6844b084e1072088c5a1032e19142c0807b0f621f3c2a885470d42139c2538559045e27440cd8195082a112c2cb811109251f3e21282c10ca6094c10247c98f7e19e23e2c34b0f2f094c32944938f2e124a3d8c5a101c21ec43dfc2530f6b0b0432940ad815a138a3d8c5db032e19e44b587b48f4f0a1c3f3847087d30b9c143846d07d200ba102c33f09a625ac10284b688030ab420046938b1e1a4c2c347a5830a09020ecc7a5039e07623d2c8cd0c251e7e2c881b30b11) (ReplayFast.packedGroup 6 0xfe41c6861b08b5104e06983470eba153425785470dfa10a42d184310b1e104c21383cf11c200040ef82d388b60e3418c408781c216842d1863f0b3a108c06940798b1205844fc841f0ada164c2d187dd100e1c442a8854707360e3c04380790d42156445782d30ffd186e30d863f85762a4230dca3f0c0f0e3422a84830b42034c303858712ee078400089f70b1d181e06983470c0e00040f881df0b1a163c30cc9d70eb9181e02d80d302b620f42c781db00990ede1db80008c0b1be40d1460185ce08222fdc3a1000117e621087ba8bef120c22a44db89b61954134864b00ca03043004175891205d21afc59506be16821fbc481087a0b941fb43db81ee1652131c2ad08fa0bca030c2bf0582180403082530c1217dc275861104c6120c306875d0a8a1ab41ed85f484c70afc160860100c2098c2fa451b855a19345504263896a11541c684eb0c22094c30485f704b21ce4131830105e60c64171851b15421ab4479860c8beb12d415c82e30ee113ae17384790572086e13182f280c30b0430082bf001e17f40308611090210ac21d843d04a21812030c2c10c020184129860880c3183c214841f08be003c2fe82c10c020afc2fb821b060201843068489055a1d8c403838d0592101c2e383cb017e151435686db064a258c23040618852018210dc2bf058218042fb860f0852107c2e881690c19003e307821b0c22107c15f82c10c02003c12986090bee10942a385590a8a1b6c21485ff0bea13ac0008033071a0e441cf83970c1a1134156817b06e6127420282c5117d17de1a185f689d7107c27545f58582180412986090c1e086c3088429083e17fc2ba85c712d202fc01985450aa2151c1c8839f0db61a842ac88af089a01b40ff85f50bf5003e10d8611083e183c16086010bfe15d403d82530c12003c2e389690cb600cc1c8832084370b0430082bf05ce0ae439c8601009a108417382b904b2183c129860906860c0421285450a8e1ab42ac832507960abc10d85fb085e1f0c30687e708fa11ca10dc43f043611d2157c08b055e00da2fac60f0582180415f841f0bea171c1298609001e16ac074800109d71d6c27585f78ba20d3c306400f8c1e10a420f82c10c020afc2ff807b0a4a183415685d106e60d0c46e84250e22196c1c68391073e15142a3814904061b6c2ac84050ef20f2c1fe800f08c117d6307845f017e151c2ac85510d420b0430085ff0aea094c30487130cc2000407485aa87df03641f745f18d2e12a20bfc17f000117b60e880008bd31f9c0d545e78f5a00022f2c1eb0001178e15e858684df16ec13785c1085e1f0c2f0c78f0ab909be13785ba8a5f21d40f585ab12c20002137c26f143e16aa137c5870ec215442738961000207ac15f86aa80b31ad449c40578872270c04f84390a5e015c13780588b5307440f58624854b0a9422a40b185760c04210835504c2262c2a285510a8e1ab435084e70dfa14cc4bf80b10e22196c0ac82c10b5117160ed84588b53097c0fc85930b120ae4173858b0b4a163425580af13f5162e0d7850681630d540584573825e033229ec3e1134914ee29d8a8f0c6514ee29d85fd03b614f431b8a7d090514f62c8800107320d3c2b985470dfa14f422f841f0d4e172c3cc86948ae70d3c2c8875d0a7b0afc374453b8002019431b84ef869e02bc50544cf857e165202bc1b100ae082c4b7444f887228fc30f410b8882042a215c2e707ef1864104853487a7121c2ad42c788521d7401985510a8e0e441cf84e70ab2064c3ff8937062a0b1c1a2422b88fa08aa178c6ef05970d0c141c301123906f617382f883070d5c21285510a8e1a842ac8a29089e1a5c3bc82ca829f0c6445b830105c104ee22c845d086a27aa09ac0650c9504a6215842d068903e651f8458818f1d8c3cb4099826a090a02bc9c30d7e04ec3e34001850600042f08057125e0a0c00085e1018e079c2fb809900ae06b42c582c1057e037406d85e90f2e10842fa85250fd1031e00085e1050602543d54099850602643b185f481331f6c2f8809900ae0a0c00085e1035a29b204cc0990b8a0d7400085e1050606b44f684ed0bee178c1cb858b085e112c2ae88dd0da61ccc05f40a98dae1e5a04cc283000217840d6876b0002178414183d30bd206b40c18011013217c406380f881330a0c0c1802d0002178450181e70bee073c2f1842f00ae1b342c581ad057e1d2c3cb85f90bea01863e189650aad015e00085e10506084c2fc820b0bc610c420f87ed03f2012c2d480610a8a1b6c231846507960b7c0548a030f56030402b8099012a04a42fb84ef029e17d42f981878a3219b419e414f8fda0fcc3b18485106222640238406825300042f08283009616a43f682130bf2082c2f180a90f5603042f885470ab210c410887cb0f8614742fa8489113102a60fc841f0862151436d846505be151c2ac81e7046a17dc3e5828680c30a0c10985f900c217dc3ae83d30bd202a411a81290fda084c01c8253030e134a054c0010bc2280c094406180021784141820b0096162c16085e50bd1000603080010e6a0a0c10585e3015217140cb89d7029e1092054c5f90506082c2f1843103f2065c01c85f30bea1cbc054403981b20db431f40018b16000401c85f70e6a0afc2fa8065055a12d422a82f305c620c201cc001007206f439a82830442))))) (q (q (q (ReplayFast.packedGroup 6 0x151c35686fd064e032c53481b502e624a41b980c9014603ca146c13d0b1a01e42d2843301da0a342c3829d084a154427386a305621684166859d09de00044bb838d05e21aea166c0790b4a10cc521429d80f2169414e858913f20d5c2d0859d08ee2352158c5a508ee299446a87e500010a3609e858d031a03b41468393053b0a742d0834706b60d3c3f7429d80f2169423b829d0b3a06641a185950b7a1e4c3f3429d80f21d1c2d2428d830e020403c85a50ada164c2c4829d13f20d841a6828d0b410a7621287110cb615440a681fd09ad04f60c380ed027a162414e85a113f205844ba80810e210a7603c85a508ee0ac42c3829d00020eec338429d830e02040a9829c856307cc333429d80f216943888361069a0a3614e85948393056c1a78710827b061c03c85a50f5e000453385871406020407681a1027a16840ad8711068e072209ec1af0a0e11dc52c813d0b29061e0c385a505ce0c2414682b103ce1f0416642b1861222340c3c309051a0ac403c859103ce03e40d686ab030e09d4047870b0919061e2c481ad0b3a16841a7841f00020e640ab8349061e037449787c703f2163c21888530796061a184c479090e1694182c0790b210a36146858c807300e435e428d851a0ac42d0830508aa1c6c51f87c10b1e16741a78618860b0a3418281d50b1e065c15885a113ae1094376835b069e16542ce83bf075a0a0417186ea860b0ac42d080f908b213342ce87c10b32163c1a7875d078615443318000851b0a342c880790f820fa42d2428d8b2201e43e084550b2201e43e085a5056216840cb82cd05ca0a041df83c3051a167400082fd069e056c3aa42cd8b2201e43d385a48563120c0de85a500f2164415887050906289422e42b18ef6079c41341bd837a0ee41d4828105ca0ac424182f285630ee41d4828105ca10cc24183fe837b120c38c4181815e24d209ec2130b221f9c0fc8181069603b415d82b3027a06f20ccc18104c2097c37082b883030f8405a858f0332168c158841b087610f43af82810b120d84166859d0dc210bc07684730fce1a740c085fa859b0d8c1da86f085631b840aa419988660aec0cc429d87c211dc42a843306d2182c069853c84e70604000419988fa09ca076c421061e108420f85a5033216841f0829d01da165214ec41f0b4a10843a88837050206642d0829d057611f4247429d883e1b842d24199883e16940cc85950dc20b3420f85a5060a107c2d28309042616443f381970b1a0cb40258587056216240b0829d050d0ac620f85a50842065c2c682cd083a11ac10c858f03f2103420880d90562167405c87c30aae13a43ce80a0865b107c2d282cd08d21072184c19907e6065c2c6841f0b4a1084366830908ea272421d82810a3209541bd43098332165415d841f0b4a10841f582cd005e0a1c233841c859b107c2d2842108360b34184847506620ae2184c41f0b4a1f9c0fc81970b1a10841668333112a164418483070b3a106c0d38365065a0cc419e846d0b1211e40b085a30d5e26821b2c2cd05710cf605c80408667106c1998944861306642a042cd883e16940cc86e10b2906661668421032e163420f85a509721624399859104ba0374187833d079606641b28161081e167441483058b4610cc20e42cd88420b342d0834f13b227e2166c41f0b4a10841f082cd04ba16541aa83610b3a0ac42c442cd883e1694210859f0e2e16741ab858883930cfc28c819907c209743f941a98752034e1dc828080ff151436d842907aa080445c4079883e034c03c85a100fe06a42c68065039204d42ce80bb068601cc21285510d4225e42c784390f1a133400086070f0d072615d85950352163403f80790b42034c129859d0dde1ca44eb80010f1a163a0d4c07f01a6107c0d482bb0096165412985870b3a02041808343084a151c37e8319071a293c182858e835301fc03c85a101a6107c241876d0c96163c2ce81ff068602ec09ec0730cb502ee17e87690552095a043c833000101fe06985a300fe021c2c4859d06020d3420f84250a8e156437e85510d42151436d856d0b261c5418c880b0b1a25d41c8839f083e17ba043c5a301a601fc2c4834d083e10942a286db0852094c12a859504be0aec15c82df05c6119414081ff1472163a03fc5a300f21684069807f0b3a0dbc12982550b2a097c15d82b905c60a0405d830880ff01e42d0807f074200040bd808706e604f42c6856d083e164c0698343058e06342c783a100021c542898748827b030c0d78a10810f01e42d0807f074200040bd838d01a60c4c22f8221143a021c2c680c30f5a06bc2c5811f03ae06a404f813c810f0e84000838d0686107c2b68593058e1c540c680a30a26163c09281dd0b0d01fe0698343100d01e606981c90b46104c2b68593010e01e403f40878392104c06985a307e615b42c9808700ff0d1c20f88070eba180c1cd838f0a8a15442a3820104061b6c350855900fe215c3ff82c50939072606983470392163c0ff8569107d072606981c90b3a0b340ed81df0b1a074c00042cd81a607242ce830108720d1c16986fd0a8e1d720e4c7b70002056c20980d3068e0f3c0e4861b0a95072621c834708b621441c683bf12220a040fc82530392097c16682b88827034c1a383cf084e10a421885a30b1e1d742a684af082616743db800102b6) (q (ReplayFast.packedGroup 6 0x1a2401ac7a3057e174433e8343032e19241f9818b084a0e4c2e185510a8e059c27385590c76066c34b803480cb019434487a3031e02fc2a884e7033602ac4d5418f857e1e8c2e886490b0a094c3fe867c825312b416b8128824f00942ed4035815602cc1808343032e10942a286ad0a661544350818f0a2e125426e852d098e0b34113865b024e00d449942cd87b215cc193429183a2030c309413d85021114147829103a204140914001859a000209dc13d0001046608c8000821f043c09d43ff821e2a0a1f4c10f0a750f9e2d480008037006c00043db94c200021e6c9fd00010f263468000878f0f1c00043c592ee00020bcc179000109d613a800087870f3400040ff81fe00021e0c63500010efe0878a78877b29dc000416b82d600021ddc9e500010ed6087889a876328b400043ad930200021d5c7af00010e0e4e38000820f041c00043818e6e00021b2c81b00010d263818000867b23bc00043338ff60002198c52900010cb63858000865720140004323901e0002184c73d0001006600c800082030404000416d82da0002158c3b100010abe08783c883ef043c1e24105820a00020fac1f5000105de0bb8000821b043c08641f18d660002091c1230001047e08f800082430484000401d803a00020f7c3c30001047608e8000824b049400041e9821e07da0f2c3ab0001078e1de800083bf0eec00041dd878200020ebc1df000107460eb8000816f02dc00040bd817a00020bdc17b000105f60be8000820707a400040e983ba0002062c1ef0001030e0f18000813b082c3e381cf0131009604e80250186079434285a1004a027407485bf0442009c03d860d035e1af405687fb03f21a1c000813908521f7c35840c38f1218da056c2190d7900962d0842101d216fc322858103ca1a14056867909a6030c30680c502060b1c019875d0562063c1cf83910a8e009416a895c82070274061860d004e18dc15f8687087e120431640c5815e236c3ef8954818702b433c830109a607943428421013a10942a386fd1406075c00087df063102b604e80e90b7e02b40f8807b055d02b60f2860d004e02b400086f7018a027430680270c6e074415f81b70706047408181b10416030c36240ad8c1a009c31b82bf015a030c34340ad83ca1a1407485bf0b02191421087c5084a0e4c01985510a8e063c1d1839509ce15640cd8779015907c604e81f1055f18dc0e787a883e310841298653069607c432d429f8e5a00020f8c1f90b1507960f2830903e202720f2c09d03ca07c602b863683cb027401387670c1902762d0809d0f6904460888652813b027407481450099045e26980f6818706c4109873e813b1e1431b809d004e280c306409d8c6e009c30681af0c6e009c30680e90b7e188c2d0807b03ca07c40618685085e034404e80a101f6045c078833f128605c603d87a10cb613c42088418813b0274185830f03f210840b841e581d207dc14f841f03c90a7e343887108661c6420e8381148627aa0f2c63701d216fc03d80270c1a188c22f81ff0d2a1efc0b8c4d30cb503a619680e903ca1832074c32301d21a140f68785011a121c14f40e98b420afc19180e902e2188c19582210d0e168404682af00021bdc46742af831a27d43e440e98656111c176808d0d0e10a42d08221083e0c8c19880010dee07a412081f901d2188c35a84df05821fb436d865311260aba198c32b0b421a1c19187e10c4606344fa8393058219e43e280390ca50cae195832d8c6e009c025860c86570cac2d082bf09021c02195c5a1009618340138637057e02320f2c1e50db20c8e0d886370613009c0d7860c85d718340138636859b28fc37a42b782060002158c19706862a1208dc11b00010a7601e85a2819b13ec264825b019a0caa146c0e9000109fe030858c83d7094c32a41b98cf219ec32784830a3504f6160813d0c7613ac315413d8a22271209ac1e70b3503ce2ac87f4816b07c4000403d826a00f409e8001026a02d42c880f3037207ac22d81e709de16320f5c27f026906e62d0848504fe1152079c0f30b1202d42c881b903ce114422984ff0b1906e605a8591037216842428a2483730e34189813d01da0fcc5418a87027a0004079858902ae061c1ab80b5026a16442a3854d0dfa12bc42383f90796066438385a48333117c175413d826a02d42c882530b3a04f441a85a0827b03cc4fc80b50b2206642c680ed0626202c212855109ce04f41c686a31302163a09ec0ed01e627e405a85910332163421285470dfa04f20ccc1eb037104f6189858910161e044ca41358b2a0aec0c340f3816a164402b858f01e6079c0f5858d000204d42ce896109c2151c076842506860d541ed4135816a164407981e70b1a04f409a85a0827b02d42c880570b1e03cc0f3858d031a061c1f3819881e702d42c880570b1e061c09e858d01e6167407c84850b42275c0ccc1b105761f5c01c8594827b03843c840f3830e02d42c881b1056e03cc2d0818500ca090c24887ed007e1a0c191854081e702d42c880570d16163a02bc1d500ad02d607680790b4a10cc09e858d051a163c10c80b50b420b342ce8a87069e15442a384e70dfa208420b800081931edc00040b580f21694146858f027a10cc23b80b50c96167205ac0790b4a086423783cb016a088407681990dde0d0c18085950a8a) (ReplayFast.packedGroup 6 0x3fa073c00d08fe039c07e85b3101a1ddc52640fd84260032073c5e305ce039c006821300561d842a884e709160c0c3a5843f036206b42d685ab098a1a8a073c763001902ee339831d04bd021e243845480db21fc07f400d8b5e00ac2dd80870b8601b43b085470ab21c4c2e08759001a0d0c2a684af149616fc24180e70aa2139c2a286db084202ec232874d084e10c422c85ad03b61b042d540bb801a021c2e18759017601cc2d7802b0b7601b43b085470ab21c4c2e083430a9a12bc52585bf09060b7c17b40e78eb216bc01585bb010e170c03687610a8e156438985c1001a07fc2d6843901ce16ac0e987870b7e0e342fb40e78b5e00ac2dd80870b8601b43b085470ab21c4c2e081ff0b5a1bf400681db01cd02ee2d780bb0d51039e527838d1406211c2d340bb8b5e00ac2dd80870b8601b43b085470ab21c4c2e087590dfa1544273800d068610840ad865b0b7e07fc24185ad0eda06042d5408781ce01b401585bb073216fc036802b0b760e341d087e30b8101b601585bb001a10842d785b1010e1d842a285510a8e1ab436d86a10ab21d6405d85c100da074434b85ad0d3e10bc1c68397073e11342df849d058a0b0c42d85c308fa044c03982290d5207e40a4880d0b6e0aa420383cb01f9044e23e870080db021c03685ad01fe069c08281c480db021c2f385a70b5e02ec2e087610a8a1b6c2c38113001a10a41ea802b0b76039c1cf83910a8e15642a886a1084216c42b781ff00da1ffa089c5c30176170401585bb01ce0e441cb85af0eb2021c3b085510d421514356800d0ade179c2d385090b5a229c4328861120603f62fc82590ce5039e01585bb001a0b2c3b040bb8eb216bc04387610a8a1b6c006844710da1cc407381df0b7e02ec42c85ac81cf111c3ac808710da1cc42d787610a8a1b6c00683ad08ba16b424188590b7d021e04385aa8177075c21c85470dfa00ac2dd800d06020d0c16940878b0e003401585bb0b621d842a884e7033615bc05587fc805700ac2c3406b8ea610a42318659058a09e2015c25300550176210834702b61caa029c7750675010623c8454801b00342d587610aa2139c47e85af001a01042d38053022607e406e82b480a716bc00685ab0082169c02980e70b59014e3b0855109ce1e2c51e86a30b76028c02985bf076e1762029c7610aa2139c51e85bb04aa1a8444585c30fd61aea020c4b90ec900ae16085b2801b010408a8053061e00343b085470ab216bc02e80bb07e61d842a385590aa21a842d8856f105a244c0fc85871162229c3d985c30ace09c4015405d8b5a01ac08985c103fe1a7c2e183a101ba08dc2dd4053861e003402087610a8a1b6c2d780bd035e169c2c380dd014204142d680530b8213e40ef80870cce116c24185c3084e0af40ff805d0b65014e02985ac8057151c2ac85450db610a420f807f0ffe080c282802b058a14c41eb846080d716b408981f903fe16f42e1400d8b5e16fc006813902b61d842a886a10b6215bc11380fd00d504e62e085af0b7e0034187841d0daa28fc3e085ad0d2216ea006c041001a04560d785a6801b16fc020800d033e039e18781050e4d00362d7800d0b5902b620f83d080bb107c23282df0dd500360b0835d0ec2153425785470dfa154426886a10ade1e54113886103fe07f42c38849114e13dc0158353099214c428680e7001a16cc142825305c216ec1be814e808316bc02085a70ec2154435080ad01fe13e40e885ad00a616fc02e888880a716c43b0813f0b86151c2ac869f071a1544350886107820f842dd8697022a089c0af813900a611f43f382b307b504e63b085470ab210bc226869f051215443508675121a16d208ac5b10ec204fc2e185470ab210bc226869f0512154435088610ade07e40fe8053121a23ac25440ad8082169c05685ae8227054c08940bb8daa1702056c7610aa21a84416805d83f203740d540418db2059c0ed85c1017604542df836b015a1af406c85c3038225b409c841d0eae01042dd82ff0b66028c1aa805c82cf02ec2df836b0d7a0364347830f066d04561e485be81771b6409c85bb022a0e5c05d81d10b5a178434f40bb822a111c05d41158b5e1b6427c815b0d7a07e4089c78f124d02ee36c80bb03d103f61a7835b0b76094c2d940bb8db21af40e086ba80a711f41f080530cfe10f42db81e305520f6a03ec4890aa500e601c83ee806b05ec2bd401783b21b6200ac2bf002a005c34480350bbe01f431d848900e61da43d1407d817e1544273807b00ce170a01ac73b002e1a243b980350c21019e02589e30c21005e00a80670b8601f403d86e90f8201cc44380ba802b0afc0b38611037e177c00a8689017e151c37e81830e7619f41d083570d3500560c1818b0b86059c30881bf0bbe19242c284830f8217143a2888708aa189c3bd867d071a0ee41d4863b014e19ac16180150a460c6a00ac1530d4212cc1128015022a044c0fe81fb07f6005c07e83fc8307059c30881830d12120c166c7c1016a11620c1c1670c22060c0c7c0bd0679060e31d81670c2206fc2ef80bf0aa21a840c585c3045e053445385470ab21de43d081f907e61e8c2ea82530d0219f434b818310ca189c0e88323149a110c1b241838c9216140c182db1155062e0b383b2802706141b781b100261e5a0b3c7a304a60afc3d180650a36))) (q (ReplayFast.packedGroup 6 0x954327827f10260a3402641378852107c42d818d0db6248207dc2e7000210a412a864f0096003403d80fb141a0e843ad86690b9d03ee025800d05ce0004214844704aa193c13e832b017a0a7c09e83b10c2e1aec07d81ff068605c2098c3350679045615f82e7022a19cc12f8481050e0bdc29a851d07d611ca08ac2bf05ce120408a83f7087604be17982a70501000e15f849d068a01ec0cd8393009e000c28b4115890210aa084c34f02d1040e160861f04a6185a07ec22105d60d741a78347096e12e42eb40f3869e0d6c0f5867a81d70b9c00040e78566022c17e40d38816101c1bb83e2819f120c024864b04f6146c12b4067867e0d0c29f406380ce0124171843705a2120c17b806308b1019e02482e309060bdc14380908093033c0698045026e019c0d4848308ba0124075817301ce06d2075c1ab01be00ba073c04503e60242067c4830352117415280cf0092120c03381a9054a0aa42058407065e117422a84390d1e03960ce81aa81a7120c0d482cf05490126241864b0906146c02440cd896a1152024c483019a0a041dc845d0092033e25e82ce8093019c0de80cd05020ee424182a90c420ddc22e81f305520ee40de8483059e05cc0248090819b120c53540c989060eea056c343069a175a033c067075210d4043406780ce034c241845d04720b3c140406781a6120c14082a9052e0b3c28e8233047a1ec420340338786171a018c06d0062172c0f385dd0066049c06181cf0b920cd42ab86db035a03242c482bf04c2049c2b880ad000212043008066815b0d1c21083350aae1b6c356839d0cbe02b41e788f1040e03340ae833a81931bac16f873301ba0004497841f12a500ce01885cb035a01b412980c900da0da40198001083e00c42e581cf0b92079c2ee842f0186175c38985570db61df2064c06d0066000401885cb03ce177406182530eb6175a05dc001039e079c15c81a114860b7c1718763088a1f4c1c581f901b61e5a019c031053200ca01cc3430f3100ce2e5847f05ce08ac05d8155091e2672018c06d006217240ed85dd03a2024c2b885cd0b120afc03d8039019215442a386a10ab21e841da822f12261de4093815903f2174421080330faa0002064c75d084a029600087250ce500e601c82530bad011e3398000806714141d1803280630a6401885dd008e024c2c482c100f6173c27582530002175c0ff80390cb5011e20f8421008d00c614c8031083e0004339872500db173c1608588806306dc110809300b6111c0f48571033a1624160807b0b9e094c2eb8525024e17441a1865b0e2207e40fe81fb09b206ac01880db005d019e01780db0bd100e61a7812706aa1dfc2e7402b82060032000c7bd000100560d8803880031e8c129867d000200ac308806709c2151c2d280151512049a033c5a50cfa01b40008015024e00ac3088067069e2a242a386fd032624041b3818d071a0eb4313406d8cfa00ac3088001002a049c54485450d5a0d3c0598067032e19242c289d1093e125428084c705821e8c12d85f504ba0c0409840678f46000434485a5002a049c4d5802b03121842000c0010b4a0054343802b0c2200340cb806709c2151c3ee405789c203ca000c057005618440cb835d084a15442738001021219f2000c001014a18ea000c02b0c22065c1ae84250aa2139c4be806d0d1200043de8486814b01b4344802b0c22065c1ae84250aa2139c324858502c6134435088890f2a12ec430812f0c4e0394064406d8056184432485850bd615442a384e70ab21fd402b402b8e76169437d867d00da02940df85df0b4a00540158686814b063c31d408d811a0032036c67d037e177c2d280150d0e00ac2d280150d0e06fc2ef806d06e2154435086cf0127012c006406d837e177c1ab80b5096a116c1c686bb0506245a02bc687002a1692015c0a706ae0e640ab89930a5614e41fc802b06e2011e3e086ba8057029c2a8854709a21bf453188bb055605bc067400d801a01b42d34017865a091a006c0570b56011c2df802b001a088413781b3002d01b604985c300ae16ac02385bf005616ec3b0855109a200340d688950196298c036409380ae16ac006811500ae16ac02385bf005616ec3b085470ab200341cc809303ce1d4c2e04093805616ec02385bf00ae16ac0a786b70b4d015e01585bb008e16fc3b085470dfa1544273836700ae17043ac800d0bca02942438a1903de117202bc02b00ae13142dd80470b7e1d842a386fd1109015e02385bf001a00ac13785ad0416011c2df800d005609bc2d685bb0ec2151c37e87890362015c4a581ab02ee17b406a81c70d89011e006818302fe039c2e1818102ce04e42d687610a8e156407e85a7031614543c481b106461e943e380d501260fc401d8047142e04940758404831704e42d6820b001903f601585bb01fa16ac055835706a21d8207ec183030203f400641838302059c09c85ad005616ec3b085470ab21544273800d0a9e16ac10581ad14da1eaa0c0c1390b5a039c2e1802b0b761d842a38559001a07542f687130b8104e601585bb0ec21544273800d044204e42e0852f02cf00342e0848508b200342e08485140a28620a7c537001904e62b785b10ec2154427385470ab200ac2dd80e70b86044c2d5800d0e26045643f80fc8227107c0c686a30d3e0c5c16340fd835a) (q (ReplayFast.packedGroup 6 0x19ec39584b700ca008c0004065931e24f402e82010406158404180648083187c22781e108b60a3c1ff877104ad0086001819705820afc32780070002275c0ff8425004219e4269898f01e609742fa402180060afc00380010e1a175c16083f302e604ac0dc40078582193c15f8021004619ea001c2bf000e02ac00140079532003403982bf000e06340208009019212d425b8392808300d40cb89d705822a2421280410ca9001e54c800d00e600d4003828d0c49001e0048007096a035e160861680e70afc320857d00022a6400681150cf601cc06b85d70cf205ec081812b8002065c4eb81ff084a0b0400d833f055a275452a4115801212d407ec2c10c9d035e54c800d01fa040a055c4330011017649e815b0dbd008e320857d0046045402e867880830d0c2e88026800f10e400440038582006c12982c10036001c33d86410afa0454011849309a6000c1ac823e80070b0400d81150926134c09a8131071e0e6c2a8854709ce129c0014007806a191c2c18673022a09641a180230d0a001c3eb85450aa2151c35686a109ce1bf42fc89d1126a04ac1fa849709ee08ba011c2e704c5001e1808343006a191c0cb86850fae14ac05580b30a8a154435686a109ce17e419489d10256001a004c03d0012008615f82c109d6006a004c03d0082077c249838d0002035c1a78a890a8a15442a386ad09ce1bf4480824f0042002447986ba80432a242a884e713a21a8424b8151004600840b240d7807a01040ef849303ba2a5c06b8103851a187a06bc001032e10c40ff85f30d7501061e283ad001a0afc0208001146a035c081417186021aea0b7c479000102660d68099125d05a613e84d482a710841a681530e21059e17480008007000c4ae40e981d200320b1c15306ba1caa014c0290001053e367871109e615644d0413d8432000205fc395074610a427884f30db613842ac86590eea1134162834480ff0e341628a0080d7107c214869d084a151c2ac844d05121544273806b040612ac1a9813d0eea143c2938711029e01ec16e406b8852107c21285470ab211342a884e70a8a1b6c32d806b00ee014a039c41f08be02fc039855100fe1a8427388a702c613dc255865a82bb0afc03c415588fa00020a7c27104ee0e9209ec0530ad500d60cb819104420afc160801b027a0e5c17587d9057e08840c8813d072e0bac01a84be827b0afc0cb813d004e2a240848551082a1b1a09ec13d027f0b042e8801a827b0d0c1ac88dc806b02ac160801b027a00d42b88800806b065c18b84250aa2139c4e885470ab2151436d86ad062a0e441cf838d0582006c15683f3016602ac057813d02f60dcc01a840508fa0f2c000842900fe118c3ff84610406001c16283270a0504f60cb85250c8a174415684c106861c5421280ab0a8a151c2e686ad0dfa05ec1b9824d0e3e093a09ac42d032e042409a81398582094c00d413585860fcc07e81390c3e175c09a833f096e134c06c8339061a293209ac42d032e109434e8547073a15643bc8134827303f430f819707e6058441281cd0e2201ec09ac28d001904c60cb83f3084a129409840fd832e06441f989d701fa1092098c4b7022b0b9c37540fb8fda08c4159840a81cb06b4244855481bf157450b40d387c61d0c0ba407380e60d8405dc01b0b2901ce1298072812b0b8c01b407386ba0d5c1a683610c9e01cc2e8867880e70d5c033867b00e602fc2ce407380020d5c033867b08520d84327841f069a0cfc2a286db00020c3c3284067857e00f2032c4e700a501261a6835d06ae0d840248447009a094c4da84db012a09a2024c34d06ba0d5c1b08049009b193c33c85d100970afc2ce404984a60d341b08655060e18f4000841d144e185c09f80bf0b290116519875c8037006c15f8045000219cc3f5825f0d7501160228655057e012413f804b001a006c12b8a43144e185c060841f08be01342a285510a8e1b6c3508559109e1d4c315838d035a1eac09887410ca60d8c12f80ba809b117c0228655017e1d742e7833f035e03444a74049808a195422f80490c9e0c2c5218a270c2e063435a83930946138419f855d0a8e1a7c05f838d0ede173a024c01b0626095a022c01b148a095a00dc2bf04f60954033862b01f6006c32a8049096e0a2c179847900021d7415c855104be1a8435c86170f72213c01fc09304fd006e033862b01f60afc12a864f0036012c13f81890ca60aa4247803708fa0194039871d10260ae412f830f051a037c08086170142028c379401b80ce18ac07d82bf04aa006c339825f009a1aec14582f308fa119c23485190d9a0dea00dc0670c56003407d82bf04aa193c000841f0852042432982a9006e0244022803f01a6078c00d827f146a04e200dc03b008a00b414f80bd043e07c400d80e481a7095432780670c5610a420f81090ca601ec4098a0d0eb609fc2e781af0995019e15f8115000204d432a82550852107c32781090ca60aa424482fd0ec6147404780670d3a0e3406981b10ed504d615f82550c9e09ec02484870ca60a3c14b8135026e179207dc2bf05ce000420f82df04aa193c13d80fb0caa012432984b7051e10942a286db135e185c1d68a4f026f13bc13f40fb857e0b9c000841f04aa193c13d8429026e09fc147810901f6194a09bc2bf05ce000416f82550c9e064409b81398c2e) (ReplayFast.packedGroup 6 0x176075857e809b002c319801b009a05142eb404d857e006c005863300ba073c30f842f018601340d580dd027e036c063413f8cf21f7c11f404d801618cc0fc80f90fda107c10482a3009903be1a68553138102b637f80ac813303e404c405d857e0172072c27501120cb4246405d801618cc02e80e504ea002c14a863281cb090c122816d0a390176005863301ca1f7c020861f0d3e15743698099001618cc07286790d9203e440885d6806b19e44528135091e0702005c00b0b3a017400d82bf008e099413380348017024c2ce807b00ba002c2eb897f09ea1b4c160864f04a2070422b405d8b3a03bc05c801b001600ec049807b00ba296433c40ef8076107c00580930c8215f42eb81630cf2167403d82bf02a604fa027c10f0355002e04981db017206bc2ce80d100f605e4077800b0a0e07e402784990f4105ae05c81af01a205aa0edc0930b3a0afc0f481dd0c3e07442ce81db00f6175c02685510a8e1a842ac87a1045e07e40a481eb084e0d920f5c44b071a0a7a0eec59d057e07740f4c41f03c310840efc04704ba006a0eec59d057e175c02685510d421b3c42782c10cf203ac45285b90c9d01363ee82c1122e01320edc67b007602d42ce87c1079a1074188828111220afc0b740b1822a0704058417583f2168c001858b0c1d04ce07581348163039c0648132815b03e409582488147065c33d8425007607741a88639015e05dc1c9818d0c4a0f9c0d887c71276082c06a82410a3a028c0ac8a130ca901e630780030b4500ee01d809b00f102560ba8458807700ec00d8078807700ec04a815d015a033c01284b51406076c05a861f02b620f435d40ad883e033c012834f084a153425784b507560d0435d40958076107c058815d019e02544f38425069e049a04ac4b5012a116c1c680b10a8e1bf435d80ad0f3102c603c82bf0162153425785d7012a033c25a845b104a19e41c6816107f20f3c35d40b180f20afc2eb841f019e2094212409580f2107c0ed80b502e600c403d897f09ea1b4c4f3861f03fe10c415f80cf096a19e42b186ba8077077432a841f03c202c421285470dfa154435085dd0cf6168c15f81e90d0a0ab42e88301012601ec427897f0c4a274c0ef841d0612027c017832b070200ec04a83c683d31adc0b0809300f6213c116862503f2077c0f2c1d106c9077e12888fe81630784058841f03ca1c42058c1df0caa19ec0f481ff0cca088c05889d30bcd07a60f081e5083e196a0efc1e10cf6107c212854d095e03840f4809303be196c38881ff02922824312833306821a141b980b9142107a620f86650cb607960ef809283c319ec1a7834306aa081432a83af0ba1077e03d85a283bb0b042d141d980360c120e9c6990849072e12f8046838f03ac0984115822a00ba078c373055a122437340d986d60364078414b8fda084411882b3029610220e2c0f902690706041807f0501059624281650f82039c0ccc0f9026505960b281e70e0905960e080cf090a22440cc4005890a24041c6871b000a059446f41c1819e133c160803c82a30da42504141869e238204dc00300c1025e04f8097013606ac0a08150831704140c58054837f00b40a841bd8c6e033c31c41b981d60bda00cc019001906860e58253148229340d083bf013e1b520dac3690801059e1ab879b0eb900060738167000106ce40a8556835301dc09e813280ab03a408283c700aa072a0d3c28f04ad068608281ca833703a40c9c055078d062e20d80a083070a1c017411383ca0f6a048c5510a8e139c2ac811280b7016c0f4406980b6024200fc05b003d0036034800c818b0314006418183ea0032045c08b0019006600c800c81130224006417583c200320b9c1f3001905960f6800c803b0074006405580aa00320acc45f05d9054622f821e8297117c1f8400188da000209ac471000104ce2378000826311cc000412b8902000208ac2150001043e10e800082070fac00040fb841e000207cc213000103d61f2800081e70f7c00040e787c20002064c47f000102fe2348000815711dc000409d88f60002041c43d000101fe21d800080ef10fc0004073883e0b1a035c0f9021d019611a80fa80c70d5c52840538852118a024c1af0d0501060d6809c806b06bc07a4027830a0b2200dc2c10035008e001803c80431c74006400785ca0002001c1390442000c003803509de009c15f80630582195439485d0800f0afc54c800d0042187c01183f30082001c0018049029605640a482210046018c33d83f30c8215f454c8197095610a40358775067e137c25186db0aba159c3a987ff058a0e3416084610c9e0f2c0994007800601240a581590292088401180630cf619042be819700ca08a403b805309c2139c2a3800680cb01240a482210046018c33d8003032e13d435086d3000f10941608007067e193c00082ad14a90126110802300c619ec320857d0006012411384f30ab2001c00080bf0ea50126110802300c619ec010861f0c8215f40018a99001a065c03980650eea137c25184e10db615742a3804880e7088401180630cf619040018a99032e13c427984f50db615643698049884a0b04003833f0092193c00085d7055a159c3a987ff085201fa032c3f30afa08bc04184ab00830004452843f01ce24a2011c0030cf2056c01086410afa2a6400681970082)))) (q (q (ReplayFast.packedGroup 6 0x443e080cf004a010c023818700f6072421086ba808f1f040b782cd030e00240304043819e00943e0816f08b206040b981368023011401880e10086000c023860f1412280c049805d009e00bc1de80110035011e0228043001600c4028807b00aa042c1d08025008e056c36f894680ab026c02a801b0a4a10841b6816a80ab042c01240518126011404d8042809703142f3404783920092021c0310016168c02180470b1a06bc049805d1405011e00580310b46010c2778657098200941aa80e707ba05542ca81b5051e0aba021c04b0b1a06bc0b5804f01a2141c0758047005e0e0c00887cd008609ac17c80bf0d75012e2b685930096062402b802506aa055403485948097164c34981b705f604842ca802500960dcc156817b02aa008407a8408808b00c4005804500a2021c0b7815500aa18e2043c0df00a101560128055035e181402ec05b027a141a02ac1890bf901460228031001601440b781550c7200941a7865700a901462c880450062002c02e87c1019e025402880250c2617f416088e302da18aa02ec00b008a18e41d0803101d6060c08781350262109c07a8103047e0092022c0450c7205bc09d8590808b021c01880450016164402e80a50fae077a052c3970a8e156434f82910bcd021e0498045801617f4022818900bb042c31b4057832e021c212404f81aa013a022c00b008a18dc02b815500b901162fe8197072e2a1c2a385590d3e00743094031808a172c2c480030b8e00c405680450b12002c0638155024e1494052801a810f03bc2a384bf0ab202cc3bc869706ea138a03ac2b10ba50116005835700ea022c02280a9018e05bc0aa868502c201ec0f0871080eb0114054800b01fa04b403a81550b4207a403d8a0d0b0219141ab87110cb605340af81f9029e188c03b81e480eb02a4022800b06ae01d4506878300f6151c0434075808a002c05480fd025a01d408b80690035045e03d800b06ae19142c081170c4604fc0a6815f03d2053e217842501de196c34e854703fa0e442ac8779095104fe03d800b06ae07a4388407580160d5c2c9856d01da045c21280ef0b1e15442a386a10ab228a403a88610ef217c2096c00b025a03b40908077027a1a9c0f2412d82c20d5c03d814e824303b42c7842f021101a6156806905e5045e03b813d03c9044e1e581a881fb03f404d808a81fb03f4175810b82aa037a07ec12d04fd03ce30a8577095103be16d839f03a5011602286390f8205bc22a80eb008e086c0d3404580160d5c2c880c702aa18dc1cb80eb058218ac02286ea818f037c05440698ed20ab40348007018e03cc52640df81d60bdc1438068818f044c139828081631fe42fe40a98152172c2c480030126171a056c5dd0f8205bc22c40a98126002c3fc827e8117061c2d1408781da109202bc1550ed20ab404582f3005e001c07a811307b6078c3174055812617f2028c17308b1013637e85590349012e0aa8768808b0a0c3eb401d80ee0152005c04b00150036064836902a2255c058400b809a19ec00e8429008a05e40d8800b0f12082c028813f030a02a2005c04502f2013433d801d02c6002c304800d00b2015c25180df004d01460d8820b0bda01444a6851c80af002c3048045018e05e2022c01d009a19ec0058609001a19042be85d702f2006433c8489008a25f4270854701de1d72022c16300161824026867b001a00742eb86410afa006433c82ad02f21224214819705e603bc16f875d100e01142a282d504f223da00ec01d02a618cc01ac1b1015a03e40d887f70a390076006800b0c12013433d86410afa175c0bc80f9003203ac01a40199442015c2a3400d809605e4046859d001a12243b4801a801b00640bc859d009a19ec00e8429001a04fc07b801a8033012c006800b0c12175c026867b02f202340e68679091200642ce401d8096002c304801d022e04ac04680f903621b2a00ec00d009a19ec00586090bae05e4095808d0b3a073433c80198ed203f2006c04b0019005e03b8364801b002c3048087001a18cc015808d0912005c00c861f00a200742eb405182ee0e1a00ec00b0c12063441283928033005c319802b020a0d94085844305022934196801d034e048200bc04d0cf60034319812b08520234015800b0c1207e400b861f031a1fb40288018802f00ac106819303860062006c00b0c12021c319802b011a005c319800d0c3e002c304818d00561b242eb839301de2092028c051037615940ca400d8c660234015800d0326083400b419383260062006c08d01d2110c2208281003a00340e1801682f318cc0a9c00b010e1822026c00b0c12013408bc633010f000c2ce404d809a012c243404d809601340058609019e021c0ea80c78c3e06342ce8393022e006a043c6ab009b167415f800b0bae1824043804d019e19e4063845112fa13842a3881102a5031e063859c82db097402340878bca013415881ef11220a02026c04d086a012c043404d809a0a041288163803616720a9c0eb0389013621b8454801716740058633009a19ec0f3804b090e031e160855b0c9d02760f3809d013101362ce800b0c6606b40058633009a0afc2448163046a054c26980c682a7002c319804d057e04ac0b1848902a6030a0b1c00b0c66013415f84890256068c05c85d7017a20940a9c7df100d031e36688250bad) (q (ReplayFast.packedGroup 6 0x173400280270b8e030c00b848902fe1da428e808f017a040408d811d03c6007a013c01709120ab40058057067e0d0c2a44021800a069c50e80bd06560492008c06d001f049c0188027004600440008305019e0084001800e8043002c2e8834306020ab4000841f000a05ec31485790bfa015c212854501221ab436d861301d200840fc8323006a096419480cb016e062a010c001083e10a4002805308ca0f2c16f803700420354014403585720b8c5264031804e00c2014c217005100c60ec800080530adc0a34027824e122400080230852107c014802701e216e41c683cb05be23d2014c0050052007400d858c8053008c00d800b0b2a0d542b6859300020014005875d00ae02443494023824e033c000803b037a177406785a3019e00140d882c10caa0ab41b98119142500760618536802302e452c4009868603da002c009000a0fcc008400980520014000841f00161a9c00e8023006200d42e780090bb900d60188023006a051432a4035804600c400e865c8063008c000803b000a0fcc31c862b0b9606bc30283e90172034412880cd03ee0ffc1c2894880530aec160808a804709fc00584ef000900260f383d2800b002400280118062004200bc489011a1da2004c017003600242e8800500021d6c00540178002001400583a1002e1624053835714fe1c4a00bc01700521654000800b000a0d54371400580120014000803b037a008c34281e7090e01aa011c023003600140048001007606f424487690a3a06b410880db035500a600480cf01e2009c1df837f1499008e004808a80230004371800a80131e140028023003a0afc008800b0002243c2ab86db083e10a415d80090b120d5c46482ff0b2a0da4328400980121622008c0110e9e002c000890f0aba147c1d080388047024c002401d857e0a7200bc3050001001613f8023001602bc00280010076022c0de88db09ca1a9416080170d0a00c43298487019a0e3418f40178116002c46d82c109ca1a9405780cf0caa1c2403e400584fe0004005800508520074093800b000210a415d801d057e19bc00b800c800b000400580af083e00a400683af02ca0d0c21285510a8e139c37e86a3000900a600580af0002107c0188a9c8047002c4098000803b0d5c32140178b12142c2ca40118002003615f8304800301440008029001a002c0118011002e007406180ed06ae18742c7807701f60d9200ec001044200343cf802901861b642c4401781260036028800d00160d5c01180e1005216342c9856d1016065c02b84250aa2139c351801d0b1d00360118017001600342c685930ada015a00bc023005200040058049006a0324093858d002e163c2178040809300040d88588802f03ec0158016808b1ad4349400d80520004005834306aa00c40068594806b00ac02281770b11008e011804e801b039c0bf800c805300a40058011006a01340088049075d00d601a8785002100d600880350002012c2a1404f80a2168a014c0110532000401a802901f21b32024c049005101361ab80a71326112429c82ef0e4100a613f804d001600440148357009d00a6026800b006a0004008802909de049a014c029009f195c1d7402981ce032419f8355009e106c0e0802912ae06142e7404f81ce03240cc404d801600d4000801102ca13bc3c2404b81ce1d8c00640358022002c0258035014e18c41d74035806a000400882bf0b120aec0a28594808b090c022824a809700d4024c09d000101160448114806b0044005802304fe13041d7402380ce0042004c3a105b214844614001808a00042a180108003004400580230002002401a804907e60e6415f803d05ea168c150855f095e280c0a0811300b50126008800b0002002401a802500960dcc024808106860134037404b804a1f04055805f05e20e3422a404981ce1b42011c001001200d4008800b00920094011806100f1012604081c9057e03b2011c02304fd00060248035000205cc501400180160124004803501c2000409b812680031f040558455071a0ee41d4828104fe1e1c0004049801200d407080110016012c012804500d2168c00180850c1e0b0432a8a09009e01241a1806f884205d432d406981260182026c3430dde01342a3404984da0122030c3a100c21e1c13f406181ce08ec15f858d0b2a0d5432b404b80160024277803e80130114025803507561f04004827e80bb0eac2fe404b80220afc2d180350022002c02e804b06aa1654012834300bf039c11d404b804a0aec2c9856d0b2a0dcc025805702d61632025c04b0ada164c0cb84250aa2151c1a884e70ab224dc094404b8096163202ec00b01da149202ac1ef00e900d600882bf007a00d4028c2bf0021011653e8010806b16242d185910022002c02285930ada0d5c07684250aa2151c35084c30ab200d4049404580161fe42c6403585b2020443d8779096208bc47582d7029a12a4037805e8063002c1a782048023004401a80308083065c0844031806203ac008812b038a01fc041812b025e006a018c08b00620044005858900821684021c0f9025606e4021851c808303e41ab83a1025607340ab858d0082163c21786dd0796071a018c08b002204ac00580f9006216340c48045002204ac0dc4047811a00ac1234045825614742d0804381ea071a018c0c3013100460058031008a) (ReplayFast.packedGroup 5 0xafc2c94017802e007e15f8002802f00f4000801f001600142b685a3002e0d0c1e1858d0d260634039401f807a001401580030002005c2c48177036203940ac80b701b1005e002800b06ae024c34987b90b1900463f6802f01b624ba007c3cb07b5000e0058003001e1fe401f400f8006003c0118001060a107c00589e70aa21a842a385590dfa018c01380050052074434b8011109e1e8430a857706410046007801700220084001800f00460004182841f0016279c2a886a10a8e156437e8063004e001405e854500520c043bc835701de1a5c31483fd09fa004431b8807071a074400b82610d5a067412d83290656094404b80cb023e06ac0df801e8053000c007802300020c1420f800b13ce154435085470ab21bf4031802706ae0014014884f00f61e84403869701de1de445388af0e22080c1c68149053e03ca014c0050006003c0118001060a107c00589e70aa21a842a385590dfa018c013801701fe067c13085450d5a00441ab86290c6e0ab4403869701de1de41c683fd09fa0084180825b064a0cac12883cb069204743178405013e265c4d940218ba218da00bc003001e008c0008305083e002c4f385510d42151c2ac86fd00c6009c1ab8005002e074434b80ef0ef2008445388af109e1e8410180f280430004007885d0609005e001800f00460004182841f0016279c2a886a10a8e156437e8063004e005c010884f01ad0086008800f004218da013c001001602c42ff85750cc1004600580110047000c0058357001e000401d81bd004617f440885510a8e139c37e800b0fa2000a011c00f000200ec31c8005016a06f40018305102215142a686ad095e009c25a802308b5009e007800100762172011c6bb071a008a007c005031e003c13f4017800a02f408280168047002c1ab8001079e14ac0718924802f00140d38a1d0245003e005800302ce0002001c0010016000c0078017004e172a00bc00f000a00cc0078005002e177400181890015005e2f284871122015422e400f8006002c0088001001e001401d863900ba008c0078001007618e425a800300160d3c0028191151215442a384e70dfa005c02c818108b60e340b88318802f12d41d681d703420a4c0cd400f801e005a011c0030002002c0118027931a00ea011c00f002e2a3200ec01b0115005e0028023003a005a011c00300160d3c00080050146179435540178c1e1794243889110fa1172008c98d0001003e00180010852107c084800a80070044011800f0016049c2c480170b96000c2e3809300f61dfc000841f085200143ae87110cb6151c0a481ff0ab207ac2e44017824e0044011800f0ae2))) (q (ReplayFast.packedGroup 4 0x118c159800e801b006c2c94007800610a41e784210a8a151c36d855900a6215c3bc88f91312001a000c001002e002c006801d00060d1c391400d8526005c005800d00d90026015808d00160024010803702fa0a6a006c02b001605dc004c00304be0084013828105c60ae2000c127001601b400b80130912002c00085150006052c0118064800f01c424d4003802e000c1878007083a01fc0144003800600142c940038006001401e40038012065c00b80050b460c14214800d0b12000c0e685a1001616541b0869d071a00b2001c305001a16242b6800b00060d7c2d0875d003215442738044805b00c40698518802f002c2a14013802e0092004c0130012005600581d8802709fc0d68033061e005406e80a107160044276802d02190006009800080670cc4000403186c60002017c741000100a64df8000804f041c0004023874e0002010c2550001007e1db8000802f0dbc000401581820002006c0150001002e129800080130004183816903821072003c083000e165a002c1390001000e000848906c60edc0bf80d308050006010800500060004006800300ce000c000801700160afc15d85a30ada16540b3805700121622002c023000a007c0c7858c8047000400f8304802f000c00b815d0001005e00b8a7d0005005e00b80218006) (q (ReplayFast.packedGroup 3 0x6ac004800301d604cc098807f02860fb2004c0170085001e0018001035a00cc214800b04be002400581110006001c00080170016097c15c82e300421d8c14080230dca0e2420382b30021001e0018429000206b4019800b04be001c004c1b31279001e00180070696000400b8489001600941bc8807071a00ba003c00b0175000600080170016072c0014001802e002c00e800300160004006834d0eba151c2ac85450db610a400b800f10ae001c49e82df07e60022007c00300020d343ae855109ce09fc4be800300020d343ae85450db610a421080170016006c2d0848902fe003c1498046801f007c24481f90fda) (ReplayFast.packedGroup 1 0x3002e000400581ca800300540008017000a022a000c017000206b400380f90256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456067 : (runProg 6 (evenMask 217) (s2456067,get4 s2456067 0) p2456067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h75 h91 h106 h107 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u98 := (R (R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2456067 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1562,Z2906,Z4022⟩,⟨Z774,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3300,Z4160⟩,⟨(R u81 Z1050 81),(R u57 Z2490 57),Z3651,(R u81 Z1050 81)⟩,⟨Z1224,(R u101 Z2732 101),Z3931,Z1224⟩⟩,⟨⟨(R u7 Z304 7),Z1606,(R u60 (R u57 Z3001 57) 60),Z4060⟩,⟨(R (R u81 Z859 81) u89 89),(R u101 (R u71 Z2000 71) 101),Z3328,(R (R u81 Z859 81) u89 89)⟩,⟨Z1126,(R Z2589 u122 122),Z3780,Z1126⟩,⟨(R u74 Z1331 74),Z2771,(R Z3956 u76 76),(R u74 Z1331 74)⟩⟩,⟨⟨(R u71 Z366 71),Z1653,(R u121 Z3149 121),Z4091⟩,⟨(R u81 Z899 81),(R u60 (R u44 Z2243 44) 60),Z3452,(R u81 Z899 81)⟩,⟨(R u71 Z1172 71),Z2648,Z3835,(R u71 Z1172 71)⟩,⟨Z1477,Z2797,Z3978,Z1477⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z1818,(R Z3232 u64 64),Z4124⟩,⟨Z970,(R Z2404 u43 43),Z3564,Z970⟩,⟨Z1200,(R u60 Z2667 60),Z3879,Z1200⟩,⟨Z1536,Z2837,Z3999,Z1536⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1574 u27 27),Z2910,Z4028⟩,⟨Z798,(R u37 Z1913 37),Z3310,Z4167⟩,⟨Z1058,(R u121 Z2519 121),Z3668,Z1058⟩,⟨Z1228,(R u101 Z2740 101),(R Z3940 u76 76),Z1228⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3106 57),Z4065⟩,⟨Z878,Z2051,Z3352,Z878⟩,⟨(R u7 Z1137 7),Z2618,Z3816,(R u7 Z1137 7)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2781,Z3961,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨(R u71 Z370 71),Z1657,(R (R Z3179 u58 58) u64 64),Z4101⟩,⟨Z908,(R u37 Z2285 37),Z3501,Z908⟩,⟨Z1182,Z2654,Z3860,Z1182⟩,⟨(R Z1496 u89 89),Z2804,Z3983,(R Z1496 u89 89)⟩⟩,⟨⟨(R Z702 u110 110),Z1850,Z3241,Z4130⟩,⟨(R Z996 u28 28),(R u107 Z2420 107),Z3589,(R Z996 u28 28)⟩,⟨Z1205,Z2679,Z3883,Z1205⟩,⟨Z1540,Z2847,Z4005,Z1540⟩⟩⟩,⟨⟨⟨Z186,(R u91 Z1584 91),(R u57 Z2922 57),Z4033⟩,⟨(R (R Z805 u76 76) u79 79),(R u101 (R u98 Z1938 98) 101),(R Z3316 u124 124),(R (R Z805 u76 76) u79 79)⟩,⟨Z1089,(R u121 (R u81 Z2532 81) 121),Z3746,Z1089⟩,⟨Z1288,Z2758,(R Z3945 u76 76),Z1288⟩⟩,⟨⟨Z334,Z1634,(R u57 Z3118 57),Z4072⟩,⟨Z883,Z2056,Z3386,Z883⟩,⟨(R u7 Z1148 7),Z2632,Z3824,(R u7 Z1148 7)⟩,⟨(R u91 Z1425 91),Z2788,Z3966,(R u91 Z1425 91)⟩⟩,⟨⟨Z599,(R u106 (R u98 Z1749 98) 106),Z3193,Z4109⟩,⟨(R u91 (R u81 Z945 81) 91),(R (R Z2325 u105 105) u110 110),Z3515,(R u91 (R u81 Z945 81) 91)⟩,⟨Z1191,Z2659,Z3864,Z1191⟩,⟨Z1528,Z2815,Z3988,Z1528⟩⟩,⟨⟨(R u7 Z725 7),(R u37 Z1875 37),(R Z3260 u123 123),Z4149⟩,⟨Z1018,Z2450,Z3614,Z1018⟩,⟨Z1213,Z2689,Z3899,Z1213⟩,⟨Z1544,Z2858,Z4011,Z1544⟩⟩⟩,⟨⟨⟨Z287,(R u91 Z1592 91),(R (R u57 Z2929 57) u58 58),Z4054⟩,⟨(R u81 (R u65 Z847 65) 81),(R u37 (R u7 Z1974 7) 37),Z3322,(R u81 (R u65 Z847 65) 81)⟩,⟨Z1120,(R (R Z2562 u34 34) u58 58),Z3763,Z1120⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z2766,(R Z3950 u76 76),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z1644,(R u121 Z3138 121),Z4077⟩,⟨(R u81 Z892 81),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3434,(R u81 Z892 81)⟩,⟨(R u71 Z1165 71),(R Z2644 u123 123),Z3828,(R u71 Z1165 71)⟩,⟨(R Z1469 u30 30),Z2793,Z3973,(R Z1469 u30 30)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1765,(R (R Z3207 u110 110) u122 122),Z4118⟩,⟨(R u91 Z952 91),Z2345,Z3545,(R u91 Z952 91)⟩,⟨Z1196,Z2663,Z3874,Z1196⟩,⟨Z1532,Z2830,Z3994,Z1532⟩⟩,⟨⟨Z768,(R u37 (R Z1888 u5 5) 37),Z3293,Z4154⟩,⟨Z1022,(R Z2485 u110 110),Z3619,Z1022⟩,⟨Z1220,(R Z2698 u124 124),Z3909,Z1220⟩,⟨Z1553,(R Z2881 u64 64),Z4016,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1563,Z2907,Z4023⟩,⟨Z775,(R u37 Z1907 37),Z3304,Z4161⟩,⟨Z1051,(R u57 Z2493 57),Z3663,Z1051⟩,⟨Z1225,(R u101 Z2734 101),Z3935,Z1225⟩⟩,⟨⟨(R u7 Z305 7),Z1614,(R u57 Z3010 57),Z4061⟩,⟨Z864,Z2028,Z3333,Z864⟩,⟨Z1127,Z2594,Z3783,Z1127⟩,⟨(R (R Z1336 u89 89) u122 122),Z2773,(R Z3958 u76 76),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z1654,(R u121 Z3150 121),Z4093⟩,⟨Z901,Z2276,Z3458,Z901⟩,⟨(R u71 Z1174 71),(R u60 Z2649 60),Z3854,(R u71 Z1174 71)⟩,⟨Z1489,Z2799,Z3979,Z1489⟩⟩,⟨⟨Z681,(R u98 Z1845 98),(R Z3233 u64 64),Z4125⟩,⟨Z971,(R u107 Z2409 107),Z3566,Z971⟩,⟨Z1201,Z2674,Z3880,Z1201⟩,⟨Z1537,Z2839,Z4001,Z1537⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1580 91),Z2911,Z4029⟩,⟨Z799,(R u101 (R u98 Z1932 98) 101),(R Z3311 u124 124),Z799⟩,⟨(R u81 Z1067 81),(R u121 (R u81 Z2523 81) 121),Z3670,(R u81 Z1067 81)⟩,⟨Z1232,(R u101 Z2746 101),(R Z3941 u76 76),Z1232⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1630 u30 30) u64 64),(R u57 Z3110 57),Z4067⟩,⟨Z879,Z2053,Z3382,Z879⟩,⟨(R u7 Z1139 7),Z2619,Z3820,(R u7 Z1139 7)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2783,Z3962,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z1658,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4103⟩,⟨Z917,(R u101 Z2316 101),Z3506,Z917⟩,⟨Z1184,(R u60 Z2655 60),Z3861,Z1184⟩,⟨(R Z1498 u89 89),Z2806,Z3984,(R Z1498 u89 89)⟩⟩,⟨⟨(R u7 Z713 7),Z1854,Z3252,Z4131⟩,⟨Z1000,(R Z2432 u79 79),Z3593,Z1000⟩,⟨Z1209,Z2680,Z3886,Z1209⟩,⟨Z1541,Z2850,Z4006,Z1541⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u91 Z1586 91),(R u57 Z2923 57),Z4050⟩,⟨(R (R Z806 u76 76) u79 79),(R u37 (R u7 Z1962 7) 37),Z3317,(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1098 u30 30),Z2541,Z3752,(R Z1098 u30 30)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2760,(R Z3946 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z1635,(R u121 Z3132 121),Z4073⟩,⟨Z884,Z2057,Z3388,Z884⟩,⟨(R u7 Z1149 7),Z2633,Z3825,(R u7 Z1149 7)⟩,⟨Z1431,Z2790,Z3968,Z1431⟩⟩,⟨⟨(R Z625 u5 5),(R u106 (R u98 Z1752 98) 106),Z3199,Z4110⟩,⟨(R u81 Z947 81),Z2332,Z3524,(R u81 Z947 81)⟩,⟨Z1193,Z2660,Z3866,Z1193⟩,⟨Z1529,Z2817,Z3989,Z1529⟩⟩,⟨⟨Z758,(R u37 Z1879 37),(R Z3262 u123 123),Z4151⟩,⟨Z1019,(R (R Z2482 u108 108) u110 110),Z3615,Z1019⟩,⟨Z1215,Z2692,Z3901,Z1215⟩,⟨Z1545,Z2859,Z4012,Z1545⟩⟩⟩,⟨⟨⟨Z289,Z1594,(R u121 Z2939 121),Z4055⟩,⟨(R u81 (R u65 Z849 65) 81),(R u101 (R u71 Z1988 71) 101),Z3324,(R u81 (R u65 Z849 65) 81)⟩,⟨Z1123,(R Z2563 u58 58),Z3775,Z1123⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2767,(R Z3953 u76 76),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z1645,(R u121 Z3142 121),Z4078⟩,⟨(R u81 Z894 81),(R u60 (R u44 Z2240 44) 60),Z3437,(R u81 Z894 81)⟩,⟨(R u71 Z1167 71),(R Z2645 u123 123),Z3829,(R u71 Z1167 71)⟩,⟨(R Z1470 u30 30),Z2794,Z3974,(R Z1470 u30 30)⟩⟩,⟨⟨Z652,(R Z1787 u43 43),(R (R Z3209 u110 110) u122 122),Z4120⟩,⟨(R u91 (R u81 Z954 81) 91),Z2349,Z3546,(R u91 (R u81 Z954 81) 91)⟩,⟨Z1197,(R u60 Z2664 60),Z3875,Z1197⟩,⟨Z1533,Z2832,Z3995,Z1533⟩⟩,⟨⟨Z770,(R u101 Z1891 101),Z3294,Z4156⟩,⟨Z1023,(R Z2486 u108 108),Z3620,Z1023⟩,⟨Z1221,(R Z2699 u124 124),Z3925,Z1221⟩,⟨Z1555,(R Z2884 u64 64),Z4018,Z1555⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1568,Z2908,Z4024⟩,⟨Z777,(R u37 Z1908 37),Z3305,Z4163⟩,⟨(R u81 Z1054 81),(R u57 Z2499 57),Z3665,(R u81 Z1054 81)⟩,⟨Z1226,(R u101 Z2736 101),Z3937,Z1226⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1627 u28 28) u30 30),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4063⟩,⟨Z875,Z2033,Z3335,Z875⟩,⟨Z1128,Z2615,Z3784,Z1128⟩,⟨(R u91 Z1372 91),Z2776,(R Z3959 u76 76),(R u91 Z1372 91)⟩⟩,⟨⟨(R u71 Z368 71),Z1655,Z3155,Z4095⟩,⟨Z903,(R u37 Z2278 37),Z3488,Z903⟩,⟨(R u71 Z1175 71),Z2651,Z3858,(R u71 Z1175 71)⟩,⟨(R Z1494 u89 89),Z2802,Z3980,(R Z1494 u89 89)⟩⟩,⟨⟨(R u74 Z689 74),(R u98 Z1847 98),(R Z3234 u64 64),Z4128⟩,⟨(R Z992 u28 28),Z2411,Z3568,(R Z992 u28 28)⟩,⟨Z1202,Z2676,Z3881,Z1202⟩,⟨Z1538,Z2841,Z4002,Z1538⟩⟩⟩,⟨⟨⟨Z161,Z1581,(R u57 Z2919 57),Z4030⟩,⟨Z800,(R u101 Z1934 101),(R Z3313 u124 124),Z800⟩,⟨(R Z1073 u69 69),(R u121 Z2525 121),Z3689,(R Z1073 u69 69)⟩,⟨(R u57 Z1242 57),Z2753,(R Z3942 u76 76),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1631 u28 28) u64 64),(R u57 Z3111 57),Z4068⟩,⟨Z881,Z2054,Z3384,Z881⟩,⟨(R u7 Z1145 7),Z2623,Z3821,(R u7 Z1145 7)⟩,⟨(R u91 Z1421 91),Z2784,Z3964,(R u91 Z1421 91)⟩⟩,⟨⟨(R (R u74 (R (R Z487 u66 66) u73 73) 74) u76 76),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4107⟩,⟨(R (R Z938 u17 17) u27 27),(R u101 Z2317 101),Z3509,(R (R Z938 u17 17) u27 27)⟩,⟨Z1187,(R u60 Z2656 60),Z3862,Z1187⟩,⟨(R Z1499 u89 89),Z2807,Z3985,(R Z1499 u89 89)⟩⟩,⟨⟨(R u7 Z714 7),(R Z1869 u108 108),(R Z3258 u123 123),Z4147⟩,⟨Z1002,Z2435,Z3610,Z1002⟩,⟨Z1210,Z2683,(R Z3895 u76 76),Z1210⟩,⟨Z1542,Z2855,Z4007,Z1542⟩⟩⟩,⟨⟨⟨Z261,Z1588,(R u57 Z2925 57),Z4051⟩,⟨(R u81 (R u65 Z840 65) 81),(R u37 (R u7 Z1971 7) 37),Z3319,(R u81 (R u65 Z840 65) 81)⟩,⟨(R Z1102 u30 30),Z2548,Z3754,(R Z1102 u30 30)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2762,(R Z3948 u76 76),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z1636,(R u121 Z3136 121),Z4074⟩,⟨(R Z887 u17 17),Z2059,Z3390,(R Z887 u17 17)⟩,⟨(R u71 Z1161 71),(R Z2641 u123 123),Z3826,(R u71 Z1161 71)⟩,⟨(R (R Z1446 u76 76) u124 124),Z2791,Z3969,(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨Z635,(R u106 (R u98 Z1755 98) 106),(R (R Z3205 u110 110) u122 122),Z4112⟩,⟨(R u91 Z948 91),Z2339,Z3530,(R u91 Z948 91)⟩,⟨Z1194,(R u60 Z2661 60),Z3868,Z1194⟩,⟨Z1530,Z2824,Z3992,Z1530⟩⟩,⟨⟨Z761,(R u37 Z1880 37),(R Z3263 u123 123),Z4152⟩,⟨Z1020,(R (R Z2483 u108 108) u110 110),Z3616,Z1020⟩,⟨Z1217,(R Z2695 u124 124),Z3903,Z1217⟩,⟨Z1546,Z2863,Z4013,Z1546⟩⟩⟩,⟨⟨⟨Z293,(R u91 Z1597 91),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123),Z4058⟩,⟨(R u81 (R u65 Z853 65) 81),(R u101 (R u71 Z1997 71) 101),Z3325,(R u81 (R u65 Z853 65) 81)⟩,⟨Z1124,(R (R Z2565 u34 34) u58 58),Z3776,Z1124⟩,⟨(R u74 Z1326 74),Z2768,(R Z3954 u76 76),(R u74 Z1326 74)⟩⟩,⟨⟨(R u71 Z364 71),Z1646,(R u121 Z3143 121),Z4079⟩,⟨(R u81 Z895 81),(R u44 Z2241 44),Z3439,(R u81 Z895 81)⟩,⟨(R u71 Z1169 71),(R Z2646 u123 123),Z3830,(R u71 Z1169 71)⟩,⟨(R Z1472 u30 30),Z2795,Z3975,(R Z1472 u30 30)⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R u107 Z1799 107),(R (R Z3210 u110 110) u122 122),Z4121⟩,⟨(R u91 (R u81 Z958 81) 91),(R Z2351 u42 42),Z3547,(R u91 (R u81 Z958 81) 91)⟩,⟨Z1198,(R u60 Z2665 60),Z3876,Z1198⟩,⟨Z1534,Z2833,Z3997,Z1534⟩⟩,⟨⟨Z771,(R u101 Z1892 101),Z3298,Z4157⟩,⟨Z1032,(R (R Z2487 u108 108) u110 110),Z3644,Z1032⟩,⟨Z1222,(R u37 Z2703 37),Z3927,Z1222⟩,⟨Z1556,(R Z2885 u64 64),Z4019,Z1556⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1569,Z2909,Z4027⟩,⟨Z778,(R u37 Z1909 37),Z3306,Z4164⟩,⟨(R u81 Z1056 81),(R u121 Z2516 121),Z3666,(R u81 Z1056 81)⟩,⟨Z1227,(R u101 Z2738 101),(R Z3939 u76 76),Z1227⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3105,Z4064⟩,⟨Z877,Z2048,Z3339,Z877⟩,⟨(R u7 Z1135 7),Z2616,Z3810,(R u7 Z1135 7)⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2780,Z3960,(R u91 (R u75 Z1373 75) 91)⟩⟩,⟨⟨(R u71 Z369 71),Z1656,Z3158,Z4099⟩,⟨Z905,(R u37 Z2281 37),Z3500,Z905⟩,⟨Z1177,(R u60 Z2652 60),Z3859,Z1177⟩,⟨(R Z1495 u89 89),Z2803,Z3981,(R Z1495 u89 89)⟩⟩,⟨⟨(R u74 Z690 74),(R u98 Z1848 98),Z3239,Z4129⟩,⟨(R Z995 u28 28),(R u107 Z2414 107),Z3570,(R Z995 u28 28)⟩,⟨Z1203,Z2677,Z3882,Z1203⟩,⟨Z1539,Z2843,Z4003,Z1539⟩⟩⟩,⟨⟨⟨Z164,Z1583,(R u57 Z2920 57),Z4032⟩,⟨Z804,(R u101 (R u98 Z1937 98) 101),(R Z3315 u124 124),Z804⟩,⟨Z1076,(R u121 (R u81 Z2529 81) 121),Z3742,Z1076⟩,⟨(R u57 Z1245 57),Z2755,(R Z3944 u76 76),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3112 57),Z4069⟩,⟨Z882,Z2055,Z3385,Z882⟩,⟨(R u7 Z1146 7),Z2627,Z3823,(R u7 Z1146 7)⟩,⟨(R u91 Z1422 91),Z2786,Z3965,(R u91 Z1422 91)⟩⟩,⟨⟨(R (R (R Z567 u10 10) u11 11) u28 28),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4108⟩,⟨(R (R Z943 u17 17) u27 27),(R u101 Z2322 101),Z3512,(R (R Z943 u17 17) u27 27)⟩,⟨Z1189,(R u60 Z2658 60),Z3863,Z1189⟩,⟨Z1527,Z2811,Z3987,Z1527⟩⟩,⟨⟨(R u7 Z719 7),(R u37 Z1873 37),(R Z3259 u123 123),Z4148⟩,⟨Z1017,(R u44 Z2446 44),Z3613,Z1017⟩,⟨Z1212,Z2686,Z3897,Z1212⟩,⟨Z1543,Z2856,Z4010,Z1543⟩⟩⟩,⟨⟨⟨Z267,(R u91 Z1590 91),(R u57 Z2927 57),Z4053⟩,⟨(R u81 (R u65 Z843 65) 81),(R u37 (R u7 Z1973 7) 37),Z3321,(R u81 (R u65 Z843 65) 81)⟩,⟨Z1104,Z2554,Z3756,Z1104⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2764,(R Z3949 u76 76),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z1643,(R u121 Z3137 121),Z4075⟩,⟨(R u81 Z891 81),Z2060,Z3433,(R u81 Z891 81)⟩,⟨(R u71 Z1163 71),(R Z2642 u123 123),Z3827,(R u71 Z1163 71)⟩,⟨Z1447,Z2792,Z3970,Z1447⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z3206 u122 122),Z4113⟩,⟨Z950,Z2343,Z3534,Z950⟩,⟨Z1195,(R u60 Z2662 60),Z3873,Z1195⟩,⟨Z1531,Z2829,Z3993,Z1531⟩⟩,⟨⟨Z764,(R u37 Z1885 37),Z3292,Z4153⟩,⟨Z1021,(R (R Z2484 u108 108) u110 110),Z3617,Z1021⟩,⟨Z1219,(R Z2697 u124 124),Z3907,Z1219⟩,⟨Z1550,(R Z2880 u64 64),Z4015,Z1550⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z1603 u79 79),(R u60 (R u57 Z3000 57) 60),Z4059⟩,⟨(R u81 (R u65 Z856 65) 81),(R u101 (R u71 Z1999 71) 101),Z3327,(R u81 (R u65 Z856 65) 81)⟩,⟨Z1125,(R (R Z2567 u34 34) u58 58),Z3778,Z1125⟩,⟨(R u74 Z1328 74),Z2770,(R Z3955 u76 76),(R u74 Z1328 74)⟩⟩,⟨⟨(R u71 Z365 71),Z1649,(R u121 Z3144 121),Z4089⟩,⟨(R u81 Z897 81),(R u60 (R u44 Z2242 44) 60),Z3445,(R u81 Z897 81)⟩,⟨(R u71 Z1171 71),Z2647,Z3833,(R u71 Z1171 71)⟩,⟨Z1475,Z2796,Z3976,Z1475⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),(R (R Z1814 u67 67) u97 97),Z3211,Z4122⟩,⟨(R u91 Z961 91),Z2382,Z3563,(R u91 Z961 91)⟩,⟨Z1199,Z2666,Z3877,Z1199⟩,⟨Z1535,Z2834,Z3998,Z1535⟩⟩,⟨⟨Z772,(R u101 Z1901 101),Z3299,Z4158⟩,⟨(R (R Z1046 u5 5) u17 17),Z2488,Z3645,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1223,(R u101 Z2729 101),Z3929,Z1223⟩,⟨Z1557,Z2888,Z4020,Z1557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456067 ok2456067)
