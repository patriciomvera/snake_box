import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2401419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 16912449603) (lf 55528894275619) (lf 55528894275619)) (lf 125908377247941) (lf 1925227)) (node (node (lf 9961593105864873607174) (lf 3440993) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920724719606218129416) (lf 16174948497) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 12214919222) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 9224371956933029675162) (lf 2040054)) (node (node (lf 51129237020685) (lf 139649252048936) (lf 51129237020685) (lf 51129237020685)) (lf 9224227823600260169882) (lf 106390194929469984315408416) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 16913129596) (lf 125906229436579) (lf 125906229436579)) (lf 876635) (lf 62129722712109)) (node (node (lf 5436219409) (lf 3359083) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 8043744303020015894674) (lf 13577380161132323012656)) (node (node (lf 47832447049751) (lf 2031623) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 68725718491165) (lf 17114816731)) (node (node (lf 86441664369572614550798358) (lf 100067638165556) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 15772459235) (lf 3326223))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 7315497029) (lf 132507057873069)) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (lf 3154468903) (lf 990909030104334484) (lf 811091)) (node (node (lf 13745439023113) (lf 125354526933016) (lf 13745439023113) (lf 13745439023113)) (lf 12148170901) (lf 53332690034775) (lf 115457138711704186634747966)) (node (node (lf 53328528744465) (lf 13893025846) (lf 53328528744465) (lf 53328528744465)) (lf 17114325175) (lf 15906676933) (lf 3244315))) (node (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (lf 1695943) (lf 9298240007367613317292)) (node (node (lf 29139004465157) (lf 3408255) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 1108003719927611542) (lf 8523800679)) (node (node (lf 32437673631771) (lf 94569274638376) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161174) (lf 140202699579551) (lf 70927023841377)) (node (node (lf 1335331) (lf 16644522042) (lf 1335331) (lf 1335331)) (lf 1614019) (lf 16712081639) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 14362001487) (lf 29139809902597) (lf 29139809902597)) (lf 12027664488512300269574) (lf 109412288176133265261609002)) (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (lf 11879653513) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 6641530511650192507012) (lf 1695879) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879653521) (lf 53332555816989) (lf 8389615707)) (node (node (lf 10805813397) (lf 13087637548) (lf 10805813397) (lf 10805813397)) (lf 2072763) (lf 123709890896033) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 126458065109076) (lf 99517145063557) (lf 99517145063557)) (lf 1794253) (lf 68727060930661)) (node (node (lf 14026940553) (lf 3244399) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 46734814781461) (lf 16175177937)) (node (node (lf 118207768879251) (lf 17046683655) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 139103053766869) (lf 14020102025499227553884)) (node (node (lf 10671579287) (lf 13893009460) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 15772442787) (lf 3522835))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 14832771277) (lf 139104396091621)) (node (node (lf 15944596496403) (lf 3449251) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 52232775720983) (lf 2056439)) (node (node (lf 84628054252196339615170568) (lf 138548666662936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1499191) (lf 53332690001951) (lf 115457101795695841518534718)) (node (node (lf 10805829785) (lf 125356540198966) (lf 10805829785) (lf 10805829785)) (lf 140200551866551) (lf 1892455) (lf 3440925))) (node (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055115281) (lf 53332287348761) (lf 7986798647)) (node (node (lf 10404368998033204142098) (lf 11274838056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 9371950412022486253726) (lf 3162371)) (node (node (lf 87650737709102135901454371) (lf 14228676692) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1613893) (lf 16711999657) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 15302516836) (lf 55528894341157) (lf 55528894341157)) (lf 1712327) (lf 15906726059)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 5839151123) (lf 62129856946225)) (node (node (lf 17044108140563) (lf 14362402902) (lf 17044108140563) (lf 17044108140563)) (lf 3691421747) (lf 53332555767885) (lf 8523833403)) (node (node (lf 4228128799) (lf 117659287601196) (lf 4228128799) (lf 4228128799)) (lf 2072757) (lf 123709957996704) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 139652204838996) (lf 125905692565637) (lf 125905692565637)) (lf 1794243) (lf 68727060930605)) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (lf 59926403964965) (lf 12544182333624451366932) (lf 1085498367919390896)) (node (node (lf 100615985488019) (lf 94568200896536) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 139103322218701) (lf 1711438235534458972)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732696719070832476190) (lf 55531981545509) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 138553766936676) (lf 56628540203047) (lf 56628540203047)) (lf 14832738445) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 88520954912905) (lf 13087506460) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407855654) (lf 105785658228184424664121374) (lf 140203773386943)) (node (node (lf 10805813401) (lf 138550679928886) (lf 10805813401) (lf 10805813401)) (lf 1564849) (lf 13208364209366475784230) (lf 3522847))) (node (node (node (lf 42334217805837) (lf 3490139) (lf 42334217805837) (lf 42334217805837)) (lf 1384489) (lf 12396716465226540220432) (lf 110620845065368920025317422)) (node (node (lf 99516339626131) (lf 10201653272) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 6376104027) (lf 16712130775)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 53332690018385) (lf 3252619)) (node (node (lf 11476983971) (lf 15301640259) (lf 11476983971) (lf 11476983971)) (lf 11953868503918561476612) (lf 16175112361) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 16107823216) (lf 99517145063587) (lf 99517145063587)) (lf 1712265) (lf 9224444023324234498218)) (node (node (lf 2214731785) (lf 3424615) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 14295916691) (lf 62129722499121)) (node (node (lf 47830836387863) (lf 15435874311) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 68725987057693) (lf 16980599019)) (node (node (lf 6375596059) (lf 131952938975276) (lf 6375596059) (lf 6375596059)) (lf 12148121757) (lf 7181475939) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 16644751446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 59930162339885)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 8707655931444491223180) (lf 121510330671253) (lf 974899)) (node (node (lf 7895918115861830975622) (lf 10201096216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387139475112869908) (lf 139103053717661) (lf 2089087)) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (lf 12819325087) (lf 1603336999258325028) (lf 3490073))) (node (node (node (lf 84122371432581) (lf 3375445) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218610196643) (lf 138553901154406) (lf 96218610196643) (lf 96218610196643)) (lf 647239) (lf 9298240007368016167084)) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 122609976533143) (lf 1859763)) (node (node (lf 84122707067016) (lf 131951865233436) (lf 84122707067016) (lf 84122707067016)) (lf 93696104730988573316399126) (lf 140202833862871) (lf 1148555359906676926)) (node (node (lf 123705863905425) (lf 123157785346106) (lf 123705863905425) (lf 123705863905425)) (lf 565315) (lf 16040911047) (lf 3457315))) (node (node (node (lf 112711552868493) (lf 3277151) (lf 112711552868493) (lf 112711552868493)) (lf 10920724719606218145828) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 117108525703317) (lf 11543085063) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 14832853203) (lf 17114783927)) (node (node (lf 18143888236565) (lf 126455112319016) (lf 18143888236565) (lf 18143888236565)) (lf 11585104749883086422042) (lf 106389051217826615441096736) (lf 3326211)) (node (node (lf 29139809902627) (lf 16107044931) (lf 29139809902627) (lf 29139809902627)) (lf 13758931077) (lf 2040049) (lf 3457325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 17046683715) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182341) (lf 7449976939)) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (lf 97318121824393) (lf 132506252353681) (lf 140203773485231)) (node (node (lf 117108525670533) (lf 12483354682) (lf 117108525670533) (lf 117108525670533)) (lf 11879686289) (lf 1810525) (lf 2056315)) (node (node (lf 10478164982626875818004) (lf 98967589650476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1532085) (lf 123710025212113) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3244351) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 17046683727) (lf 99517413531813) (lf 99517413531813)) (lf 12175328519692063703106) (lf 68726792478821)) (node (node (lf 82209907429036952849055752) (lf 3441003) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 1744981) (lf 13577380161132188794928)) (node (node (lf 84023517438318590189256710) (lf 2031751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282405043) (lf 123709890978005) (lf 17114816699)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 34638576148511) (lf 15369789603) (lf 3490065))) (node (node (node (lf 1122439) (lf 3260747) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 131956428636256) (lf 30239321546787) (lf 30239321546787)) (lf 5167947789) (lf 139104127639781)) (node (node (lf 14161207443) (lf 3473779) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 120960574849172) (lf 811059)) (node (node (lf 48929945346057) (lf 126454038577176) (lf 48929945346057) (lf 48929945346057)) (lf 99517816152213) (lf 69825498701915) (lf 115457138711704186634616894)) (node (node (lf 10625756950164884652048) (lf 116560447045686) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17114325167) (lf 15906676901) (lf 3277083))) (node (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (node (lf 127005875314855) (lf 16913465468) (lf 127005875314855) (lf 127005875314855)) (lf 1827023) (lf 1957999)) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (lf 26941189365801) (lf 1108007568553853078) (lf 8523800663)) (node (node (lf 32437539397651) (lf 98967321215016) (lf 32437539397651) (lf 32437539397651)) (lf 1107986125593821334) (lf 8265145767599913156766) (lf 70927023743073)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 1630403) (lf 1974503) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 14362992726) (lf 55528894308389) (lf 55528894308389)) (lf 12027736546106338197510) (lf 16040960235)) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (lf 792726454291169416) (lf 6107603027) (lf 1974385)) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16174686377) (lf 68725718605909) (lf 8389615675)) (node (node (lf 14832345237) (lf 11543371820) (lf 14832345237) (lf 14832345237)) (lf 12550840493) (lf 123709958095056) (lf 3227913))) (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229469349) (lf 131955623329876) (lf 125906229469349) (lf 125906229469349)) (lf 1925325) (lf 62129722662989)) (node (node (lf 14027202705) (lf 3285391) (lf 14027202705) (lf 14027202705)) (lf 1417261) (lf 51132995510293) (lf 16175177905)) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 123709890928845) (lf 1711438235534573676)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 1876069) (lf 3178773))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 126459138850916) (lf 56628540153895) (lf 56628540153895)) (lf 14832738501) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122169894) (lf 48934106488855) (lf 2023651)) (node (node (lf 84628054252200188107194376) (lf 139648178307096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638441930791) (lf 69825498701855) (lf 140204578693311)) (node (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866543) (lf 61029808365639) (lf 3490077))) (node (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 53331750395921) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 3211649) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 53332287332377) (lf 7986667575)) (node (node (lf 10404369013426501156891) (lf 13087604776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813337) (lf 1843297) (lf 3187075)) (node (node (lf 11208532131) (lf 14362001475) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 1892521) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 15435874383) (lf 55528357404677) (lf 55528357404677)) (lf 1712325) (lf 16040943843)) (node (node (lf 1140957193) (lf 3539301) (lf 1140957193) (lf 1140957193)) (lf 58826892337187) (lf 102157552558725185994768402) (lf 70926084202545)) (node (node (lf 30238247673875) (lf 15033491552) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 68725987057749) (lf 8255266875)) (node (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (lf 1417373) (lf 123709823778976) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 125358687682646) (lf 125906229436549) (lf 125906229436549)) (lf 1925315) (lf 62129722466349)) (node (node (lf 5570207763) (lf 3408241) (lf 5570207763) (lf 5570207763)) (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 1007735)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 123709890863261) (lf 16980599005)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 11732696719070564040734) (lf 59930162274341) (lf 3326231))) (node (node (node (lf 9739988966106397196292) (lf 3227987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88858040197222780681601030) (lf 139653278580836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 103367511432038939215151126) (lf 2056403)) (node (node (lf 720660063086346376) (lf 13892812828) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730989123407855638) (lf 105785658223678075989245982) (lf 1148555360443678942)) (node (node (lf 10805813393) (lf 139650191573046) (lf 10805813393) (lf 10805813393)) (lf 1564833) (lf 13208400238163494748198) (lf 3178785))) (node (node (node (lf 9887797112474236461060) (lf 3539291) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 31338833174565) (lf 15101206733) (lf 110621361578709332567638062)) (node (node (lf 117108525670547) (lf 10470088732) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126824) (lf 6241869907) (lf 16712130743)) (node (node (lf 981886983952629915) (lf 117659019165736) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576050203) (lf 53332689952801) (lf 3260675)) (node (node (lf 8338730055520019054755) (lf 15302418532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11953940561512599404548) (lf 2040037) (lf 3309867)))) (node (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130211) (lf 2031695) (lf 125905424130211) (lf 125905424130211)) (lf 114362498449544) (lf 1941613)) (node (node (lf 3288473609) (lf 3457383) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 14698602707) (lf 13577380161132323242064)) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 68725718556749) (lf 16980599003)) (node (node (lf 4228112407) (lf 16644407340) (lf 4228112407) (lf 4228112407)) (lf 16980025501) (lf 6778806307) (lf 3244303))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436448837) (lf 68726792233005)) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 120960574963908) (lf 1007715)) (node (node (lf 7896026205551489900678) (lf 13087473688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363446580124630417428) (lf 9298167940976811278492) (lf 70927023726655)) (node (node (lf 18143888220177) (lf 139650057355316) (lf 18143888220177) (lf 18143888220177)) (lf 17114325179) (lf 13134568224772871192612) (lf 3522841))) (node (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707747) (lf 139653412798566) (lf 100616656707747) (lf 100616656707747)) (lf 778319) (lf 8855504637150434525356)) (node (node (lf 29138736029701) (lf 3539325) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 1108007568553951430) (lf 1728691)) (node (node (lf 87971199107208) (lf 16644276252) (lf 87971199107208) (lf 87971199107208)) (lf 105015642742935) (lf 123710025162911) (lf 1148553160883421374)) (node (node (lf 15100813465) (lf 125356808634426) (lf 15100813465) (lf 15100813465)) (lf 581699) (lf 9076870067985174806694) (lf 3522851))) (node (node (node (lf 774704907479523460) (lf 3318163) (lf 774704907479523460) (lf 774704907479523460)) (lf 10920688686960707141640) (lf 123709085556881) (lf 132507192090799)) (node (node (lf 99516071190661) (lf 11543830572) (lf 99516071190661) (lf 99516071190661)) (lf 11879702697) (lf 16846135515) (lf 16577781975)) (node (node (lf 51129505521691) (lf 131952670539816) (lf 51129505521691) (lf 51129505521691)) (lf 12819325083) (lf 106390194929471084095537184) (lf 3350935)) (node (node (lf 55528088969251) (lf 16107724912) (lf 55528088969251) (lf 55528088969251)) (lf 15369674949) (lf 1974441) (lf 3522861))))) (node (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 24741763391493) (lf 17047249022) (lf 24741763391493) (lf 24741763391493)) (lf 8412670172895966150788) (lf 7315742763)) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 11879653543) (lf 8855446076609906966672) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 1597575) (lf 117110136348821) (lf 117110136348821)) (lf 16174686381) (lf 53332555817045) (lf 8523849851)) (node (node (lf 10478164982626875817996) (lf 100067101294636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1532077) (lf 123710025212065) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3277119) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 17047347326) (lf 95119098552453) (lf 95119098552453)) (lf 1695949) (lf 59930565189677)) (node (node (lf 10805715081) (lf 3457387) (lf 10805715081) (lf 10805715081)) (lf 1053944579064430763) (lf 48933972369477) (lf 16175194349)) (node (node (lf 84023517546408279781031942) (lf 16912449543) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170915) (lf 139103322218715) (lf 9372081034554964132026)) (node (node (lf 12819112095) (lf 13087703092) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 15772475619) (lf 3358995))) (node (node (node (lf 1237127) (lf 3293515) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 16644833376) (lf 56627600613411) (lf 56627600613411)) (lf 6241755149) (lf 130307900350637)) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 1761367) (lf 679987)) (node (node (lf 84626873552489231146975240) (lf 131951596797976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12148056213) (lf 53332690034719) (lf 115457138711704186097745982)) (node (node (lf 10625756950164884619280) (lf 117659958689846) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 17114325151) (lf 15369543845) (lf 3326235))) (node (node (node (lf 11342585993) (lf 3359063) (lf 11342585993) (lf 11342585993)) (node (lf 100617059360931) (lf 17047683198) (lf 100617059360931) (lf 100617059360931)) (lf 1958095) (lf 62129856929895)) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688749) (lf 53332287348821) (lf 8523800631)) (node (node (lf 50031738724379) (lf 100066832859176) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974220062870) (lf 9371954918371161129118) (lf 70926889525345)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 1728707) (lf 16175128745) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 15034081376) (lf 55528088969221) (lf 55528088969221)) (lf 15503909063) (lf 15906726115)) (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 5704933395) (lf 70926084202605)) (node (node (lf 7822230220957683957892) (lf 14228185172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686353) (lf 51133398294557) (lf 8523833451)) (node (node (lf 1302559) (lf 13892943916) (lf 1302559) (lf 1302559)) (lf 1482925) (lf 123709958095008) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 16644735060) (lf 125905424130181) (lf 125905424130181)) (lf 1794255) (lf 62129722662957)) (node (node (lf 7674638256168252833928) (lf 3309935) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055131685) (lf 12544200349672429731908) (lf 132507057660081)) (node (node (lf 118208171548823) (lf 85772107743256) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 139103322218709) (lf 1711438235534573660)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 59930162520133) (lf 3211543))) (node (node (node (lf 22541129293829) (lf 3293521) (lf 22541129293829) (lf 22541129293829)) (node (lf 30239724199971) (lf 131956697071716) (lf 30239724199971) (lf 30239724199971)) (lf 15906480325) (lf 139104396091597)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 52232641470535) (lf 2023635)) (node (node (lf 88520954929301) (lf 92369446043676) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680279) (lf 69825364451415) (lf 140204310388959)) (node (node (lf 15100813471) (lf 131953610063926) (lf 15100813471) (lf 15100813471)) (lf 140200551833775) (lf 13208400242012121219142) (lf 3522845))) (node (node (node (lf 24740957921293) (lf 3342681) (lf 24740957921293) (lf 24740957921293)) (lf 8486285992611741450374) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 99516071190675) (lf 3244417) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 1549291054346977304) (lf 17114800375)) (node (node (lf 10404369013426501148690) (lf 11274936360) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772715033) (lf 53332690051153) (lf 3195139)) (node (node (lf 11476967587) (lf 14362894422) (lf 11476967587) (lf 11476967587)) (lf 55530505150469) (lf 16712081637) (lf 3162411)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 15436734566) (lf 55528894275589) (lf 55528894275589)) (lf 14027366537) (lf 16846282987)) (node (node (lf 3288473613) (lf 3359079) (lf 3288473613) (lf 3288473613)) (lf 58827831877675) (lf 14430150867) (lf 62129856716849)) (node (node (lf 47830433718291) (lf 15301640199) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 53332555767837) (lf 8255135803)) (node (node (lf 2080595991) (lf 125355869110316) (lf 2080595991) (lf 2080595991)) (lf 2072749) (lf 1859683) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 126458199326806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1925339) (lf 68726792429645)) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (lf 11068532857727317475340) (lf 12544200349672429617172) (lf 974947)) (node (node (lf 118209782210711) (lf 100065759117336) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 139103053717709) (lf 16980484317)) (node (node (lf 18144022470681) (lf 131953475846196) (lf 18144022470681) (lf 18144022470681)) (lf 12819325111) (lf 1603340847750594628) (lf 3375385))) (node (node (node (lf 9740061023700435124228) (lf 3277139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 131956831289446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1695823) (lf 130307497500845)) (node (node (lf 15944596496389) (lf 3441021) (lf 15944596496389) (lf 15944596496389)) (lf 12819226795) (lf 103367511405016791359471638) (lf 2056371)) (node (node (lf 720660063086346376) (lf 125354795368476) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104703966975552176150) (lf 123710025195735) (lf 1148555360443678910)) (node (node (lf 15100813469) (lf 13893058618) (lf 15100813469) (lf 15100813469)) (lf 1450145) (lf 13208400242012120989734) (lf 3277089))) (node (node (node (lf 9887797121270329483268) (lf 3211615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 22542605918217) (lf 16174948557) (lf 110621361574202983892762670)) (node (node (lf 117110136283283) (lf 11274616839) (lf 117110136283283) (lf 117110136283283)) (lf 11216124826914795126800) (lf 104576584825608357357961242) (lf 17114783975)) (node (node (lf 981886983818403986) (lf 123156577386536) (lf 981886983818403986) (lf 981886983818403986)) (lf 11585104751532957909034) (lf 70925010280529) (lf 3285391)) (node (node (lf 1351717) (lf 15435874371) (lf 1351717) (lf 1351717)) (lf 14295867589) (lf 16711983273) (lf 3326251)))) (node (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 2031823) (lf 99517413499043) (lf 99517413499043)) (lf 876621) (lf 62129722712165)) (node (node (lf 5435957257) (lf 3506535) (lf 5435957257) (lf 5435957257)) (lf 129204361715875) (lf 14430134419) (lf 13577380161132323242032)) (node (node (lf 30238650327059) (lf 16107044871) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 51132995575837) (lf 16980598971)) (node (node (lf 6375596055) (lf 138550008840236) (lf 6375596055) (lf 6375596055)) (lf 1135009372759752860) (lf 7181492323) (lf 3260687))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6241787981) (lf 132507057873125)) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 120960574963860) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 13892780056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387137825643986964) (lf 9298154428528259072156) (lf 69826438225983)) (node (node (lf 53328528777241) (lf 102266795671606) (lf 53328528777241) (lf 53328528777241)) (lf 12819292335) (lf 1603340847750348836) (lf 3162395))) (node (node (node (lf 10268778629) (lf 3424597) (lf 10268778629) (lf 10268778629)) (node (lf 127004935774371) (lf 16644964464) (lf 127004935774371) (lf 127004935774371)) (lf 909391) (lf 9298240007368015970476)) (node (node (lf 46730922074117) (lf 3359103) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 999917328870719638) (lf 1126035161941164210)) (node (node (lf 87971199090824) (lf 138548935098396) (lf 87971199090824) (lf 87971199090824)) (lf 855784546461073558) (lf 140202833862815) (lf 9408965512754617893054)) (node (node (lf 15100813457) (lf 126456320278586) (lf 15100813457) (lf 15100813457)) (lf 680003) (lf 16711999717) (lf 3211559))) (node (node (node (lf 918828892453707908) (lf 3375457) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920724715757726105608) (lf 16175079633) (lf 140203907735783)) (node (node (lf 117108257235077) (lf 12080701492) (lf 117108257235077) (lf 117108257235077)) (lf 16174686383) (lf 14967070931) (lf 16577781943)) (node (node (lf 15944730714125) (lf 16644374568) (lf 15944730714125) (lf 15944730714125)) (lf 12550824107) (lf 106390194929471084095471648) (lf 3449251)) (node (node (lf 29140078338083) (lf 2031683) (lf 29140078338083) (lf 29140078338083)) (lf 14295801989) (lf 2039977) (lf 3359023))))) (node (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 14228774996) (lf 55528357437477) (lf 55528357437477)) (lf 1630279) (lf 7449960491)) (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (lf 11879653541) (lf 1728595) (lf 9372026984762366017742)) (node (node (lf 117110136283269) (lf 1695751) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833297) (lf 68725987057755) (lf 8389615723)) (node (node (lf 10478164982626875768844) (lf 102266124582956) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1532061) (lf 123710025113761) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3326271) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 1679555) (lf 68726792478765)) (node (node (lf 11879456905) (lf 3211631) (lf 11879456905) (lf 11879456905)) (lf 1053944578930204834) (lf 51132995624981) (lf 132507192107217)) (node (node (lf 100615582834835) (lf 16912539772) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 123709890977949) (lf 2072701)) (node (node (lf 14966595743) (lf 12080242740) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 15504007331) (lf 3490067))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (lf 7315496973) (lf 139104127639725)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 52232775721031) (lf 13651140118577370775602)) (node (node (lf 84628054252200188107210772) (lf 16644243480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 99517749035156) (lf 69825498701911) (lf 115457138711701987074490430)) (node (node (lf 10805829789) (lf 123157516910646) (lf 10805829789) (lf 10805829789)) (lf 105015911309487) (lf 1062975421309026468) (lf 3391773))) (node (node (node (lf 11342651529) (lf 3408215) (lf 11342651529) (lf 11342651529)) (node (lf 127005338427555) (lf 139654889193596) (lf 127005338427555) (lf 127005338427555)) (lf 1712209) (lf 69826572574827)) (node (node (lf 46732801122309) (lf 3506559) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 48934106603545) (lf 7986798679)) (node (node (lf 50029859659795) (lf 102265856147496) (lf 50029859659795) (lf 50029859659795)) (lf 9076653868811560468630) (lf 9371954918370892693662) (lf 1729453183866896480)) (node (node (lf 2886000675) (lf 14227767363) (lf 2886000675) (lf 2886000675)) (lf 1859779) (lf 2040039) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 15301640271) (lf 29140078338053) (lf 29140078338053)) (lf 8486466157489704943750) (lf 16846266603)) (node (node (lf 927837191354318982) (lf 3457381) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747504683) (lf 6107619411) (lf 62129856946257)) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 68725718605853) (lf 8523833435)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (lf 1482909) (lf 1013431976714698912) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (lf 1925327) (lf 68727060930637)) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (lf 59926672416811) (lf 12544200349672429731860) (lf 16174948529)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 123709890928797) (lf 1711436586065690716)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (lf 11732412989545260630046) (lf 59930162520101) (lf 3227927))) (node (node (node (lf 22541666164741) (lf 3342673) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540137507) (lf 16644866148) (lf 56628540137507) (lf 56628540137507)) (lf 15906611405) (lf 132507057627309)) (node (node (lf 29139004465171) (lf 3375485) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 52232641372183) (lf 2023603)) (node (node (lf 88520954929289) (lf 100066027552796) (lf 88520954929289) (lf 88520954929289)) (lf 93694038668630720082395158) (lf 105784551419033653416149022) (lf 140204310257855)) (node (node (lf 88521223381137) (lf 16644489270) (lf 88521223381137) (lf 88521223381137)) (lf 140200551833759) (lf 13208400242012121219110) (lf 3440927))) (node (node (node (lf 24740957888517) (lf 3359067) (lf 24740957888517) (lf 24740957888517)) (lf 8486322024707362447494) (lf 12396644407632502292496) (lf 69826438324327)) (node (node (lf 117108257235091) (lf 10200743943) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 1549291054346960920) (lf 16712130791)) (node (node (lf 837756402579759250) (lf 13892911144) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 53332690051105) (lf 3227907)) (node (node (lf 12013838499) (lf 15033983072) (lf 12013838499) (lf 12013838499)) (lf 55531042021381) (lf 1974501) (lf 3195179)))) (node (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 16107044943) (lf 95119098552483) (lf 95119098552483)) (lf 1613961) (lf 16040943787)) (node (node (lf 5435957261) (lf 3408231) (lf 5435957261) (lf 5435957261)) (lf 32438747488291) (lf 14698586323) (lf 70926084186161)) (node (node (lf 30238650343447) (lf 15301927012) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 53332555702301) (lf 17114833147)) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (lf 2072733) (lf 6913040483) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 131955757547606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786243596) (lf 121510330785941) (lf 974931)) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387139475112869924) (lf 121510330736797) (lf 139105000063196)) (node (node (lf 53328528793629) (lf 16644472884) (lf 53328528793629) (lf 53328528793629)) (lf 12819325103) (lf 1603340847750594596) (lf 3408153))) (node (node (node (lf 9740061028098481635332) (lf 3342675) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120685952352403462) (lf 16644882534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 663631) (lf 139104127393965)) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 103367511432038389123694614) (lf 1859795)) (node (node (lf 87971199107220) (lf 126454307012636) (lf 87971199107220) (lf 87971199107220)) (lf 93696104730989123407757334) (lf 140202833862875) (lf 1148555360443547838)) (node (node (lf 10805780625) (lf 116560715481146) (lf 10805780625) (lf 10805780625)) (lf 12752126112) (lf 108203214782563297027211302) (lf 3359011))) (node (node (node (lf 112710479126669) (lf 3244383) (lf 112710479126669) (lf 112710479126669)) (lf 31339370061861) (lf 14027432081) (lf 132507192090855)) (node (node (lf 86321931657349) (lf 11275395112) (lf 86321931657349) (lf 86321931657349)) (lf 11879702701) (lf 14967087323) (lf 17114783959)) (node (node (lf 1286173) (lf 125355600674856) (lf 1286173) (lf 1286173)) (lf 11585104751532957909018) (lf 106390194929471084095537232) (lf 3293443)) (node (node (lf 24741763391523) (lf 15436636262) (lf 24741763391523) (lf 24741763391523)) (lf 15369609413) (lf 1876137) (lf 3440941)))) (node (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 16912449615) (lf 125905692565667) (lf 125905692565667)) (lf 876611) (lf 68727060930667)) (node (node (lf 5436088337) (lf 3539303) (lf 5436088337) (lf 5436088337)) (lf 129205167055019) (lf 14698569875) (lf 13577312605488510795824)) (node (node (lf 47832446984211) (lf 16107233392) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 68725718556701) (lf 17114816747)) (node (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 6913024035) (lf 3293455))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 125359358771296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6241755205) (lf 139104396091627)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 117112082825364) (lf 1007667)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (lf 1387139475112755220) (lf 1826911) (lf 115457138711704186634747998)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 12819292319) (lf 15906676963) (lf 3195163))) (node (node (node (lf 11342520453) (lf 3473749) (lf 11342520453) (lf 11342520453)) (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 1108007568553951382) (lf 2023543)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (lf 1107989974220161190) (lf 140202699612375) (lf 70927023841393)) (node (node (lf 8264866511433774596240) (lf 131953878499386) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 811075) (lf 1892581) (lf 3227943))) (node (node (node (lf 385041) (lf 3408225) (lf 385041) (lf 385041)) (lf 10920724719606218145800) (lf 15101206673) (lf 140203907735727)) (node (node (lf 117110136316053) (lf 12214255623) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 16846151899) (lf 16577650871)) (node (node (lf 51129237069837) (lf 138549740404776) (lf 51129237069837) (lf 51129237069837)) (lf 12550758555) (lf 106390194929471083827036192) (lf 3457285)) (node (node (lf 55528357404707) (lf 2031811) (lf 55528357404707) (lf 55528357404707)) (lf 15369543813) (lf 1117024664420122792) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p2401419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1c4a74c01979a1df419b4bff8422080c4bb4bfd86222a8a585c3091615185637c87590eae119436a861506be098c3444b13879a0f3c047475b825e056a3acc75b0d921d6253bc42b14ed21864308b130e612fee24484d497f318dc3188a4c97ef012c13e4bf58d721adc5f44b6790120ce2481c903011d20264048b670e592fce37f86dc97e3185c1514bef86260cf25f6c48f0a8213425f5c7050ec21d0a3b4c8cb0ed2000a418c8c710611e2e463878a82a30294016815100d12fa619c8be7956212ba5f2c70b17c714643964847908e108a5f0c339156e05125efc4eb01be2f7a55ac20b0501201e27580df0a26052c55a8806974f165c5c08ba70b6d2f7e0a58ab706712f76188835497b71b3425d4bd98a5214025ebc52f098506961b1836105b206925eacbc9164a1cb25e9c34717a31b6c25f4bcf8d920d7a5e6c6bf0d861cbc5e5c88f0b6d2f2628984ae978f1af42574bc586220cda5e1c11702262a225e0c20b10b70c4419d4807900e216c5dfc33b161f1b1425747e9961e1fa25dec72f17772c942574bb98416294a5dbc72b176b2b343514bb382361bac1a94a6f86060bdc04742f185e229bc0404b1f837a1602447cb1f111d1eee314872a8f0b1e143dd47998f3202025d8cab702952ebe2cb85cc975b2a0c19e4bab873e0f5a3c0c7810fd11f9e46487e6975304cc1b148419082108a5d3c88b0fc92e9636986c9174704bc270456f8ade051a5d0c5b90d8212c25cfc71714ca1b243804b9d825e0d825cdc0df09612e660a7828a9087096c1af4205840a0a023bac4230eea210a5cbc24707420d425cac6d307ea12ea5c9c2d303e20aa23dcc8850f711df6404880b0efa1e0446a888f17231cbc5c7c6bb0b6d2e361898aa2971704bc1b14b898dd2092c1a84b878e161d7c1d286e5167e1caa5c2c5b50b7a165c108820b132e17a44b04b838b6e1aec3954b81849609e241ec46908da108c039883d11961e42432c0df067d08fe46f8864846f08dc004823e96ff075c412c30907ad1eae3ce88ab104903a600180e90ed2232c3d5449b8aaa126c26d4b7d8256023a559cab310352dee24b84ba96f303f425f4b2f8e2e2cba5bbc30d05fa023a3b5c76b107a108a5bac6690a8e1d125b9c5970b6d2dc6466876c96df11b43514b6d8bd6103a5b5c7050e552da6189833d15321caa5b3c8c911a92d9624484d28e8f09041318a570b2e1b842e747458e8e1acc3a24b638e220dd25b0c6b90d7e1d0a5afca83066d2d764db820b149d2c9646a885d919221723c1c809101a1df43c188d510c22c925a5c2ff16952d6e37283a506a52d6635f872c96af19a434d4b558dfe0d8241fc83f08451f2e3c187ca96a708ac1a34b518df20d825a7c5590dee1d5a5a6c21703e52d2e10b828a96931b4c26f4b478a720ee624a84bc876f0edc1dc4b458a8e1d0a5a1c3c906c12d062398592967f1d0c59ec8dd119d2cee1e183c5011d2b7e3b285130b01225656f889496730ed41b04b3784be023a59acab109612cce558833c8f8f234c3e3444d889a112c39b4b318e2e1cda597c67d0ea920e64558838965b1c8c1c046fb881a1bec2704b2b8e0a18dc3954b29893212fa593c70b0e592c9625986bd0e592c8e37786f1081d2c862fe8946961b0adc586872a963f22e446b4b1d87821be43aa4b1b86762c6654185b887730ee40474b1784be2c4658883bd06cb1b3c1b24b1584b60cac1ae4b13910a23620d2c1a5011d2c461de835c961f1e0440547cd8f0a1f32586c8d70ff322e43fc4b0b85f6023a584c5fd13352c1e459888b91a6222a582c39114c52c0e2fe8a4e960314640c34af18dae168c57884be95ff12242584afd8ab22bee37b84de95f3147c3974af78b2e295a3dfc8cd0f7d2bd657a880895df03d45774af591921fda568cad110b51fbe46687ee93d327a400b4af388fa164a578c0ef002d2bbe24c80c4911b23244464aed83b628fa575c0ff09852ba60ed815a95cf03fc0ac4ae58de61c02571c8110fc52b86378870095bf237c4584add874a1d0a56dc66b0cca2b6604084230f32233441f4ad787d212fa56ac52d0979220e44288828b8b171425f4ad38af623464688ad191a621fa567c49509c12b3654988b295971a7439f8ac991ba22c244cc8c911312b1e093836090331e1440c4ac59112237646f88dc9587125426f4ac191c620564648814957f186c233869e957b0ce4407c785101d2aee24a84da9573052455bc807156b234c3db48bd8d8e1cb445e8ab391be233a558ca9710192abe077849909792ab628f872c955722f43634aa9810201543cb88cb0f0d2a9e37485cf0d860d523d0c83b0ef702043bd87a0954b14642bd4aa384060cda550c211066d2a7e0e681dd011d2a76105833695370c4c3978339153329d446a4a978f06218254ac31306712a4e46988d095231ba42cb8207049616dc2e78889151f237c44a481191be2042546c007002208e2545c187030601bc0b181611513000c040876d119a1e62543c187030601d40b187930ee3000c3b7c7710edd2a162db8a8390162a0645c888e94ff0c4419c4a7d91a6216a53dc00308461dbc463884094f314b439b4a77886a14f253ac77d101129ce385872a94e3234c4034a6f8f2e232c3ff44338866005a536c2510cd6173a28bc4690a2e1602535c5090a8215ea534c3fb0975) (q (ReplayFast.packedGroup 6 0x182c3444c87817204e2642c23f0f69320e583869c990304d42b284da98ff13ac06c8515095d31f616c826c98f71c445a24c798e2231b263bc3e90b7131d6572893498e70b443444c718a0a14444234c6f8cce20ba5a2c6e3168931b637086690e81135608d86eb06320db4402880d102208fc3dc8bb306aa13540a483a30742092c0288777106e102a635c6e9049631aa2b7c11b091213ac402880d047e1ee454b856e98d7165c2e9456f917e15bc2574c698202299a4f6c00b13d9319e479833a98cb0e5c4ad4c63872a266a630c5430a962b6262fc0510382052a5ecc2910b3e1e925b8c04f04f92db624681130f352da6174806d056d27de00589f6965b123425741018dda1c02078c10101e2226a591c0df06712b8e2348ad8940b181c4ffc0030fe60a624fdc29514f527de0098015105127ce5c48ae304f121c600a801310e122e600a88b893df0e444d749ed802a004c44d49e9851e2a224d2c62d1521262617586a292db186c2db496b8dde1bc451a4951810a0c3a49dc6e506a1244e4b68969151124360d480bf0279242636984bc920b1a042d2861891fb0c4446288fb867223ce538881291bf168436e48d386520f2459648cd862a0c5c3b848cb8b360c1a464c9770c5225ea463c6d3097d130636d84c0918b0c441a948c386220d4245cc013117123063858b68917f1bac5b84017923e005a451c9131145228647888a09137248c44d488591fa221245cc90d13d121ee488887a90e7246c439487191e621c2437c91710dd21a64958868909b23dc426482991f620a245bc71b17b122ae2308b6c886f242421b43e380920f8a452c4611645103e230840e88171164205440988b21022205c3db081510261ed8408886f241421b4015802a10da005c00b086d004e0098436802f27ec00b48a393de005a450c93b002d226e4ff8016910b269400b487b93da005a439c9f7002d21c64a8801690df27cc00b4869940a005a426c96b002d20a64c48016886310c400b43e387c6005a1f2c3e5002d109e213801687c30f8400b43e787ce005a3bcc8290ef1209e41488268feb20a43fa47c590521f123d9c8290f651e5641487948f1f20a43c7442390f6108a040c87b0101000e43d8002907f21ec426478d90f61e323b9c8ab0ee5124e46384928fbf231c3ef47af918e1eba41bc8c7106d1e9e46687a6905f233441f476d919a1db2415c8cd105d1dfe465877e8fdb232c3f647bd91961ef20f4c82b03d1068641581a0816f20ac05b47eb90561faa3fdc82b0ff5211646488448ffb234c3fe481d91a620723e8c8850fa11e5e4428796814722140514857910a21a23ecc8b90fb11e8e45c87a2805722e40154855917222da429c8b911351f6e46f87da89eb237c27a42cb91be0b2a3d2c8df0f491e6e46f879a8d8f230c3634851918a1b1a422c8c10d8d1ff645f86c68c13228c30447db914218223ecc8a50c1113d643784f48faf21cc27a47d190e213d2249c85309251f3e42b84928f53215424947a790a2124a211c84508450b2e3fe82ca83d31f6c0f447a58fae07a23d1c7d903d106863e881a08f3f1f3c0d040b78f5202da3cdc7a5016d1e5e3d380b681471e8c05140818f3e02023bfc79701011dde3cd808080571dfc01540038eee000a3b9c77300051de63bc8002978700f45e1483d88ae20f2578c3e715e12aa601d8aa896e3139c5b84b758ec62dd2536c6e914d9317637884de97b3125c5ec4b6d87c62db25adc31916b5095e01f825684a700fc1294255807e0952249c3dd092519ce22e867288e3115c23843f387b20fca338c45d0ce119d622e86748aa7116c2a9454f88b6153a2a8c45b0aa10fc61ec83f080ab00ec02a40538076014a02bc03b00ad102e020840a88130104204446f88ae11ba092c03d0249048e01e8122989f0f246274b2387c62c8a034c04300d1121622f84848273011409c413d808a04f209bc045026d04ee022813a84df011c137426d808e09b2344c4650d111596231856489430f94250468788ca1a1a2b4c4630ad1158e23185628acf118c2b3440f87c6103a5f8c2d717e10546021815098b711fc0474c598cd2315e2cb85ce98ab2f1c3964c5387820f5a628c5590b192dc6244811b09a51e763ce80808f5b000c5b887ac9857147c6154c4f8df21c8c3ae4c4d862e0c5410487708f571eac1d74c4b8d96171a3b6c76d0005312602d828a904320ac4104c4786ee201440dc8df103531162d181f2988723543974c418d8616da61fc13306c12aae2ac847d0b150c1e46f8aaa85f30c1c17c808e8edf05a4001876f0f8130f637f813506c130ee36a8756961f2c3c19c4367808a011c49586f906cd30e630a875704be1b541af4c378cfe1ac261ac225051527565dd872c920727544814c3380ce0572618c20b149930be18684830d611f4e040879711961f4a616c6810ea930ae0728b669853118c22f8590984f01140218ae889c7092c33485d489bb137436684e2984b1c143964c238ed620b2610c2e705de0ec61d887ab8f5602023cec8ab0f39307e1058994983b0c445c44c1b8e0a1d0a202c3e1080930660bb853c982f19043584c158676304e3f4827898231b0425485b8981f04bc26f4c0d891212ba59bc36106be04ac59b4c0b84be0d7a404c70510113026019810c980f13e427b84da980b0efc1de808e9807) (ReplayFast.packedGroup 6 0x19a42cb85cf112e2a4c3954dc98d9a12fa6e3c7090e59371636687009b870bac5da4dc18c52082c55a87e514e2222c6dfcc41066d36f63148d8a9877068c0d38c3a976b2ed43984be781be2f9c46d88d5101e21745874be781be2d643968b230d7a2f9a6ddc75f16d536e610582789b6f0c5c3b64db58c3e1c1c3954db38cda199c56c4c4d867e313419c4bd58912144c5ea4db18912037c5e44ad395a61cb26d7c1bd154936b628184ba91a31ca44688576975f1b843348bae97db102c5f64dab81fe2f4a6d4c41b1b4f0fa42da4c3b98760d826d2c851060e203c42c88cf067a12cc2d9872e9b47138426d81ad1b4302e409b4ad195a215ea6cfc77f0f2201ca6cec15d1b3702e409e4d938e1a364a6ccc27f0096056a6cbc495097536563348c6d0e8a1c346304d938e1e2b626c8c0fd097e00bc0ac4d8f8a5212f26c6c70f0e7d2de61fe8b7895c711b45714d8b84162dca6c4c6ed0ea9361e316869c953b0c4454e4d85912a17326c1c6bd1a612d5e3b18b5690cf29f443349a5872a261c2f989db15ca1c044de86ed0dde27944ee85fd0bf2259c4ef8669134936065408b849aff1b3420984ba9afb037c47e4d7b860e20126a9c24b0cd20d546a985ce9af306f40a34d77958231b26bacac91a6135ce10f8231086535c61fd84be9adf2e7c3244d6d8e321b726b5c381070e05c26b4c35506a21dcc0cd87b10245359e275831101be0dac6b2cbc915620ce25ddc0d90a3e2eec5564d6385b20b6c3aa4d618d6e122424685d30eda0b4e41a840883e30b4c0f84b35842a0cea151c01d003e2cd20f8c1f1054531a66348d569ab30c8c1af4c6998d232ba59cc329167133e61048cf898d331a42f38a58966b2cd419d4c698bf2297c6ac80d90b2e2b944e886e9049635842e7866918d135866b0889f112e22743c28a7d10ae2b8451d84e70236346445f81470a0614fc0d9858c9ac30db46564d5f881220dc4204d5b8b9e173412487a09ab332b465780d9148e06f428a8d5909d6287c49285fd12fe17e42f38a5f14b2165c6ae8d191ab5357612586e910b2218c547878514da174c0a38cd50236045c3d0c7a10811356e5708a3a9ab30db46abc5fd12fd35560d181369aa7214c40b4c5b8b1a164c2ae8c5a9aa3148c2ab858c8897231c22589089a9f013c06a814a96fb30141af836104d62df2682c6251a09353619183629a97123c2488a7a9a931bfc0978ace9a8f0a840f94d4586560cb41f04d43823204545444d41840e0bac3168ba686370c6c18e876c9a7f19fc2ac8a9f0b2134f636984da9a771a0c3aa4cd186da1ba412585cf0cc633441a84d3996d634de566869c9a6b349c31b8d339502235c3954d318dc6151c39f4d2f8e562b3434d4d2d8c52082c695c72b15320cda655ccab1a532a645934d278c6e322a692c38f12bd348e2da86c1095918161ba83770c0a05a43e288469a4318c41758bb69a3f04cc24e86fa95ff139c57f4d0b89d6144c68587289a3b0c8c1a34d1b864e0c9444d4d1989ce303256fc4eb08da070456f4d1782c206d40c14adb8d461a74236846915b534562f389b29a2713ac5e44d1186320e945c48ac118f1343e1d183a10eed34360b28cb69a17235442e84b49a130b541544d0791aa21742564d058b32322a681c0330865063e0c7819d0af519c645386709a030b1c15f8278955b1c2c5564b9786322e5a66fc319022e337a67fc6790e3e1d4a67ec24106bd33ee420859b0ee133e63cc8cf783f21db267ac3a50e81200e40182f499e70de41ba819702d133c6333874096a30f045a84cef88ae116c2bb4ced87ba0f642564cc199820fca0fdc59b03f533ae33285cc99d3339c3b88205809e0812673c1f7048609e2672c4090ba5338e2d185c699c3013c106828099bf0e8c1a9406b994a01ac315882e99bb1be419183c106bd336e33186189173281c45c4cd9887611ba324c6490e6d335e174828099ab01440dd814a99a70c4c5914cd1873e1d52667c3ad07561e620fdc1fb0b6d33360df858098df1a8c637846d0f31332e13c801d04fd33266598319137d1416282857a998f115c22e86a0887b10f421d84b4998b20c41f948cb87ca0f9c36e476b908e1dac3bc882d063e232c1f94cc388ae116c2bf4cc1809e00a41404cbf88d214442bb44b1895e10fc2584cbd8916059428684f109e932ee245830699730f741ec84b089e3122c27884ae996f122c282854309e91eb63d681248fa71dfc3cc882d0eda123425784b1087e0fca0c9c19103261d0a0e1c7d3038532d622e845b0e7d32ce1ee83df060d327e388854b193d31be351869d08d231ba658c711074e19b43a0406b994a16f41f5882e8073061c25a806b07d200e2657c5f314a132b657289d099570c4c1b78b22995329145798a5c994f19a4370873e994b18742cc85b69947122c28284ae9943199c30e869c993f0ea43a14acb8cd22b2a564cac90d3922e600588b8993b2b944e64c9b82c60de2088c20306de219440587f9101a2da415b82b300e201bc0884c998ed61e423cbcae51309044606f831305220a3c14a8841108e1dc43bd848d02c604443cb4c9787e6325641887929927176c50a4871801621c24e9c6ed0de6274a60fc203183d00ee01e803b0291320664084e0992320dc466840906761734647c85310153236238876b1091322e10385b69913))) (q (q (ReplayFast.packedGroup 6 0x336e3768239137626044e986f1147a0da436f83110dde296c12588a5100a20441aa811b1296043c36684bf082e05624b3c6290ef922963768239137626044e9836906221b3454e833914a6031c6b847db86720cdc0708cf684731bb411c839114cd08e6376838d133e08e431b86310b8b294c2f68a6084731b3c36f86ed13a61bc451e895f03da29241c6899f04720d1c0fa85190d9a1f1c2e28a528f8f1bb43778a5b0d9a2b5c3e3870b0706259a3e3c5970b761ed6447872e8473031c07a80ff10d2252c0f0811b09d208e41b6821c847306f428c8a231252280c0a387b50f6e20443e3818700da0e0c4f2831915160e841a941ed8dda08e445289bb0be61bb40f6821d8bfa26020f6c6ed14a61bbc52d8a2513a61b2436686cf0d9639b44a580ff097e12f456a834707ea1f6c2fc8a67043a07b45308629133e198466d8a909cdb1bb43778a5b13a60db42fc8a611a82379e1c6899e91f7369c25d48a58be61bb452985fd114a26023edc5230a56005211cc7db0bfa1bb452988690d9e260445289bb01ea0d1c1c68238914b1bb43778a5b13a6092c2cb892b114a1b3418883690416379c19b8a6710161e04540827d1c4a16e40258a6107d211f420d47db8bea1bb44c0886913a61b3436787db06d226ec07a85c5068d1f6e37686ef14b6274c4c0824b0de228f436f87db018e03d407789bb12960c4408d88fb06a91f6e3668d708d331a643ed4e6b945a125451c44d989b2106a730c32d113538de099849d09bd098e7308e6912fa396c7368263189317dc5274c35861231224f0c10311351d1e1da832906bd098e13187468f43019461a47478ec617ac52b86e10cd21e8443e88891cba266c3a38a3909d20e4c1ca895b1b5e298a3a3ca570dc21bfc71b87471132238c7268e748f43237439f8e4d0e22298c1c489e0817f1bfc05f4263943624842a3854b1c2628e473982631c6e266c3d085eb14ad1e863b186691cba2c1c444888d08da2a3c45a8baf1cd61e82131c7630482098c52b86e10cd2315c44b8a8f11162a4c4588e5d0d36266c2b687311ceb0e545314e738c5218b4738cc6314c538de17f8a1d1246254c71b889b1cdf017c61a4e37908638dc5a54e6d9cc226da6afc5470a86357a735c62d05ca1a72734c36f136d399e1ca898e960f18b472e8b0716ad39966028c3d011d0f1e194825f078e0d7a731c4bb097a00d405c83e69cc32b9472d4e5f86be1b6c26d4e5d842218b45b94e5b9caa39662fe8e57936e0dac4e74e559caa26841b689629cab0dac1b789649ca725dc4d88369139139460fa8e249c9f2cf463c4d839b0623821b1c36303560d7a726c7050ec21cfa304c665052a1822725c4890a3e03645de4e49805e0a2a5d6c62d04222eb45b94e47865a04e2722c2b90739348e39788d510ba22346914e4384220cf26c2cd850d35390629f857c9c7f126471f86db068d38fe10c822907c938f625f84bd07d2140c2da888f0e61011e022804706c538ee05f88d29c73097c1e6835e9a6718a46998e2490870cac42148958e162ef20d4c8950d3902fe05f81a89c6f01946024d758cd235d271ac6291a71218606c851f10c212ba719c0d90a3e27526e7c6291b9e38926d8c4eb0a8e36c44338b649c6312f425d80f507c138be24480d90a3e38b631b8bbc9c572ccc63f4e2987820d7c1eb825f038d389e1e1867f0ea938963148b729c471b9466787991c43152c3a144a98e52235444685bb095222f2468c7650e0a151c7108d310d2a1a444684e2191c2239c54988830e521a642bb4e1d8c521c1470e4e1f8dc23162571c32d15c53876394889d8dc22272571cc0515c6023a70dc46508c61d4a70cc08f16760f5c0d387569c2f27341b589b49b072a4c595489d8cd2233c5478c5690af151c3348c57113a226442b88e31b06134a70ac319074a0d62571c13106c11f6e57186950fb5384e37c86ff14ca151c51c41a9835204e2708c5570e421d5a707c8d710aa233c46e866916ae15c439f4e0d865609a41b14e0b82ae00b40ad4e098a3e3462703c32b07c538165248a470ebe290a701c0e501ae24fa5f1c51915a52ea63828be292a70cb45d4487192a621c21b2c50317d10d761b2835c9c030c4c3858c47066d37fe50e86430ca227b224fca1d0c9a18fc4f642d985aa0b640f94333802a0cca05dc49f017614026fec01300160422199c013001610dc19988ca84eb09d41aa4dfb978e1ca26fcc20b062e032c19d4df78d8216d267dc59919f537d633485ce9bdf1bd46f74dc78a1e371a5bec6fd16f937ce2208df18ed220b41f84def8d0a0f0c3aa4ded8256056a6f5c15d034605626f4c5b90b6e11041f84de78a5a12f425d80c707d22c6419f4de5857a16042bd80a1033e1dda6f1c7df0eed37862ac86f709b5377e15f82bb0b9d2cbe37a8b2e9bbb033c19c4ddb84021dc20e9c20b0b79071e0e981c7011d376604d809d0d45375e2068d489bab259c4f04dd38d761cba6e8c1e3066d373e4478b6a9573139c08d831101be2ae4591455190ea1542544c24704862a2213ac275029137364088a8f06aa174c087840709c1372e3af873e9593156426d84dd0da6127409b81ab0ead278e564874093bf03243b849a598da19a4564496792ce04044f249678bfa259c57289bd134a278c38286e50bf217cc2f389df13b627743af86290496) (ReplayFast.packedGroup 6 0x18b46418e5c9ceb066c0a34de79bce2dca739c24b182939b6525820b13650d5e10683ef1c250d3e1ab86b9069d39a64058a75150223545c14e6384d20d7a71cc369139d2efe06f851309d61ca446d88d5101e21745df4ab7956e051a71ac6f30e8d33b667680d30ed91e1e02987690f0d38a606f8946986325ec61889b49c4f293c52e862914c5387620d85e705e92d163828b449c2b191470a4e1986222eca70ac6550029384e31485bc9c1f0ff408184be9c031acc395493b874a24ea6fdca7115262d6419c4df981c223326f9cab7067d37c606f84ae819b03345964de78cd2320a6f2c6d51c4d36ce1088e009aa7144c6a94d958a2612d26bec3131c8535d631b82071619358604088ac9abf29f45498dfa9abb29f45df4d538c6e0844392c70b17de2a643974431919610cc21887249a9708240fc87709a8f14bc2c94d438b2e1ba412589f7191e174a67bc5290e6d0f761ee8cf690af1d8c42b4cdb8dc2336a69fc4651a7d34e61b58d7c98cf0f6c6334a9d8ebe3872501c6f9140524161b48a9c8f4303343d04661892a2b5232cc5a91209027e28987610e0a1cb446788dd1a62139411f84890dc6151c26888d510ba12b446c8883168a0b245b2819b08ba00f42bd8577013e1ddc41b840b08761dfc424866908e110ae32c842b0cc134961b68d5c8ed70f643b547d399721f4a34cc4570d3131be3b18c6e998f1d8c6ca4adb998e2b6a13ac36d04e9343637c8e2899ef1b046b04ce986da33a242bc6e710ad33ae70d8e1899b71d8c7074cc39986379265ec7631ae932de22e8db2951300fc5444c818dca354a638c03d1a850a8e07382a295971b845654c5b9852316a630c75f1a711c5638a8cbc88b7116c630469386d61a4a633c45b1abd30ee3af8e3497b31b5c7314ae3801a2b8a5eac4e517a92f061ec8df097730f746a54ba38dfe3202489c8f51225069602381a496db0dbc6fc4ab98ebe373a533c36b1571280e1e78c3a93ef0da45e049ed8e2a34324e9c31f17b11e8618e8b6c86030c043d049818dca38524a9c6f91c7124a637f8ba2920b0cbc6a348ab8e1e32da452c6f31c25225637f89528f8f39a44be46958e3e2412267c98d13ed103e50e89ec8733012445542f58092103a10ec48b091a1de441d8847081233aa082c6ed043a1bb4267810514621bc451e839909ce274c08d84890dde296c36f824b06da1a4c4dd869505ea0e441c6838f0706299c4cf895f13ca18c428f88948d2b1bb41cc81051462036469242f58dda0bd2349c31101be319c1aa44cf8dda133c4dd85fd130217cc52982071bcd133e376821d041622921cdc09915510e662fc86ed14c21bb40828a310de228f45dc8a4909ca1bbc52d85fd1302274c125839913760c441cd8a231252280c36f85f314a6165c10587c71026225c3f2887f06aa315c2e98a6d04f2048433284cf0d260bbc34a85770ef631c25dcc6ed0dde296c2fe898113a6092c1cc89bb06220e6c4a586df0be6294c10587c710261f941aa827d021e012c57447c78dda17f44c0839913760e6c4e98a7115390e6637685fd073226022e2c10f0096031c0ac439b8dda274c2fe898106d226ec1ccc6ed114a1bb43788a3d020a28c424486ef14b6274c36f859707060e441c689e514ce267c18c870b1a4e0c1c44441058dda041410e42379bd604f2082c6ed020a1b3411b8b79129508de37689d30dde296c3788a3d046e26ec1b4824b0be6294c18881050dbe1b3408d835510260ff453884bf018e2f0211bc237020a1b3c0838346846f1b34082803703db00cc25f41058dda229408286ed0bfa26040f686ef14b6274c36686cf046e252c07c84bf07d208ec1a389ba8477165c188836904162d7c2dc42378dda1bbc52d85fd1302165c4e9824b0de228f436f86cd02360db411b89bb0622082c1aa881314e2222c5e085b9018e2b5a11bc6ed03da0e642e2899e820b1bb43778a5b13a617f44c0824b03da128c3788a3d0dbe041411b8a530b2e0e6c4a5811b073226041b68a5303ea24a450189bb04760c440f08355102629c44458bc11bf216e42db80db1be50e6e37686ef14b617f44c0823714a6165c08281f513a6092c0f6817709461b7c366813f01f212fc1f485b91112224c408880f0fd60e644dd836904fa294c4c08929140626ec11d8311178207841aa80af003603a211bc1050dda07b4366821f10d203cc6b841058be61bb44cf81f50bfa07b43668a53046e041425e839b0a061f1c53345c58dda17f44c086ef14b6274c1b685c48f8f18dc3e347ff8eca1cc211cc11b09d235e20f6c5fd0dda07b453389d30dde296c11c89bb13021ffc1ca899e8fff1ffc452c5f314a51ffe1b485c59a820bd62fc8a6083db1bb44e986ef14b61bc451e8239137626041b4824b0622257c0f68a49144624a436f851919b62294402880b14ea20443c088d511860d5409082f504061ffc1d8870b164e1cbc3b286370b891ffe12582e304f10bd64e986ed047226ec4c083690dde296c12586df114a20144088cdb12be07b452485190de228f44cf838505ea2e5c4f242f586d20c445118929100a202c53a88110f022354461835502421dfc1d887ff164e1d9453082f50bda2ee413c4cdb8dda257c0f68a49047226ec4c0851913a61bbc52d8369049606fc452880d10161f2c3c08cdb018e061c04a809304fd)) (q (ReplayFast.packedGroup 6 0xe244cd8dd505d604426b6c51f17d13596009800b002a228a611c00b046915de23885768803100c2008b47886e2cbe009801507c1285633e8b1c940f004c00a800b10e514de3408b1c80f32874522853700f122de6328a628a6f13ac06f8a1d09031adc35c84811aca298a240cbf50a2a319203cca1d148a28b403c88b68897168c36e4079943a28b424a89fd14361f6453283350d6a1ae45a38a63165e29742f78a4f16ba178c52b80790e461c7c3908a151baa103c28185370872112c4ad8e77066e031c0de8623101a202c3e58a811602060c61185b880f31f6450e8a650dd2273c1e08a2d092a1b7c6bb8b47165e29742f78a4f066a2d7453186b50d722c746b687570cf202442408e77066e157c207861b0c6a18dc406880b07ea266c3e58a8100f216e4229853712b6035c0de8b01004601d464a8a06988f0ff41f04b47892a1f6450e8a65066a1ae438b8d03168e293c5ae833b10162a045a18a5d0bc6295c37489cf142a2c7429a85290cf2103a5a1ca2118c522de50e8a39116e28743ec8a6514721bac4e783c10dce295c52286df165e297433e8b1d0eb21b543908563035a0d82597ca1d14c61acc35c876516ce34b452748b78fb2287453286eb139e0f043738a570d722cbc52e839513362a8c4058a8114422832330c32916850d9635b86b906ca35ba1bdce69066d06262ac84950a5a198457d80350b1a02e40c4810882bf1c5c35986b90dbe29e46ff86531c22155c45b899b073e057c1bd8aa3188e37526f4c32b1cc12d9e25186b30d720fec2ef8a570dce39ac53484bf0a06031c5b34d038dbe12546bb83fb14d2177c25f85350a52295c2078dff0dd2168446f89cf0b8e0cac1968d029bc728743ec8a6488cb144c3b284649aef011402484e09adb2c4c3ab87550ac219fc0474c23804605946118a06957b380471e88db018e2af260fcbff183e2582585c49514d110962128b0a9a73109470a4d25884a37f2199c42506652b8e2128ae29a3f10947324d0d884a34320e3c425038d2df62128b7c801710940054013884a004a537c42514dd00562128014980b10946024b13884a2c4a59dc42516752cde2128b3685f3109417c41a5884a06925bbc42516ed2a7e2128a9e876f10941db408f884a023a542ca85066d2d361808b4d11351f6650e86e114ae1f64666c5eb12f900d625d803509792d1e06380d7168e256a62ec52918b314d42074b1b950216d2232c4651a25287636f87009423003400281088fb331643708a571582287462c8a4f06de1acc35c87d90ebe34b23eccc590dc6284437286e10e721b7c3ec4a158d6a1ae425d8b1b09791f6653184a31cd6273c51c8a570fb214b450a84ba9013202419b4b1b818e0fa458d4c598dc21b8c5f3c5e717cd30a638c871b081d28763708a1d0dc61b842ee8be795c228d25b5c6b50d72082c3148a850675284637086e516d628425ecc10f16712e8e558833a96d7179c579cae5139528465088a2c94431ad45794a119442298c63180df06de1ae4101833b0dc2295c4058a8114221ad42f18a5d15e718b46454a218dc2295c510875f1583178c52e4a89814a01a2510c6b701be1ae41b78b23101a2a5c6898a4514ea235439386b318562dac612895b0a0607545108af31c4d28863708a1d8b56284250cc0d71579285633080351a3e10341fa889b0936103c19585a71ad91f6652b8a39139e39ac51686fb081a1f640228abb174613fc27b86dd097612f401a8d449423295c506c5df149d282e1fd84c2940f1ad46f447d98b4e1b5c20686fb15762e8c02284f717b110962128a1c8ccf199c3ec49c188da33324d4c0cb01b61de24c6c5970b6925be2898be6927b046c69c44258bfa10944b7462f8c5e1cc2212c4251439241e31785210e6121c6544835488c718c439544618496316205fc35f017e0d7222fcdf9067d11566f18256885f35dc60e442d8d7a329a212c461135210b4217842508aa0e3c4384455958224f45068a0701b226345708a0b09ce2b944e08a19120e115422f84630bce17cc2c8858b142a28440d985030b2e349468c4a0d931a2b944e08a1908be118c380858b0dde0414281852d142a28841258a9d1d0d26364c68a0c95832b944e0846113522b0450c8c29141a1c042f38105142a1d8c6888b2587063752560c98d141a1c0437989c106da3a124c6c4611352286457289c115c2282c37585f30bce1c045088a15020a19a41258c570a8e22644718e4d07222882232cb250e511186230836908c91186572846114322b044e083a51baa17cc2f38a11142a35041c2898c95832b845058c5d141a11942308a190bce285460e8ac116e93176505842d085e117c2318425185224f462e8ae513822ecc4098a710b22075443880d713ee3a1a62ec31108c928961c48dd488cb2b944e0446188c6119451281050eb239f470d839f13821b4c230836906223a244098351069e1bac0878c5d14153a265128e7d138229c44828e878be62842742cc2912793a0e101833e973b1bfc5ce4e8180a61e2c3bb4c9384960d3a230c6c90da2118423282410496324a49dc3191275286650c8a1c95931bdc5644e7d88c6119473e4c2983b630a25d3c369174d28662fc8a189cff082c1b4827c983b0da460e4e7d87821d6273dc0af06a92ff61b48bfc9cf30c7408983549cef082c5af8d8a9907) (ReplayFast.packedGroup 6 0x119c20686fb0bb604a40a7826709b20fe444d40c1943a2b0450e86b31a06299449186df01822cec5068a450ab216443a5847b0d02103c2ec849a81831acc50e8d0314ca1b7c616896d081e2834522855901823142506ca1d0dbe340c53286b300ee251c5fa8a0d149e28545318765192e3332506ca1d14191ae61c38dd48d6728746818a6514721bac4e783c107ae28545318077128e248c35986b90dbe2c4c093812b173629bc2128b7700ba266c4be8a5d02ba080c31880c701fa03dc19e8a2d12b629d428f8c4292db1c844b64a0d8b562832616c71f18592d0e3188bb4942b28746668a1d0bbe293c50a83350d7238e45ae833710162a045a18ac0942b28744918077128e344c38b8def157a177c5278395133608441cb895b142a29741e083d70d721b7c5898c2f025628b421280e512fa0cf45418a209a7f18cc03882b69a2728745328d038dbe01dc50e89470dca273c3718a39025e340c4918b1302b6018c6024d039246075c6028b129933031c5ea4c97943a1acc35c8e391a5931665e5872a985f0f045898127173603f402e815c97eb0f040978b12973737a4731889a96d7100c5b3c2310b8d2c4e491836106ba37a41358e0b157b075c0e4808e94331d946994a03825e2ce24f0c06302b9193e4cd864f0c82103a325c64b0c7a103a10dc22d0436226a412c6550c8a103a3ecc675000622b235ac7170ea903ae07b80eb11351746295840e86cf171c32a8645081e148c5bd4047808e2c4c59b405980b205720e7c063039d0c26031808e839f073c0ae42a99a6e1caa0afca93184901de19a87d9143a01dc72b87c714ca248c1e0815f06660aa45a786d512a6347c54f882485531b7c50e8077066a395c3e387d914ca0f04421815f06660d9400c89fd143604fc35b86b3148a278452782a9145a037c275830914c6144c6898bbd10c6389c31a86230c6e1f341858c53133606cc5018393070a256c0ef8dd51602060c048807502ca3262184ca1d055228b406f89e1149e291435b86b9072a0e5c4cd895b042238aa154c9e1143a01dc52283351cae1f6453287c702be0ccc52b8367092a1b7c1e0884306ca248c1fe85d10daa1c8c38f8721118e254c68f8e0f006a0aa4207803100660c242278e448ba31b7c1e0884306ca017c4918757163a158433184250bf6298c52786b50d66297471387651a5e38046998467119e07d420d8a8f0516101c2e843678dbe287403b83351cae1f6453289e1149e057c52b833307821ae438b8395072e1d5c58e899b12b6157c10880d7067a202c540836693c3287403b83350bee1f1a4b6c55f0ead0d966f48c3f1135057e03b8a1d066a17ac3e3407786ca01dc50e87d90dbe2994491815f0666295c2ac86e9139e0f043ab86d512a6347c54f830918a51d2e49187530eb21c7c3908b3b08f6103a1ccc3990bb514de06384c2890303cc4f04365943a0d9451680df148a13ac24045338c86171a1b2ca1d02be0ccc6f18a4506ca14cc29b45d18482174229bc0770bf628745278a63092a1ad435c8a5d1c4e1d9455e4533943a057c6f1836514c629142f78b670eca29721b2ca1d14ae1ba44e783c106661ae436f8717072e0e5458e875712b6266c2af80d70672202c5408365149e0d9e72e8a5d093e19e462c8b3086cb1c5c681833394721b9c52b415f8bd601da09bc5351ac901e61968e0680ef28744be807902be01dc6f181370a061c9c50e83350d661ae45278b5d12460ccc1e08b3b139e1ba452b833714ea2354397861b1c4e19f46174333943a248c36f8e11066628e42ac8b4f0eb21c7c207852b089228b406f8b6b1a7e297209bc0791bc604dc1e083c3143a248c4e78a9f0dd6314451c413780f2378c36f8e1100ee057c50e8335149e2d741998a390ab22d3c38f8137081d0cce36f8e11143a1b9c3758a57139e0ccc06b895b03aa0d9420780df17e90d9638f853686671bac4e786e714ae248c36f8e110d6a1ae45b5833b14ba202c33e8a1515021d6438f855d081e2ddc23c896d0d6101de03c8de302be287449180770e3e1c8420783330e960f0c59d8a9f08f61642199c15f00f2378c03b871f143a1b5436f85df14ae1ba437389cf147215643ac85ef0d120b6c1af413788e6162a060c4490b2101de50e813f00ee0f044e786e90dd6295c50c8a3880ef287449180c101be16ac35b86b90dbe2d3c70887570eaa28e42ae86e709ce295c1b28def0cfa1a044ad808f14ba103c299809100ee11ec21c83f708a6186c32a899b04060cdc175880d10162a5c3fc8b9b056e008c64b80728183287409f83350dbe28b41b38a391cd6030438f8721081e10042958d968183156457d8d77169e0f041e283bb078604dc54f80c118a2354446f852b06650d9e50e8a2d0dbe1bac4e783c11c220d9c369871f081e100429584ba86cf1b7c50e86eb139e0f0470886e714ae28b43ec8b1d1bde1a0420784010a562fd454f84bb0db60d9a5faca2d159314ac5a043658d6e1ae46b6415f80f2378c0af8a1d027e298c527871706ca28e45a783c1139e1ba452b8a19881a2b221b2ca1d0dce295c38b86eb139e285452e86b9072e2d0c4ad8a191125057e2d58a1d0fb22994531871702be28b41cb895b06ca139c5068a3914ae2d3c37483c1139d0d9606f8a1d0fb2299449089fd14360d945fa8a5d0a061434598861b0ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x20643f5885b06aa171413e48718632337c4384ee783662f8258ccb1906793b964478a0c88ab06f422a4ee385de0b9c56c4ee18c621cc276fc8311095315653e8a9318a938262c581a71c113af637c8ebc9827080c18883690496304c19b474387520ddc0cc87429d37199474d4edd86262a825a9c32316a53aae31b8b2b11b62354407888d1d560cda4b7c4eb12dd3b6e1fd852d14f229a426186430ca2125c6924ed9813639fa76bc3a706ea0b0c3a04ed599de1a445c04dc59a6639a46e24c41867a22346204ed3885210d432d4ed1837a146431b870b0e5e236c3e687fb16d22a2c767c28f05c60aca766c429086a197a765c6cd0a5a12ea642c2eb1909397e54788dd1c3e2ebc6368ca70482101c1cf853f1cbd3b2654788110cd2092c5534ec7862230aa099c32302652e0e31b8b82846f08dc0ac4ec5846608841f24ec3834604e26a3c47f1a8d3b0607f815c9ac306744624bf188ba358433948d38df21c8c5f888d2987f0cb461f4ab7956e29fa75fcb2715322a5267fc44f0cb92aae37b8559155633fc2e84de1947239ac6f04e458b2e0fa42dd4b5596aa29fa57ec10f023628e47358afc9bb708546ed4b8f971e1ca227fc4ff0ad1382627e85689bbb03647044447830e111c397464d8c9a3912288c5111bb926f6188831313790b2e14782ca9d631c2c7584ebd87920d7a75dc31317d1195e298865716610b5e30b82d70d1139d621b8e749d73122c2574e7580263a3a642c20704f107de0fb89d3848a274a26cc515030500ee27384c509b2321401d4191832239d275bc0df1646139c5aac11b156d22fe402823f117d2096412899a826704cc5aa4bf197e21d520f8c61703e1379e384850b1bcd18be28d862e9c571c247154cb5996a1c1450f4eb5863e0a445b14eb3858e1d020bdc17b02f212ba758c3131af62a52757c20f067d07f63b888cd03fa0cda756c32317390d4e1a8835304a2093c5e14eab8d8616ea754c40708352d1e36b85a10ba229a201ac03509760fd45a34ea7812a061a752c6d70b4e3a5a731cba901ae398a751c7050f752d8638881610a962d841bb44018da61c6438d840097632ec419f4ea1820e03d444d4e9f8c76189c4234e9d8a16122c4ea4e9b8b3a1732567c6f1159d3a6606b88fc9d2f00d471845d18a461742587c0ef161d3a56132835c806f00dc1f04401880212ea749c90511e6307202cc0fd00b13a2e3798e8a9d23165c2dc888f0e5903ee07d8233068d0106020803f0ba53a3e0058015119537de46e8811033206545b083529bcf122c3e84da587d618ac6fb421d89120872676c0e719d9344e1758de688ab1d8422a46098c421822677c6e91a25176627285d8808f1be402345db843e176a501c6ff140515de6778576843b1adc10e4c9180ee324267dc0771b492c4e3708b1297370f7c67d46fd8dfa2e6a1fcc49507f1182638986089b631b8c6d848fd80ee23f25d4c761175124f6375893c974f082c5d344618dc21182349c0770d252d163b08b44918b01dc46248c380ee230a71bc6ff1c6d04de29681368d6b1bb435a46618df21982616c6f518593a3636084b29d171bf452b4e8981a60c5e18b83389d0f011409a808e9d0b0c6c1a94b8b8dfe2e2a591c311164539f63ef825284ab079c12a4e6587b20f7c2da4e6395320cfa730c02d05150d9637f884306c9391629887369bef37dc2594e3d80c205721edc3db07be1732715c50b0e59386e3348c3a9c2b18c4707c66918c1379e103862d1bcd3836114897c9c0f165c6454e01863237526fcc0f112b5310e06e8df8900f037c27585131aba21fc0e08c43100d15de3bd845b109e15da6fec2c50b9d1e3e27585810296027421e847100aa1e3c4274493919a124c1834df9809e052a6f1c48d060d37761f584b49b8b1afc19e4d5d94e23572693c3171a4d364646683368e1f1c3c2a1874297f72fec41a840a9b1f0c9c07683468a6716842994d7795422a645954d6f892e363a0afc15f11c12cd607383ef166a2ac425a4d2781a6349a59ac0e7166935963348c829ac703fc6e28d709a9b28043828cb2962719a45894d4983ea2dca596c0d31659349e2468be89a27092c62b4d03849624ea64bc7111ba930be1068c2e98fb0884119889a988702742c041378a5204da1a7c0e514fd048e01e803f069d00060008122985f0fbc2dc4c0d88ce38725fac211067d2f8e2728a2c96272a3c46e85cf0d76329a216c42d09a52c3e07e889a8d8f1e8c3634a858d7e1aec5424ac18336134a50ec323025e029424d847a88bf117c18b8ddc942b14646fd4a0d8b2e349a4b6c1e10531029637f812f02b2055c05281a48a0b150c282474b8db601e449446df8eda1f7412946b398fa3532329ca7114fa2c3a184c0430611176e3298ce28bb314540728c0c88bf352c22f44d9807a01045fd890e88bf117c19b449b8dfa383223dc0ed01f6226a22ac70517c508a610c822911350fe60978d491b220f8a133c99d072625720a7c03f08a9030632285c680ef01dc36f8a1d1246251c060833314ae1b843748a65139e0f04097836106ba1b5419587571ac609b42b08b7f011d030603b8a1d128e248c36f8a1514c6340c53280c103ae07440ed81c9157a2cec4ad8a450d0a37bc61687590da21b4c3918721081e158c6ea8ac10a7e14640d986df0eca2f9446c88830afa) (ReplayFast.packedGroup 6 0x46c06f831100ee21644318811101e1e1470c8355067605240a38191058a09d400e839a887f01dc1898711060d104610182eb067a2bd415b4129893a04a427043f58a321d947704287850e28321bfc71106ee2d8c0b0816313d108ee2fe85f904750d9e3b08d8316890a1e31b87b4847728ac2f38ae114aa08ec14380c70be626d44bd8c3115ca27341b48c1d11e6216a143c23b136a25ec52a8287183a3272143c23b14aa204c44587010be61b345268c31097e165c63b423b946e25ec143823b14aa0404530839114be2d14470888b141a0cc62f98a4c850f0e344cc423b94861c0457285f303b61b3411d89b501fe3b04142c417097d08ee52689cd1d2629520f1c0ff02ad062676b802516c60ddc3a0860703ca02c44ff40af9dae00941d28b5b12762d8c3a080af03c62812090ca9f18b5031608080c50312298c4db8121047626dc71c8ccc8477273c1888923018e29fc4028a751036235411d839f16760eec23f81dd1baa164c38583750a06174414686950e5d08ee37a8923185a38442e8840f16822a7c5ca8dee8243062411d80c5094604847358a391bc21bdc2ac84df082216440a6c14d01723552090c923024211fc239841316760a142c4858703b6075454f87590d062dec6924285824211cc6a8840f08fe0a1c2098a57136e273c49180c716760a144be85ff168e0cc417083d68663092c1888c13182a266c0fa8366850b18044db8a5d14c6031c25185f71c4e293c142894715fa165c18880771436248453f8805101629d44088a8111aa0d545b98e5d0b6a093c10a899b070a37543858eb10e5e10fc5dc428581f22c3c14283d6850f248c4db8e391cae25f44a38b3b01f22c3c0ed8d5107ae103c142c285050e0bfc32c839c8243131417a8a57136e273c06384a3024217dc7138a4f0b2e0cc420d83e9097216d42c98893101e29fc72b81db128d0cc64db89cf0622248c0258067051201944a38e5715fa2cec77383d68243131417a8a57139e0c4403b8a1b124227f452e80c712fa17fc71c824b07f6106c0258a7f100a202c408878106aa307413e827f0242047c17782bd19f108ee06280c708fa17e44db89cf1556178c52b82f50bde293c2fd897d049608ec4fb8b5d07d2202c71c841b0f022fda062c0c50bc603142fc8331073e26dc4e78a570bde293c749837c8663031419889b7139e295c2f78a4f07ea174438f86790eaa1b341bf84be87eb130c1bfc3e904760df62fd897c8663178449186f5185a38442e882a10985031608080c4865f1b6c73a42a187fa0fd4597429f8e3e34ea062c189089a298c4db8923139e03146ea870b053e3544564840f0e3e30b452b82a11c4e293c2cb832f0d061d5436684bf097a0fa428187b50b690cbe2cb870b062201dc62d85030e5e233c46a8307111a121c56b85b485432b246a8840f07f62d1c5eb84bf09320a841ce429f94c61c2c4db892303b6075454f894712b6395c06b8a95101629d454088d5053e0fec26185d10b0a1a0c3ac42a19246193214fca631c4e293c39785031212130c6f783e9131a295a062c9b7139e0c4403b892314ba11342518723070e256c06281db153e251c6f78e5715fa035c52b8339100a202c4088a8106aa092c4be85f7149e39741c2899a818b0e146a88ac9081e06240628d511592103c1c3895b0e46248c14f87550eae184c2ae82a10db60cc41978c47097d0a8636e84991ad50a7e4cd8d511592103c6168a570e462d3c4e783110d961b3c3668381097e24341f483fb149e10ac2cb82110c322c643a680d70b22251c20a8158818b30b452b8723169e273c491837f06fa0a8414f86170eaa1d64366855d097e023c1f483fb07fa0f8452780c5047604ec5bf897c8c9b35cc1b3444d82021132323c6291ced11361e1839f136e248c4e78b3b153e11fc6a3859112b6156451c83d513c2251a1eace5702363a620c4cb9f0a5a062425e84c30db61b341fa8c5907aa29e4305875502020f0c1e9892318b50f565cf8a790a5a062426184bd173e0fd436d8c5907f6191c4cf8a5307d20e444dd8397071208444af89e50626113452d85971632035c4a581db0b2610540ae41898c9a14b45cf80c70cb60e440c48a61137629e41ea8389072a10dc4f2899f0c860c4c5298211067a202c5408e5d14b611362f38a6487ab14b42268b4108e612ec6cb8e08831306242968a7903b62b2421b860b03b614b4628858d0aba2abc58e813d0b2611fc613815b167610547658754831314b406383971db604040c484370cae0f0c1e98a1118b506261cb81890a5a11345a084731d9612ec1ea81dd09320424002802d19d6106c6f782f48caf0e2453c86570c1630b458e87551d960fa44a38e57136e186c4de8a4f15ee265c19c85971636202a77bc59716312bde4de8a4f04222a844058a8115ee16ea77ac60b086d195e29686570c8e10da3fac3f105361fd44194d6f8dae16a401a465b8a5a125c5348435085219345cf8a79072a196a326c52d173e29e4326863f1ade10de21b80150016004c1f083e5097535be296847d0b16155c2fc8a6498b335bc25e86cd1ce91b8e31c82b7088616f2216c6e3047e2374216437b86f62a143618c589de719ac12485d49de30bbc13f4cf58e2233d234ac61b0d293bbe10182789ddb1c2c1834eeb8ec235da774c0d70471171644f8311101e)) (q (ReplayFast.packedGroup 6 0x3602062c0a91452196c4d9803101ca255c0628a57018e1bcc0e741e58cb626cc01880a9145203941cb8956815300c40638a57018a193452081db0e021ed40ae4031818a19345208a570cb626cc5798a4b04220aac001869514aa18b45f384c50bfa25e4175870115ca04144e5836910b6201440588110f022a0442a8281170a012c1f48ae91c3a043c2338ab31189000e52b88730006196c4d98a5715ca272c51a897906d20e544cb84d510162154540878104062b842fc8a5505d62e3c31682810d460fa40258c0c8007295c2fe865b1366193452080031452295c57289cb018a1c0436681db12f20da4018828502b900c63268a41018a000c5148a570e0229640808a5b15ca272c32d89b303b6031c53f8a7511aa30942818d7f0b25000e52b865b13662964144846705aa2774385803100060b843578a55176e18a43188a4b132e17d4572839312f2272c4ab83691d8d00c6385872b155a255c132839314aa265c2f686371495000e3268a41018a076c1eb839f05aa2774385865b13660c4c23384a313ea246446788db1022206c407837706ea0a3400189970726255c072816317de07d40f2841915d2057405c810d003200c415c861b0d5229546978bb7057e2812001c39f0cb626cc18980c50c9a29040ed807713ea246c48c828f05220edc06380e701a6055c0ae8003021e02a43f08c05139623141ac836904a90ede32d89b31afa2fbc5258203169d0b56062864d1482196c4d981db070e0e144ab89970a3e039416a83d70d660ed439689cb11b60c44763880f17050b5623382e10d5e2d0c52a428994b203143268a410946076c2c985910a0614fc16a83b7070e0e1453b845107ae1bb414480a7011a17e418744518cb626cc03b839f0d660eec3968b3f14b50ede16a864d148203140ed85930b2213dc29f850314b2196c4d980771236277459388cf11b6204446e880f076e055c08781ad08a20f5c1cf8c1b14b60f0459d89cb00c223141b4897888a3277432d89b3123629bc212899712f22a7c5c643b793ba03143268a4103b6196c4d980c7005a062c5f7810d14ee14f41ce81f50022113c22883b705fe2bf44bc43b787ae342415c42d58c9a290406281db0b26164427b865b12362ba40ae81ad0172062c0868a770a7a00cc018844f076e0e7453783d7015a0ae416a808e876f193452080c503b6164457481ad12361bb41eb80ad076d1bb63268a41018a076c2c9859109ee246c1e88b7718e62f9c26285690e46362226ac65b13662e341c489dc88c70844755429f8c6e1df45e68aa2818b031452b4265870e0e4c4c689dc82431c2c23140c58e9a2b9406285f914a903160628a2914a6135452c82710d16048452d875f04c904863268a4112ce135452c891b0dda17cc09089430786147c708829f12ae281c0ea8b40818b294c32d89b309aa29644b589cb14fe29d446a864d148217e42f98a55149618a46dd80c514b5259e281896b0cb626cc26a8a5914a617e452a8ae5139629fc2f98a4b1cda259a4a1ca5514a6250c32d89b3149639b4314877d10c925ae4a1865b1366037c51480c70c9a290406b89570a5e130c0ea84130b2513563268a4114a6250c32d89b309aa28a457289cb0712277438086cd12d6041456a811b074a031c47e44d597ce2b944e585fd12f2250c32d89b301be294c509891909ce12241c489dd09aa29fa559c73b0d3d294e5598a568c9b2bbc32d89b30c9a272c1b48a52971f196c4d989970c5a2e125b0c067025e1d6c58b8abc95df1a5452a8a3514ae2bbc52c876504cb09944394aef871228d45778a590d2a29543b2826514962bce2f98a5695df295c57989dd14ae196c4d9807717ce0c4c0808a5b15de0e542a38997137623a44078b6083130cdc3888188970f11b417786a2912323644488b8e968b2a5c5e348738be6292a132ca550c522d120e7c91b03a2073c0ae8157180a0174093812b10e6023c195826497070da44bc8e430bea292a5b0caa11546292c5a7c5f512f12d1e2898b2684cb09941af4b458b56196c4d989791cda0dea59ec1d118652c6e3bb8b1b15b12cbe37f8c0e9637376c6524afd8be639b257bc7091d392bd63188dc295df1a5452a876315bb04143804ab39286196c55989b29593100439b87010b822f6a559c36f0e992aae1898336953f0da45794a799d161c02023c30b18a61be45bf8abd1bca011a529c979146b17f452b4a1186260de2249c07709250c9e1938aee93d31c24283872893cb18c44c449e185d608124ddc71115b926363858463132d252e0b187a08ccf045c0da81468cb7199c4a5869514aa0e344cb839114b20e3c4ab838313ba19344e583a50cb629041fa8b3d1689196e32d81db0d2a29541c88a590ebe0e344cb863107062774385864d13962e1c52b853f0bfa16444bc84671a411ed636682848cb70e4452c838313ba0e344cb869514aa252c32d8a5b0c9a272c1d286311286295c18c8dbb119e20443da8bb2929728d45708a568f6b0db43a6c5fd12f11ace385870513ba0eec52d46958bf2295a333ca5b0cb7040452b46598b36090c14887a48caf145458f464d95ca295a2e8c2071da116261918011024e1acc1b044b987522d8224ec37715661caa226cd3919c50e6e549888b040e2e0a19dc88b15262e4218bc0cb062d09d638882950ccd045608a8bfa803b) (ReplayFast.packedGroup 6 0x14c4054447388e602a2297c52f015114b629680a883ab075405440358da61c6438d8034924f286c49381011445249e4938a0f1436116403b85f9142e2ebc44b88991116238c72e898b072a287c3af8cb4924f17cc50d491f920a323c67747e98b2e3612395c7e9109906460c88e2083270fec0c946198022002408441e98c52082c1bd4137989a352c0738d90815304dc05489d8826f291448f8a43124e04dc3938e05026e1c2c30c89af062607a44ba872b1a5a17cc51f492782022912491c245106a339248fc5f91489228e5e688a28e5729140f489750c321cac4d743dd8d2a097c5cc8b1683d317f452240a9870a02a2057c3130e1601dc5938ebf1012233c408881b11ba02ba054c0a9135e186452240178b2e18dc385851f002e348c5de872f001e225c1f788db07ba0a440ff81e8802f2a4c53e851f002d246e674827f00a21dda48cc26d06bd245e21d83f11dbe11ba488c3191dd9240e0eb8e3c9203031c6be48f785d6383a478c6d506c109961948ebc815302a44e38ae5148902a64c980a904ca29122f6c2c90ce5099609b85fd12ea2ff44058a810bda09945068a3e914303946b640a9948a264c52188a112ea2ff4175880b150223c460980a891e304dc4c988cb147d168e2d183e69143264c45085f5147d228610881371486177455c88a09197283429e48c58a3e1cc2451c77d06791bee01b84be8c3314f437d81370c320e344c9863105d6383c450c10114912216382863105d619a43af89e28e9b0db468146198bf2290a09bca47026e27ba094c40d025103ee19180fa8bcb0bd43a941378e9a291201ac13700690b5638c82d50bca186243dc0371c9121ce75a837e90df1b3436d869503ae0ef417c4869890a0f5a023c3c1008d21361758eee905304ac1ae47ad8256023a3a6ca470be628fc3a6839513251d362fc85fd15ca14f45218975138e1d2e1b48d408e572b941b489c68dfb0e9451246fb8bfa25d2349c0330211180e19a85ab186225ec50b891d0d2625ec2cb8369066a16ac6188a17123a180c42d8805101620443c08a81185e1bd2301c97b120a2014301880a8deb092c1b4831100ee0d5460e819b170239fc15e809b1d01180e4bd8811183a2a3c67782c904960da4188807706aa066c2cb83350b5630c450b891d13f21e045408b811cfe362c2dc8c110136180c22083071b262fc2349c24b0b2e0da4188807701be1a4c42d8d43182a046c08b88051016102454787811076377c73f80510ef511562a3845488570aac215423b94ba08ec4a246ef9d66230a002c00516c1011e00280468ddb001476242a1800a0a8201bc005006d1ace0028e8e8007001400146af800a3a5a354c0051c7d1a560028abc884b00142124431800a10c2344c0051c611a1e0028d1e8d0b001468641c7800a071a340c0051a8917fe0028d728b9300142ff45c5800a232a2bdc00514dd0f8600283e087cf00141f34433800a10ca1f2c00507c9109e0028426890b00146024405800a2cea17cc005166d095600282f883cb00145bb4193800a2bc2047c005011d022e3a5812f1c1502261b48a7e810700f43d640498a96064c2bd404581ae35e2021c0d714fd00c633f83c30eb1005e5e3872e801f1afc3628bbc800b079449180050a7900364298e1e800b0014007800d109a00c412580890106248c024887b0116228c0218045002e22145738254802f0014007800d109a00c412580890106248c024887b0dd60da420285f90be6005c437846104161712202c031000a003c006884d049602240418923009221ec04588a304ab22842f9811b09d221bc42b82548113248c0078005001a04044344049924601240228ace8107248c0448005010617cc20240838116248c04480830092010c20d85f90909022e0f2800f000a0034491808b04ab17e400b408b92460014007800d109a022c43485c910de095429e45c98be6248a12ac031001e0034002804500862ba4450836d04a916262e4858885af172416b467d8b923222001cea5000519de6eb80028937126c001465b943a000a199c5c90665193637e800287330e6400145ff96fa000a2f5c6fb000509ae135800284c30984001425d84ba000a134c2690005103620680028bd31a1400145e78d02000a2f2c6770005169e2d380028bc71bd400145e18dde000a2efc5e5000517762f480028b4b17ac001453d8bce000a26ac5df000512ae2f1800284df1724137426d8b9209b2228c5c90d110ede2e4868685eb19f400142d58b4a000a15cc5c905e90a262e485fe84cb178400140a98bba000a044c089015107962fe892281130224045c101124502260f2891f0852248c04485e712350226018892b0dca248c045808901060124021800f000a0114006866904960a244788ae9114615943b185f3122e137470f89111132151c47189bb1c9a0992144c92b124600c41b682550be6245a132c9030712249a12ac0310496387c44f87eb1032022c0448083001e00140068c85127620a41c2890283cb17e449141cf95422a0c72e40c58a163ae2060c22f0b420302054c9230bfa23da018c90115ca248a001ca570bf200c44cb8003072a02a452c4031800600c40f28a5914ae17b4054c70114aa1d7c08240318cb626cc5258211006202a451482ab03ca296431b8a57146a25e406289cb06d2241414f880b0956))) (q (q (ReplayFast.packedGroup 6 0x37b421247ad8d2a240c3d68156947b28dc51e8e1f14652e2e27b8562970b2c3c5164b838a3e31525becde90b912dde4db8dd514c6389c4604b7194ca1d7c5314b6194ba1d8c5324b5585160f740308868969f14ac53447bf8f7e05b25a2c1d90396023a5a1c49907c92d0623f808e967f076423f80a8967711fc2c94b3789320ff41f24b238b2e29320aac0fd00ba055258dc47d0b252bf617d869495e7076c1eb442781ea041c2134af1818e390a559c63715652bbe10480db10b52ba633a869e95cf0c6c74283510226090c3b64ad981c60fbc7468c2e95ab1a540ae477d8efa241255ec76515792b3e275851301be2efc35f8ba3178d2af61b784eb0a26037c105862911222d145df4ab786de25ba106c20d16e12ace108837a955f01dc5ee4aa980a23bc2553c0110d5d2a7e37f848518161a1a54dcadd14c91a3e233868f1b512a2e3ad812f0ad715ac0d240298052009c19f4a7d8a5a1cda52bca57145529ee5f88ed9170129163b281e89463215454085bd122e1a8a209c4130b2528863348ca70d36279e29f84670b1509d651685f304e9275e2fe897082630efc098835c8adf155c2b7427584ea28b22adc1cd0ab602a2224c58d089202a239ec5310e6d09d62fc8a45145a289c1c6898f145618b448589e714f628c43af87050706275c09088cf11b6235446b8a8f11ba1fec446837f12e217742cb86691572383c5d78ca70b6a09d4697821305da10ec633891686ff237440d87050ebe18b410382eb1a4234d46ba8a211a0a07ec37185bd18c21b0c36080971962008c3a18cb7140a0dfc52d850f0e7a13d253dc101145929de4fd84d294df10941eb4a5b82c6059450b4a598dfe397a52bc5f9145929564088a8f154d095612a86b094a70734324c1dd011d0d8e1b186489497120c0544a418ec22902524c1e505fa291e095836106ba0cac1364a45872228ba521c70b1535290628c8808947f04bc0ed815b011628d60318485173928a6385828692af125c2918a688bcb058c06481828adf178c2f2433987e220c4420423787722abc11b41c38ee21dda04cc07706260ce4402881119be15bc5d9895714ce0e8404c81c2834f069c1eb491b8be60d8a22bc457123521ce22b88728deb115c37a4a2388ae2c6a0a7c457029d007622b801c943f115c771487188ae21c22e8c4570ba10dfe22b837e943b115c6464a1b88ae3a7a50bc45714f50d4e22b83529427115c6c94a0f88ae2e6a3d5c4570f55087622b821c85e3115c1784a0988ae388a503c457198d281622b8d9e93f7115c5dc460588ae18121d8c457076127d622b8c7093e7115c6ad49ef88ae31ba4f1c4571a1d070e22b81c28fa7115c3e949c788ae333a088c457022126ee22b8ad88ed7115c3b5406b88ae01aa211c45708451dd622b8774905f115c417484788ae211a3bdc4570ef51e7622b879c8f33115c3cc408188ae02023bfc4570efd210622b88408eef115c3bb492988ae308238ec457178513fe22b8aa888ef115c54544019c5228b21b1c9e308020e444e381f5173e1c741cb8dd5145a26dc4ad831301ca0cf4402881106c638e44e78d0309a90d8e26a8401072226dc38e8dd50626271c0fa839712b628b4072833d101a2a5c4028a8f0e321c6c4f18271072a26ec3998b9f0e2e27cc03b86d30bde29743348363048227bc2ea83bd059e101c49483d7147217640ed43638d921b541b18b8b06be28e427f848507a6176423b858e93e710041c889b70e3a375418989c703ea0e5c4ad8a2d01ca0cf44058781100a206c1ca899b13c62e7c36486d5128e115c1b78313124227f42f78a5d05d62134102828104820914028835f073e0dfa4f7c1eb04d911e623c859293c717dc4be4235800e004411a49dd890a0d824ecc319074a092c1b689f2938f17cc38d86d11bfe271c61449cb88ae0c4c4078821067a0ddc1ba8eb5041e05940b189fa938f0fdc2e34951811a2542110c22101ea109a200c5f3185214d4200410982ee04224ddc015184526ce2a38ca6935f11fc20d49a78aa6115c43b8875106e20bc2048e9a88af115c50d4997839a023a096c06703b6056c1eb812d0849249e23f81dd01511b9e191821904b6210c1b18485084a01941454457924e2b8450485f90be614f450b8a0f0dce115a493c927143e1c04082875f0bf2285a3f4c52b0b2513f60ed815688bb13dc27e84ba88b3120c2024457924e287c22e845908ae18a43f44927932e249c1c889a6932f14f450d499383b6164a438c36d10e10d4e3748352803b0dac00e43d5866a0f5214fc203053d22463148890893b1c2c24e498d8e223b5a3a1c7110e85262e1b58b5492f31c2c696497586d62ada32cc1ff0cb11b7e01f86de92d71b946fb48858dc222124b3c36b1dd1234e1e488d292af0dac75b49438dca33d2495c36b164516463af8ea28ad7021c34a41df8ad6077a29dc56b0a7515962b585648ac715ac2b145678ad6159a054c5910151163e2c780a88b1b1634054458b8b1602a22c9c593015107660ec80a883bb077405441cb839602a20e6c1cd015115562aa80a88a4f149c05445258a4a02a2291c5230151076e0ed80a88907120c05445878b0e02a223fc47f015111f623e80a88b0b161405445838b0602a22adc55b015115762ae80a88aaf155c05445598ab202a223cc479015114ae29580a88a63) (ReplayFast.packedGroup 6 0x1be45328a630e0a0d7408789b7128e1bfc51c8db107ae266c53189471472139c0ea895b1c9606343188131149d032e37f86f90d921b341ae89b707ae068c76183890e6e17ec6ea8011133629740a98a4f07a2190c28082a7076e159c16f8648806f03c400389b707ba10044be8551006e1d72061c211163100de6f483291baa17dc02f85fb149e0a2c52e822502a6266a003c0f112fa15443ae83dd128e030c53180cb06ba00dc003832d065637a40f6813510f613041eb853903be14b20f6c32d06ce0d72003c35d153e0f5c761835f0d9a0d7405c82230022001c2fb81ec806f251c065835d14c60214032828b0bee00dc1af86ff0272001c00881ed872a08f201bc6db065a0cac6f4803703d9089e0ee83d68197298c4db82270bf626dc1da8dd5078229945318a5d16c2098c06588e9101e208463183b51baa0f04532848501220e7c531892113fa319418980d71d5e21ca113c3b51baa12140ee852d072e0e544ad899b01ae019414581eb14ba054c527891b0b8629f2061c0f1136e25f42a8875d07ba030c113839f090a0f041da8455054a077459d42a593360c0428c82a48603266c1808091086111561da83c1133612141808091073e140c21885030782299438283b51baa12141df839f00ee14ac29181dd081e115459388cf11ba032c3a08a5d0cc6120c60b4455860237a4532875f14ba120c32080a904aa15a430b8613112a2d32218cdd5062629943828de90e4e01dc4908761164e233c40d88dd0e860dd463d898d0e822fac3038a390102229444a87f312da10c2113c0c31336089c1af8e6f1bd10a961c9895a844f26dc061899b070a3754189835d128e1b341c9895b01ae0a9425f83e9082e0a2c0fa82271dee293a1b3cec307ad0a9630c80b911360894730426589d21152115ce4f024104c62f88a5c8187030c62440cb873e0f0463c8a64818726dc2518077128e24844fe85970c6e030c51c86ff0e8e3754189870b02622224449888d10360c1c40788d51afa1cbc06b80db019613cc24987cf0f8226a41488cf2826326dc1088b72818716ac15584c50262030c1cf83c106ce2992061c35d07ae3b0c05c80c3000e004411e8223850a0a2a098c2ab0e4e04c44db821114ca2ae410cc5fb14b904c61e0826507ae07541ce40f192fa1d7466e8a6501e207d4111822b1c1a08644cd8a4f0b2e04c45168ea109320e0c1c88dd514c61c4431b82a50e5e23544468ad70b750a9624c8503154d04c64be80f11c1a225451c822b149e088c4cd8cdd14ca0f744a384e709120e3c4ad80d9026106362738e2e82630e0c1c88dd514c6147c3888e2c81e30c8c4be855107ba0a2c0c683470f5a03c4016810b026202e458b8065011d06361c88cdd064625f41ee801100121b9c36586ff03e60e341a38383071e042c0c682a5011a04e458b418d83c200442a8897d05162994308818d09a62c520c6c99b0dfe1b2c531855112fa0a2c3ae83dd0692248409c818d082e171c2fd8a4f14ba21a45ed82ed05ca140c3bb8e7d153915464be83dd0eba210c17f899b061629744a38391136e312419a8e5d0422224c1c4880f0aa23752421c86f14ca10941df82fb14c60bfc4cd830b14ba0b842fb8a4f10862d4433083231baa26dc3858867042228642ae4843877e210a437c30b05c221a65318a5d1c363122433ca5d14c618c4707861514c9210e0d686148f5b3a8468e475d8b4a25f2260cde9098200cc7304551936e0c4c19e80d718c913c652789b71baa0c4c03b8a650d1624844fe8a6316e213c46dd8b770b36233c06d80cb103623743b8898d0e861dda278ca4f0d16298c7138b710b6e223c53944d380ca1212258c5d901ca2cca1eec00512f90f46328864300250f1e2ab85250b1d0d6e25884f1105e154217cc16502c226ea141c201150d086e16b86f90eba313c38f8b9283d7120c2c9415386262eb2075c1db1865011e0ed815c800b17f402381d1000a03e46194005808e09c4141835b1c1a26dc10d8a4f0b4a165c0028a39145a12240a980eb042e17ec4cd8a5d1cba22240f583c1076a299421f8dd483d71694138828306b638344db821b149e011c516815301d6085c4cd85fb14ba3974444823f000a28e42448333162a0f74421810f17c622942694153967a011e138828306b638344db821b149e16942cb80051472019c0fa895b008e37540a98a2d091203945f78805101a10fc54b8a650bb20f041e8415384e20a0c1ad8e0d136e0c4c10d8a4f0b4a128c0a980c7170a085c2fd899b175a29720a9c28306b6086c52782711c1a26dc2d28c330f5a240c0ed886f077a17ec52e8b791bd2226c4a982f9042e29945b088a513361c4472e8ac5194d011e1ad828303d600dc44d804700661eb46e483c6808f0a0c1ad81eb113608944cd83b512b6086c52782711c1a26dc0028a3900ce16945168c0902a60f7443385d914ca217c0238a811cba29720a9cb170d2a054a433c005147228b4244827105060d6c70689b70b4a0ccc08783dd17c6151c2ec886709a50f7603383d183b62e3a0f5c32905060d6c10d8a4f03ea16940f585fb1d7a0e2452e8a651572298a1adc127162e1a54414428387ba0d6c0ad83d107ba018414188689053019c0ad435b87a2097c1ad43d196aa10941e8882886b704ac1ad8b7f011d2bf62a38b1287bb2bf41ee4b8f87ae)) (q (ReplayFast.packedGroup 6 0x8ac3af8d3087270e4c006457d8cd202822b6c62d0acf0e5400645618b2e0fac10e455181ae2fd22a1c5431b19145e2458a1689e70b246fe4253858a094a278c7111042272c07084d38e220ddc75a8a5a899f0bb45b744c195ca270a249c3350f8e251a22ac3350843395c4a341978626108414a871314220dd40cb876e88631bfc11e4413800e273a201c2110b790ff629f8b1287bb11b40df857c87a315b434d41a183720eb40d043b78a322c7a1bfc0ff00c62b521b3c52b09750d961fe8107097d0cae529858d0b2615745a041a1822e25ac2a581a0863b03fc61943018fbe1dda177c4a7060d009638387091081006e00d802504f90b7e18e8e7a81431a74050869a85530c746f142a78d2a0c243ad42a58346023a141c4950dfe30fc37d425b8d3a1a6c15e80a181420bc211ec32b089508b64838dc708be36d442040318062294c2c74227862e1b7c18a8dd0844b0fec24a8b0b097e140c0638ebe834f2cdc26141339bb62102006c99b034e266c11281330019086e38288d1197904ce570899a801b2c244b08133001a266c4c884e90a7a2b943808985020a046c12588568333092c557413393362b944c282270d921bc40828991045a086c099899d072206644c1421b933604cc4ce8ae5130a089c36481050de22644116800d07120e444c38983074a24f410d898e845b04cc4ce800d14fa0e244c7898707220e9449e8982844f1c044cd421b8ca2086a099c99b026617f42f9853d12c208f44ca42238e0e1994154400d9336069c4cd822d1336088c006898f16121c0457285e1130a08944b088f90b2e118444f889710321fac4458c2f044e0e444c142278b56307c37a4223844614f44cd4223844e2654099899d161225844cd8223047b1e5c4cd822b045b04044cf422b849618a4382875f08c22a7454788990a0622c44718a20844f17cc4cd42239336088c112c5f31329088e4cd853d02662674006898f0a262674584896113362b944c2824b153a2b72099c9990bf2266a006c99b034e0034099899c8437190c2e084cf043314a45bd413393362b944c28b0912c20404380899f0d9217841c88983043214b453e8ac9026508661b487631a222892006c93113362b944c28b0912c204043808ae1133e17844c887050ebe19a412582191a6217cc472800d1329086638085e10202267c0ed85f3132a2a74281841317b507b654c87fe838f1c143dd88cf11ba2a3c33486e10b2e386c6988c9f05de27ca0d3c5f9133106660998b0912c104ce4cd853d132a186c6c58893101e266c4ca89050f2d03c62c888cf11b623543fd888d06fd016e38585b71112224c446881b0ff623541bc82b502fe1cba01cc75f045500de037806d002f0c64439400792fa001c00b801904821d741c88a6314ca31240658218802f00644be800704b6097c12085510eba0f744a383c1033200dc262813306ca383402d83c10722298c3d68a2d017e13ac191873912420e34342899b0706256c6ea80d90072005c2f88a4e806f06640788085003225f42a8800704be0f0405f8563070610d45c980370431066600c897d07821544003825f06462d4404781a307ad03c61be808500321d744be83c107221544003825f017e1ce412d83dd128e297410d8037098a04cc1b280651c1a00e653187ad145a29743b28039168e2c9201cc51309d61d944fe88cf11b6235446c8a8f0f9a21744418039018e37e45e48eb9037a36bc35b84d90a2e06644d3403991aa217446d87cd09d60e3c4ad80d9037a00e201bc0190eba25f41e0839114c61544003825f017e1d941918b5107ba321c0f68dd50e1600dc5a98a4e806f34cc0fa8d1c803325f4003825f0aa21d741ee8947006e28b407883c10bf600640d380bf038e18520f6ce3b0cc1071e04285630e42097c21a84511639069e4be800704be023c2a880f10782069c4be800701e217ec1e0825f0c29006612f84950032023c743856115f5006604883c106ca006452e89b70df224844fe81c705560e541c9838514c6256c6ea80d718720f5c29f855903661d9428c8be511b6236440787cd11062fbc2be85f708d20a0c52741c7810a096c12f899b0df20f0461f836514ba26dc61c83d70abe071c0b8895b11a6035c6ea839d02a61c5c5278b1d045a100c6ff84510c26171a078c97d0bf603c209ac06f026903c64be83dd0eba001c12080f114c60e5412080f114c629741cb8389133626dc4ad894701ae07b46ea41318b7e1b72078ca6514ba3124065c89d0b2100de4db8241128e037c01b8a630bf629740658a65026237540788393133607b60a98c4881e303c45314131870e03c64ad851f153a3122065c5fb006e298c4a389b701be097c1e08a5d0c2a0f5c29f81b3038e294c4ad84eb0a261d9462a887f154900de2fd8a25006e251a05fc227132e0f5a01bc9b701be04c2003c5510eba0f744a3897d01e226dc0038a2d080200dc05f83b51baa032c2fd8131989229744db815318c5032e1da848501220f042fd80650bee29741458e2703ea13c205fc94706be1bfc37c8a3914ca139c24480bf070a37541ca8a630726256c5dd875f043102fe1af86ff147212244a384e70df2299405f89b7124227f44cd813107ae032c0d985031be20e5c1c4885910c6256c6ea843f101e1f342cf859d17de061c0c1820f026b01c452d413186be) (ReplayFast.packedGroup 6 0x37124afc0d7126d2576549813692b7147c07288a2845b29c4116495985d6080c69f41d583aa24da1c7c38f126d25566ea820b155524de49b895a92a7123c4dd494f85ce095a163c2c70d3a0aec15e88c2929b0774525444b8e0a26ca192c32508951ec61fd80ff16521ec2317cb43097d0dfe043837e846716dc2da821303fe2f02110c233044117ae24a85ea826f3a24715862f1b6a04dc4204937926e2574080895f0bf2256429e86690dc217f44a68ae5129e254c1258c570ada225c548888b0e26362c1154937926e254e2f98954926f17e44ac85fd129a24dc11587130a7a2b744a8c75f1a2524de2f989550bf2256431485fd129a2b944a78369062224ce73b853c91770dbc0f445f1862235da1d6c6690dca1c14125836d0d3a26941d688b111760eac3898a8f1d92203c3f5822b0be22bbc554871c925718a45e587ba8f47081c31b833a889b087c226424d849a1e8a45fc8bf125506760ce855292630e94749492d8ec22ada48cc311180626f2483c76112dd23f606f851f096a2ac449548f98ef6286a04cc0df06d60262469ca91111234d4408873b192523462fe8976914b012c55a45bb8c6a0fac28d8dd30b75227e389822a913b035c50a489989d2225606b898a802300441968918911f1d8456e48858a7a17cc59140b381661ea243dc5fd000d21be3ea897a90d3123406884ae90cf0fbc2b040dd87de03745d041a7834e12f23feca931116165c3148da706321c2c3fe872f090e36b2155c8191b1d09561558ed2801b0954006485796d60032428c2ab12a108d6155823490870aac67f483985563b3240cc2ab151907c615581f08bb7176c00645ff8bfe00322bdc57b0019200e5a5800c85ef0bdc006407d855601f232ec2ab0cb91916322800c8cbf0aac32f42ff85fe003203dc2ab00f50c3e155830e8cab1954006439d85560e72320c6410019085e10b800c846308c40064303860600323efca5f071b29740808a2b14ba298438287d512f60e34380800d071e17844ac851f050e0cc227fc9e306ed0f560288cd685972a3c68082e3049213cc16542a38912036418c834913160f5453381bb036a0e8415184fe8fab17f452e47cf81ae0dac47e46c995ca2972278ca5d15ca297419889cd0a7a17f4301434d94ba27e448e86250c6e18e452f83891baa0c4c1cb8959069a13c41d28c9c869b186c52e863714be0e246ea87110626084403b83350f9e1b242f086f10de6165c51b89cd10a212241d28717047629f470b834c8f9f1c0452e429d8b52096414e81f28d9714542a386ca8f5b080410a89fe858f0b1c16488c28e57067c6b043e187c212fa1cac70d19e10ac617582e917e10abe385831904962e244098817103a2a4c3c083750e5e0ac4157827884130c4410481f9066d0b7e1ca87ad0e56003205cc15b01720572104c311066e29fc10482de83271b5c5bc81928037092c677820b113e203c40c87eb003627da3e0c2751355006e00d86f4889b113400647b181fe2f4c37684be8f5b0e54551800c8f2f0204401422d952608b216fc2df1ad11dbe38089468ed30bac6c347458c5a2622351c2ed056d1926324894682671b04252848d091604cc58c46498b8a25141cb839107120e544968933126e003438086cd0bc219240a985f3128119260638e030c3314b425e45c58bf2251a061c313018508be30d86310b8e08bc00640c1818200322cec6a3057e1a6a24dc47d0c3107163ce87d503890b4e334846d08d21d8c11f8a8f11ba150c22d8b130e8a1cfc12486bb0d7a1c3450985cd105e1924169445b8cd211b423485470a9627cc2ce845b18ce3bca094ce8b147210343ad812f011604a45d2805d093617123a6c70909ee02a238bc5f914551c4e1c6800c8e1311f44c946b58e0a18dc39746b38a4a19ae298840e8c8f0c4452045a78c6234aa10fc21f00190f9e6b88a0b0db6126424b844f0d650f8e00a800b00260f8a0f6c63103da2f121c5cd2915550d9e1b3840e86a3169c1f3434d92ce035c6f94113823627ac1b6824b069a1f8c44488b1190a003408983951475044e125836d041a2aa42cb8113007a18a40fd85b50e3a1da4173866b10921a7434f876519b10d3612586e902360db4408864714763504006838b069a0d421c5c319062237541c5822a8c8f2a3c67786630496387c082868b0b5628f42cb88110e2e1ad46688319077637521a6c36d1a8200341a68647071a08aa37dc6e91b991b7e6568a3b12fe046c2f9853d14a21b7c373c5f914bd1b7e1258ec90fc63212365cad10bb11a161758e14843718a410d46659a6614f2330c55d015118262ce86088c9315245604619968a02a230bc22b136d185618c83a516c5184e09280830f62167c122883919c917c62cf82451be9170e5b3800c8b83144c3944305860a00321c2c385001916fe38288d5116a238c394869b0e7e140c4f341a9835233ba115c5f90455115e41b8776875b19a412586e90c620bac442869d07560eb445888bb10221fac73c8456895b1db44e3446189ca12b2115cae5134226d468a85fd0be6258c4d88ae1135a1c04082822b137211843888a2488c317f44b185f3136226b43808105045626e4230889911c6227c40c866904961ba42c7838913460e943a689810e9224cc087853f03b6056c20c80a88b1f1d8c698422b88c2226447186690e0a))))) (q (q (q (ReplayFast.packedGroup 6 0xc61e3803108b21a9a1e3c32b0bf2149424f432b88fa101419583c6880b0bf461b43c7811e294c330432b88fa10142fc808703ba0cac1e3866a8d4f1d643538b30880b19e43658759129a1012365c6790c7e1b2c358855d03c91b2e31f858316611ae606f84e70912003c5f4469980ee1b944d0457d8afa274230cc6290eca202c53a8a8111aa16dc35d85c08beb1bec3f1457d974e25fa2b6c75f060325f4162c5f910dd094e4be871307220e0c4bf8dd502022a6c2fc886f0ebe14f438588f50be625dc69980cb1c3607fc2b6803904a60b1417683a9060115b61d280390a791586191837f0b91139624a8d7088af0fec4ab844c855b0c8c37f82ac885f079457943d18e16207c46a837506ee1cbc147816502c223e2133c10104cd06a628987fe81f303e40d485f904ce13c411542678bf206a407c84a307221f7a0d4c1a90a79096e4078bee838f108c3f941a9838e096c07c81a9038e099c6ea856702a603941c9c397126d099e1c481c6847708ec12dc391045508ee11d88e1111639742b3423b8cd2163c11d8ae1121d08ee2b687630cd21b8439f854b0e82163c12d8d8b0475096e2cb86e11112223454788b5175e13cc5ab840908da115a11dc6690b2e39745b98e650b6a0854100823b1162096a11dc5970dc22a3c5d7856108120c1c6db8834838f06a407c8a9b038e08ac03b823b0ec6099c38286290b82233c46a88d7151e237444688550a7a165c3348e5d1b7a01046538c6d16ae1a742a584f308da0bc2133c5fd153603e413381a8855b28d4545426792fe24940e3822b027e14f4334801b195908ee54d80f90352071c115823b055a0e146ea85fd0a7a25fc10583130e22249403b813f0b2e19a400d89d1147e099c51d80e5091235ec5f742ad84762a6c07c81a9038e08ac2fe83851baa0c4c54d875f035218a453988cf103601dc46e87431962235c42a80f912d618a43af895b041614f447a857c847706a454d823b01f2071c1158211157214f211dc53d153606a431686690e021bcc15641c78e2618b40e381db0e022b942f0866904760ab64e88a911aad08ee3348713070630ec6ea82e1175600e20e3c7130c5a1d8c0e387050b82233c46a88d7151e237444688550a7a1b842cb866916e62d5c6538c6d00820f6c27985430d3a086e156854b0d31071e3b187130bfa14f4689897e826f20144678136835303e454d81c7043617f429e85f312ee06a45288ae51392092c1c883890456394c4de82de8353071c29e86690dc217cc2fe89770e0a1d7c11d822b0352272451f8a3309121a141c283931baa24dc1898aad01ca147c61588cf11b6275454788dd101e329c5f784c704e6175211dc6850e25086e54d80f9043608ac2f9823a870f012c0fa827a847714f438981c70bfa24544f8897704760e44528423b85d61d8c38286310b820f44565421b8e022a6c07c81c70be627c448a86f30de217844e48a330436375411d8331870e24da11dc54709ca19a43b185d90d9606fc42c885d036e2374440858f16ea32fc1d58a1284371bcc4e485e115361d8c38883a5085e23420e3c5f9066106a63af870506d23b1c688815f8d7224da07cca9b01f2057c0e3823b0456086c1c881a91ac629420d4c5f90722297c3b1871305d60e0c6ea87110c5a14f43348cbd134a06a451d839f1d5a274211dc15f01f208ec65785f915ca14f42f9833504e229344e48e530ace112e125884d0fca29c45fe423b8a7a057c07c8a9b027e08ec2668669089513362fc8c9c88972a6c07c813f02be08ec0af81c701f22a6c656820b0e022b9457086cd138a15b45b988891126237440783891baa1c445f7858f018e186211dc59706d20c4411d8669190200f400d423b8bf208ec37e8a5e838f057c54d85f9027e242c51587c10a7a17cc5728669144e270c00dc3690035057e54d80f902be01dc2fc886f038e1c042b3838915ca2b842f08dd50cd21c442fe896512e60e942f989770b2e39744448a8f11ba10fc5d784cd0e91071e07c8d5682bf08ac1c88d568143067c05040f981f22a6c0e381db15361d7c3828ae50e022b842f08669089610642c980a90a0614fc0af8ca68897076c3af80b902b604f40d681ab0b1a02a41eb850308ce0b846128acd0d41086e11587c10e0203fc3da8046838f17e409f886f04762b9438081db073e27342f083d7074a0b846ea83850706304c11540f9953617e409f888f038e2b9410d886f0476273407c83a51baa0e141c1822b06220da41018808843714f454d888f04362b842f9844b1465071e4eb8a9b0bea375429e85f91456242c44781c70be6289a2fac5f914560e143188dbb11aa22342fa897111ee14f22fac5f914561f042fa85dd1cba289a225c0f91302112a07cc97b01f2146449b40f981f2074420b815c8897112c3ff4981911e2a6c382863113021cb4225c88f1536233c46e844b0a79260628c896a87a319a437088cf11ae2a3c42a845b0d41086e33486e10e0a18a42cb821b0b6a222444688dd11aa22d439f83d10e51086e2cb86290cd21b8438283e907b225ec3948a9d119e235c46c8cdb007e2a3c46e88551106086c02485cd0e7e31b42a1869b15b610242b98837198525ee2818519098625b607c893692d70e4c49b4209919e236c408880f0411052e0e08dd90295258e00f8e7e8a5f14bc49b49618c52) (q (ReplayFast.packedGroup 6 0x21ec389880910721bfc098487b8df20f043a7463d8bf2113c20786410c7a17e424985030032298c527861712fa0e0c6ea870b10d30a1c25548098bf21a2c40442af94c63754157897c9013298c51c86cb0e0a1bf23e0c7210f7f1c7c20746818d0217223dac4a51ba919c61d2881b11ba263430a8eb512860a543b686708f5b0e4430b47a38a2a0e4a3bec6f70ab22b0a3b5c20b16be074a3acc20b0ef91d5e1e4874c8eab25b429784c28ea7121c47d40a18cd2233c46b8a8f11ba21545368ca7014231b239cc5030f45138627081ad0ac9137626e853f0ab219a43828dca88c32bfc2a741158912118207bc05d01ee0572062c4e701be082c03b8805101a202c11f8a97150203146c585b700d604545074189919e236c407818880730e9401c41df8cfe1d320bbc17703bd14ee0bb853a873b05dc1ce410b82ee042a086c177021901f60bb807c80f705dc03d417182ee05c20b9c17702e505be0bb816e82eb05dc0ba45278a4e24da07bc0f7126d040e08189368317062c49b41d183a224da29cc539126d03ce07989368acb1ce42b245698e7215a23a8c75315351d3e3ab8a9a8e9b1d5454d47418eb22a6a2aec55d1535179e2f38a9a8d071a0c54d43cb87962a6a1e2c3c515350f0e1e18a9a879b0f3454d43cf879e2a6a2afc55f153517a62f48a9a87770eec54d43c187822a6a39fc74f153519fe33f8a9a8cf319e454d42f585ea2a6a391c75115350f261e48a9a8bc7178c54d47218e422a6a38fc71f15351bde37b8a9a8df31be454d46f58e462a6a2dfc75f0b7d0a8e27382a2883f082c37a421d8d820872104c3690411065e20f819686b732e41ad444b86d2112a169c6e105a5116e370845a80b718dc02d412382462b9a30fc2110f59088e30f822281fb1d7c07e42bf8bf22212158c2bf05611c663b18afc8dfb139c725401d89ce0072349c31312f10dae18981ce80870dac02146598a2a1a4a099ce8b02650ce61ec8338869b18b41a644e38dc2138a301c7d50c050c7e18f86588caf13ac32b45c386de170a0ccc36903311a265a18688854b1684152464f8bf2193a0d1c3350345192e2fc864a82031bfc61f40f9820203e2353c9cf145a185c07286a6841301dc10446df94e22572223c521088d1b3649085f91239155e2ab8a9a8d97251c2fc89448d8f27f42fc89f886c728b4200851314850b2e0c186c7030d00ae18980770bf2006413889fd1242251c24980d7037a170c402880d1016206c4e987cb0f022a0409a8363149e165c6828e770c720f54165861b08ee2cc439b850915361c0c01589ba826b27f4490850318ba060c0c3860102691b1e0378a5a8d6b08445e28a990d691a9e1888e3904060bac739418991ba206c189807703122a52349c0d9037a061a0f7c47d03b61d3205ec1ef09462e1405e403d807a00fc55788fe8cd7008441e466180ee1c2c1898cb28ab3156454d463f8daa2f3a2e1c0d71d05169e30b89cf1cae29fa2b7c77713761dc414a8321193514c624b8523097900c654d8a5d0062193a28ec06303b20572269c6eb06322112240cd1b18fa1202252c93b11e60d3a240cc45113511661c7861688731efc4e343b9928e124c2758044872f185c3e3855086871c4c30b40bd83de120405e83430d250df61c28dd4862f1b7c4a440fd8e0a03f2152c64510ad03f610185a680b3341450b402f81fa01640ae85c9005e2f4214cc58b08e610dc45c428d87fe170a0e3c37506ee0a640b281c681bb037455541fd81ae251a06dc317067e036c0fe40318e4215ba00cc03115360a94324828d0bf228b400c85250722185c0d183891baa334c4028363149e11f42558597087e122451c85550b150b5606c80d713550a9600c85250e110a3600c85250e12006438d8389072e24dc53e861b0a4a0e442b385f906c6192452786171baa084406b8bef10162a0410c8e450955068e2fc814d89260dbc22c413386be0d8413582a4809b068c0a683b9027500d618f8291048a1b1a00cc397003224da015c3a905f1006600c85f9006a0df42fc81330c7e1c641c8861714fa17e451680e500ee24844fe860100622a6c10583891baa1c441898bef100a2034405881b152e2a0421c86c10b2e166c16a828d06ea0de41d383a902ca058c24f84b30a3a05fc52d89bb009a00aa24fc3eb07de1daa21cc43f094a16e201ac03514490376402881b0c2900d600c863f0e320e4430b80350c920c4c53e85f9145a039449089fd0c021cdc2b385030bde293c108833d100a20344058a971502037438a8ba110d20fac5078a1709560a443d285fb048a25f201ac5f9006a04ce2f78a4e806b006431f871914fa18042b38617062617e451680e5124227f4108833d100a20344058a9715021c2438a8ba10a0617ec1f583ef10d225f44208771141e0a443d28245095500662fc849f081e14c438485f90a620d8c52783910c2e0e246ea83130ace08441cb8937087224844fe80311536192406b833d100a2034405881b0f722a5c5408405006a28b409980dd0e2a134c41783a5074e0ea44e7879900320dbc66a41338a62159c2fc8363149e0844189833d10162a042028805087224844fe8031153604cc21f8597095500d601a8a7c88b321ec72b44058b3218942db43c781b21c5217cc37506ee0a3c17c432b872e257c53f40318bf20cac0188557093d) (ReplayFast.packedGroup 6 0x94108886510162a0446542ef8c2e01dc03f896b004a133465684c106b60cc429e8dd50b2e36f40a983130e162224177828686b72b944b2407f871e25ac012861704220f2c4be8a63145a0da45fe8805101a202c4088a971502072c51c848900fe139c45f80df06b501fe1b483110c6e39dc4fe807f094f12ac52e407f97fa202c42a8a8106d20c4431b8e7704220bac1ab8759080a3704285806b00fd0d6e202872b06b50f2e2fc861712d600941e5897f14be0da46a0853c8797009431b86170622084403b853d0662165c6ea85b70e162224449888d060e203c46a89051afa1cbc25389708397156437b81d5124e02a42c685c508e6149c3df874e813315742c6403b80ee037c01d8098835703e45cf85e30ce61d441e581cb035519ce2f18b9f0e9e1d342ae83ca8c7f341c397460780ce367441441d983b2292a1e7c3cf187906ae0d5882889c7327452e449b8c0e19ca009c52b00250f2e2f485e7168a023c3598b3a87931e3402941f18df21bd40ef83c903e20e0203fc789114e014c03f809d15d10eb6046849a868b023c3418344865b33f413d42398c9225220f7c53d14b9077e37a81ee804b2c0c01240fd8dea0f2c0ef4025949e0eb44d88977004a0dbc352402581fa1aac52883ad1362009411c8ba911b6203c4bb85190eae03e44a080d70b863afc1964239949e041457285f9149a25dc3558a5101fa009428c8757075a26c44f889151392394c188822d0f6e03e44a080d7008608e44b7880514ea28cc51388d5092a14f4396824b09bb1aec37d4025949e2b94012432d870a276a012cb0313920eb44bb8e53149e00943558a5101fa0eb44d8807713e224542fc8a4d0ebe08b407c8813112e23844a0853d0332138c087811b080e1374519425f8782001437c81cd14a6097c58b835f0c7e0cb443d85590271009652785fd004a293a217c42f073a04ac59c402595ca293c1d68e53139225dc3558a51136203f44f885f9149a2204513851f069e039434b880d101629d45ff8bf905d62a5c3fc88d515f20adc4ac86bd00de009466284b2910327244bb80fd075a26c407c89410086201440888848d2f220408283ad1ca627244bb86ab14a226c407e851f069e0394402880b10221e0434b8941003a28cc2ac853d124e06642e2810f16921d3a34bc5f9149a0eb44d886ab14a22bb41c2853d13b6092c0cc8a43021e1a5c6cc488192ee03f41d689b10bf22934729891513e21aac528822d102604144e480f91282220451388858a7a0664087811b0efa28ca440c3ad13621aac07e8a51008629d446a880d152e3b1c6ee8aad0e0628cc4ed85590d59126e2ae849a81fb293c57283ad110a22044e4896b16060eb407e89b0901325b461940fd86221aac528897701fa2022442cb031ca5220656e8a4e901329342fc8a4e8eaf1aac528888f149d1c6e1dd874c803b037c00e46ab9606293c35589770ace293c2fc8a4d05d61c6c4a083ad13622ffc1c489db0a7a276456e471b81f2293a379c5c50e9d1ab61dd874e803b007468c46ab95ca2722352c0f91281197e01b86588cb71c6c67b464f8aae21ea1d6ca4f0bf21c4c526839114a22fe42fe897705d603e44a087010bf229344f88915020a1bcc2f0875f075a27220f8c1f106bd192e38f874e8c830f0437c874c8c1b0e844f189df08ed13de2ae8424890715643a7430d861a0f5a219c0f914c50fb61f2874d07ae17a418743e585ea1d32099c3d70daa075c09943cd87820f5a00bc3a5002e0fb417c43bd94ea22346df43458df20f343a6407d94a60f0c03e43418ab21bdc3a842858ab21bdc55d41ef8df21d5a098ca7f1d06104a005c5ef003217e4531800b0c2e04c430d8503050a148c41c81ef08020abe521837c850b17e4527801914c6002c30b81310c36140c32781af8422300203ec585077a294a005c5ef0016113c00c83e50e25002e1c185fb08fa12ac0988503003217e4355800b0e2602a41eb839f035e01f4241828480fb14bc291807d092a15a2005c5ef0a461a942fd847d095604c422785030b0a076c0ee82af0c820a8400583e31512106a157c383003217e41a0839f055d0d0600c85f90e82094c5318705050e293a056c32317e501f61b285ef0a46113c25581310a0600642c287130cbe01f4307860d0c2202b42b4808d035e1aac05f40ad86ca17ec23e855b03ca0f5c056834501ea0d0421986dd03e60b6437f826e815b11f42ad81e507ae0e7c3898383003217e425f8417015a0abe2428285855e273a0d6c47d0032076c1c780a9035a13dc2b48c19092a03fc142804687cb20e460c838e87c3178c3a640138a4603fc005801500260f941f041318bf604c231ec523081d17161e283c3011d13e6138800689070f041eb80bf0b0a0ef633f8740835b076c05484f7035a078c60c43b583b6121424180a909ee076c1e08485077e120c0548a3f0ad104c62fc897d0032298c0988503076a0da430b83830e26375438583bd09ee192c4348a4e877b076c23e80a8876b17e44e784f9077a126c00c85f914c613e41e08705076a0efc0ed850309ee193c32585690116293c05282870316196c1ce44f983b600642fc8a630a062bcc2178305061a1ab409580a909ee15743258e0b0e0a293c1438b7c8263186c00c85f90c7a13dc27d84f90a46149c2e287c712fa28b41b689cf0646))) (q (q (ReplayFast.packedGroup 6 0x17ec7138b73148616d410a85211781019604d813f0aba156409d800d084a155c0128271073e0eec2e2873f0e463754385813901fe02dc2fe84131cae046c3758319071e05cc0c68a2d064e08a42fd806502e21f5414587fd0482204c1ac4171845209c42098319124227f40488171048209741ac8ea1102a1aa425e850307a105c661a8351073103fe1dd8dd50272009431b870b0b8a02441cf809b001a09c40b885fd13fa248420980ff0632204c538881d15263b741ba872f0c2e0a541c7852105f105c62ac80b68273026c00681390e26396209cc3bb1baa1c2c2e281dd013615640068271016e17f420980ff08fe17ec40985931c4e2a4c281872e816f17f451c409b801a157404d83c104be29ba04dc55d013629bc0ed8b20813715742ac85c503ba181c590407f8a560a6203ec62d040e0ef4542881f0fee0dd44ac829505f1016e2f1871f0bce1d3201ec52b08f100c61a4803d118609e413e83a30135004e23f8992801b009403f800d15ba25f44fe892114c600c41038637002604fc03e89cf0df20f040b88323070635641b08dd50482043c38581390b2e28341438d351112224c446850f0a422a3c0fb87fb016e1d9c47688eb105e0a5402d82b5064201bc3b840b78ff60bac30482b7108201bc0c0817f106e1dc419080b70d6e27ec672413986460f0437c83611ab209a41358ea114a634741eb8819050604e4428855d05ea1d020b8cadd00fe00345318031002601f44e780250c6e25f42518617072e202c5408d8b082a2974064c2f503be0e7203ec025124227f44be84a306da102c03e80c90b2e1ba46a08a0d0496222444988110fd60d5410686bf063634d4475876681930094253813f06920eb451c840b0c6e081c4fe80c90b7a0fa40b881c50da61c8438f8366838b178c3a6874f0bd2179c2ae855714a6023c207847f0fd105c61b685c501fe077423f88130e72164a064c6eb06da222444988110ff61fac5b489e10706375418c8871019212440b180b681ff0e7c1dd8e01176501f64be836d0c6e185c1cb880b0f022a04201875900fa341428785210389004e0188add14c6003403f894703b6004c4e786f907820f5c09e8d5903c603fc167812b0612057209ec1db07820f5c37c842f073a214437a8329167207c4327812702e1004e4a381db004a25f410384a306920c7c30b81e301fe0aac0ae804b06f61f9409e827b00260dfc12585e30b8a0fb2009c0ff0e3e004c484413d83b60b8417583d714ba0f142e2813d0ab207621bdc637040e222c39c85bd07d22baa18fc0250c6e25f4103831106d20c7c73b84a680632b74531800d094601fc1bd83a10062186c713830508fa1ac433f867914a6164c295863c806325f43898b5d0c2e1f1c06b833f10162a040128d8b082a2974018830505ea11f4358441592fa00944fe861716ba1f1c06b8c01067e143c290880b0f022a040e981fb194a20bc3ee8339041a253c67043a187420d0a205c10f02361df451c41b18aba06c21d6c04d0a56148c207871f0bce0d021d0cadd12fa0dec1b6802514c62484006807f00ee082c0218805101620443c083a10c52188c71383851baa337c5cb84ab123e092c53d43a1804a010c4058a8112fa0db403e897d06da0094021880b15021e044028811041601dc49089fd0946384c65287590a1e148419c8ce1143e0e1466f8dd486f72b744a381db06f6273c37c83c1079a15ec2ae812b11e221ea1bdc07f15ba298c389861700ee00344be8b5d1242128c0128369120a20144058811151e1e041bd86291c4e12ac2cb824b1d2606645c084f31cfe066c04dc09b0f2d0dee4be87130c2e0094482880b15020da45ae807d063f25f4012890510162a046c58805047e01dc4a381db13fa16dc65287590d82140c28785210b1a20bc29f8559106a21ac51c840b09de1342026c5590efa01342c641c593c20ce203ec6c704160dec3ac85b70ece143c2908599105e23aa006c07f004a2b744be8a63145a147c00681c5063e01f44e786f907820c8c1c18d591baa1c2c0c68287147209ac2ac89270d0d01f631b807d16490c7e03f8add14c628b4389800c80fb1c2c516851f0dfa1cbc51c88cf11aa1564547894b111a0c7c52e847d00f90c7e51c85590dee24844fe835703f61de441d892708121714635874f081a34f20e2c51f124227f40128713128e081c31b8bcd07063754385872f050e233c46d88d50bc6206c3e687fb10ba22345b48ad9080a16f41f582f9073e07144e783231ab21724134847b0a39071618f83a313c60e840e2877101a211da006c97d004a185c5ae82ef01ca29741d6800d0f8e0cfc406847d152e377451c855900fb162c03e80a8875b009431b895a801b251c0ed8a5d12420c1400683cd139d0036012870908fa0eb4005800d0cc6006c17a43cb89e20bbe105862912b5031637a86ac80ff0e3c03f852f094625ac0ea80250c2e2b744be89fd1242298c0628947092632a4144c63704220bac0d783bd1b821fdc028804f056e11140398793106223341f8876a818b14bc0ea896d0eaa164c20a804680ff0e3c03f896b004a185c10882ef12fa27f44908a63145a273c31b8289128e10042498865101a202c53a81cb152e2a0446a8a39141a16ec57f83ef018a129a144c3c10df207541e680f71bd20d84095812703ca0a24326435b86de) (ReplayFast.packedGroup 6 0x2e7c320887b0cc614fc6418c570d3e090412285750e8e0d746ea810f025e182453b8a388037185c09f86cd0602006c00686f915ba29740bf867f01fa19045cf839c82ff0f0437c8695061a291c047401b84220c44482836900363a4c402880b1cee20443c0862503322e040cd82b0827702ec0018025027618b430b82111cba224c44687fb11aa22d40bf834915ba104c1c989fd14c60bac3b28961044627a43a2866b056d05fe30b81730e9603e44e7417381f225f20b8cadd139d05be56e897c827702ec012813b028b2b7452e413b8c2e07442fc897d0726298c5068893101e2ff44e786f9078229241eb40bf821e02fa05dc02504e217ec437862d000604ec2fe80050b2e273c4fe89210dd202ec30b87ad14c60fd446788d5151e22345b985b503ea07fc1f48dab145a219c4888b24817700142fe89cf0276019c1088e5d0622224c446880f11aa0cf41fa80c701ca298c5168b9f1866240c11b8deb0d2a171462e8683017504ee1c9827103a217ec43785fd14c611643b2821112c2031c6194139856a05f41bc409d8f1221d402a8553013a15e2096c77101a20b2a05fc24106b102ee3a687410dee2e2a04dc09b126902de0c7854916c902ae13885fd0825026e37c876e80ff1b6c5bc407b8c062732006c9cf0bf22732001c02500062e7c00c800d0faa0e441c980ab0ace0e246ea807b14a6097c1e9806500fe2b7472b80b680ff009416a81530c2d01ee006800300322e7c03d8a7d00fe0f5c21282fb0aba1d043a7867d0bc501fe001807b01562e7c006807f07222b741c9839f1cae185c4e7840b1d3101ee0018b9f001a01fc055807b004901fe43d84f7079901ee1c88393071237541388b9f00f6016c1eb84250aba1d3c0828e57013501ee1cf839107260b541c48dd50ace00643ea8b9f0c2e054c2ee807f0ab20d0403d858c8157003400180250c920e241c98dd503b6159c07c80050f5a02ec516852d0156163205dc0190faa03940a981ab015720a4619855d0ab2366a006c003173e003443d855d0c821be405d805b004a0e241c883931baa159c30b8211062602ac32480d7025a090416d80bf05c22b944be8493182904b61af8e4706b902ae5cf887b0aba19040ed83cd05a2023c055812d0a5a164a096c01915ba297430b8b9f0c82375451680e500f6264a032c5e907c1003605d802500060e241c88dd50ace00645cf8617042200343248e551dba202c540806514fa186c07f85e30e0202dc52e40ff96e60092032c003072200343248025173e02ec02d8389072637542b3801915ba0192006c0030722003405dc5c501220f041cf800307120e4c2b383910032185c56e897d1c7200946ea897d13fa248452e8617137a01f205bc61706d6071204dca390c2e273c1518a2c80ff28e430b89cf127a28b203dc6b30c2e054c2f3401d9472185c4e7801d145901964be89fd1242297451c8617145a0e5c175862d09ce20144068111152e0f1a006c00315ba003400c802512fa29744e7861705d618b45d38672801b159c001c00d0006013202dc6f7090501362fe8a62800700341388025000617f420980650e8201ec02d804d1472046c04d8713070618dc6ea870b031a28b42fd87d5016e07345298683017601fc20740bb8e42148c24b8531017605bc28040b78e82198c1eb858d01520b8428184670e5e235c42a869e81371d0413885fd000e104c30b8e570622035c021809b100a202c1ce881115020bfc55783d7048206cc5298be10bd219fc02587d51ca20a2a026c05b00f604fc032800d04e2009400185fd000e1bdc3a786d50da61c0c390871f081e02dc3898637009a28b428f872f11aa11cc44684df09b6156c6d0840d1a920d1a026c52b009902de00680030bfa019437b874f0e3e1c8420786f51baa016c03d8271000e185c72b80d7016d016e03d8065001a09c401280030bfa001c20981d506620f5c6ea82ff06160e3c18c87d50c2e395c0e7805a816f17ec2398e270b16140c521409b84e2104c021880b15021bd43a785e30bf61f5472e838480f701940068271004a000c2fe80070826251c0ed83d705fe0c2c31b87d5025a28e403d809b0706375405b831d145902de38586eb0912147c39788cf1222165c02dc5e300b61d3c3908449081d026e3a08617073a0c4437a874f0d9e178c16b8e5d0702224c486880f15e213f203dc1db1866062c2c640658006017e49385c4800700342ae84250006097c1e64003813604fc006855d084a155c2ac80250276019400183d703aa294c0ee85850b0e2b7451c8e570e260e0c31b8dd502e61c2c37e8a2d064e08a42fd842b00be096475086a90d5d017e145805f082e01ec68d868908a60a7400a400380ca026c09f855d0ab204ec00684250aae14fc012827115ba104c51c811b0dd602dc07f83710e160c6409c818d02e628b40b8832707ae08a40d98a530b0a17ec00187d50ffa204c3db835504820a2c02584170a6e05120b8c3710739000e2f180030bd209841cc4139804a003429f8559013603fc31b838f0c2e084476e880b15022dcc2d240ff8c6e28e413884131baa0e0c37a8617117e0c441088a2d1542202c5408b73038902de2ac8025001a026c56e8a3904e2104c375811b124214fc389896b0c2e035c45f831100862014405881115020d541c28dd50b4a165c12789110922)) (q (ReplayFast.packedGroup 6 0x1840d981d70d2a17142d287650b2e38940fa828b04820b6c2e985cf0e82101c3478e4080c30bfc6198061042e2c3a0d7c19710dd056e590892e817f006c1be80e50162000c28c80250e160c4c0d7886f0c521d940d488c1119e23541008a8f0cc2223405f897d11ea14f42cb8cfb10ce16d205fc1af10de03943b28629118206a446a888d10ba233c3308a8f0e16080410a83130a3236942fe85a51242165c10e8cfa80c30f5c1cf85c500c20a2c05f815a835f1a2c0cbc5fb06010506188836f0416165c1258161030a06640a081131cfe12542fa41858b2e204c40b888b0f02214c76a85b682c3092c2cb8311041627dc60a880510162a3c5408cef0d2216da058c0b103b9039e105807706d2230c5cb82430ed616dc54283eb0b32071a058c01b0acd01ee515807b1369026e00d896a80cb3244420401b8136039c17580250c5a081c00d800300ca1d94058851907ea0e6c5e68bb51122233c46d88d50fca22cc2368469152e206c3fd888d0ed20acc15b8e650b6e32942de81fb058601bc35d86c10cea22a445388af10621e2c3f7882f104e0fc414d816518fe0ddc27a80530a8a0a0413d834b07650196032801b0a7a2c12073c01b03de00940cb863701ce1b2c36686c70136081c00d85e300060bd40538dd50e1602c428c81bd0e5e2f3446788db11aa206c3e687fb111a17945b481fb1916174436080d502721dc4147877702c20ddc0c2819f00e213d4507419780ca04161c880c881cf039c074c0f914b903263738a6281630e3c03240a78dea1c6a042c971000a270a032c065003614f203ec5f909e21c5a032c0b1013609c430b806514c601f42498617013602c40328a6300fa38e40018519004a18dc49082110036032452e83cb05d60fd43b28a2d1146233c46d88d515ea19dc07080cf0ff622342348a390466283c15b85410d761b040be84f480fb000c28c80250c6e06ba032c92113fa185c058809b04e20094108801b000612ac52e862d00ca251c24981bd01ae0e5c1de880d10161f243fb8a970f022a044ac89e103f616dc2018d050d820e2463f8dd506721424165406580362e7c058809b04e2185c2f1813f00fa38e41e080650d2a0fb41eb8085014e0e246ea831300362e7c1e080650d2a21ec25580250422000c3ad81290ac612c412a865b145901f604d8025003612ac52e82eb0c5a2e7c49089fd0c2e02c410885e300060ef43fb8b69056e0acc03783891baa2554148828f00fa202c3c08c85156a095c1e487e080fb18b41088bfd10162a042db86c10f0232141238d0505d6339c4028311077a1fdc15b806f12b22da440f8a8500fa296c1cf83a30e9e15bc29f850909e902c601280030036185c04d8393016214f413885e313fa24845318947092603a46ea86f507760f9452e8abd051103a631b82710926251c49089fd06c6128c14484a68163006c29e80b081a71b543908b9d0ac502c60af86170726298c0128637124227f40e8813f0136084400d800306e21c2c06980e714ba0bac3b2869314e62ddc69a8b0d176e38e446786c10b32166c010883d025203a42838541016213d2073c01b0955034e38586371242074410880770946144c0828d530e5e2ff406980e7119e23544e7881b047e2174446812903f62f8c244811519da065c24f883517d9041653a88d50bc618642898a5d0e5e0bd4381870b0209063e2cd87d8828b14f44be413b901228b2082c71b1ba9026e0b785a500370094001801b0136041409d818f028a07140ec81dd95ba298a0eccee507e907161c7809a831f21bc5928253071e2c842fe81bd0c5a165c4fe892114c6104c3b283f50a321c2c18c88cf11b6235c6998a8f0f9a21540ff821314da1794267860d0eda12740b087988277041404d8003004a17e4531818f071e04ec592418f813617ec129418d8632278c1a941058722026e00d8003004a185c0c6809b020a063c0ec8e5d1126223440788d50b860fd44a4418f84e2298c2498519053d04160c7810503b218b472e874b112622343f588d5116a07141b7836b190a375412086f50e3638d433189d1111e1da20e2c1c5129107662fc894514be0dbc4478ab2831f09c453184930c6e39dc189815e8137063430b801b000600945cf8393031e076472e874b1126203c2e1809a83b317e430b8597128a1b1c36685c3037a035c402880d10161f2c5408d051916186c31c83890e6e375428181f70595063e5cf8271042201dc2cb8921128e124c2e1880510162044547878115020f546828c8b1cba18e452e818f001a190433185cf048a28944a385c3101a1f2c06b81bd124227f401582cb0f4628b20c7ce93123e0664164819b17e106360128617000606344be83010c5a397444688d5031e25fc1fa81c5838a057a0c7c617004a0634180801b125e0e4c1c4818e838b223c53941ab8c2e104c00384211789063600d818d0049063e06b81531ba9063630b85fb10de17f42098311000e10840e741818c2e104c210840110b502ee37c83c102fe03f43a68ead017505c617e83d681771d0404687210ac5006e05d801b071e099c001802512fa0e0c6ea8b0502771464514401b8176000c012801b027503f633f817e8037165c30b80770422006c3168e5d1112224c446823f151e1fec46a88b500820fd40b782eb0e96256415b806f02e21be41e08add14c6) (ReplayFast.packedGroup 6 0xd600785f90046000c4a381db005628b401e81ad0e1100ae01185fb071e00c4129802500061c1428f886880531dd450b87c302d61e82007c003004a003c52e886f005200c438285190161003e01586cb0d9a1b1c01180310052003c592802500061d8459588db0ff618dc1038b6911aa22343e688cf11ba206c28c81bd03f612e42f285d101aa1db47678798801f009400180310ec200a459588db0f9a233c46e881b00561b2c1328519037a17e436686c70046104c372800f070637541d285e50e1e00dc75a818701aa00d43b9859701662442007c0030dca0094018876100522cac46c888311aa217446d87cd119e237446b851900561b2c0de87050c6e1b3436384eb01b2218432c86570a0a0334024800f0a221b04037806d08e2287442588490ee21dfc0ff8293049900d637286cd0d8e375418c867080630414011402b81d2000c01180250bf200a401580c90e0a14640188413001a0a1c19185c903ae00d42b08a2c806b000c04f8128806300a401580c900061d8401285190e0a1cb446a888d11b61fec467881b0c6e008c36686c7032e081c5b485bd179a101459280178006005c012402b8722008a014c38f0047185c011802b005214f41628025141a224c40780f90b861b2a014ca5d0c2e008c0158029095629740018705004a283414388930a06146440785c30e12251a015c023004a185c001802b0bf20b141a680f900b100ae01880c90c2e008c01282110d9a1b1c52e8a2d003212ac1c48dd5005200ac03e80350019023601282111b1602fc12d8892806b009400187110b2e28b41088077011a2fbc06380e1019e02fc31c8625006a16e444481f7087e121c4fd8b79147237a4052403587d22f0425f8487006902fe06780e10626000c38880250422362c4448893103607dc3fd81390ee22da4147887307521dda046c0250626000c388859704222014406880b103607dc21f87cb1502121c7038d050b722de431c83e91bd212fc25d80c7161e317439981350b5206dc0df86dd05f21bfc1d38953147101f60018931004900c60648617094601f401840598d96170c4058a811c0e14f2018c61700461b343638a5d003212ac0148a25004a165c072821100062fbc061880510160fac1f781f7087e27b4540848d00b100a60cb8a5c8047009430b8023006218dc01480f90d960dbc5728919126500a604686170062008c52e8a2d005201560ea80548053009431b827104221b3436380030ec22cac46d880f0ff602fc365849316da036c77584631dba1fc418a80291782107422182b7056a0b8c14d40bf804a000c3b08b2b11b6203c5fe800d11aa22345068a2d12da074407b815d016b018c5be408d811a14f4001808d0c2e008c01880b503aa1c140128a0d050e224c1ad8503101e1b2c2c98331083237544808046816b000c38280250a2602c6143853c811b0234253409b815204ac2b4408d8006297430b80230062023400680950e0a00941388a0d050e224c281880f01361c24249409b9dba057a04ac0030e0a009404f892d0a26251c14381d10251023652e80250c6e0da41888e77095500c61c980c880470b14437802303aa00c451680558a5e2c6a018c02303aa21bc30b839301920b142098301000e00c42108c330842062c38440318006009436386b50a16146c0af802504220c4419b88051022000c1d28b5b01ba36cc14a80b5032a05a43e288468047185c1c980c900060b1420983110602001c012821100ee1d847758b2b0842236c0e8880f1c8604ec00187610e0a009431b85130952165c2d2401b8dee1c842af874e8007006c3898617006202c400d8003004a026c02a836f148a00c404d80d70162000c0de8025003601541b7837d0d9a1b1c00180b1004a082c19f880d0f962c0428c818314ea23544058a81100a1c9c3858be51486111c4478e270c4612ac2cb85b90046023202ac0d70a32015431487ff11b6203c0218413055e396c05f837d0a3218a43ff88db101e010c20980d7037a1f345808183119e01dc3308d1702ca025205fc5fd11e9025628c86290ffe235c42a88cf151e1d9453c859715b6377c04a82f080ab04fc162886f000e068c02a408d951e01dc189816514b620bc12287a5052e229c24d85ce80ab035c16286c714ba0c0400685a7100a203453a87b90f9623544b3837d01ae06f4580851903060c4403b870b0bca290c0b284470c46177c41787750b2e1e2448887a909d62f7c59a809300a90186081889a806301840188add128d00c601286170162000c04d8519006218a43b2873111aa22346de853d004a02c4314820b00061d9428c873111aa22342db86bb03f6384c6de8e651146033c070833b11660bbc00d89210ef20e144198dd507e211a4697859d031d00c607c861700362974182808d05ea02fc71c8030817f0f040998640811b297430b809b04e2000c05f8e39078205fc07e808d0c82034c3a040bf94ba006c18286170162000c28c8025041609c460080310c3603f432086b10e421c7c23a840e8063273c30b801b06fa297400d8025120a202c3c088051022082c03b8b970062092c25540618136185c0ad80bf035e05cc00d837d00ee0c4c030418f8c521c9406786290e4a32942db80e1031d01862fe80b10036000c28c80250c521ffc46c888311aa22344678a8f1022104c51682ff00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x298c020c00f0acd00fe001800f004a1c4c30b80230e0a1d8401f830112fa25a447a89710c52144c2e088cf11aa235c46c853d11ba2174446885511062d5c3348cdb18da329c712869d0ae62cb46ed8cc2807f010429e8023004a010416286290006003c3b087050b2e00fc4858085014236ea01fc0250b2e18a400780030ec21c1428985c1153a00fc05080aa8083008c51685a50826248401e80250b2e000c3b08705001e18a405085c0807b17ec437403584ba200a011c003001e0094011803512fa25fc4b8853d04760e1464b4035801e17f4738402b801e25aa011c5670191005e42883d6801f005c01e8017000603e401a800f004a008c1388041005608e4572805315c20e444e8836d062d014e30b8e5b1cba2a0c2a840418a7a005a015c003001e1d8c68980248047005c07c800f004a14f401185fd04722b944bf82531cb60e2430b836b1ba9008e00b853d0056000c00787630dc200942cb8669002e03e43168617042239745838d65111211b423482e5151e23740208baf07b6150c01184090b1e2a142fe8263125d00f629e80030e0a003c012875f0f7623544468017141a397430b802b8bfa094a00bc035004a003c316800313fa248400b87050ebe1eec46d88d511ae1fec4468855007a128c015820705d603c40fd87691aea0acc68285bd0dc619b403787f4805700f4251801712fa00ac2d280030e0a003c012875f0f762354446862d0cd2165c6998e1b1a5e16d410982ed122d00f600b80030e0a003c01280350ebe1eec46b885511aa223446d87fb119e24844fe862d145a00f410382eb01e234845b4835703f61da415986e3080a19b414d87f10fe61dc441f80810846059c455846e807b005c516892113fa25f420985a500061b94382800f004a1d7c3dd88cf11ba165c6998e1b18da0aa40ff821305da12b2015c41312fa005c0018705001e00943af87bb124227f402a85a4802f298c1c8803d14c624844fe8035004a003c316861700a6128c00b89cf00560e242968dd5011a016406380d7034e130c11c80090a3a1a0202cc313004a003c17582070c5a000c04a8bef0822207c45a880b00de01b44398a811462074c39d89170d3d00ae01e805314c6289400782eb004a185c00187631aca00d44fe89210946005c03b820704e218b4189802b128e124c06b8397182a0ef4208880b103e238c0368a81097232c40fd814e8057003c175802500061d8c6b2803513fa24842518017139e00ac33b8a3900b2031c0ae81d70b9201fc5be40598006151c1898711001e1d8c012807705d6081c316809517de104440f88b50fee238c407806f00e201b425c887319420acc65889bb06e6142424787d6802f009400782eb040e18b41b48bfd0622005c1de876b1016038406787f70f0225646738bc080a700d430b803d14c628b402c80a5144a00d44fe892101ca005c012800f0c5a081c17580950fee0adc03782b316d2256440f80030e220c4c5f7828f052a0a444398805101a202c4078a5b07522a5c3c0814f13761dec6dc848b0a1a1c543eb886d06de15342764017804a003c316820705d602543fb82b700de0acc5b48959103e000c1b48bfd06223054542876b100a202c123824310221e045408ab51a0a005c14d87f10fe61fbc3c587710102108c4e38053023a059c0da872b0f3d029600780250c5a185c49089fd011a289202cc00f007a0bac01282070c5a00d4531892113fa000c02c8a24812b29d462040598ec6039403b831317de2014405881b11ba27b442a8743196227ba01eca630722001c209897d14c6003c0128617062200f41c48dd50b4a073c0a98421018e03aa01ec97d13fa248420986170b4a000c0078763062200945838d651cba073c236846905ca222454788dd1c3e0d2c50340358006003c01280350e0a1d7c01e85fd014a094c04a8616807b000c0078035004a27f44908059007a00d42098007006204fc1c7800f00061d7c0128617084217c201eca2d071e24844fe8003007a075400780350ebe1c14012862d0c2e08443dd88db11aa235c40787fb111a215405882eb06ae07ec68289e50ed203c458682b30dc619b404b807305361fb43c840b18c2e08444be841303560c445788c32812b0844332403d807a003c0018035004a0254052c9510a79025601e8035071e003c001875f0e0a009430b82111a6617f40a2403d801e000c01a802513fa248401e805981e2057a01ec03d006a104c018838f001e000c012861704c60c44775403d871e00f202ac0030dca235c42a88d5111a233c46e8a8f001e1d7c38280250c5a19a42cb8e25194e29b434e869b0a86086a01ec025001e18b400180350ebe1c1451685c111aa223430b8e5d0eba07a404a8e38806b22dc1c984590bfa14f4007802512fe0bac3168ae50af900c64be894703a22022015c53d00ba02d2011c763106a20ec417877b0e1a152c653400f804a003c43782070062000c382863714ba03e457087010d9628dc27185e102360db415f88d301fd003e2558031001e17e40158a2d00aa008c2fd825308fa00d409f80030e0a009431b8727050e2834281850f0a42222458d858b151e073452981e5007a15a441c85310d623a84643866305ba2a4474a800c807b11f42c586c7098a12546cb85550d5e0a846b786010cf620bc35888350c1e10240568c6b0019) (ReplayFast.packedGroup 6 0x134389822b00560394012800b094600d4011820b070a37541898bef0962201451d8003001e0e146ea871100161d8c0128a590a79019e007804d0e2608ac01580e50016128c01a8023004a082c03b8003011a37544de871117de12c4402880b151e27b45408cc900d620d42048baf0a79019668b8612809b003c01a8e70807b07445f180f7147237a451a875a806b009401e800f006a1c4c11585f9079600aa01ac0350016144c00187610e0a0094007894709d600ac06c804d00ca1a2c3968b8311b6235443f87cd10ba195c32c84b5012e11c4427879507de01d2032c035128e002c012803d001e297455e8342809b002c00187610e0a009431a83eb1a1500d601a803d894600a40054035801e1c4c30b8b5d0016144c00187610e0a009404f872d1472236c4078905139e280c0978dd517de031c07281d102ad002e007800b006a00f4024ce67145d00f601a800b145a275c0058035145a1c5c001875f007a24fc0078713045622ec012403d801600d407c8a2c806b003c01a803d0092013411c85fd0e2608ac1b7856712fd013601e85fd007a0194007896b0a3e2b940264065801e00f4389822b0bf200941e5896a809303e401ec03d006a003c02480070e261082024c03d128e00d400782710e261f1a01ec00f1ce2003c3898617124227f4024841312fa00ac072808d1baa00f400183a5062201dc012875f0c52164424e88cf11b6206c46e880f0c2a26341ca807e8093003c389861703b600d40128e39009225aa01ac03501f2003c1c2800f12d6003c01a87131baa019c30b81db004a2554402880b1022206c5408065139e159c531804987960c14024406580ce003c3898617062627f40128003074a01940738a6300fa0064278406793fa003c38986170826159c531896b00cb0094072834f0a3e2014521881b0c4618d4033404d801e17e40018705004a259416288c911ea15b4394853d0b2e028201ac00f12d6003c1c280250006375402680850a3e020430b807701ca0bbc4aa8a430d8e1b343658805101a202c30d86230c6a2a3c54b8a811bba019429e8ad90b2e10fc245848d0069019600186cd0d8e0094105800f14ba0c14255847d0b2e1ac4617843f0cc6122c0324085801e08e42b38c6914c50136012804d0a3e020430b80e5152a290c40286290c4618d440d8661058a019c2094081801e1c4a03ec0250c561874033c31300061c4400783a5094a18541608066809b003c2b3804d12fd00d650b882f124500be3448107034d002e007896b001603e40ed8035001e39c40178a5d060a012400580f9006a076c0078e71005e2974490871316ba185c09f8025001a2414402880b10221e0454084ab0b2e092c20f89630b71019e0f381c6805f000c382800f0e26185c03b80f9124227f45ae80250ebe2ae43148591125607a446788d50d86166c71c881b11ba02541c2802f01c2033c6ea8b7d0ee232c43a180910eed002e007896b001e01f4389861700ce1b2400787130c2e019c1c28dd5006a1b2c1b780250416035c19f880b15021e0440687cb100a2a3c3668077060a11f4042850300161ac425586630b2e17342e785b9080e09241f4841b01022292042c47d041601dc13884ab1636165c6c585b90c360fa435884c30cc6054475485cc80fb00d400780850d9600340468dd50686000c1d2807d0f9e14f4087811b0bd628e2046c00f0709021600780670685020668b879703763a9a033c025006a082c0338271000618a43af8e6903d22414249836f18e9019e0078e71113e003c73885f901022b940338239006a0094105836f0a7a06140cc81410de2044a040c56714bd019e2b389d0806b00d40b9806680ff2fbc0b1861e80db03bc09384fc80cf06bc0128035001e159c4bf862900061c14497897d00aa1c4c115853d12ca1a642cb8669062201842df852f111a1d4c4224035835e01b403380f9001e000c01281db186639c4587803510060904065406d835e003c00180250bfa251c4fe89210826001c38986171cb639c4314875f070a375453983a503110186012800300862a642c8405981e6018202acae5000d01265798485076a07aa01fcc0709c2136a014c003004a00fc01187050ec200a4180825312d223d44b8892f0c52185c2e084eb04c6037c03b88cf11b6235c5678d0b08ca23743c28855042a08041f5848b091a06440a58a1712260e5415e8ca0805317f4001800f00461d84382803f004a28b42098007128e144c37284eb005218a42e088cf11b223744418049068628b44a386290b8223644418adf09d6144c46a885d019a235c42a888d119e204449089fd080211542888ca3058e288a014c00f068621bc01f8947082628b449089fd004610040d18055004628b42898025007e251c275841306222cd40018761001e24844fe80af0e0a30ac20083350dca001c6858d950c4618d442c8863101e06840c082010b5e32ec01440558a2600942758311166a000c37287610e0a015410085b30b6217046af88cf11b6235440987b710fe238415481a110ba1e3c6ed876d03821ddc4e386ee80ab13ac00186e50a261d843828025159e357431185ad1026238402a83ab0ddd0156289802509d60c4459a80030dca1d8438283eb00aa08042d985c1119e0c1c154851680ab13ac28987610e0a201c6ae87b710fe23840c8857680a7)) (q (ReplayFast.packedGroup 6 0x1592009c00f0016146421080130c2e380c49089fd128e273c51681bd1ace169c18884eb11fa194c5ef86bd091a122c4068a7512ea204c00f87cb11aa045c32c84470306015c049882d10621ef40c6816c8027002c01180fd001e03ac24a80130dee368c20380c7084214643b2861700ee02fc6fd8921128e273c4be8813112e1f94188824b171206647798aa9022e0ec2009c0eb018e108430b8ba911b6203c53f89ce801700ac1c7800f0042002c0ea8a630c2e00ec0068a5d12d601cc13882eb1826273c37c83c101ee0f346f4835f059e0c3c009818b0a3901ce0e581d512fa001c61986070316026201dc00f12d600ec01ec68501f900ee007897d082617ec52e803902bd002e1c7800f0042075453189470c2e25ac07f836f0406003452e863105d61a140e58c131472273c014803b145a100443286b9101a202c28d8a970f021fe457f820507aa0adc0058c9500e500ee37c852f00ea16342c986db0da61574239847f068a39d2018c00f06de2a5453a88d5101a2a5c18980770e0a1d7c65581370dbe142c28d881b11ba1f943a18ca71b6a287c420882f106221d4005846080430e3c01d81d11242298c30b807712d600c4251851301b6018c003803d1472080c244809f011629743b282eb0c62047457a88cf11b6235446b88d908d211b411f87fb10ba215444182b705662f2434e80b700420b0c50240db8062273c07f8e390406144c0f680fc8063003c09f8a2d006a25b4075800d006212fc4bd8dc90572297410186850db61d94175863115ea304c3988467139e236c20d83c10fd6012c196408b801e0f04002817102fd018e37f812f0eb6018c04589dc80b3036c082403b871e003c02c833100760d244b5892113fa298c4a386171baa001c28980df09d60dbc5c68ebb1a4e194c5218805091612243db86270c76286c0fb8a170f66013c62181490372049201dc00f06620164251842112d627f453189470c2e37544e7851301be13ac03b89bd12de1c2c1b18cd30076241c6b386531a4e1d94313863b100a1b042458813112e108c417881b19be22b441a8605081217b42e64059945a0e3c02c412182961cb202cc02300b2298c4a386170f8e04820a5c76501f905163428a5c8243001c4b5820306623754555800d14ea297446a8765024101660078023084227f44a38617139e25f4125805903c225ac5fe82031826201440582e305d220443c0819904fa013c38e4059801e01640758a39023606644098a7117fa25aa0a0c6d10db2012473a413b8af604ae0ba812b036104e62388edf00ad04d63908557167e1bca099c36912f9014e05a80530e7904a612181f904f1049e75f837c823b18c40d4411383ea0132033c067086d041602684bf118e01ac19741039c7203fe011897c81fb003452e40038b46000a07dcb4f000503e6152800281e710c400140f1851a000a077c481000503ae272800281d3115c00140e7864a000a070c231000503760c9800281b717fc00140d5904a000a069c8570005033e10f8002819b0f9c00140c18182000a065c22f000503266b88002818708f400140bf844a000a05ac91b000502ce4ab8002816303ec00140af8442000a055ca0b00050296226800281471bb400140a199c6000a04acc7d000502462998002811b176c00140859616000a040cdff0005002e0058cc080ff002c3e9407d9896000a03dc8df000501d6534800280d7191400140678c86000a030c3ff0005015e00583f280ab195400140538ca2000a026c5c7000501262d0800280830fdc001403587f6000a015c5f3000500a6390864e804b1ec400140238bee000a007c4d5000500362f78002801716ac001c00f0ace000c4fe80f91272003c389822b0d8e280403a804100a9000e011800f001a012401a8025001e008c0068a2d0e2608ac00580290416000c52b87631b9d00360068ae5001e39c40068035001e000c389861700aa002c0158ba911b6203c3b08025041614643828e9107d2233c2cb83851baa2fbc21f80c7090e12fa020c025041600ac005800306de398a01ac53d00a6003c001800d0e26185c012802b070a3754189871112420154105807700161d845d488cf11b6235c40d88dd101e21544c68c9f067a038406784a7125618a42cd8b8703850036001800b004a020430b807b006a013400682630ec601044e881e9004a00ac0058003175201ac731403580f6020430b800f00ae03e401a85670056000c1b4800b004a082c32380c91292035c0b04035801e159c01282c50006002c3b185970056003c030803500ce1c145d4862901410186162802b00c2355a02bc0250102185c001802b0016003c02b83690416191c7384057801e159c04086170056298c012800b00062ea446d880f0086233c46e881b11b20c4428c87610d321c1403d8597117a2484011800f011a37541d2898d0c2a31ec4a18c6d06ee1c3c33781630f4e1ea403f8789100228243ba80e102f205f402b82f308d6028a03dc07b0a7a273a03dc53d001e020430b8e71004a000c015800b1752236c40789050a7a1d7203ac00f0e2608ac4df8311004a01dc00183df07b228046a68629111216d2035c0cb1c36236c10a82bb101e089a033c92101f223ba026c9cf01f224d201ac4331291008e251800f004a01342fc8713004614f4572807a8047003c2b38067001e) (ReplayFast.packedGroup 6 0x3144938dd50b8a2a54521801b00b6201430d86310da21b4c3e0881101e2137c0208023021e02944be8199113638dc4e74009801e0054000800b0dc21c1401380fd0ebe24844fe89470c2e28b416a8c25119e236c54788dd101e31b465380090086067c1b780311856117c361882309e60eba013c0150016147c5164015801e000401a80b3004e0ae401680230076005429587c1081e0124017810701ea12dc7508d1b012a039c02686f90c22182c077826f010e0b6403487410b06106a017c0c90db612640518346802b008c059803500ea2f6c055802f0dae1b6c36984990146041c050803d00aa11cc00a405588362a242c9403d801e184430581f30c821d341e1826e8077003c07f8001005a0034059803500ae00ec281852b14ba19a402e863100dd00ee007800101fe00b4017803d01d100b600780270572000400680b3006a002c07f8271007600b4281852b0c2e124c52e89470f82103c51c80d70092015425b8059009a01ac30582eb0c82304c4e74059801e07d405e833f00f6201437c8811139e046c0cc4055801e003405980350192372436d849900aa18c45218dd507760314053855d05ae35aa02acdc900920162016c001016600d4005807517b602ac36b86d3093204240168033135e106c02685c508e63bd43a6403b801e009c15c800101fe09c4006800b0e0a015c01d85030c2e124c0fe80548077003c00680b3006a01d40558499021200b420d8473086e051407c4027801e000400680b3006a125404280eb01f6140c01d8057004e0d9407a80030046094c07e866901960174037cee105d634da02ec0c1081d009e02b870501d6031c0428503004e09c430b849300a9015e3af8a5c80ab1cb475f88db101e3a0c1be4027810a140c075802710dd00ee24a80fb01660a142ac86f7124e0f8c2e2864a804f031c3af8c2511b6203c004c947000e169a000c02b14c6003c00082b9066600240058a39004e00941c18a2d1baa027c385803b000a1be405d858914ba02543b28c991a3900ee00780090016000419982b91472009c1c18dd5004a28b45f189fd1242273c045800f06321c2c244851917aa2ab445e80e301a2233c46a88d90b3e1de43b8881b10ba220c419811500ae10ec2c081bf02f613fa013c61701fe009c516814b0bb2217446a851916b22c9c2588dd504060e12013c61701fe146401a802700761be41e0800d14ba1d9402a820307ea0bac57a88db08ce1fac20d804b00ba09ec6f48cfc80ab1be4037805500d603543e080cd092e030c587406f81ba00d402680f1019e37a4563889a8077003c28c87610e0a30942a388cf11ba329c07e4027801e185c07f89fd1242146409f89cf1c72092c013800d14ba1d94007831104961464116803b1026225c43f8199183a066c08f84c909963bcc2e986bb0e5a236c40787db07ba1e6201dc00f0a3208b440987e510fe066460e89c10336047c01d82e712521ddc6a5838a8077003c125812919961e1c13f4027801e1d846128547119e2c4c07e400194c600240008027055a273a013c0090002002c01d808b001e24844fe803b145a1c4c01182530706375418c870b0a322ab446788db11aa235c46c881b03ee1f3442e8855001a297431882eb1a42133c111846905f20e8c4f18adb091605946f385710ae618fc257802702590006007800b001200ec51685190c2e0394011897d0002273c0318a030dfe04bc0eb8dd5034a1b6436d8de909be018402e81590066013430d800d14861c9452e820304ee0354707855e8003003c01d8a2d01ca27f44908519098a04fc1258089041220144088199183a066c0008765001a13c2000c0e5118a1cb46e387830e0e110442088310f5e000402b403b827e008c012849512fa185c5bc803b00c61bfc0978de90ad500ee00780eb018e12544fe89210a3213144e78e390496082418880891752048440286f709b900265318023007600240058a390296003c4a3897d0e2613a40de89fd1242003452e83f50c620bac46b88d910aa220c5358daf0a922b6a01dca630012002c01d89470c2e28e40de87c709d2099444a89cf02961be406b8519113a3afc3db8dd517b2011201dc00b001209c44a38617082628e4010c1bd113100260048a628027122c32c84b500de01c404e882b00ad00260058013004200ec0118947001e0c8c38986ff0692104c516809307820f3c6ac8101012a3474085800904da021c167817707ad024e00780d909d614643b0868517522e0c46d88d510fe1f3442e83b70cb212d421e806f012e04e201dc035092a0214075836501ea000c05684fb0a76109c22780af0141008600980210046251c4e7897d0076022e3b28073801a1f7a01dc00f001628b406c84eb04960db437481bd13fa2484262803b17062bdc40988970f6e21fc73c8c5f1a9e051c3338daf033a21dc43a8879106e1dc4091879d0812167c16485d68077003c00580d909d60db40de85190e0a2e0c3968e3315ee2b4c40987b711b61b14246854b1a06317c3e68b8908721362010c013001600d404280eb01ea3a8404a800d0142113c29d843510861c4a009c0210026185c2498947145a052c4b7401389f2004a010c0130692002c07580c70046185c249841300423a0c53a88d507ea03f2010c0230c2e124c0068a5d0eca02fc1be401f820238dc1df83c108ba))) (q (q (ReplayFast.packedGroup 6 0x20843fd8855004e0bac4ac869d0d42188423682f907520e9c4dd850902ca123c3e84027806a086404080dd01a6023401740239baa0c4c258401d8c2e007407e800f0002159c4e78023089605ba00ec00f139e185c4fe8921003a1d8c3348025004625f41258e3905d621343f187e7151e2c4c45a845b0d41007600789cf004e28b4000801d12fa0e4c1c4824b1c721ed2013c00f0016000401a802301ba00344be821914ba0204026844b01c2033c0174021825e0a9c16d835c803f000401a845d003e158a00bc1c9002d007e05a8495003e03cc1fc401b90aa006a00ec00d0fa9006e0078669004d00564b685390985002e0008391001e002c00980010726159c3248019016a0b5449089fd0c2e297451683891baa0c4c00a800706de080c1758e8305be2014406880b14ea09241228a8f0f962a5c3c087f90c1227841ea828112b2087452d801b1a2e140c28687370c36044200dc07f0f32050c3cd876c802b003c30b800100160e246ea83130726159c03b8013145a006452e89fd1242192416a8421139e1a9c2d382a3100a202c53a8a391022206c46e894b0ff2182400a893b19be19a438883a504a2093c3a4803706ee05942a7887710ea21e43b8882f0f3a083c31986a2802b000405a855900be016a009c00100a602d4059852d00ce29f2005c001072200042b38393002a251c30b8a2d05aa14540058a39003a34640038863101e170a005c00f0002002c1c98015145a14544a384eb0ace185c03b81bd05aa27f4262800d14ba004c1a4800706de080c2e18d270ca62ec44068389112e1edc02787cb1baa01940224013801e28b428a894709d6185c0de82d50842273c2d386a70ca60c444ba880d10fe2fa45ef81170f962a5c0094015801e000400583930ace00344fe89470c2e29740de80d7002a28e4274802108260dbc10185c317622014406880b0712013c02887b90f0237540a3884d03ee09244fa4015806a02d424a808501d61bdc62e8091017a01ea005c0010016005400d8a39128e185c51685150bb200744318007101e170c2b340158016131400a83490dfe1dbc30b8007145a100400d800f0a2a06f4275836f04e227f4000856707123a0c1018dd50ca6349c5d88805101a1edc02781f70f960ee468b8082804f0b4c17586a0804b159c000401b8726000200ac421001600042b38389072624844fe89470c2e273c5168dd506560e94402880d10361f2c32f400b801e0004011800d00060d240048a5d0ec624844fe8a39128e185c003854709d21f1c1c981bd01ae002c2bf82d30ace20142e1400b801e13a42a387630cd221f444388dd0e3210b43c28b750b1e092408c8cd50e221eaa004c035016a125404280eb0dfe14a429a803f02820f8c36e8091006601e2001c00f001a008c0008a5d0c2e273c4be844b0acd00060158a63001e000400481db002a009400d8713005a0ae400680230016273c19180b107821be401483cd1ab2162442882cf00061284184808f0dba26bc02087c08017003c00080150012006c3898025005a00341c682750016147c51c84890c620e0c6ea870b0e5e235442e802312fa0bac46d87eb0496009c1f480610966346c0638047070e0d1a013c00f002a000400d8009070600940168dd514721c4c15c800d071a18c400582750a3e1c2c39788d50912134c2ca802312fa092c17588db0fd6009c018899308363064025844f022609ea018c00f00020054004801b0e260094016800d071a0ccc0ed82750016147c51c84890c620e0c6ea870b0e5e008c4be82eb11ae2154467823f08ce11cc23f869f183217142e5858d07ae14fc18782cf059a135c08781571c1603b407740278012005400d800d00021c4c0ed8429086a04d42ab865d00fa02a404a84190171006e00a8713004e03f200ac0090002002c00a86170062273c0118133003500c60ed8005078204f437c8029079a0e1417b83030af62b8c095401b801e002400a801b145a00b451c848901fa002c30b8077139e008c188834f12fa22844028a750496204454788d50332132c2ea85d30d7630ac3468af88037002c00480150c2e00040ed8035004602cc06e897d0036273c71c8311006229c45fe833701aa044a018c00f004625f4125800d14ba00d440987e50332213408780e902aa00be587862e805b00040ed800b0ab21bdc2c68449026a306200dc1db078201b409e83cd070a04ea00ac00f0002002400586e10e0a185c00a8a2d0a3e039407e86690ebe309446788db151e23744078ca7003600b451c848913aa131c011897d0b9a17543618273067900b651f81028037039428f8131024d00560078035004602cc00680dd12fa297434280e901aa2c3c078862e8013002c00a800904ea251c00d83831baa1c2c0168a390dfa18c4389402d801e006c3458009005e251c00085590dee00c449385c500b61d0438f845100460b6c4be8d59005900c6007801b0d160054004802f0016000413a851f0ab21bdc49380c50b8a375402d87410e161b44369871f0f82198c26f84510046010408782db12fa032c6ac872f139e233c1258a54805f002400d80270e2500b61b689ce804f003c3428413070600e46ea401b802a01cc004c0150002002c00489470c2e28b416a851f001a29740a68a2d0c2e006c51c84e709121ae475d863106f9006e00785590dee) (ReplayFast.packedGroup 3 0x3433482eb001602d44c98abf0e6d0036007800b001228fc15c800503b6004c00083930ace006405a83c10df219041e6801705a2004418783090a3a26bc030810c801300041c8800b000202d430b801d000a001c00680090ace0f04320887b002e080c00f8021145a28e41c480230725002600e8007001a297430b89fd1242002c0008763001228b40128203002a28e45f183930bb2216400d885e802b003c0318a03025e1bfc0e8869503ae37540d280e516221b6c5f78241165e0ff44024009801e003452e86690ec60074003861713fa24840058001006a002400a8389147237542a383130e22163c47488e711ca)) (q (ReplayFast.packedGroup 2 0x41c8800b0012076c00980010726159c30b8a2d071203946ea8003000a28fc003800d1472080c2448bef100a203421f8a970b2a003c28185250e6a12cc1f4804d046a004402381570832026a008c0330219003e0078617000200241c98013145a03941c48dd50ace000c003820317de202c42a801914ba) (ReplayFast.packedGroup 0 0x56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401419 : (runProg 6 (evenMask 217) (s2401419,get4 s2401419 0) p2401419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h58 h60 h92 h94 h96 h100 h108 h116 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z4099,Z873,Z873⟩,Z1755,Z2700⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3760,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z996 u52 52),(R u100 Z2056 100),Z2843⟩,⟨⟨Z483,Z3906,Z483,Z483⟩,Z1220,Z2325,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z670,Z3998,Z670,Z670⟩,Z1499,Z2461,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,Z4129,Z899,Z899⟩,(R u37 Z1885 37),Z2757⟩,⟨⟨(R u7 Z344 7),Z3801,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,Z2112,(R Z2884 u52 52)⟩,⟨⟨Z512,(R Z3933 u60 60),Z512,Z512⟩,(R u57 Z1254 57),Z2349,(R u121 Z3143 121)⟩,⟨⟨Z728,Z4017,Z728,Z728⟩,Z1564,(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4148,Z917,Z917⟩,(R u37 Z1911 37),Z2783⟩,⟨⟨(R u65 Z427 65),Z3837,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1141 7),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z548,Z3954,Z548,Z548⟩,(R u94 Z1320 94),Z2383,Z3233⟩,⟨⟨Z776,Z4040,Z776,Z776⟩,(R u96 Z1586 96),(R u116 Z2579 116),Z3445⟩⟩,⟨⟨⟨Z184,Z3713,Z184,Z184⟩,⟨Z950,Z4164,Z950,Z950⟩,(R u101 (R u71 Z1997 71) 101),Z2805⟩,⟨⟨Z457,Z3882,Z457,Z457⟩,Z1182,(R Z2220 u108 108),(R u57 Z3010 57)⟩,⟨⟨Z602,Z3980,Z602,Z602⟩,(R Z1390 u92 92),Z2427,Z3267⟩,⟨⟨Z811,(R Z4062 u60 60),Z811,Z811⟩,(R u101 (R u65 Z1692 65) 101),(R u116 Z2678 116),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4116,Z878,Z878⟩,(R Z1787 u36 36),Z2722⟩,⟨⟨(R u71 Z327 71),Z3775,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u116 Z1015 116),(R u57 Z2067 57),Z2855⟩,⟨⟨Z487,Z3920,Z487,Z487⟩,(R u96 Z1225 96),Z2333,(R u57 Z3111 57)⟩,⟨⟨(R u94 Z690 94),Z4004,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u96 (R u94 Z1530 94) 96),Z2476,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z4135,Z904,Z904⟩,(R u101 Z1891 101),Z2764⟩,⟨⟨(R u71 Z367 71),Z3821,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),Z2126,(R u116 Z2897 116)⟩,⟨⟨Z523,Z3937,Z523,Z523⟩,(R u121 Z1274 121),Z2361,(R Z3179 u58 58)⟩,⟨⟨(R u71 Z742 71),Z4024,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1569,(R u121 Z2532 121),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z4152,Z924,Z924⟩,(R u101 Z1933 101),Z2790⟩,⟨⟨Z441,Z3861,Z441,Z441⟩,(R u7 Z1149 7),Z2177,(R u121 Z2935 121)⟩,⟨⟨Z570,Z3958,Z570,Z570⟩,Z1341,Z2389,Z3237⟩,⟨⟨(R u96 Z790 96),Z4044,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1592,Z2594,Z3454⟩⟩,⟨⟨⟨Z188,Z3722,Z188,Z188⟩,Z958,Z2025,Z2811⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,Z1194,Z2230,(R u57 Z3014 57)⟩,⟨⟨(R Z621 u5 5),Z3985,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1396,Z2434,Z3317⟩,⟨⟨Z833,Z4086,Z833,Z833⟩,Z1712,(R u116 Z2682 116),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4121,Z882,Z882⟩,(R u116 (R u100 Z1850 100) 116),(R u101 Z2736 101)⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,Z1028,(R u57 Z2080 57),Z2863⟩,⟨⟨Z494,Z3924,Z494,Z494⟩,(R u57 Z1239 57),Z2340,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z713 7),Z4009,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 (R u94 Z1539 94) 96),(R (R Z2486 u108 108) u128 128),Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z4139,Z909,Z909⟩,(R u101 Z1898 101),Z2768⟩,⟨⟨(R u1 Z392 1),Z3826,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1083,(R Z2141 u58 58),(R Z2909 u128 128)⟩,⟨⟨Z531,Z3941,Z531,Z531⟩,(R u121 Z1280 121),Z2369,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z754,Z4028,Z754,Z754⟩,(R Z1577 u32 32),Z2551,Z3427⟩⟩,⟨⟨⟨Z158,Z3699,Z158,Z158⟩,⟨Z935,Z4156,Z935,Z935⟩,(R u101 Z1940 101),Z2796⟩,⟨⟨Z447,Z3874,Z447,Z447⟩,(R u71 Z1165 71),Z2191,(R u121 Z2939 121)⟩,⟨⟨Z583,Z3967,Z583,Z583⟩,Z1363,Z2406,Z3257⟩,⟨⟨(R u96 Z796 96),Z4048,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u96 (R u94 Z1634 94) 96),(R Z2617 u52 52),Z3467⟩⟩,⟨⟨⟨Z267,Z3739,Z267,Z267⟩,Z970,(R Z2034 u36 36),Z2829⟩,⟨⟨Z472,Z3896,Z472,Z472⟩,(R Z1203 u32 32),(R u37 Z2278 37),(R u121 Z3028 121)⟩,⟨⟨(R Z647 u69 69),Z3990,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,Z2440,Z3322⟩,⟨⟨(R u65 Z849 65),Z4091,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1734 u36 36),(R u116 Z2686 116),Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z892,Z4125,Z892,Z892⟩,(R u116 (R u100 Z1863 100) 116),Z2748⟩,⟨⟨(R u7 Z339 7),Z3787,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u121 Z2100 121),Z2875⟩,⟨⟨Z500,Z3929,Z500,Z500⟩,(R u57 Z1248 57),Z2345,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z720 7),Z4013,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1543 94),(R u57 Z2493 57),Z3384⟩⟩,⟨⟨⟨Z87,Z3647,Z87,Z87⟩,⟨Z913,(R Z4144 u60 60),Z913,Z913⟩,Z1905,Z2772⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1125,Z2161,(R u57 Z2922 57)⟩,⟨⟨Z541,Z3946,Z541,Z541⟩,(R (R Z1311 u30 30) u58 58),Z2374,Z3211⟩,⟨⟨Z765,Z4032,Z765,Z765⟩,(R u96 Z1582 96),(R (R Z2565 u52 52) u58 58),Z3437⟩⟩,⟨⟨⟨Z178,Z3707,Z178,Z178⟩,⟨Z944,Z4160,Z944,Z944⟩,(R u37 (R u7 Z1971 7) 37),Z2801⟩,⟨⟨Z453,Z3878,Z453,Z453⟩,(R u71 Z1172 71),Z2214,(R u121 Z2943 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3976,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1367,Z2414,(R Z3261 u128 128)⟩,⟨⟨Z802,Z4058,Z802,Z802⟩,(R u37 (R u1 Z1666 1) 37),(R u116 Z2626 116),Z3483⟩⟩,⟨⟨⟨Z289,Z3754,Z289,Z289⟩,(R Z992 u52 52),Z2051,Z2834⟩,⟨⟨Z479,Z3901,Z479,Z479⟩,Z1212,(R u101 Z2307 101),(R u121 Z3038 121)⟩,⟨⟨Z653,Z3994,Z653,Z653⟩,(R Z1472 u30 30),Z2457,Z3327⟩,⟨⟨Z866,Z4095,Z866,Z866⟩,(R u100 Z1751 100),(R u116 (R u100 Z2690 100) 116),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3550,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4101,Z875,Z875⟩,Z1758,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1002,Z2057,Z2847⟩,⟨⟨Z484,Z3908,Z484,Z484⟩,(R u96 Z1222 96),Z2329,Z3105⟩,⟨⟨(R Z675 u30 30),Z3999,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u96 (R u94 Z1527 94) 96),Z2463,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3609,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z901,Z4130,Z901,Z901⟩,(R u37 (R Z1888 u5 5) 37),Z2758⟩,⟨⟨Z360,Z3805,Z360,Z360⟩,(R Z1072 u69 69),Z2117,(R Z2885 u52 52)⟩,⟨⟨Z515,(R Z3934 u60 60),Z515,Z515⟩,(R u121 Z1265 121),Z2356,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z736 71),Z4018,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1565,(R u121 Z2523 121),Z3397⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z4149,Z919,Z919⟩,(R u37 Z1912 37),Z2784⟩,⟨⟨(R u65 Z428 65),Z3839,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1145 7),(R (R Z2169 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z555,Z3955,Z555,Z555⟩,Z1322,Z2385,Z3234⟩,⟨⟨(R Z782 u32 32),Z4041,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u96 Z1588 96),(R u116 Z2580 116),Z3446⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3715,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z952,(R Z4165 u60 60),Z952,Z952⟩,(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨Z458,Z3883,Z458,Z458⟩,Z1183,(R Z2221 u108 108),(R u57 Z3011 57)⟩,⟨⟨Z605,Z3981,Z605,Z605⟩,(R Z1391 u92 92),Z2430,Z3272⟩,⟨⟨(R u1 Z814 1),Z4063,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1698 65) 101),(R u116 (R u100 Z2679 100) 116),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,Z4117,Z879,Z879⟩,(R Z1788 u36 36),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z328 71),Z3776,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1017 u92 92),(R u57 Z2070 57),Z2859⟩,⟨⟨Z488,Z3921,Z488,Z488⟩,(R u96 Z1226 96),Z2335,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z697 94),Z4006,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1531 94),(R (R Z2482 u108 108) u128 128),Z3353⟩⟩,⟨⟨⟨Z61,Z3620,Z61,Z61⟩,⟨Z905,Z4136,Z905,Z905⟩,(R u101 Z1892 101),Z2765⟩,⟨⟨(R u71 Z370 71),Z3823,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1076,Z2135,(R u116 Z2898 116)⟩,⟨⟨Z525,Z3938,Z525,Z525⟩,(R u121 Z1276 121),Z2366,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u71 Z748 71),Z4025,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1571,Z2541,Z3412⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z926,Z4153,Z926,Z926⟩,(R u101 Z1936 101),Z2791⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,Z1151,Z2179,(R u121 Z2936 121)⟩,⟨⟨Z572,Z3959,Z572,Z572⟩,Z1346,Z2392,Z3253⟩,⟨⟨Z791,Z4045,Z791,Z791⟩,Z1594,Z2606,Z3456⟩⟩,⟨⟨⟨Z247,Z3726,Z247,Z247⟩,Z961,Z2026,Z2813⟩,⟨⟨Z467,Z3888,Z467,Z467⟩,Z1195,Z2236,(R u57 Z3015 57)⟩,⟨⟨(R Z623 u5 5),Z3986,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1397,Z2435,Z3318⟩,⟨⟨(R u65 Z840 65),Z4087,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1729,(R u116 (R u100 Z2683 100) 116),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4122,Z883,Z883⟩,(R u116 (R u100 Z1856 100) 116),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z335 7),Z3783,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1030,Z2086,Z2868⟩,⟨⟨Z496,Z3926,Z496,Z496⟩,(R u57 Z1242 57),Z2341,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z714 7),Z4010,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 (R u94 Z1540 94) 96),(R (R Z2487 u108 108) u128 128),Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,Z4141,Z910,Z910⟩,(R u101 Z1899 101),Z2769⟩,⟨⟨(R u1 Z396 1),Z3827,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1098 u30 30),(R Z2142 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z535,Z3942,Z535,Z535⟩,Z1282,Z2370,(R u94 Z3194 94)⟩,⟨⟨Z758,Z4029,Z758,Z758⟩,(R Z1578 u32 32),Z2560,Z3430⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3701,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z938,Z4157,Z938,Z938⟩,Z1957,Z2797⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,(R u71 Z1167 71),Z2193,(R u121 Z2940 121)⟩,⟨⟨(R Z593 u92 92),Z3970,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1364,Z2408,(R Z3258 u128 128)⟩,⟨⟨(R u96 Z798 96),Z4049,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u96 (R u94 Z1635 94) 96),(R Z2618 u52 52),Z3469⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3741,(R Z269 u5 5),(R Z269 u5 5)⟩,Z972,(R u100 Z2048 100),Z2830⟩,⟨⟨Z473,Z3898,Z473,Z473⟩,(R Z1204 u32 32),(R u37 Z2281 37),(R u121 Z3029 121)⟩,⟨⟨(R Z649 u69 69),Z3991,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1461,Z2444,Z3323⟩,⟨⟨Z859,Z4092,Z859,Z859⟩,(R Z1735 u36 36),(R u116 (R u100 Z2687 100) 116),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R Z4126 u60 60),Z894,Z894⟩,(R (R u100 Z1866 100) u108 108),Z2753⟩,⟨⟨(R u7 Z340 7),Z3789,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),(R u121 Z2102 121),(R Z2880 u52 52)⟩,⟨⟨Z503,Z3930,Z503,Z503⟩,(R u57 Z1250 57),Z2346,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z722 7),(R Z4014 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1545 94),(R u57 Z2497 57),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z914,Z4145,Z914,Z914⟩,(R u37 Z1906 37),Z2773⟩,⟨⟨(R u65 Z418 65),Z3832,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R (R Z2164 u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z544,Z3947,Z544,Z544⟩,(R Z1312 u58 58),Z2379,Z3220⟩,⟨⟨Z769,Z4033,Z769,Z769⟩,(R u96 Z1583 96),(R Z2566 u58 58),Z3439⟩⟩,⟨⟨⟨Z179,Z3708,Z179,Z179⟩,⟨Z945,Z4161,Z945,Z945⟩,(R u37 (R u7 Z1973 7) 37),Z2802⟩,⟨⟨Z454,Z3879,Z454,Z454⟩,(R u71 Z1174 71),(R Z2217 u108 108),(R u121 Z2944 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z3977 u60 60),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1384,Z2415,(R Z3262 u128 128)⟩,⟨⟨(R u96 Z803 96),Z4059,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u37 (R u1 Z1672 1) 37),Z2646,Z3486⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3756,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z993 u52 52),Z2052,Z2836⟩,⟨⟨Z480,Z3902,Z480,Z480⟩,(R u96 Z1213 96),(R u101 Z2310 101),(R u121 Z3039 121)⟩,⟨⟨Z656,Z3995,Z656,Z656⟩,(R u94 Z1476 94),Z2458,Z3328⟩,⟨⟨Z868,Z4096,Z868,Z868⟩,(R u100 Z1752 100),(R u116 (R u100 Z2692 100) 116),Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z876,Z4102,Z876,Z876⟩,Z1763,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 Z1003 116),Z2061,Z2850⟩,⟨⟨Z485,Z3914,Z485,Z485⟩,(R u96 Z1223 96),Z2330,(R u57 Z3106 57)⟩,⟨⟨(R Z676 u30 30),Z4000,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u96 (R u94 Z1528 94) 96),Z2465,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z4131,Z902,Z902⟩,(R u101 Z1889 101),Z2760⟩,⟨⟨(R u71 Z365 71),Z3806,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1073 u69 69),Z2119,(R u116 Z2886 116)⟩,⟨⟨Z519,Z3935,Z519,Z519⟩,(R u121 Z1270 121),Z2358,Z3155⟩,⟨⟨(R u71 Z739 71),Z4021,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1566,(R u121 Z2525 121),Z3401⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3668,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z4150 u60 60),Z921,Z921⟩,(R u37 Z1914 37),Z2786⟩,⟨⟨Z436,Z3841,Z436,Z436⟩,(R u7 Z1146 7),Z2170,(R u57 Z2928 57)⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,(R u94 Z1331 94),Z2386,Z3235⟩,⟨⟨(R Z783 u32 32),Z4042,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u96 Z1589 96),(R u116 Z2583 116),Z3449⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3716,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z954,(R Z4166 u60 60),Z954,Z954⟩,(R u101 (R u71 Z2000 71) 101),Z2807⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,Z1186,Z2224,(R u57 Z3012 57)⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,(R Z1392 u92 92),Z2432,Z3278⟩,⟨⟨(R u1 Z817 1),Z4064,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1703 65) 101),(R u116 Z2680 116),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z4119,Z880,Z880⟩,(R u100 Z1799 100),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z330 71),Z3778,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u57 Z2074 57),Z2861⟩,⟨⟨Z491,Z3922,Z491,Z491⟩,(R u96 Z1228 96),Z2336,(R u57 Z3116 57)⟩,⟨⟨Z705,Z4007,Z705,Z705⟩,(R u96 (R u94 Z1537 94) 96),(R (R Z2484 u108 108) u128 128),Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R Z4137 u60 60),Z906,Z906⟩,(R u101 Z1895 101),Z2766⟩,⟨⟨Z386,Z3824,Z386,Z386⟩,Z1077,(R Z2138 u58 58),Z2901⟩,⟨⟨Z526,Z3939,Z526,Z526⟩,(R u121 Z1277 121),Z2367,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u71 Z749 71),Z4026,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,Z2547,Z3424⟩⟩,⟨⟨⟨Z153,Z3694,Z153,Z153⟩,⟨Z928,Z4154,Z928,Z928⟩,(R u101 Z1937 101),Z2793⟩,⟨⟨Z444,Z3868,Z444,Z444⟩,(R u71 Z1158 71),Z2181,(R u121 Z2937 121)⟩,⟨⟨Z573,Z3960,Z573,Z573⟩,Z1353,Z2394,Z3254⟩,⟨⟨(R u96 Z794 96),Z4046,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1597,(R Z2615 u52 52),Z3458⟩⟩,⟨⟨⟨Z261,Z3732,Z261,Z261⟩,Z966,Z2031,Z2815⟩,⟨⟨Z469,Z3889,Z469,Z469⟩,Z1198,(R (R Z2248 u36 36) u60 60),(R u121 Z3026 121)⟩,⟨⟨(R Z625 u5 5),Z3988,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1402,Z2437,Z3319⟩,⟨⟨(R u65 Z843 65),Z4088,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1731,(R u116 Z2684 116),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z4123,Z884,Z884⟩,(R u100 Z1857 100),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z337 7),Z3784,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1032,(R u121 Z2093 121),Z2869⟩,⟨⟨Z497,Z3927,Z497,Z497⟩,(R u57 Z1244 57),Z2342,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z716 7),Z4011,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 (R u94 Z1541 94) 96),Z2488,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z911,Z4142,Z911,Z911⟩,(R u101 Z1901 101),Z2770⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1101 u30 30),(R Z2143 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z538,Z3943,Z538,Z538⟩,Z1288,Z2372,(R u94 Z3204 94)⟩,⟨⟨Z759,Z4030,Z759,Z759⟩,(R u96 Z1580 96),(R (R Z2562 u52 52) u58 58),Z3432⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3703,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z940,Z4158,Z940,Z940⟩,Z1958,Z2798⟩,⟨⟨Z451,Z3876,Z451,Z451⟩,(R u71 Z1169 71),Z2194,(R u121 Z2941 121)⟩,⟨⟨(R Z594 u108 108),Z3974,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1365,Z2409,(R Z3259 u128 128)⟩,⟨⟨(R u96 Z800 96),Z4055,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u96 (R u94 Z1646 94) 96),(R Z2619 u52 52),Z3472⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3752,(R Z270 u5 5),(R Z270 u5 5)⟩,Z973,(R u100 Z2049 100),Z2832⟩,⟨⟨Z476,Z3899,Z476,Z476⟩,(R Z1206 u32 32),Z2299,(R u121 Z3036 121)⟩,⟨⟨(R Z650 u69 69),Z3992,(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1469 u30 30),Z2452,Z3324⟩,⟨⟨Z864,Z4093,Z864,Z864⟩,(R u100 Z1749 100),(R u116 Z2688 116),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,(R Z4127 u60 60),Z895,Z895⟩,(R u37 Z1876 37),Z2754⟩,⟨⟨(R u7 Z341 7),Z3791,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1062,(R u121 Z2106 121),(R Z2881 u52 52)⟩,⟨⟨Z505,Z3931,Z505,Z505⟩,(R u57 Z1251 57),Z2347,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z723 7),Z4015,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1551 94),(R u57 Z2499 57),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z4146,Z915,Z915⟩,(R u37 Z1907 37),Z2780⟩,⟨⟨(R u65 Z421 65),Z3833,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),(R (R Z2166 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z545,Z3950,Z545,Z545⟩,(R (R Z1313 u30 30) u58 58),Z2380,Z3231⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,(R u96 Z1584 96),(R (R Z2567 u52 52) u58 58),Z3441⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3710,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z947,(R Z4162 u60 60),Z947,Z947⟩,(R u37 (R u7 Z1974 7) 37),Z2803⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,(R u71 Z1175 71),(R Z2218 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z3978,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R Z1388 u92 92),Z2418,Z3263⟩,⟨⟨(R u96 Z804 96),Z4060,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u37 (R u1 Z1677 1) 37),(R u116 Z2675 116),Z3500⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3758,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z994 u52 52),(R u100 Z2054 100),Z2837⟩,⟨⟨Z481,Z3904,Z481,Z481⟩,(R u96 Z1217 96),(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨⟨Z657,(R Z3996 u60 60),Z657,Z657⟩,(R u94 Z1478 94),Z2459,Z3333⟩,⟨⟨Z869,(R Z4097 u60 60),Z869,Z869⟩,(R u100 Z1753 100),(R u116 (R u100 Z2693 100) 116),Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,Z4115,Z877,Z877⟩,Z1765,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z321 71),Z3764,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u116 Z1009 116),Z2064,Z2853⟩,⟨⟨Z486,Z3918,Z486,Z486⟩,Z1224,Z2332,(R u57 Z3110 57)⟩,⟨⟨(R Z678 u30 30),Z4001,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u96 (R u94 Z1529 94) 96),Z2470,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3612,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,Z4134,Z903,Z903⟩,(R u101 Z1890 101),Z2762⟩,⟨⟨(R u71 Z366 71),Z3820,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1074 u69 69),Z2124,Z2888⟩,⟨⟨Z522,Z3936,Z522,Z522⟩,(R u121 Z1271 121),Z2359,Z3158⟩,⟨⟨(R u71 Z740 71),Z4023,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1568,(R u121 Z2529 121),Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z4151,Z922,Z922⟩,(R u37 Z1915 37),Z2788⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,(R u7 Z1148 7),Z2175,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z569,(R Z3957 u60 60),Z569,Z569⟩,(R (R Z1338 u92 92) u122 122),Z2388,Z3236⟩,⟨⟨(R u96 Z787 96),Z4043,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1590,(R Z2592 u122 122),Z3452⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3718,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z956,Z4167,Z956,Z956⟩,Z2011,Z2808⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,Z1189,Z2227,(R u57 Z3013 57)⟩,⟨⟨Z612,Z3983,Z612,Z612⟩,Z1393,Z2433,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨(R u1 Z823 1),Z4085,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1704 65) 101),(R u116 (R u100 Z2681 100) 116),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,Z4120,Z881,Z881⟩,Z1817,(R u101 Z2734 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3780,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1025,(R u57 Z2076 57),Z2862⟩,⟨⟨Z493,Z3923,Z493,Z493⟩,Z1231,Z2339,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z710 7),Z4008,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 (R u94 Z1538 94) 96),(R Z2485 u128 128),Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4138,Z908,Z908⟩,(R u101 Z1896 101),Z2767⟩,⟨⟨(R u1 Z389 1),Z3825,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1080,(R Z2140 u58 58),(R u116 Z2904 116)⟩,⟨⟨Z529,Z3940,Z529,Z529⟩,(R u121 Z1279 121),Z2368,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z751 71),Z4027,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1574 u32 32),Z2548,Z3425⟩⟩,⟨⟨⟨Z155,Z3696,Z155,Z155⟩,⟨Z932,(R Z4155 u60 60),Z932,Z932⟩,(R u101 Z1939 101),Z2795⟩,⟨⟨Z446,Z3873,Z446,Z446⟩,(R u71 Z1161 71),Z2188,(R u121 Z2938 121)⟩,⟨⟨Z577,Z3963,Z577,Z577⟩,Z1362,Z2404,Z3256⟩,⟨⟨Z795,(R Z4047 u60 60),Z795,Z795⟩,Z1598,(R Z2616 u52 52),Z3463⟩⟩,⟨⟨⟨Z264,Z3733,Z264,Z264⟩,Z968,(R Z2033 u36 36),Z2817⟩,⟨⟨Z470,Z3895,Z470,Z470⟩,Z1201,(R (R Z2249 u36 36) u60 60),(R u121 Z3027 121)⟩,⟨⟨(R Z646 u69 69),Z3989,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1408,Z2439,Z3321⟩,⟨⟨(R u65 Z845 65),Z4090,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1732,(R u116 (R u100 Z2685 100) 116),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z891,Z4124,Z891,Z891⟩,(R u116 (R u100 Z1860 100) 116),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z338 7),Z3786,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1034,(R u121 Z2096 121),Z2874⟩,⟨⟨Z499,Z3928,Z499,Z499⟩,(R u57 Z1245 57),Z2344,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z719 7),Z4012,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u96 (R u94 Z1542 94) 96),(R u57 Z2490 57),Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z912,Z4143,Z912,Z912⟩,(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨Z410,Z3829,Z410,Z410⟩,(R Z1102 u30 30),Z2150,(R u57 Z2921 57)⟩,⟨⟨Z540,Z3944,Z540,Z540⟩,(R (R Z1310 u30 30) u58 58),Z2373,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z762,(R Z4031 u60 60),Z762,Z762⟩,(R u96 Z1581 96),(R (R Z2563 u52 52) u58 58),Z3433⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3706,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z943,(R Z4159 u60 60),Z943,Z943⟩,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z452,Z3877,Z452,Z452⟩,(R u71 Z1171 71),Z2196,(R u121 Z2942 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z3975,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1366,Z2411,(R Z3260 u128 128)⟩,⟨⟨(R u96 Z801 96),Z4056,(R u96 Z801 96),(R u96 Z801 96)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2620,Z3477⟩⟩,⟨⟨⟨Z288,Z3753,Z288,Z288⟩,Z981,(R u100 Z2050 100),Z2833⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,(R u96 Z1210 96),(R u101 Z2304 101),(R u121 Z3037 121)⟩,⟨⟨Z652,Z3993,Z652,Z652⟩,(R Z1470 u30 30),Z2456,Z3325⟩,⟨⟨Z865,Z4094,Z865,Z865⟩,(R u100 Z1750 100),(R u116 (R u100 Z2689 100) 116),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z4128,Z897,Z897⟩,(R u37 Z1883 37),Z2755⟩,⟨⟨(R u7 Z343 7),Z3792,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1064,(R u121 Z2109 121),(R Z2882 u52 52)⟩,⟨⟨Z509,Z3932,Z509,Z509⟩,(R u57 Z1253 57),Z2348,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z725 7),Z4016,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1553,(R u57 Z2503 57),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4147,Z916,Z916⟩,(R u37 Z1910 37),Z2781⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R (R Z2167 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z546,Z3951,Z546,Z546⟩,(R (R Z1314 u30 30) u58 58),Z2382,Z3232⟩,⟨⟨Z773,Z4036,Z773,Z773⟩,(R u96 Z1585 96),(R u116 Z2568 116),Z3443⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3712,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z948,Z4163,Z948,Z948⟩,(R u101 (R u71 Z1988 71) 101),Z2804⟩,⟨⟨Z456,Z3881,Z456,Z456⟩,Z1177,(R Z2219 u108 108),Z2999⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,(R Z1389 u92 92),Z2420,Z3266⟩,⟨⟨Z806,Z4061,Z806,Z806⟩,(R u37 (R u1 Z1678 1) 37),(R u116 (R u100 Z2676 100) 116),Z3501⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3759,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z995 u52 52),(R u100 Z2055 100),Z2841⟩,⟨⟨Z482,Z3905,Z482,Z482⟩,(R u96 Z1219 96),(R u101 Z2316 101),(R u121 Z3041 121)⟩,⟨⟨Z661,Z3997,Z661,Z661⟩,(R u94 Z1481 94),Z2460,Z3334⟩,⟨⟨Z871,(R Z4098 u60 60),Z871,Z871⟩,(R u100 Z1754 100),(R u116 Z2695 116),Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401419 ok2401419)
