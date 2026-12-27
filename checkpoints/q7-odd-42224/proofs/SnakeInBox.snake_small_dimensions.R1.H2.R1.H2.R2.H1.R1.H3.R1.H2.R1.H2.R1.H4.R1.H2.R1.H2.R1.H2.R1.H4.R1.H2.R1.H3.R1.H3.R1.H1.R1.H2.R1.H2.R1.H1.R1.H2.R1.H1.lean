import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2262222 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 8560262142083443769540) (lf 141839281831940) (lf 141839281831940)) (node (lf 118209782145171) (lf 843875) (lf 118209782145171) (lf 118209782145171)) (node (lf 1368103) (lf 572024230805094462) (lf 1368103) (lf 1368103)) (lf 11215841098488869093392)) (node (node (lf 110512261243017) (lf 6241804357) (lf 110512261243017) (lf 110512261243017)) (node (lf 120409073885339) (lf 7449960491) (lf 120409073885339) (lf 120409073885339)) (node (lf 26940786663461) (lf 3326223) (lf 26940786663461) (lf 26940786663461)) (lf 104465954168998)) (node (node (lf 5436219409) (lf 729161) (lf 5436219409) (lf 5436219409)) (node (lf 10671579287) (lf 655408) (lf 10671579287) (lf 10671579287)) (node (lf 102815948431523) (lf 3227975) (lf 102815948431523) (lf 102815948431523)) (lf 12752216234)) (node (node (lf 10537312403) (lf 761933) (lf 10537312403) (lf 10537312403)) (node (lf 1351717) (lf 8523800631) (lf 1351717) (lf 1351717)) (node (lf 7449468967) (lf 3252619) (lf 7449468967) (lf 7449468967)) (lf 140200551866543))) (node (node (node (lf 2483200005) (lf 1925339) (lf 2483200005) (lf 2483200005)) (node (lf 3246879176145877778452) (lf 802852) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 56628540203047) (lf 140203706269886) (lf 56628540203047) (lf 56628540203047)) (lf 3959873587)) (node (node (lf 95118293049477) (lf 48384015106068) (lf 95118293049477) (lf 95118293049477)) (node (lf 990879889489084564) (lf 15906717900) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 252224121671548936) (lf 3227941) (lf 252224121671548936) (lf 252224121671548936)) (lf 31339772715033)) (node (node (lf 1543675923) (lf 5973286937) (lf 1543675923) (lf 1543675923)) (node (lf 10625756950164884652048) (lf 1007715) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053944579064422562) (lf 3260747) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4094124077)) (node (node (lf 10537312389) (lf 123709890863261) (lf 10537312389) (lf 10537312389)) (node (lf 3020234789) (lf 1007723) (lf 3020234789) (lf 3020234789)) (node (lf 16040468655) (lf 1277980) (lf 16040468655) (lf 16040468655)) (lf 1144019321196232862))) (node (node (node (lf 22541666230281) (lf 15906611405) (lf 22541666230281) (lf 22541666230281)) (node (lf 7969822190145161576596) (lf 531485236082262054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100617059377319) (lf 3285391) (lf 100617059377319) (lf 100617059377319)) (lf 12349374612)) (node (node (lf 1302673) (lf 122060287959238) (lf 1302673) (lf 1302673)) (node (lf 2214846491) (lf 7449960495) (lf 2214846491) (lf 2214846491)) (node (lf 8560118009301034123428) (lf 3326247) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12416639145)) (node (node (lf 10403111059) (lf 123709622395033) (lf 10403111059) (lf 10403111059)) (node (lf 123705863938193) (lf 811059) (lf 123705863938193) (lf 123705863938193)) (node (lf 130303739076749) (lf 3211601) (lf 130303739076749) (lf 130303739076749)) (lf 1564735)) (node (node (lf 47830433718291) (lf 140202833862875) (lf 47830433718291) (lf 47830433718291)) (node (lf 95119098552483) (lf 8255266875) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040452263) (lf 1523770) (lf 16040452263) (lf 16040452263)) (lf 630853))) (node (node (node (lf 110511187370117) (lf 123709085524113) (lf 110511187370117) (lf 110511187370117)) (node (lf 1269787) (lf 127558852591782) (lf 1269787) (lf 1269787)) (node (lf 1035923583082487970) (lf 3178761) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4353683833214512447510)) (node (node (lf 2214731785) (lf 729175) (lf 2214731785) (lf 2214731785)) (node (lf 4228112407) (lf 13503584176538450182190) (lf 4228112407) (lf 4228112407)) (node (lf 10994736874783114616866) (lf 3244349) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 101717040758936)) (node (node (lf 1946329107) (lf 1810525) (lf 1946329107) (lf 1946329107)) (node (lf 11208532131) (lf 974951) (lf 11208532131) (lf 11208532131)) (node (lf 1062944631225090188) (lf 3318163) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 69823216705567)) (node (node (lf 100615582834835) (lf 140202833862815) (lf 100615582834835) (lf 100615582834835)) (node (lf 95119098552453) (lf 8188035132) (lf 95119098552453) (lf 95119098552453)) (node (lf 3288719401) (lf 1884262) (lf 3288719401) (lf 3288719401)) (lf 179227241021511)))) (node (node (node (node (lf 1335443) (lf 7969930299079227113608) (lf 1335443) (lf 1335443)) (node (lf 118209782210711) (lf 876643) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239321546787) (lf 572024230804963390) (lf 30239321546787) (lf 30239321546787)) (lf 97318524526761)) (node (node (lf 1155085) (lf 6241689621) (lf 1155085) (lf 1155085)) (node (lf 981871590655615122) (lf 549499634860179498) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 26940786647049) (lf 3244315) (lf 26940786647049) (lf 26940786647049)) (lf 104465954168982)) (node (node (lf 10805715081) (lf 5973286937) (lf 10805715081) (lf 10805715081)) (node (lf 12819095707) (lf 974947) (lf 12819095707) (lf 12819095707)) (node (lf 129204227498147) (lf 3342663) (lf 129204227498147) (lf 129204227498147)) (lf 12752216218)) (node (node (lf 86321931657349) (lf 6241755165) (lf 86321931657349) (lf 86321931657349)) (node (lf 24741763391523) (lf 7986798647) (lf 24741763391523) (lf 24741763391523)) (node (lf 7449600047) (lf 3187075) (lf 7449600047) (lf 7449600047)) (lf 140200551866527))) (node (node (node (lf 4630814725) (lf 15705260236) (lf 4630814725) (lf 4630814725)) (node (lf 3246879172297385738248) (lf 6577225764) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 10847144912193109418018) (lf 3195139) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 3691405331)) (node (node (lf 112711552966797) (lf 4353854988144777773126) (lf 112711552966797) (lf 112711552966797)) (node (lf 990879889489084556) (lf 1957999) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 252227970163572744) (lf 3309861) (lf 252227970163572744) (lf 252227970163572744)) (lf 3825655849)) (node (node (lf 1812127763) (lf 123709622509769) (lf 1812127763) (lf 1812127763)) (node (lf 123705863954589) (lf 1007699) (lf 123705863954589) (lf 123705863954589)) (node (lf 1417261) (lf 3293515) (lf 1417261) (lf 1417261)) (lf 4094124061)) (node (node (lf 1237015) (lf 121510666272924) (lf 1237015) (lf 1237015)) (node (lf 2751766533) (lf 1007707) (lf 2751766533) (lf 2751766533)) (node (lf 11745452199) (lf 1376296) (lf 11745452199) (lf 11745452199)) (lf 1144019320927797406))) (node (node (node (lf 40134926082057) (lf 15906480269) (lf 40134926082057) (lf 40134926082057)) (node (lf 7969822186296669536392) (lf 531481387455791142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 3293443) (lf 127005875314855) (lf 127005875314855)) (lf 2287648496959042666518)) (node (node (lf 1433759) (lf 999917878962077846) (lf 1433759) (lf 1433759)) (node (lf 2214846487) (lf 8523735143) (lf 2214846487) (lf 2214846487)) (node (lf 8560118009301034107016) (lf 3260715) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12416639129)) (node (node (lf 84672462880915) (lf 6376104027) (lf 84672462880915) (lf 84672462880915)) (node (lf 123705863905425) (lf 679987) (lf 123705863905425) (lf 123705863905425)) (node (lf 792728653582860428) (lf 3244369) (lf 792728653582860428) (lf 792728653582860428)) (lf 34638576148527)) (node (node (lf 30238650343447) (lf 123710025195679) (lf 30238650343447) (lf 30238650343447)) (node (lf 11342749859) (lf 8255152189) (lf 11342749859) (lf 11342749859)) (node (lf 16040583343) (lf 1638472) (lf 16040583343) (lf 16040583343)) (lf 565253))) (node (node (node (lf 110512261111941) (lf 712787) (lf 110512261111941) (lf 110512261111941)) (node (lf 10404368998033204142098) (lf 128108608430249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1035927981531660455) (lf 3326217) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 4353710855362368028694)) (node (node (lf 3288473609) (lf 5973401625) (lf 3288473609) (lf 3288473609)) (node (lf 6375596055) (lf 140203773452463) (lf 6375596055) (lf 6375596055)) (node (lf 10994736881380318601250) (lf 3277117) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1531963)) (node (node (lf 1946361877) (lf 761947) (lf 1946361877) (lf 1946361877)) (node (lf 11476967587) (lf 974935) (lf 11476967587) (lf 11476967587)) (node (lf 1062946280693858444) (lf 3211631) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 105015911309487)) (node (node (lf 118207768879251) (lf 141302345490593) (lf 118207768879251) (lf 118207768879251)) (node (lf 11342749829) (lf 753724) (lf 11342749829) (lf 11342749829)) (node (lf 26941055115281) (lf 2080894) (lf 26941055115281) (lf 26941055115281)) (lf 127008023060679)))) (node (node (node (node (lf 10872832132) (lf 181426532859980) (lf 10872832132) (lf 10872832132)) (node (lf 963857191877664914) (lf 811043) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 30239724216359) (lf 141304358756543) (lf 30239724216359) (lf 30239724216359)) (lf 97318390276241)) (node (node (lf 95118293082253) (lf 50583441129540) (lf 95118293082253) (lf 95118293082253)) (node (lf 981886983952621714) (lf 16040943787) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 252227970163589156) (lf 3178785) (lf 252227970163589156) (lf 252227970163589156)) (lf 101167352037526)) (node (node (lf 11879587985) (lf 729113) (lf 11879587985) (lf 11879587985)) (node (lf 12819095703) (lf 974931) (lf 12819095703) (lf 12819095703)) (node (lf 129205167038635) (lf 3195211) (lf 129205167038635) (lf 129205167038635)) (lf 104466155389082)) (node (node (lf 10537345173) (lf 761885) (lf 10537345173) (lf 10537345173)) (node (lf 2751766563) (lf 7986667575) (lf 2751766563) (lf 2751766563)) (node (lf 11879702695) (lf 3219847) (lf 11879702695) (lf 11879702695)) (lf 140200551833775))) (node (node (node (lf 1122313) (lf 5436448837) (lf 1122313) (lf 1122313)) (node (lf 3246879176145877762056) (lf 557092) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 100616656707747) (lf 3227907) (lf 100616656707747) (lf 100616656707747)) (lf 3959840803)) (node (node (lf 918820095555379332) (lf 4353854988144777773078) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 990879889489035404) (lf 7449960551) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128105521160329) (lf 3211559) (lf 128105521160329) (lf 128105521160329)) (lf 3825655833)) (node (node (lf 3025491222364862709779) (lf 123709622509721) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 123705863954585) (lf 1007667) (lf 123705863954585) (lf 123705863954585)) (node (lf 33538393350181) (lf 3342667) (lf 33538393350181) (lf 33538393350181)) (lf 4094009373)) (node (node (lf 17044108140563) (lf 1826911) (lf 17044108140563) (lf 17044108140563)) (node (lf 3020201989) (lf 1007675) (lf 3020201989) (lf 3020201989)) (node (lf 12819226795) (lf 1409068) (lf 12819226795) (lf 12819226795)) (lf 1613893))) (node (node (node (lf 9740205143287027277828) (lf 1712209) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7969822190145161576584) (lf 130857454854342) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 127005875298467) (lf 3326211) (lf 127005875298467) (lf 127005875298467)) (lf 4353710855362368127014)) (node (node (lf 11678236816) (lf 122060287959190) (lf 11678236816) (lf 11678236816)) (node (lf 4228128799) (lf 7449927727) (lf 4228128799) (lf 4228128799)) (node (lf 1400875) (lf 3309867) (lf 1400875) (lf 1400875)) (lf 101717107875993)) (node (node (lf 1220629) (lf 6376087579) (lf 1220629) (lf 1220629)) (node (lf 1335331) (lf 549504032302579762) (lf 1335331) (lf 1335331)) (node (lf 1062946280693907620) (lf 3342673) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 69823216705591)) (node (node (lf 47832447000599) (lf 140202833862871) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611185315) (lf 999516) (lf 11611185315) (lf 11611185315)) (node (lf 1450033) (lf 1753174) (lf 1450033) (lf 1450033)) (lf 1630279))) (node (node (node (lf 92919001391241) (lf 745555) (lf 92919001391241) (lf 92919001391241)) (node (lf 102815008792731) (lf 15638249672) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035927981531652258) (lf 3162383) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015777091751)) (node (node (lf 5435957257) (lf 6510288969) (lf 5435957257) (lf 5435957257)) (node (lf 6375858207) (lf 901200) (lf 6375858207) (lf 6375858207)) (node (lf 96218878664867) (lf 3326269) (lf 96218878664867) (lf 96218878664867)) (lf 34638710399003)) (node (node (lf 1677893637) (lf 6241869853) (lf 1677893637) (lf 1677893637)) (node (lf 11476983971) (lf 974903) (lf 11476983971) (lf 11476983971)) (node (lf 7449485359) (lf 3285391) (lf 7449485359) (lf 7449485359)) (lf 105015911309471)) (node (node (lf 118208171548823) (lf 8302034753247350751392) (lf 118208171548823) (lf 118208171548823)) (node (lf 11611185285) (lf 2089087) (lf 11611185285) (lf 11611185285)) (lf 3288703017) (lf 114912455614601)))) (node (node (node (node (lf 4630585349) (lf 1794253) (lf 4630585349) (lf 4630585349)) (node (lf 963870386419851410) (lf 802884) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 56628540153895) (lf 140754603065534) (lf 56628540153895) (lf 56628540153895)) (lf 97318457376912)) (node (node (lf 112711552868493) (lf 50583441129492) (lf 112711552868493) (lf 112711552868493)) (node (lf 1286173) (lf 130857723322538) (lf 1286173) (lf 1286173)) (node (lf 216195324652584968) (lf 3211553) (lf 216195324652584968) (lf 216195324652584968)) (lf 1515577)) (node (node (lf 7674638256168252833928) (lf 6510288921) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1318945) (lf 974899) (lf 1318945) (lf 1318945)) (node (lf 1053937981860438178) (lf 3244363) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12550750362)) (node (node (lf 10268876933) (lf 123709890977949) (lf 10268876933) (lf 10268876933)) (node (lf 3020202019) (lf 1040507) (lf 3020202019) (lf 3020202019)) (node (lf 12819243183) (lf 1245208) (lf 12819243183) (lf 12819243183)) (lf 140200551833759))) (node (node (node (lf 22541666164741) (lf 6241755205) (lf 22541666164741) (lf 22541666164741)) (node (lf 7969714099905612644488) (lf 1892455) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 127004935774371) (lf 3252619) (lf 127004935774371) (lf 127004935774371)) (lf 3959840787)) (node (node (lf 148437157003280) (lf 4353827965996922093590) (lf 148437157003280) (lf 148437157003280)) (node (lf 1302559) (lf 8523735147) (lf 1302559) (lf 1302559)) (node (lf 6789194545579406164104) (lf 3309863) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 3825541145)) (node (node (lf 10134659219) (lf 119311441666201) (lf 10134659219) (lf 10134659219)) (node (lf 123705863938201) (lf 811091) (lf 123705863938201) (lf 123705863938201)) (node (lf 216197523944275980) (lf 3178833) (lf 216197523944275980) (lf 216197523944275980)) (lf 1423171021246398492)) (node (node (lf 30238247673875) (lf 12913288357932669026334) (lf 30238247673875) (lf 30238247673875)) (node (lf 10773096719422698307588) (lf 8523833403) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819226791) (lf 1490998) (lf 12819226791) (lf 12819226791)) (lf 598085))) (node (node (node (lf 9740205152083120300036) (lf 12396644407632368042000) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7969822190145161560200) (lf 1071984270166769830) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 3350935) (lf 127005875364007) (lf 127005875364007)) (lf 4353710855362368126998)) (node (node (lf 1187857) (lf 118761685827734) (lf 1187857) (lf 1187857)) (node (lf 6375612447) (lf 8523735087) (lf 6375612447) (lf 6375612447)) (node (lf 10994520702001000833058) (lf 3178801) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12416524441)) (node (node (lf 1677893651) (lf 122060556427418) (lf 1677893651) (lf 1677893651)) (node (lf 2885984291) (lf 1040503) (lf 2885984291) (lf 2885984291)) (node (lf 1062946280693907596) (lf 3211615) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 69823216705583)) (node (node (lf 47832446984211) (lf 123710025162911) (lf 47832446984211) (lf 47832446984211)) (node (lf 11611218085) (lf 999484) (lf 11611218085) (lf 11611218085)) (node (lf 3288719405) (lf 1835104) (lf 3288719405) (lf 3288719405)) (lf 179226167279687))) (node (node (node (lf 110511187435657) (lf 679955) (lf 110511187435657) (lf 110511187435657)) (node (lf 102814874558611) (lf 1925227) (lf 102814874558611) (lf 102814874558611)) (node (lf 1384489) (lf 3211535) (lf 1384489) (lf 1384489)) (lf 105015642742935)) (node (node (lf 5436088337) (lf 794713) (lf 5436088337) (lf 5436088337)) (node (lf 12819112095) (lf 901168) (lf 12819112095) (lf 12819112095)) (node (lf 102816082665643) (lf 3350935) (lf 102816082665643) (lf 102816082665643)) (lf 4501284809600976371738)) (node (node (lf 10268876947) (lf 794717) (lf 10268876947) (lf 10268876947)) (node (lf 93469629776035) (lf 8523800679) (lf 93469629776035) (lf 93469629776035)) (node (lf 4228243495) (lf 3342703) (lf 4228243495) (lf 4228243495)) (lf 140200551866551)) (node (node (lf 118209782161559) (lf 9445746396616225063072) (lf 118209782161559) (lf 118209782161559)) (node (lf 774711505958748292) (lf 572024230805094494) (lf 774711505958748292) (lf 774711505958748292)) (lf 3288670225) (lf 128107132035209)))))
set_option maxRecDepth 524288 in
private def p2262222 : Prog := (q (ReplayFast.packedGroup 6 0x37c1b78175008a084408080ad032a049403280eb06ce051c09b830b032500c608d838d069a05440a080f502a600c41ce830c8237046c0e8830c8237050408d834502e5046e08a814102a205940c381c5008a046c078835702b202741c441c587520daa0c3c165028205440e2809d030d059608f811b8282054407a815301be059408d418786ae0daa08ac1510282071c04e835706d605041c2820b01ea037c080830d02a2054c0228175038e02741ab809903a20a7c06a8187006e04541b782c701d6051c0cac1a706de06e416e8065015a096417a82cd0329051e0c8805500ca0d9c12281a50762051c18a8253039504561a2811506f60c5c1bc42c7835604920cdc0eb03e60a320c9c19b058e064a0c3c15301be05940c3438d8282045407a80de87130844055422f843601d4117415182a20c321a6c10f06990d5e1d48185830a0e22153c39b05e905ce1bd823b06f105460a0838500560094105838b038e030c1c681eb06ae05cc0a882a6873b0d5c0f5438581420e12058c05d01610d6602b8358872705ac1d8828906fb0154070819086cb07bc120822886c304fc0a9434d81e20d320d2c057034906a60d483c683b70b941be41a583160d820bbc239072504460bb82be818b04440ed81a0810b069406281a080a30144042431785660afa14ac1fb052a0c5c118423b85ce0d92060c23b06e90216060808486af05b40b780de845308a41678286869f044c0d2429380f20692091c283024500f601d803d058109be1ab826e80d70664149806b0765051e0d4814685a70b2414342c5850e05ae16482f4828f0b4c16283c681bb05ac06e8146864f06cc0d242d5850e0b3c112425583520dba0e5c25b066d063e14183b882c3063c1dd415d82c20574092415785da072c0ab424985060a1a0ecc189073904de0bc825482470d1c142830e8207087c0c582d481930a0c0ec82af02f204dc15140b386e2003e0078366816307cc075839e807f062401f406d83aa0c0201fc1d5037d004e10e8224801f0bb417b806d001e017402b82ed005e0bd412d822301ca00fa007c1cb05da00bc00982f504b6003a036c2ed02cd00be13082f4801f06bc12280e5005e05e40bf809b016602c4045800f02460a241df82d105860b3c026818c80270bb417a825f04b60984072801300ae0174111803f850e0a0c1c0401381ca004a017c1af048a0b0415f803f005e02cc05882490116085c0078353061e063c10f804c805f032404d832705620c4a009c1af048a004c044808d001e0044017817902460a241df82c3059e0c641e2818c805f0b0415f821706a60d441a7830f062601b4158802e81c7038c0818124878f0654082819681cb0a1407243c5848a015c0368088874f0afc1608161074e085a0bdc17b02550e4e16d8392867f05f41b640e581ca0a2205cc0b90111063619b8315031a0cfa12ac2b1057d094e113820f045102ee10e8253044d012e12a804a80670bbc05d8032864b02d405b830281370c94064404b8096026a1e1c2ef03ae0adc18043c1877e0a340f8831285ff03f40c842df85660b7c17f43bf85060a220ecc2af057d00ce0ec8302806300cc0188186814b029405543b981d20a22027c04f010904660b7811886cb0b7c1dc436385c6041c140829286c3087c037804c86b3087c1134105820a040c185434b82fa0b02043c0c100a2021a1a2c1df03810d0614182d4867f0a1416a4145828a082a116c2e504590c5619f8314867b0cfc19e4331867e0cc218dc33f063508161ac820480030d64000432986c20ca218ec36106810c4e1b28344805f0d8c017420586960812017c31d005d00061898000862b0c5400043a384720e8a124c1af049108b611d822c82130b8c084439183120e4208ec16b02390ef61408290845b086c03a822c8777087c16a43b985660c020b3c25f05e90116022816686470b44144430d828207020a1c14301bd026e04d8001061a0c8a041c08303450ede0108096876b0b9c17a43b383ea08da192c02f063a0d8c192412d825a080a135c0a704d50ec611382cb05e90c5e1558316875f07940f38034803b007402342f985f20eb616582248757086c11743a981e205040a9434d8282037a19bc34d04090cce0d281a302de0cca14ac1fb05290c2e039806f061506060c08337005d0e9e017834f06c60c721d2c11303410e8e10d8226868f0d1c10243a183de0a32052c05101490e7e14582cf04510d2603f81a28027090c009808c862308141888348873b04140e98194814b0304052424980260924045439b85920a221ccc07f03490e5e14482c905ed08d603e8234872b0a041444393843608b21c8c2e103aa065a1c6c38d006a02740ee81c2871b04fc1c6438f813e014a1a2c34504090e360ed81c0871707840f18034870b05040e340bf8386071c05f83848713060c01a438783be068a067c0cf06ed0e160b6803487070b9c17b435d821a06920b3c167066702fc01a432186ba0cca18fc1b706d50c660178205063e0d941a2431784da0bfa0adc0c304ad055e13282f8802f00bc00b831d06c60c620a4c02f062e0c8208ec0dd0239036e0ad815701b60522185c001005e0c2c1b2831e861f0004186c30f06190e060008205061a0d841a3437f85da0bda19bc31d06c60cda15ac1ef0449042608482b505210df611682d3032d) (q (ReplayFast.packedGroup 6 0x2aa01bc1e104ae056c01b81808037027404f80a102aa000c002801b005203e401a80d10432011a030c06900c20012060c1fb018207d40fd822f06e9029e06880be805b029c01640ab81560da2065c0cb06d10346068836883c708dc1b441e184ce0da2012c02506d100a6014836880c7018c1b4406980d20da2030c06106d101960328368805700ac1b440a181420da204ec09d06d1027e04f836883bf0bf40f441db86120dea0ebc30706f5072e134837a836b07841bd41ad83c60dea0d1c1e506f5067e0f3837a833b08ac1bd418d860a0dea0c5c1df06f5035606a8138816b098405a407f833a01fa0c2c1ad06dd010e02183688303090c1bd417b85de0b5c0ae81d7060105e61c5837a82eb08341464173847a0dea056c0ad06d102a6054836882b709540ad4171849a09cc11a414583e207cc0c64085810a0daa07cc0f9028903c61c3837a819f081419a40bd819e0da2020c0f1017a010200bc03d002d05860b08082824f049c01e821682d703a405c815d031e03940d1810a81070994041408b82e204ba02ac055011502961d0837d06c901ee052807b0009059e0b583b882c70bc41a040a387060acc051839482c3087c02c822682bf055c000c00106d1019e033836c8007000c1b64155830a0db20a5c14b0439054e0b9836c828b059c1b640dd829603720a1c14b067d05060a2836c804b00941b6402980520db209fc14106d903fe0a580fe805700ac1b64027804e0db209dc15506d903e607c836c81eb03d41b640fd81fa0db207bc0f706d903560fc813a802300440bd407d80fa035209ec13f06d904c609781310042076a08ac15306d9043e1b7805f06d502d60f883ad005d01ae171806a80af02c4017826504b60e0402b80b5006103be02b82610245035e06b80ee81b7036c15f408385ea0bac04140f182c6057a021c0cb008503ae16982f681bf07ec11840db850e092414082b881770ba41758346808b062c022408b8446022a020c2bf057a01040c040a58436029203fc19f02de00d400f807e812306cc04840958432076a049c25301760206189826e80ff034c04a405f86ea02040da807f06ba017c049824d049e04541b94081836a01fc1ae805f02e606441b6820b01e60734040836881ab00841288094814b043c0f5409b84a20eda045c175032102160bc836880630224018808a8107043407282f505920a1c07581f1070101c612081ef050e0d941468249059e0a140048059044a0c5412e8263066d010e06880348073081c10482a8806300e404d400180c201a4032836d000a00041b5803101650006032836706da0184034800500aa00c41b882ed048a047c06a827900620dc407a80d5021e050c06f813d00020b5c16d82dd06f60dd41b781b103320214041818501e2036c01280430552081c10880a480030bb4122811f039608a41b2802f03e60dcc10d81eb06ea01c40b08001051109e614082d9072a08a40b0800b000101de1728076843b082c10e407b849e01ea036c2e100d909de13e837684eb09fc1bb40d381a60dda065c0cb06ed0336066837684cf099c1bb424d849a0dda125c24b06ed09461288376843308641bb427384ee0dda138c27b06ed09a613c837684ab09cc1bb424384e20dda11ec27506ed08de134837681a303441bb41eb83f607aa119c26505f5053610d823280f707ec03d40a3829a0afa001c003028200c40514119851e04620ccc19906f107160e2837884670a541bc4117822e0de2087c10f06f107ee0fd837884570aec1bc411382260de210dc29b06f10476147811c84030a5c1bc41eb85320de20edc28f0539072e12d81ea82530cec0e7403b824a00ec09441a383960ae205bc073011202d405b81da8327073417b41198366000c03c8119034505fe074839682f3097c0bc837105da0bd20bcc25f047e029c0dd82f502d60b2c17482eb044a0ee417d81f102ef064c0e7407184720b6c141828100e101ee03d8236825b04b4100406d85de01b20a3c17f02f20c62086c2e905e901de11c821b02ee08ac03b8146817305f405c40f1821a03c210ec37f06e1083e074836a84170db40e4c1c906e1080e1b581af06cd07e60e4837e81b303640d04173836205ca06dc0db004a00d2038c123068e01c418e81f9075507ae10e8226817303a409240b5816a02e206ec2a501b9004e12d801283a306cc1a441cb86620d7a0e2c1b1074906660d8834e830f090c15a8261030d0206040838e832b007c101410785c6041a08ac23d0229053e0d9814e830f090c0f7805d84520a1c02b805d0245005600a8187042d053e03c81a2826b053c09a81c083270cf419b415f82be0a420c3c31b06a9060e107828c82eb0384146417381ee06420b3c18306c1028e0e081c70186028a033c06705fd056603e8232820f041c1de40eb81d605620b2c1ab06dd051e0a381f882b307cc14540fb85020ee2049c07f0123024c0488043066503c60788185025d03ce07980fb0009046608c832680bf017c0338004810700d41d78082803f007c01a415180a2070a0a3c315068504de17381668003000419580ee823709941da411584be07bc17c40458092066201bc2fd03d500c608d834d06d600c40d3811b071a095407a819100ca0d9a018c14102a2045408d834d071a00c40e081c707160dac01b809903a2035407a815302b2) (ReplayFast.packedGroup 6 0x15002e00040038009023e003400181a702ca01c403280f501fa001403c814f0526046402980c3022e027c0ef40038002005c00680bd0012001c1da825900ca02a404c800300160dc2001c0110142000a005c00105ae0ed412d80e505ce00bc003800f02f60a34144832303e6088c110828302460134102833700660cd41978149027200ec00583950215003e00082e701c201c40d9836f03b201b401f82a1019e0352006c009002e0d9c122800f03760032008c0610025003600080b505ce0bdc1da80e504b60032007c0b3001100360038129000e000419080c90621002e1c881d500660112004c001002e001c1b5800d06ce091416b82e700120bdc05a8373076a096c025800b0446073c0af83c302a60044007400b800e000419c833b06520c4414183bf04920abc151800b01ad005e08d8000802702b405480290055004600082d705ce001c14082b30476010416f4007802603a41d08001026e004c008834b02ce03a40c180e501f605f412d800707820cb41a8810b024d004e004836b002e00041b3801505ce00641228373076a0bdc05a825904b60724008804b0446006c00781b1038a066408980c503ba004c021804f00a202a2007c367048a0b5c024836f006e01d400783748037028c000401786d6005400082e706e6064c0124015826e0002008c0110001004e10d81ea80230adc088400782fa03a400081ab00d20d2c095828d02ea001a007c24b0299001e01e8007002900060088001001e0d9c12f801c802300040098010801f000400880170002097c123800f00ed005e1b38013847e097c0db839280230004042836b04ca08fc0b0400f80b60ec2006c0f7036e01c2000c011001a0004007801302e606c400f814a8027052c0c581b102a203c2006c0010032000400b800f00220d9c024836f00260dcc12281f906e20e4c05a825904b601540258221001a0dd403a822d016e024c0118030801b05cc125802104ee031c06580d1017e023401a809f001a03cc00d401780020064008800f00020d9c024836f0026091405a814b003a096412d804b03da07cc111801706ea01d411680b700620204011c2b10221005e16e8373048a047c0b9824b004209dc09680c7018202240468281021201cc00b402182e6085410c82bd055605e40ed401d848a02d41ac82d5054e043417a81f301ce0bac1c0401383de091400983a106ca0b5414380ed01dd006e0da81db02d2022a008c00f0002004400cc1cd04650046004802506e5000600780010032069c132800900220dcc1ba802d06ce017c0118021049605cc07b8133025e006c10d8095023a034c00e8277004e09ac01c813a805b0994122839280470554066807c8037008407b8133025e086c08e8067027600b408a40198002099400c800f00120dcc07b800104ca047c18f825100460dd4087806705ea05c403d82cd05920554098810100d5006600c83668003003c0048373008e00941b3824500ee02d4000825b02a60dbc00d82dd06e20bb40c482f7009608840b18145034a01bc0de81968097091402e4047834e03dc0008190804b047c05e8065063e026a007c00f06d5008e132801184720e4a007c00f00220d9c132801980b609141d84011801e09941538009041e0dcc0088019042a0864132815706e2012c16282f5021a0b0401a81f105d602bc0a3401184ca004200cc37304a20dd400c836f03660e640e8819f00fd00661ba837304a209940ab837100960b1417a81ed03e202ec18e81f706c607ec052819480230e8c02c8082801f0dac008820300ca059405e800f034e00240bf816706e6072412c8251032202a404e801880230dac0118367001e050c07482bf072a0a9c122839b064605ac05882dd0022038c092815d031e06a40828056801f008c1b3807704b2003c07080250196034401a804b06e2057c0c881b90346011c0eb827103b5011e155819d057e0b6409083bc804b02cc02380630049003e122807704b602d41df8397066e0cf400781ce80ef025c17d4025809602ac01a402386d6009410780bd02860024153837304b20194128814b06960854056827504ee008c0c68134804b0dac05e80650012009417b82fb05da09641b880ad009602ac053402580ca0dcc128809106de03940cd82dd017a025c12c825b04c20bcc05680a9004a01dc140810702060ab41c0407786e60944048807702e6037a03bc36f06e609441ba808700ee023c1368277042a07fc0fe82bd0556076c10080c302de00d2048c1b30122019c0c8807901ea001204bc2c505ea04340f882eb05da05da01bc031064a0222016c2130059007e0c58037038203740d040198032025c07f801f03460362055c1ad0155012e0da804a815702740e140a7804a00d2052c24d03960562038c0650321012e09e81c0809306141b3404585de06fc0258302801300240d380a4801307bc1208229016a004c1468249050e01c4004833706260b4416182cf02460cf41ad80eb030e01241b380a5036606dc18f836f041e065c02281cf03a604841c880da80d303a40d782d7048a004405883a102fa02e41a5839b01ca05d410b83a706a60c941e2830e80c7018401280ac808f04fc00180a1038d00de0c581da8057027c00240198032018c04b401b8036070c0e3816d006e050401581e3014e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262222 : (runProg 5 (evenMask 217) (s2262222,get4 s2262222 0) p2262222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  intro h26 h32 h50 h54 h56 h58 h60 h64 h94 h96 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u60 (R u56 (R u50 Z2658 50) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u90 := (R (R (R Z4019 u26 26) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u42 := (R (R (R Z4070 u32 32) u96 96) u106 106)
  have u62 := (R (R (R Z4077 u32 32) u96 96) u126 126)
  have good : Claims4 f s2262222 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1865,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z535,(R u57 (R u50 Z2490 50) 57),Z535,Z535⟩,⟨Z917,(R (R Z3233 u64 64) u191 191),Z917,Z917⟩,(R Z1203 u32 32)⟩,⟨⟨Z187,(R u42 Z2122 42),Z187,Z187⟩,⟨Z635,(R u37 Z2716 37),Z635,Z635⟩,⟨Z971,Z3390,Z971,Z971⟩,(R (R Z1389 u89 89) u123 123)⟩,⟨⟨(R u7 Z344 7),(R u60 (R u42 Z2237 42) 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z742 71),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1054,Z3645,Z1054,Z1054⟩,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨⟨(R u90 Z472 90),(R u62 (R u42 Z2346 42) 62),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z864,(R u57 Z3012 57),Z864,Z864⟩,⟨(R u7 Z1148 7),Z3854,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1594⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1901 101),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z569 u140 140),(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178),(R Z569 u140 140),(R Z569 u140 140)⟩,⟨Z935,(R (R Z3263 u123 123) u125 125),Z935,Z935⟩,(R u57 Z1248 57)⟩,⟨⟨Z290,(R (R (R u42 Z2141 42) u58 58) u170 170),Z290,Z290⟩,⟨(R Z701 u94 94),(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z994 u52 52) u148 148),Z3491,(R (R Z994 u52 52) u148 148),(R (R Z994 u52 52) u148 148)⟩,Z1402⟩,⟨⟨(R u1 Z389 1),(R u60 Z2243 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z782 u32 32),(R u57 Z2923 57),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1075 u69 69),Z3666,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u62 Z1509 62)⟩,⟨⟨(R u90 Z483 90),Z2370,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u50 Z877 50),(R u62 (R u57 Z3110 57) 62),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u71 Z1165 71),(R (R Z3965 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z1603 u96 96)⟩⟩,⟨⟨⟨Z158,(R u101 Z1939 101),Z158,Z158⟩,⟨Z595,(R (R Z2616 u52 52) u179 179),Z595,Z595⟩,⟨Z948,Z3324,Z948,Z948⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94)⟩,⟨⟨(R u71 Z320 71),(R (R Z2217 u105 105) u123 123),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z707 7),(R u56 Z2810 56),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1018,Z3506,Z1018,Z1018⟩,(R u90 Z1422 90)⟩,⟨⟨(R u65 Z424 65),Z2267,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z799,(R u57 Z2927 57),Z799,Z799⟩,⟨Z1121,Z3690,Z1121,Z1121⟩,Z1553⟩,⟨⟨Z497,Z2411,Z497,Z497⟩,⟨Z891,(R u57 Z3123 57),Z891,Z891⟩,⟨(R u71 Z1174 71),(R (R Z4050 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u50 (R u42 Z1729 42) 50)⟩⟩,⟨⟨⟨Z182,Z2055,Z182,Z182⟩,⟨Z599,(R (R Z2644 u113 113) u123 123),Z599,Z599⟩,⟨(R Z966 u67 67),Z3351,(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z1365 u155 155)⟩,⟨⟨(R u7 Z339 7),(R u60 (R u42 Z2226 42) 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z722 7),(R Z2832 u39 39),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1046 u5 5),Z3601,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R Z1445 u96 96) u124 124)⟩,⟨⟨(R u42 Z447 42),Z2329,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u65 Z840 65),(R u60 (R u57 Z3001 57) 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1127 u94 94),Z3756,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z1569⟩,⟨⟨Z522,Z2418,Z522,Z522⟩,⟨Z902,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z902,Z902⟩,⟨(R u56 Z1189 56),(R (R Z4074 u32 32) u96 96),(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z538,(R u57 (R u50 Z2493 50) 57),Z538,Z538⟩,⟨Z919,(R (R Z3234 u64 64) u191 191),Z919,Z919⟩,Z1209⟩,⟨⟨Z247,(R u42 Z2135 42),Z247,Z247⟩,⟨(R Z647 u69 69),(R (R Z2722 u54 54) u181 181),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z982,Z3445,Z982,Z982⟩,(R (R Z1390 u89 89) u123 123)⟩,⟨⟨(R u71 Z365 71),(R u42 Z2238 42),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z745 71),(R u57 Z2920 57),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1056,Z3651,Z1056,Z1056⟩,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨⟨Z477,(R u42 Z2347 42),Z477,Z477⟩,⟨Z865,(R u57 Z3014 57),Z865,Z865⟩,⟨(R u7 Z1149 7),Z3866,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1595⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z570 u140 140),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z570 u140 140),(R Z570 u140 140)⟩,⟨(R Z943 u3 3),Z3319,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u57 Z1251 57)⟩,⟨⟨Z293,(R Z2191 u171 171),Z293,Z293⟩,⟨(R Z702 u94 94),Z2806,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z996 u52 52) u148 148),Z3495,(R (R Z996 u52 52) u148 148),(R (R Z996 u52 52) u148 148)⟩,(R u60 Z1403 60)⟩,⟨⟨(R u1 Z398 1),Z2254,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z788,(R u57 Z2924 57),Z788,Z788⟩,⟨Z1076,Z3668,Z1076,Z1076⟩,(R u62 Z1510 62)⟩,⟨⟨Z493,(R (R Z2380 u106 106) u126 126),Z493,Z493⟩,⟨(R u50 Z880 50),(R u62 (R u57 Z3111 57) 62),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u71 Z1167 71),(R (R Z3984 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z1604 u96 96)⟩⟩,⟨⟨⟨Z161,(R u101 Z1941 101),Z161,Z161⟩,⟨Z596,(R (R Z2618 u52 52) u179 179),Z596,Z596⟩,⟨Z952,Z3325,Z952,Z952⟩,(R Z1362 u155 155)⟩,⟨⟨(R u71 Z330 71),(R Z2218 u105 105),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z710 7),(R u56 Z2811 56),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1022,Z3522,Z1022,Z1022⟩,(R u90 Z1423 90)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u37 Z2278 37),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z802,(R u57 Z2928 57),Z802,Z802⟩,⟨(R Z1123 u94 94),Z3691,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z1564⟩,⟨⟨Z499,Z2412,Z499,Z499⟩,⟨(R u90 Z892 90),(R u62 Z3168 62),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u71 Z1175 71),(R (R Z4067 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u50 (R u42 Z1732 42) 50)⟩⟩,⟨⟨⟨Z183,(R u57 (R u42 Z2067 42) 57),Z183,Z183⟩,⟨(R Z621 u5 5),Z2683,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z968 u67 67),Z3359,(R Z968 u67 67),(R Z968 u67 67)⟩,(R Z1366 u155 155)⟩,⟨⟨(R u7 Z340 7),(R u42 Z2227 42),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z723 7),Z2850,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1049 u5 5),Z3602,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1447⟩,⟨⟨(R u42 Z453 42),(R u62 (R u42 Z2335 42) 62),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u65 Z843 65),(R u60 (R u57 Z3002 57) 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1128 u94 94),Z3820,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z1590⟩,⟨⟨Z523,Z2471,Z523,Z523⟩,⟨(R u90 Z904 90),(R (R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64) u190 190),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1194,(R (R Z4078 u32 32) u96 96),Z1194,Z1194⟩,Z1799⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z541 u67 67),(R u57 (R u50 Z2497 50) 57),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z922,Z3247,Z922,Z922⟩,Z1220⟩,⟨⟨Z287,(R (R (R u42 Z2138 42) u58 58) u170 170),Z287,Z287⟩,⟨(R Z651 u69 69),(R u101 Z2742 101),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z992 u52 52) u148 148),Z3469,(R (R Z992 u52 52) u148 148),(R (R Z992 u52 52) u148 148)⟩,(R (R Z1391 u89 89) u123 123)⟩,⟨⟨(R u71 Z368 71),(R u60 (R u42 Z2239 42) 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z748 71),(R u57 Z2921 57),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1058,Z3663,Z1058,Z1058⟩,(R (R Z1497 u94 94) u125 125)⟩,⟨⟨(R u90 Z478 90),(R u62 (R u42 Z2348 42) 62),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u50 Z868 50),(R u57 Z3015 57),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨(R u71 Z1161 71),Z3868,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1597⟩⟩,⟨⟨⟨Z141,(R u37 Z1906 37),Z141,Z141⟩,⟨(R Z572 u140 140),(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178),(R Z572 u140 140),(R Z572 u140 140)⟩,⟨Z945,Z3321,Z945,Z945⟩,(R u57 Z1253 57)⟩,⟨⟨(R Z295 u69 69),(R Z2193 u171 171),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z704 u94 94),(R u56 Z2807 56),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1016,Z3500,Z1016,Z1016⟩,(R u60 Z1404 60)⟩,⟨⟨(R Z410 u137 137),Z2256,(R Z410 u137 137),(R Z410 u137 137)⟩,⟨Z791,(R u57 Z2925 57),Z791,Z791⟩,⟨Z1087,Z3670,Z1087,Z1087⟩,(R u62 Z1520 62)⟩,⟨⟨Z494,Z2382,Z494,Z494⟩,⟨(R u50 Z883 50),(R u62 (R u57 Z3112 57) 62),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R u71 Z1169 71),(R (R Z4002 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1712⟩⟩,⟨⟨⟨(R Z163 u3 3),Z2011,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z597,(R (R Z2641 u113 113) u123 123),Z597,Z597⟩,⟨Z958,Z3327,Z958,Z958⟩,(R Z1363 u155 155)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z2219 u105 105) u123 123),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z713 7),(R u56 Z2813 56),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1023,Z3524,Z1023,Z1023⟩,Z1428⟩,⟨⟨Z440,(R u37 Z2291 37),Z440,Z440⟩,⟨Z811,(R (R (R u57 Z2929 57) u58 58) u185 185),Z811,Z811⟩,⟨(R Z1124 u94 94),Z3696,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z1566⟩,⟨⟨Z503,Z2414,Z503,Z503⟩,⟨(R u90 Z895 90),(R (R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64) u190 190),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1182,(R (R Z4071 u32 32) u96 96),Z1182,Z1182⟩,Z1765⟩⟩,⟨⟨⟨Z184,(R u57 (R u42 Z2070 42) 57),Z184,Z184⟩,⟨Z628,(R (R (R Z2694 u114 114) u120 120) u124 124),Z628,Z628⟩,⟨(R Z969 u67 67),Z3382,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1372⟩,⟨⟨(R u7 Z341 7),(R u42 Z2234 42),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z725 7),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1050,Z3604,Z1050,Z1050⟩,Z1450⟩,⟨⟨(R u42 Z455 42),(R u42 Z2336 42),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u65 Z849 65),(R u60 (R u57 Z3003 57) 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),Z3823,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1591⟩,⟨⟨Z526,Z2483,Z526,Z526⟩,⟨(R u90 Z907 90),Z3211,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u56 Z1195 56),Z1851⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u101 Z1891 101),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z545 u67 67),(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z926,(R (R Z3259 u123 123) u125 125),Z926,Z926⟩,(R (R Z1233 u96 96) u120 120)⟩,⟨⟨Z289,(R (R (R u42 Z2140 42) u58 58) u170 170),Z289,Z289⟩,⟨Z652,(R (R Z2748 u113 113) u125 125),Z652,Z652⟩,⟨(R (R Z993 u52 52) u148 148),Z3470,(R (R Z993 u52 52) u148 148),(R (R Z993 u52 52) u148 148)⟩,Z1394⟩,⟨⟨Z386,(R u60 Z2242 60),Z386,Z386⟩,⟨Z758,(R u57 Z2922 57),Z758,Z758⟩,⟨(R Z1072 u69 69),Z3665,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨⟨(R u90 Z480 90),Z2359,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u50 Z871 50),(R u62 (R u57 Z3106 57) 62),(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u71 Z1163 71),(R (R Z3945 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1598⟩⟩,⟨⟨⟨Z155,(R u37 Z1910 37),Z155,Z155⟩,⟨Z594,Z2594,Z594,Z594⟩,⟨Z947,Z3322,Z947,Z947⟩,(R u57 Z1254 57)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2194 u171 171),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z705,(R u56 Z2808 56),Z705,Z705⟩,⟨Z1017,Z3505,Z1017,Z1017⟩,(R u60 Z1414 60)⟩,⟨⟨(R u65 Z415 65),Z2258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z797,(R u57 Z2926 57),Z797,Z797⟩,⟨(R (R Z1099 u54 54) u150 150),Z3689,(R (R Z1099 u54 54) u150 150),(R (R Z1099 u54 54) u150 150)⟩,(R (R Z1521 u26 26) u32 32)⟩,⟨⟨Z496,(R Z2406 u39 39),Z496,Z496⟩,⟨(R Z885 u26 26),(R u57 Z3118 57),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z1172 71),(R (R Z4035 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u50 (R u42 Z1726 42) 50)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z2033 u39 39),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z598,(R Z2643 u113 113),Z598,Z598⟩,⟨Z961,Z3328,Z961,Z961⟩,(R Z1364 u155 155)⟩,⟨⟨Z334,(R (R Z2220 u105 105) u123 123),Z334,Z334⟩,⟨(R u7 Z714 7),(R u56 Z2815 56),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1044 u5 5),Z3545,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u90 Z1434 90)⟩,⟨⟨(R u42 Z444 42),(R (R Z2325 u105 105) u125 125),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u1 Z817 1),(R u60 (R u57 Z3000 57) 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1126 u94 94),Z3752,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z1568⟩,⟨⟨Z509,Z2415,Z509,Z509⟩,⟨(R u90 Z901 90),(R (R (R u62 (R (R Z3180 u54 54) u58 58) 62) u64 64) u190 190),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u56 Z1186 56),(R (R Z4072 u32 32) u96 96),(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨⟨Z185,(R u57 (R u42 Z2074 42) 57),Z185,Z185⟩,⟨Z631,Z2700,Z631,Z631⟩,⟨Z970,Z3384,Z970,Z970⟩,Z1384⟩,⟨⟨(R u7 Z343 7),(R u60 (R u42 Z2235 42) 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z739 71),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1051,Z3613,Z1051,Z1051⟩,(R Z1473 u157 157)⟩,⟨⟨(R u90 Z469 90),(R u62 (R u42 Z2341 42) 62),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 Z3010 57),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1146 7),Z3825,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1592⟩,⟨⟨Z529,Z2487,Z529,Z529⟩,⟨(R Z913 u114 114),(R (R Z3232 u64 64) u191 191),(R Z913 u114 114),(R Z913 u114 114)⟩,(R u56 Z1201 56),Z1863⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2262222 ok2262222)
