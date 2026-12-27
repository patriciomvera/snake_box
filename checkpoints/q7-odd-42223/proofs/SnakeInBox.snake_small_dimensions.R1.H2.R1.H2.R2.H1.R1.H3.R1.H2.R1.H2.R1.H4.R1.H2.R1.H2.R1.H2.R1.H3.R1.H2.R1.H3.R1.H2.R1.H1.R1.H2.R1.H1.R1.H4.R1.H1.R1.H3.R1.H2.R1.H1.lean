import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2287575 : Store4 := (node (node (node (node (node (lf 155653) (lf 127004935774371) (lf 123709085524113) (lf 3227941)) (node (lf 647185) (lf 4058562945784431853606) (lf 105785658223678075989245982) (lf 1597575)) (node (lf 118209782161559) (lf 12550750362) (lf 860201) (lf 15033172020)) (node (lf 1318945) (lf 40136939708425) (lf 7986798647) (lf 1318945))) (node (node (lf 4630585349) (lf 92919941079177) (lf 531476438915366982) (lf 3162431)) (node (lf 3288604689) (lf 106114751783081) (lf 53332488618016) (lf 13892780056)) (node (lf 88520954929289) (lf 35738356211759) (lf 1941613) (lf 123157785346106)) (node (lf 88521223381137) (lf 647245) (lf 69827243663423) (lf 88521223381137))) (node (node (lf 1368199) (lf 10994736881380318609451) (lf 119311441666201) (lf 3195211)) (node (lf 5570224147) (lf 3959873587) (lf 6644342821) (lf 17046929534)) (node (lf 120409073885339) (lf 4362592305) (lf 16040943791) (lf 15436636262)) (node (lf 11476983971) (lf 7315529805) (lf 3162371) (lf 11476983971))) (node (node (lf 110511187370117) (lf 95119232770189) (lf 1567305453124927564) (lf 3211631)) (node (lf 1237015) (lf 101167352037526) (lf 4353927054535982366758) (lf 105564659515436)) (node (lf 1302559) (lf 1459208065542299652) (lf 974899) (lf 126458870415456)) (node (lf 88253503491431971867082756) (lf 778319) (lf 3244303) (lf 88253503491431971867082756)))) (node (node (node (lf 1106053) (lf 127005875298467) (lf 6107619411) (lf 3309863)) (node (lf 1187975) (lf 1071953480082866342) (lf 140202833862815) (lf 14362402902)) (node (lf 6715326495144419672198) (lf 12550750362) (lf 15638257833) (lf 105565330604086)) (node (lf 35736342700049) (lf 468414498119122952) (lf 1007707) (lf 35736342700049))) (node (node (lf 9463472261) (lf 128105521160359) (lf 122610110881943) (lf 3326271)) (node (lf 10805715085) (lf 97318390276241) (lf 9445746397716005191888) (lf 11544002604)) (node (lf 6789122479188201341064) (lf 69823350956063) (lf 892973) (lf 109964048269376)) (node (lf 123705863938193) (lf 1695949) (lf 572024230804963390) (lf 123705863938193))) (node (node (lf 40133852209157) (lf 129205167038635) (lf 123709622395033) (lf 3342667)) (node (lf 1220629) (lf 3557187605) (lf 59380608024612) (lf 105564391079976)) (node (lf 120409073868947) (lf 141300197695649) (lf 140203773485287) (lf 117661166649416)) (node (lf 29139809902627) (lf 3984911095072614285324) (lf 3252619) (lf 29139809902627))) (node (node (lf 110512261177481) (lf 1062946280693907620) (lf 15101305037) (lf 3342703)) (node (lf 47830836387863) (lf 101167352037526) (lf 1071984270166769830) (lf 117659287601196)) (node (lf 2080595991) (lf 918844288368394372) (lf 811091) (lf 2080595991)) (node (lf 1368103) (lf 1827023) (lf 3195157) (lf 1368103)))) (node (node (node (lf 1335431) (lf 1384489) (lf 14832836757) (lf 3244337)) (node (lf 1433735) (lf 26941055115281) (lf 9371954918371161129118) (lf 10470227992)) (node (lf 18143619768341) (lf 483373) (lf 1925227) (lf 126456051843126)) (node (lf 10625612834976808763408) (lf 128107668906183) (lf 8523833403) (lf 10625612834976808763408))) (node (node (lf 10000375941) (lf 6789194545579406164104) (lf 122060287959190) (lf 3227973)) (node (lf 14027071633) (lf 11879686289) (lf 9445746396616225063072) (lf 12886179904)) (node (lf 7969822190145161576584) (lf 69823216705583) (lf 1957999) (lf 123158187999296)) (node (lf 123708011454617) (lf 1794255) (lf 17181958366) (lf 123708011454617))) (node (node (lf 40134926016521) (lf 1417261) (lf 6241869907) (lf 3227987)) (node (lf 1243022085866012676) (lf 34638307680279) (lf 1892455) (lf 13892911144)) (node (lf 121506840682651) (lf 140750441808032) (lf 17248886961) (lf 14362992726)) (node (lf 24741763391493) (lf 15906480325) (lf 3350935) (lf 24741763391493))) (node (node (lf 1207006484530044932) (lf 3288719399) (lf 1826911) (lf 10201653272)) (node (lf 10256632915856673923090) (lf 101717107875993) (lf 1908841) (lf 12214255668)) (node (lf 6375858207) (lf 1468229558850879559) (lf 1040503) (lf 6375858207)) (node (lf 56628003282983) (lf 53331750395921) (lf 3227927) (lf 56628003282983)))) (node (node (node (lf 873787397950718084) (lf 468400752277372964) (lf 52232641470535) (lf 3195197)) (node (lf 1187857) (lf 11215908654132547092496) (lf 53332689952801) (lf 102264782405656)) (node (lf 17593863946260) (lf 434221) (lf 7449960491) (lf 109963645616186)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 893021) (lf 123705863954589))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 15101272279) (lf 3211591)) (node (lf 1543675923) (lf 12953460881) (lf 7181492323) (lf 1695900)) (node (lf 1270064576834289691) (lf 96111964126363120197550110) (lf 13503516619794991923246) (lf 1597519)) (node (lf 3422855203) (lf 1053962173398220994) (lf 17249067201) (lf 3422855203))) (node (node (lf 9740205152083120300036) (lf 3984712917445207425036) (lf 122060556427418) (lf 3211615)) (node (lf 86321931657349) (lf 531458844581576742) (lf 61029808136231) (lf 139649252048936)) (node (lf 990879889489084564) (lf 1630403) (lf 1153052362061512880) (lf 17046683727)) (node (lf 2751766533) (lf 8707854109071898083468) (lf 3326217) (lf 2751766533))) (node (node (lf 95118293049477) (lf 7449468971) (lf 53332690001951) (lf 1105972)) (node (lf 100615582834835) (lf 1531963) (lf 7047274569) (lf 13422362676)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 8523800679) (lf 14966595743)) (node (lf 10846928735012546469922) (lf 114912724066449) (lf 3244315) (lf 10846928735012546469922))))) (node (node (node (node (lf 286725) (lf 100617059377319) (lf 14027399313) (lf 3260709)) (node (lf 647199) (lf 11879702699) (lf 123710025195735) (lf 13422878792)) (node (lf 100615985488019) (lf 1532074) (lf 7047028777) (lf 15435874356)) (node (lf 35736342749209) (lf 44535120453641) (lf 7986667575) (lf 35736342749209))) (node (node (lf 2483200005) (lf 128104447402149) (lf 531476438915366934) (lf 3211583)) (node (lf 5436088337) (lf 11879702697) (lf 123710025113761) (lf 126454038577176)) (node (lf 101715094462601) (lf 35738356211743) (lf 893035) (lf 126456320278586)) (node (lf 106113677893785) (lf 745551) (lf 69826438225983) (lf 106113677893785))) (node (node (lf 1630343) (lf 102816082665643) (lf 15101272265) (lf 3244363)) (node (lf 3025491222364862709779) (lf 3691405347) (lf 7315726373) (lf 94569274638376)) (node (lf 102815008776339) (lf 4362592289) (lf 17114718439) (lf 17047249022)) (node (lf 93469629776035) (lf 6241755205) (lf 3187075) (lf 93469629776035))) (node (node (lf 110512261111941) (lf 130303739125925) (lf 15101305051) (lf 3244399)) (node (lf 30238247673875) (lf 12349530278) (lf 131407277777095) (lf 13087637548)) (node (lf 2214846487) (lf 13758963909) (lf 1007715) (lf 139653010145376)) (node (lf 95119098552483) (lf 909391) (lf 3260687) (lf 95119098552483)))) (node (node (node (lf 1204357) (lf 127005875364007) (lf 5839151123) (lf 3326247)) (node (lf 1302673) (lf 1450033) (lf 140202699612375) (lf 15033491552)) (node (lf 7895918115861830975622) (lf 4362559541) (lf 128108608430249) (lf 13087719478)) (node (lf 53328528744465) (lf 468418346611163144) (lf 1007675) (lf 53328528744465))) (node (node (lf 10000343173) (lf 97318121808009) (lf 122609976533143) (lf 3350935)) (node (lf 11879456909) (lf 11879686313) (lf 8302034753247350751392) (lf 1278004)) (node (lf 7969714099905612644488) (lf 34638576148527) (lf 15906726061) (lf 12885549120)) (node (lf 123708011454621) (lf 1679555) (lf 572024230268092478) (lf 123708011454621))) (node (node (lf 40134925950981) (lf 129205167055019) (lf 1008925627905540248) (lf 3178833)) (node (lf 29138736029715) (lf 3557072917) (lf 57181181870116) (lf 13087604776)) (node (lf 981871590655615122) (lf 106115221553312) (lf 17248936145) (lf 126457259802696)) (node (lf 2751766563) (lf 14027432133) (lf 3260675) (lf 2751766563))) (node (node (lf 110512261243017) (lf 8707655931444491223180) (lf 15101304989) (lf 3252619)) (node (lf 47832447000599) (lf 12282282134) (lf 127558852591782) (lf 123156845821996)) (node (lf 6375596059) (lf 1630279) (lf 811059) (lf 6375596059)) (node (lf 30239321546787) (lf 1958095) (lf 3227925) (lf 30239321546787)))) (node (node (node (lf 1335443) (lf 22542605918217) (lf 1777861) (lf 3309873)) (node (lf 1695903) (lf 35737416572945) (lf 1843297) (lf 92369177608216)) (node (lf 13745439023113) (lf 4362510381) (lf 7449976939) (lf 139650191573046)) (node (lf 10625756967207516225552) (lf 114912455598217) (lf 8255266875) (lf 10625756967207516225552))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 118761685827734) (lf 3260741)) (node (lf 14027202705) (lf 106114751733905) (lf 843875) (lf 1597596)) (node (lf 7969822190145161560200) (lf 69823216705567) (lf 69826438324327) (lf 126456722931776)) (node (lf 123708011454609) (lf 1925327) (lf 140754603065566) (lf 123708011454609))) (node (node (lf 40134926082057) (lf 3020251173) (lf 14967087323) (lf 3277139)) (node (lf 86321931657363) (lf 30239992635415) (lf 61029942616135) (lf 117659019165736)) (node (lf 86322065875085) (lf 1153027619828400288) (lf 1153052362330144944) (lf 15034081376)) (node (lf 3020234789) (lf 13758931085) (lf 3178761) (lf 3020234789))) (node (node (lf 95117487743109) (lf 4228259887) (lf 53332690034775) (lf 1278087)) (node (lf 10256777031044749778962) (lf 106115288604825) (lf 860263) (lf 12482723892)) (node (lf 3468267126628559306774) (lf 1468229559387799623) (lf 974951) (lf 3468267126628559306774)) (node (lf 56628540153895) (lf 53331750363153) (lf 3277079) (lf 56628540153895)))) (node (node (node (lf 1089541) (lf 468396903785332744) (lf 52232641470487) (lf 3244349)) (node (lf 2214731785) (lf 97318524526761) (lf 53332622934096) (lf 105563317338136)) (node (lf 13745371906056) (lf 1423172670513905708) (lf 4501501009324950700074) (lf 12482895930)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 8188166236) (lf 106113677910169))) (node (node (lf 7231862348606289805445) (lf 1400875) (lf 14564384969) (lf 3227975)) (node (lf 3422724115) (lf 3691421747) (lf 6913024035) (lf 14362574934)) (node (lf 87421711769747) (lf 96114251527134608856825886) (lf 13503584176538449985582) (lf 1695939)) (node (lf 2886000675) (lf 1679437) (lf 141304358772929) (lf 2886000675))) (node (node (lf 84122371432581) (lf 97318390292645) (lf 1810525) (lf 3244383)) (node (lf 10537345173) (lf 531458844581576726) (lf 4353927054535982596166) (lf 11543150636)) (node (lf 990879889489084556) (lf 1613893) (lf 1153051262549885104) (lf 17047347326)) (node (lf 3557138469) (lf 1695823) (lf 3178765) (lf 3557138469))) (node (node (lf 112711552966797) (lf 4228243495) (lf 69825498701855) (lf 12214919222)) (node (lf 118207768879251) (lf 4228341811) (lf 7047274537) (lf 647220)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 8523800663) (lf 10671579287)) (node (lf 10847144907794660253730) (lf 15101206733) (lf 3277083) (lf 10847144907794660253730))))) (node (node (node (node (lf 286739) (lf 127005338443943) (lf 15101206673) (lf 3211559)) (node (lf 647215) (lf 11745452199) (lf 140202833862871) (lf 1105999)) (node (lf 118209782145171) (lf 1532058) (lf 7047028777) (lf 17046683700)) (node (lf 53328528793625) (lf 44535120437257) (lf 1040507) (lf 53328528793625))) (node (node (lf 4630683653) (lf 101716705222823) (lf 531472590289027094) (lf 3244351)) (node (lf 5436219409) (lf 12953460911) (lf 141302345490593) (lf 139648178307096)) (node (lf 119307280507017) (lf 69823350956087) (lf 7315742765) (lf 139650460008506)) (node (lf 123705863938201) (lf 876623) (lf 572024230805094494) (lf 123705863938201))) (node (node (lf 1122313) (lf 129204361732267) (lf 15101272217) (lf 3260747)) (node (lf 10403111059) (lf 3691405331) (lf 7315431461) (lf 11274715176)) (node (lf 120407194820755) (lf 4362477601) (lf 16040911023) (lf 13422420040)) (node (lf 1351717) (lf 7315497029) (lf 3195139) (lf 1351717))) (node (node (lf 92919001391241) (lf 130303739125901) (lf 123709890977949) (lf 3285391)) (node (lf 47830433718291) (lf 12349530262) (lf 130857454854342) (lf 109962706092076)) (node (lf 4228128799) (lf 13490495621) (lf 1007699) (lf 139653412798566)) (node (lf 95119098552453) (lf 1712335) (lf 3293455) (lf 95119098552453)))) (node (node (node (lf 1597573) (lf 6715398561535624495238) (lf 6107586579) (lf 3195179)) (node (lf 1695889) (lf 26941189365801) (lf 140202699579551) (lf 15436144742)) (node (lf 7896026205551422750854) (lf 532539) (lf 15638012073) (lf 12214460470)) (node (lf 53330676293657) (lf 468418346611146760) (lf 8523833451) (lf 53330676293657))) (node (node (lf 11074084997) (lf 128104984289445) (lf 122060287959238) (lf 3178821)) (node (lf 10805715081) (lf 106114751766673) (lf 9445746397716005191840) (lf 12215091254)) (node (lf 7969822190145161576596) (lf 34638576148511) (lf 15906480301) (lf 13893107776)) (node (lf 106113677861009) (lf 1794253) (lf 572022031244836926) (lf 106113677861009))) (node (node (lf 22541666230281) (lf 129205167022243) (lf 1794139) (lf 3211601)) (node (lf 29138736029701) (lf 29140413874196) (lf 59380205125668) (lf 109962437656616)) (node (lf 88521223397525) (lf 140750441873584) (lf 17248919785) (lf 139651399532616)) (node (lf 3020202019) (lf 14832771277) (lf 3285391) (lf 3020202019))) (node (node (lf 7379454313395251101828) (lf 1062946280693907596) (lf 123709890863261) (lf 3187075)) (node (lf 47832446984211) (lf 106115288719529) (lf 1071984270166769830) (lf 126455380754476)) (node (lf 4228112407) (lf 56630687899719) (lf 679987) (lf 4228112407)) (node (lf 56627600613411) (lf 1712209) (lf 3277077) (lf 56627600613411)))) (node (node (node (lf 1597587) (lf 26940786647049) (lf 120960776175764) (lf 3326257)) (node (lf 1695919) (lf 11215841098488869093392) (lf 53332690051153) (lf 94568200896536)) (node (lf 18143619768329) (lf 532533) (lf 7449960547) (lf 105565599039546)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 1007725) (lf 88521357631641))) (node (node (lf 13221601413) (lf 8560118005452542083208) (lf 999917878962077846) (lf 3342661)) (node (lf 7674638256168252833928) (lf 12953460905) (lf 876643) (lf 13423050824)) (node (lf 1269787) (lf 69823216672815) (lf 69826438324271) (lf 139650862661696)) (node (lf 8265006124671624741008) (lf 1794243) (lf 17114710238) (lf 8265006124671624741008))) (node (node (lf 9740061028098951421956) (lf 3288703013) (lf 14832853147) (lf 3342675)) (node (lf 10268876947) (lf 34638307581975) (lf 57731273252903) (lf 123156577386536)) (node (lf 720662262378037388) (lf 1153027619828400288) (lf 1071986469257216176) (lf 15435874383)) (node (lf 29139809902597) (lf 15906611405) (lf 3211529) (lf 29139809902597))) (node (node (lf 95118293082253) (lf 7449485359) (lf 69825498701915) (lf 11275395112)) (node (lf 10256777044239291965458) (lf 101717040758936) (lf 7047274569) (lf 12885426228)) (node (lf 10805829787) (lf 127008023060679) (lf 974935) (lf 10805829787)) (node (lf 56628540137507) (lf 12396576851988690042896) (lf 3326231) (lf 56628540137507)))) (node (node (node (lf 1409359877) (lf 468400752277372936) (lf 47834326425623) (lf 3277117)) (node (lf 3288473609) (lf 106114751783085) (lf 53332622934048) (lf 13087473688)) (node (lf 17593863946248) (lf 35738356244535) (lf 16040943787) (lf 13893058618)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 2089087) (lf 123705863954585))) (node (node (lf 1122439) (lf 58827026554915) (lf 14564384921) (lf 3342663)) (node (lf 5570207763) (lf 3557187619) (lf 7047241765) (lf 15033663584)) (node (lf 102815008792731) (lf 96114251522628260181950494) (lf 16040943847) (lf 14362894422)) (node (lf 3615787041520735256611) (lf 5436448837) (lf 17248821441) (lf 3615787041520735256611))) (node (node (lf 92918464454789) (lf 97318390292621) (lf 6510321755) (lf 3277151)) (node (lf 10268876933) (lf 531454995955236886) (lf 4353927054535982596134) (lf 100067101294636)) (node (lf 990878240020267148) (lf 5167980613) (lf 1007735) (lf 126458199326806)) (node (lf 3020201989) (lf 663631) (lf 3162383) (lf 3020201989))) (node (node (lf 918828891648401540) (lf 7449468967) (lf 69825364451415) (lf 12483354682)) (node (lf 100615985504407) (lf 4228341803) (lf 57731273269289) (lf 1695796)) (node (lf 14966579355) (lf 1646665) (lf 8523800631) (lf 14966579355)) (node (lf 10847144912193109418018) (lf 14027432081) (lf 3178785) (lf 10847144912193109418018))))) (node (node (node (node (lf 141839281831940) (lf 127005875314855) (lf 8265082710607389065360) (lf 3227943)) (node (lf 1216014783430770704) (lf 16040452267) (lf 123710025162911) (lf 1695879)) (node (lf 118209782210711) (lf 12550750362) (lf 15638257865) (lf 102266795671606)) (node (lf 53330676293663) (lf 468418346611163204) (lf 1007723) (lf 53330676293663))) (node (node (lf 4630814725) (lf 101716168335497) (lf 531476438915268630) (lf 3277119)) (node (lf 2951695242168969035784) (lf 106114751766697) (lf 141302345441441) (lf 11275567144)) (node (lf 119309428007049) (lf 69823350956079) (lf 893005) (lf 13087801408)) (node (lf 106113677893777) (lf 1486246157188972620) (lf 572024230805094462) (lf 106113677893777))) (node (node (lf 22541666164741) (lf 102815948431523) (lf 14564270233) (lf 3293515)) (node (lf 84672462880915) (lf 3557187621) (lf 59380608024644) (lf 102265856147496)) (node (lf 120409073901723) (lf 35738289045536) (lf 17114718383) (lf 13893173320)) (node (lf 24741763391523) (lf 7315628109) (lf 3227907) (lf 24741763391523))) (node (node (lf 110511187435657) (lf 792728653582860428) (lf 14832853149) (lf 3309935)) (node (lf 30238650343447) (lf 101167352037526) (lf 130857454854310) (lf 13892943916)) (node (lf 6375612447) (lf 13758931077) (lf 1007667) (lf 6375612447)) (node (lf 92370051022980) (lf 1695943) (lf 3326223) (lf 92370051022980)))) (node (node (node (lf 1204359) (lf 8486285992611741450374) (lf 1522266157846519826) (lf 3178801)) (node (lf 1302663) (lf 35737416622121) (lf 8265145767599913156766) (lf 17046757502)) (node (lf 1253401) (lf 483381) (lf 128108541313192) (lf 13893025846)) (node (lf 53330676293649) (lf 119310502125765) (lf 8523833435) (lf 53330676293649))) (node (node (lf 13221568645) (lf 128105521160357) (lf 999917878962077846) (lf 3195205)) (node (lf 14026940553) (lf 12953460909) (lf 9445746397716005126304) (lf 12483526714)) (node (lf 7969822186296669536392) (lf 69823216705591) (lf 130307833036972) (lf 117660629778496)) (node (lf 123705863905425) (lf 1925325) (lf 17181958382) (lf 123705863905425))) (node (node (lf 40133852274697) (lf 1053937981860438178) (lf 6376104027) (lf 3342673)) (node (lf 1243006692703223812) (lf 1499191) (lf 59380607778852) (lf 11274936360)) (node (lf 88521223397517) (lf 140750441873568) (lf 15906709681) (lf 14362001487)) (node (lf 3557072931) (lf 15906513101) (lf 3326211) (lf 3557072931))) (node (node (lf 1155085) (lf 1062946280693858444) (lf 14832738461) (lf 3219847)) (node (lf 47832447049751) (lf 106115288719513) (lf 130857387475110) (lf 139649520484396)) (node (lf 6375596055) (lf 1468220762757857351) (lf 549504032302579762) (lf 6375596055)) (node (lf 30239724216359) (lf 53331750395977) (lf 3211543) (lf 30239724216359)))) (node (node (node (lf 1597603) (lf 216195324652584968) (lf 1761367) (lf 3178813)) (node (lf 927837191354318982) (lf 11215908654132681342992) (lf 53332690051105) (lf 10200973336)) (node (lf 18143619751945) (lf 532525) (lf 8255299691) (lf 13087752250)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 1007709) (lf 106113677910173))) (node (node (lf 11074183301) (lf 8560118009301034123400) (lf 122060220711062) (lf 3162439)) (node (lf 1204243) (lf 11879653521) (lf 811043) (lf 1278031)) (node (lf 1270064574955216914) (lf 69823216672799) (lf 69826438291503) (lf 13423370312)) (node (lf 2617548835) (lf 1925339) (lf 17249067233) (lf 2617548835))) (node (node (lf 9740205143287027277828) (lf 3020201997) (lf 14967070875) (lf 3277149)) (node (lf 10537312403) (lf 279253416822489110) (lf 61029808365639) (lf 126455112319016)) (node (lf 8117288054694580748428) (lf 1614019) (lf 1153052362329948336) (lf 15436734566)) (node (lf 3557105701) (lf 14832738445) (lf 3227913) (lf 3557105701))) (node (node (lf 112711552868493) (lf 4228243499) (lf 69825498701911) (lf 11543830572)) (node (lf 87421443301523) (lf 105565532782744) (lf 7047274537) (lf 1597492)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 974903) (lf 10805829783)) (node (lf 56628540203047) (lf 14027432137) (lf 3195163) (lf 56628540203047)))) (node (node (node (lf 2483101701) (lf 468400752277356552) (lf 52232641372183) (lf 3326269)) (node (lf 5435957257) (lf 11879702701) (lf 53332622835744) (lf 10201194520)) (node (lf 17593863929864) (lf 69823350956091) (lf 130857723322538) (lf 117660227125306)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 69827243663455) (lf 123708011454623))) (node (node (lf 1237127) (lf 10994736874783114616866) (lf 123709622509769) (lf 3162443)) (node (lf 3422740499) (lf 3557187603) (lf 7315677221) (lf 15436316774)) (node (lf 102814874558611) (lf 1581121) (lf 17114718443) (lf 15033983072)) (node (lf 11208532131) (lf 6241787981) (lf 141304291655872) (lf 11208532131))) (node (node (lf 92919001325701) (lf 130304007577771) (lf 6510321741) (lf 3318163)) (node (lf 10537312389) (lf 531458844581478422) (lf 4353900032388126785574) (lf 102266124582956)) (node (lf 990879889489035404) (lf 4899512325) (lf 974947) (lf 139652339056726)) (node (lf 3557072901) (lf 647239) (lf 3211535) (lf 3557072901))) (node (node (lf 253969) (lf 7449600047) (lf 69825364418591) (lf 12886007872)) (node (lf 118208171548823) (lf 4501284809600976371738) (lf 860233) (lf 14362001460)) (node (lf 14966579351) (lf 44535120453701) (lf 7986798679) (lf 14966579351)) (node (lf 100616656707747) (lf 15101206729) (lf 3326241) (lf 100616656707747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9e211856d05b5 0xc8e07784790646 0x1da62c180eb0849 0x7cc26e856b05b1) (w 0x142410382368ed7 0x1dbe2a385ae8edb 0xa542ee866d0c1d 0xbcc1aa4295810e)) (q (w 0x1c2e885ce86ab 0x171c33586428b9f 0x171a3b8c007074e 0x172600385c78b92) (w 0x21c2e2866f0bbd 0x74c2644773800e 0x9ba3bbc4b30eeb 0x16043b5477980ea))) (q (q (w 0x1dee0f982d88ed7 0x31a3bec2af06a1 0x1d405a40f781ee 0x21c2e885e68eff) (w 0xc122f3c63d0ba3 0x19b42e94781827a 0x1e0e04380590bba 0x4223c2c4770939)) (q (w 0x19023c3c17b018a 0x21c1d385df0cde 0x1e2e19785a88f13 0x623c6c17d0295) (w 0x1bd238bc7170cfa 0x19bc306478f85e6 0x111c06a812e8c1b 0xaac15a86e08f23)))) (q (q (q (w 0x17de33785f68f27 0x25a3cac1b10255 0x80c11b47978542 0x7fc17042a18542) (w 0x1e6e10182e08f33 0xe6a3cec2bb0599 0x1e7e00c835706b2 0x1e8625984f30995)) (q (w 0x16ba3d1c3750865 0xc942d347a58a86 0x1ea610180968f4f 0x1eae11b81bf0471) (w 0x1eb622380db0255 0xc123d7c2430605 0x11dc2d447b182ea 0x1ed612383088f67))) (q (q (w 0x16c23dbc32f0e69 0xad41a547b9890a 0x1ef632083a68f77 0x25a3dfc13f018d) (w 0xb6a3e0c7af0f02 0x1f023e1c57d065e 0x159c2d447c580ea 0x15742d547c78ac2)) (q (w 0x27c1c345ab8b5a 0x115c24845ad8712 0x145426347c982fa 0x6dc0fc47cb8a26) (w 0x26c1a347cd8426 0x12cc26447cf813a 0x1f4e08087a28fa3 0x170e2e1863f074d))))) (q (q (q (q (w 0x18fe15c82a5012d 0xe6e03083650735 0x189a151c2a3012d 0xd523eac5e30cca) (w 0x86a1aac1ad0566 0x8623ebc1f309fa 0x1dea3ecc4f703e6 0x14c08d477b8b02)) (q (w 0x7bc19582d88fb7 0x1f7603d826e8657 0x12cc3efc1e909bd 0xe9c2e686448fc3) (w 0x156a322c6570b9b 0x48411846578a1a 0x1f960e282cc8fc7 0x4043f3c2f105c9))) (q (q (w 0x1fae2b987648fd3 0x47a3f6c1a302bd 0x125c08c47ef80a6 0x190e32183a68fe3) (w 0x1dea389c5770e25 0xb8a3f9c2c1063a 0x12cc26d47f5840e 0x177e2ef80868fef)) (q (w 0x1fe6156829d012d 0xc023fdc36d09bd 0x160c16d4301827a 0x75c3ce47fd81d6) (w 0x39c07187728fff 0x200e1ba84e49003 0xb72402c3f30715 0x7a417548078576)))) (q (q (q (w 0x192632483a69013 0x1e6a405c3150e69 0x150c272479b85da 0x175e33585d6901b) (w 0x18c2407c06b046d 0x170400346318cd6 0x6840af45c18cda 0x1f163e087c51023)) (q (w 0x16a2408c0751021 0x11cc21048138b0a 0x151427348158812 0x91c0e14817840a) (w 0x78c12382669033 0x93e28e824e9037 0x147607084710861 0x156233ec67d012d))) (q (q (w 0x10c240ec3eb07ca 0xacc3cb481f8202 0x19d428286828f2f 0xd4409e863e9043) (w 0x10c2764823860a 0xf9c40648258082 0xfac1f485b2904f 0x1fae2b887ea9053)) (q (w 0xb8a415c4530859 0x3f43d4482d8406 0xc0a3d4c2e505c6 0x75c166482f8492) (w 0x20ce22a83049063 0x156241ac0450739 0xb6241bc5070a86 0xbcc1a548398576)))))) (q (q (q (q (q (w 0x1dfa41ec2b51077 0xaec3bd477f8806 0x1c4e2b88712907f 0x1dfe15781a70efd) (w 0x21060f4853109d9 0x137a421c243060d 0x19942f1441f883e 0x1f563ea80868bc7)) (q (w 0xdd421a48458676 0x211e18786ae886b 0x17f62ee866d0bf9 0x6f2424c0870322) (w 0x17f4043484b83d6 0x21362dc83508bfb 0x213e15785bd06a1 0x214623f847d0f11))) (q (q (w 0x1b7a427c1ab109d 0x16e43b74853861e 0x14fe29f85ae8edf 0xb8233ec71d0cf9) (w 0xbaa42ac03f0082 0x9b242bc03f0082 0xd3a1ebc3d507ae 0x3f4172485985de)) (q (w 0x1904337866090b7 0x16a2320c3a70a72 0x171c2fc485d88e2 0xc0a2e3c137000e) (w 0xa7c04b485f848e 0x4fc18248618562 0x13242b582cc90c7 0x219e2c2859a90cb)))) (q (q (q (w 0x9b2434c56b0991 0x11c42da486b8a5a 0x21be0f9821a90db 0xa222e2c5c5000d) (w 0x3ac16e4871840a 0x21d6176834a90e7 0x21a3eac7d50671 0x12cc26e45e38bc6)) (q (w 0x1e1e01f878690ef 0x93a3e4c3e90f91 0xd641bc424f850e 0xdde1ac837686f3) (w 0x123a1bdc35906f5 0xd5c1b4448f87d2 0x12461f4849086d3 0x83a106c0410419))) (q (q (w 0xfc084420f8082 0x43601f810c8213 0x101a085c03f0215 0xf4036440787ca) (w 0x205e284881680db 0x14e2240c3e10901 0xf741fa453987c6 0x14ee1f1853a87eb)) (q (w 0x1f0a150c2ed0541 0x13cc3e847c38582 0xe6e223839a8fa3 0x19023bbc4f70eed) (w 0x160c191464187c6 0x1ea617887a88647 0x21a003c5cb000d 0x177404345cb8bc2))))) (q (q (q (q (w 0x21e2f280868bbb 0x103a1d3c647074d 0x195420745e18ca6 0x103e328840e8bcb) (w 0x188231bc66d0c6d 0x19b42ee46218cda 0x17a633785e88bbb 0x18ba30cc66f0c31)) (q (w 0x19bc2e2462f8cde 0x191e33787bc8b8b 0x17aa31dc66b0c75 0x19ac2f845eb8cd6) (w 0x180633586008be3 0x103a303c66b0c0d 0x1994301440f8cd6 0x18ce33286328c07))) (q (q (w 0x21a003c665000d 0x197c1d340878cbe 0x176631585d8874f 0x17fa2fac62b0be9) (w 0x18ac30545ff8c56 0x185631586148c17 0x18a230fc62b0c3d 0xd5c00c46298c56)) (q (w 0xeae1d5801886af 0x621acc3590031 0x1ce400c43b5876a 0x194639d80188c57) (w 0x62329c7370031 0x1b2c00c46558dc6 0x19963a180188cbf 0x62335c6b30031)))) (q (q (q (w 0x1cf400c466d8e82 0x1ace37b80188cdf 0x62365c7270031 0x1a7400c46e38e16) (w 0x6639f80188d3b 0xee200ac0150771 0x5c1dc400d801a 0xee634083b8802f)) (q (w 0xdc21b7c3df06dd 0xf7c1b9437187be 0x1946343865086e7 0xdda1bcc3e706f1) (w 0xf9c1bd437787ce 0xd66021835886f7 0xee2315c6850c55 0x1a0c32943b98d0e))) (q (q (w 0x195633b86548ca7 0x199232fc6750cbd 0x19cc33546658d1e 0x19b6346866c8cd7) (w 0x1aca337c6890cdd 0x19fc36546738cf2 0x1ace33d86e28d03 0x62338c6710d39)) (q (w 0x16e441140198d16 0x92400a86808d17 0x924006872d048e 0x340f3469d8e5a) (w 0x9b4133852b002e 0x172429386428d97 0x91c32880968dc7 0x5241da46f78486))))))) (q (q (q (q (q (q (w 0x1c2e15d82da876b 0x25a393c1d70d4d 0x12dc2b747378602 0x19242e685e10b9e) (w 0x15ba39cc47508ee 0xab439b473b896a 0x17405a429d853a 0x1cfe1da83048e7b)) (q (w 0x15c43f582090cc9 0xaf415f85c88e83 0x1d0e0a08304857b 0x20ea3dec82f0029) (w 0x216c3fc4823854e 0x1dca41dc2ef0696 0x89c096485b8c56 0x7a416e80e10256))) (q (q (w 0x5ec062810c844f 0x21e62be82d8821b 0xdca43dc1d3043d 0x86a43ec3df0bce) (w 0x200243fc1eb038e 0x3ac397488183d6 0x4de2fc81369107 0x19aa2fcc1ef1101)) (q (w 0x1c5a440c017002a 0x195238bc017002a 0x10c2442c015002e 0x199c29c48878f0e) (w 0x343404889810e 0x19ca445c017002a 0x223600b8015001a 0x86a442c00d1109)))) (q (q (q (w 0x62c08f488f808e 0x11ec3c44891809a 0x3438b489388ea 0x13dc25984de8e2f) (w 0xdc244ac58103e6 0x1eca44bc5cb0c76 0xfbc44947b38af6 0x16443d9489987e6)) (q (w 0x41c248842c9137 0x3400a86b2913b 0x223244fc70f002e 0xc7c3d9488d8dfa) (w 0x170c32548a18b22 0x13dc26448a387ea 0xca42e548a58966 0x227421948a7864e))) (q (q (w 0x22060068880913b 0xbaa445c72d1115 0xccc2d448a981c2 0x5c00a865e8667) (w 0xcca455c6d1001a 0x1692199c59108f6 0x64a456c3e307c2 0x59c2d441938bfa)) (q (w 0x6241a345fd82ca 0xf8424f48af8526 0x12ec26f48b187ba 0x22d6029821a9167) (w 0x22de10c801f0439 0x4620c8c1910941 0x22ee0c288b982da 0x219245ec1cb0991))))) (q (q (q (q (w 0xcd42ef48bf83ae 0x6140b948c1866e 0x230440085df08f6 0x87c0db821c9187) (w 0x231e0ec821e918b 0x12142d948c9808e 0x23360c485ca9197 0x233e16c85f905b5)) (q (w 0x86a45ec4b71179 0xf8424d41138226 0x14c1c548d187ba 0x1186322846091a7) (w 0x19160c280e70239 0xbfa46ac613052d 0xcbc2d348d7865e 0xc3418786f491b3))) (q (q (w 0x237607a811c91b7 0x171430982971189 0x235a462c5df010e 0xc3c34b48d78582) (w 0x238610484e691bf 0x1722471c2d50439 0x137a472c643096e 0xb0419548e78ad2)) (q (w 0x23a625a84c68657 0x862475c2750c81 0x14e2476c27d04ea 0x1272330c60d0cc2) (w 0x1b6a0b7c16302de 0x23be188830f0efa 0x1dd2478c4711025 0x16dc46548f3896a)))) (q (q (q (w 0xffc21f84b09197 0x10fe3b1874d0ebe 0x226a47ac07d02bd 0x14542b7489b865e) (w 0x23e608287a291ef 0x16923bac5290ee9 0x16a247dc57b08ee 0x161447ec3250afa)) (q (w 0x24060f9821c91ff 0x240e16182c50b89 0x2416204840b0ee1 0x169a479c52511e5) (w 0x179c1b749078ace 0x179e26e84db03e2 0x24261b7863b0c85 0x242e15d832505b5))) (q (q (w 0xb32151c2b70545 0xfdc1ec490d83be 0xc5418686f287ef 0x24460c68346921f) (w 0x109a489c36d09b5 0x75c452491586d6 0x1ff42b68422914b 0x163c2d2491781d6)) (q (w 0x246e2b484da9233 0x24762c6858f0f11 0x131a48fc20905d5 0x158c2cd492186b6) (w 0x3c62f880f09247 0x17c619383290f11 0x131a492c1d7099d 0x6041a549279246)))))) (q (q (q (q (q (w 0x238e471811c9253 0x177a495c56d0849 0xdac219492d9206 0x24be16e84df01c2) (w 0x1dca084c17f0211 0x109a3b9c1ef03d6 0xaac2a9493186da 0x24d61b684209267)) (q (w 0x127a49bc8e70841 0x10b249cc09f0136 0x16e42d7493b8876 0x1e9e2c287a6927b) (w 0x139a49fc197012d 0x14f440149418a7a 0x24fe0d3893e9287 0x172a4a2c1cf0b91))) (q (q (w 0x5dc09749478c0e 0x3f409849498266 0xc94409494b85e2 0x17043168360929b) (w 0x253e2a1893c8b83 0x2546080843d0865 0x2392174c0fd05d1 0x16342b748e5896a)) (q (w 0x12724a9c6430bc2 0x32c166495588ea 0x10da4abc1d7057e 0x13b24acc3e707d2) (w 0x2202276c50b06ea 0x12408f46b98d72 0x111c20a4881819a 0xe44277495b81b6)))) (q (q (q (w 0x5ec085439189ce 0x25760c687ee8217 0x16a24afc06b0471 0x23042ef896188f6) (w 0x24fc1a549638afa 0x259e022823892cb 0x15e419385370b4d 0x25c0bd830492d3)) (q (w 0xb8c10189650566 0x314085496585ca 0xc3c18886da8217 0x25b6473842492d7) (w 0x1a6a4b7c5850b49 0xd7c3b84971862a 0x12cc3fd497386ba 0x63c25047fb89ea))) (q (q (w 0x41421b497587e6 0xdde021837692ef 0x25e606f80d70ce5 0x242623b84751211) (w 0x1cfa48dc91b0849 0xe5a39fc0130016 0x52a4bdc42b0852 0xc1405a83d902a2)) (q (w 0xe4016825b04c6 0x1322005c0730016 0x199227ac4b309ea 0x25f63ad8017002a) (w 0x25fe1af81df0995 0x1bba4c0c2490611 0x11c49649838626 0x704107492d809a))))) (q (q (q (q (w 0x1d6c006897c930b 0x1e409f866492fb 0xde24c3c15f02b2 0x10c1bd43798086) (w 0x1c5e38e871686f7 0x250a442c6e71109 0x1d0438949438a0e 0x262635b87888e83)) (q (w 0x24224b2c2ed12c9 0x15fc48d490987c2 0x224e1f088929237 0x245a428c3e110a1) (w 0x160c3b349178b06 0x22661f088988ecf 0x13a239cc3e10e71 0x1cfa4c5c3e707d6))) (q (q (w 0x50422c473f801e 0x14ac29e851e88b3 0x5040ae498d8492 0x242e2be890a931f) (w 0x206243dc50310f5 0x1f1c3bd481983c6 0x264e17782e49323 0x26560ea81c90b91)) (q (w 0x1dd24cbc0530239 0x17cc07a499989ee 0x2e407a499b8bc6 0x267e05c811c933b) (w 0x2686383830f0de1 0x227a4d1c24304cd 0x1aca4d2c46f08ce 0x269e4318303049a)))) (q (q (q (w 0x1c1c4d4c24b0605 0x1cda4d5c9a5061e 0x14ac124826d00ea 0xc6438386dd055e) (w 0x1c3c4d289ab061e 0x552383c6f10cf6 0x21c33340338066 0x62c026811c8e6f)) (q (w 0x16a413f85a4934b 0x26b603c826e9357 0x26be36e83190de1 0xc224d8c0db05e9) (w 0x269c44f49b3849a 0x14ac44f49a78282 0x206c359489f8a5a 0x36c06f80d705ea))) (q (q (w 0x1ed435949b582be 0x54e03c80d702a6 0x1e40a989a702b1 0x26841a589b500f6) (w 0x54e38389af055e 0x5040a7889f04d9 0x18fc4d78243060e 0x65c33d870f127e)) (q (w 0xf3c2a9415382a6 0x54c4d046b38ab2 0x171430281fc82a7 0x1ed619788788e0f) (w 0x1b2a43cc0511009 0x265a365c26d0a5a 0xc5434b489f81d6 0x1ff24d0c18d132f)))))))) (q (q (q (q (q (q (q (w 0xc5439849a78576 0xd1a4dac701135f 0x16143d949a19342 0x26e623783d8936f) (w 0x14844ddc1c50991 0x20624dec26d04ce 0xc5438448198402 0x270628e85a8937f)) (q (w 0x270e2b5855f05b1 0xb5e16f856105ad 0x1b1216fc86110d5 0x1404362486b862a) (w 0x1ed616087b4938b 0x1bf24e3c5b91051 0x1ae24e4c71d061e 0xec41d983a90346))) (q (q (w 0x273621b87509397 0x273e08e80e101d6 0x6044e586a100a6 0x27461f383e906a2) (w 0x1cb44e9c3150df9 0x141c3a389d113ab 0x1d6a4e8c7571316 0x15344e849d79052)) (q (w 0x254108820d1316 0x2724123870f0eae 0xecc1d4852f04be 0x15dc41c86fc812b) (w 0x4fc06f865093a3 0x273a4ecc15b02be 0x272c11c86a1008a 0x1ae44ec81810692)))) (q (q (q (w 0x116c4e883250e5a 0xecc1f483a90b36 0x262c0f483e70762 0x1564413875b0b0a) (w 0x1b4428483eb07ca 0x98c12f8265012a 0xecc1d4852f048e 0x1c3c3ab89c90a42)) (q (w 0xfac1f384e4812b 0x384404821a904f 0x14c08e86fd03ae 0xd440c089cb0d42) (w 0x1d1c36889d30e5a 0x13c4283854d0a12 0x14bc12f8095104e 0x2561d983a90eae))) (q (q (w 0xbb437e88a50da1 0x20264e9872d069a 0x273e16280e305b9 0xd444e586a10b82) (w 0x16042c2859b0786 0x131c45e81d903e6 0x1344287837d0fa2 0x20a43ad84f10966)) (q (w 0x1c4a949d18da2 0x46407180eb081e 0x11440c089cb0d42 0x73c165835d06a2) (w 0x1f44263897f0b36 0x1d1c37e82bb0ade 0x1d6c2c289d10a1a 0x13c425983db1052))))) (q (q (q (q (w 0x1534404870f0b02 0x2544ea852104be 0x47c4b386d088a3 0x1a843e882cb114a) (w 0x27640c083491396 0x1bf42cd845b0d72 0x27542dc875b0b0a 0x97c1328451103a)) (q (w 0xecc1d4824704c6 0x2544e485210762 0x1ae40d584ae812b 0xfa41d4859b08b6) (w 0x97e1d883b307ca 0x25429742638b0a 0x262a04ac3b30752 0xfac27742658a12))) (q (q (w 0x7143e8434987ce 0x8a4112881c88a3 0x1d5c103870e844b 0xecc1d4852e8453) (w 0x16e418a872c9013 0x259e41186a0903b 0x99c2e7814f01c6 0x262e0e281cf03be)) (q (w 0x1694328801b0e71 0x1d5c32080b91032 0x19244c587d1059a 0x1cb436882ab07b6) (w 0x166c22f845d062a 0xc1c09f82bb0b0a 0x1ae41878717012a 0xec41d988090a42)))) (q (q (q (w 0x18c32849c98752 0xd6c40c87470732 0x1324266875709fe 0x27461f383e50fa2) (w 0x17940a780eb12cd 0x27440e2898b04ce 0x272425a856f0182 0xb7419a8307027e)) (q (w 0xaac04a82bb1072 0xc3c38b854d0da2 0x11741d483b30d72 0xc5439685bd0ea6) (w 0x20743ad85850b36 0x207629083b11012 0x12cc279814f1379 0xbb43ab834b060e))) (q (q (w 0x20743874967840e 0x1c5c39686b912ce 0xecc1d4830f062a 0xec436882ab012a) (w 0x8a240ec1e91012 0x1b4440e85730aee 0xd3439642298dfa 0x8a4155822513a6)) (q (w 0x1d6a112c8090da2 0xfa41f585850b6a 0x4fc0e186508453 0x1c5c35c80790612) (w 0x71413386fd061e 0x14841d983a90fa2 0x89413287570556 0x25436888090762)))))) (q (q (q (q (q (w 0x70e0eb821a812b 0x1ed2112c8270ead 0x75c37e426583e6 0x894404c7d10613) (w 0x1a82112c0950a42 0x57c4e586fd12ae 0x2dc328807901be 0x116c22e89730d72)) (q (w 0x1324267859b096a 0xea43a98309117a 0x1d1c1ed83b10766 0x2074114825e903b) (w 0x141c27782090452 0x97e27883e707d6 0x97c404c8090ead 0x1d4444f86a084bf))) (q (q (w 0x12bc21c84450302 0x20761f283e90952 0x255c35089cb06a1 0x1dc4324861f0636) (w 0x133c25a835f06ba 0xf6c17c83090992 0x153c2a68251067e 0x148404a84f1117a)) (q (w 0xc2611285070e8e 0x1f0c4db80e11399 0x1174184871d065e 0x166c22d881d0ea6) (w 0x1c3c1f383e90b0a 0x148404a854d04be 0x275c11285070e8e 0xecc1d4852f1012)))) (q (q (q (w 0x148404a82250a9a 0xb541c0821a812b 0x11dc3d984230842 0x25604a89d4844b) (w 0xea435c81a3069d 0x127212fc3b10766 0xd2a184c4771252 0x14be17785511396)) (q (w 0x97e29782ef04bd 0x20a43ad852904c5 0x155c2de82af0dce 0x2541f582638b7a) (w 0x9c410d452f87ca 0xc6446282cb043e 0x61437e80cb019a 0x14c3ed89a5023a))) (q (q (w 0x10dc21d80e10e8e 0xf9c1ed83e9085a 0x97c350852f0ea6 0x1f522a6c4f10e5a) (w 0xf6c448830f1176 0x15461ed87d48a9f 0x19343ab85330c8d 0x14c3a383f50a0e)) (q (w 0x127c08e845d08be 0x15440c280e9093a 0x87a326c47707b6 0x127c31280a5132a) (w 0x1fc026818b0672 0xc3c23b84f10c9a 0x25bc4d5854f0196 0x11dc37e8229136e))))) (q (q (q (q (w 0x1d442ba89c70eb6 0x1a8429787530a9a 0x8a639682cf04be 0x1d5a12fc43d0859) (w 0x1c3c0f481f30692 0x17a406743498452 0x12c02880b912c6 0xaec3ff81c305ba)) (q (w 0x141c3a3858507b6 0x14be08784f10aee 0x15bc20ec41d09bd 0xb7429787570966) (w 0x1ecc19a86fd0576 0x1d6c2c284f10aee 0x10ba297c72d138e 0xaec16e80e1087a))) (q (q (w 0x1bf42bb83e707d2 0x8a4387852f0ea2 0x86c011811a885f 0xcdc4b1892d1206) (w 0xb7416b89a5066a 0x14a43e8452f87b6 0x3844ac87508a9b 0x161421786a10a5e)) (q (w 0x1c3c2bb89c70eb6 0x3ac278872d0452 0xd2421786a10a5e 0x13c44e3875b0b0a) (w 0x8a438785770e5a 0x8a413187528453 0x1cb404a83e507d6 0x137c0fa85c48453)))) (q (q (q (w 0x28c1bf85511182 0x26ac24e849b02ca 0x1e8405e87391026 0x25fc16482cb0ade) (w 0x149c29186fd061e 0x12cc2b983db10ce 0xb2c27a42638b0a 0x98e13186fd0b32)) (q (w 0x194437b81e304d1 0x2363438093011a 0xc60f2803104dd 0xc404680d70d71) (w 0xc61d883b30752 0xbb44bb83090ea1 0xb1c434870f0b32 0x24e1f383e90576))) (q (q (w 0x126c0b280a30bbd 0x1ce440989ab093a 0xf6c43385270a46 0x11dc49842c98b0a) (w 0xb2422e845f12a6 0x73c2e285c9000e 0x31c0708093059a 0x15cc1ed80b7027e)) (q (w 0x1ae418787170966 0x24e1d483b10766 0x234164c1e51359 0x1c5c01886b90126) (w 0xc644bf830f0dce 0xecc1d482630dfa 0x12cc368872d0762 0x16e42de875b0ea6))))))) (q (q (q (q (q (q (w 0xad43ab87470aae 0x8a436885090a1a 0x2541f283eb0e5a 0x7cc16b403189e2) (w 0xc64e98030811b 0x15e02b85d70b95 0xc6439682af0dcd 0xb9a049c6fd062a)) (q (w 0x24c2aa422981f2 0xfac1f280950062 0x24e07084268063 0x6f204ac1c10419) (w 0x251c0fe420d896e 0xb9e2f680d084c7 0xd6c2674309800e 0xea604d838c8693))) (q (q (w 0xec606580cd0b9d 0xece24e83bf093d 0x119c237898d1115 0xf6e18c86b10dc2) (w 0x269408e81851189 0x2bc059823687cb 0xbc01584148167 0x1ac21f3c1e50466)) (q (w 0xd9c20a43e9862a 0xc6437043eb81be 0xdc0af442f862a 0x99e03d826707ae) (w 0x1cca1ebc3190ddd 0xc404b452f862a 0x153e01887c0812f 0x1f122a8c0310c7d)))) (q (q (q (w 0xc4430463f8062 0x194601887a88c9b 0x20ea343c0310d15 0xc400b468b8062) (w 0xa76018829c802f 0x1ef2350c0310ff1 0xc400a46d18062 0x36018800c802b)) (q (w 0x24fa151c0310545 0xc44b246e78062 0x1b2e01886ca8def 0xb7a37ec0310f2d) (w 0x113c24040318062 0x42421642df8942 0x76c0eb86c28213 0x1c5e22d84148e1f))) (q (q (w 0x1c5a38ec54309cd 0x47238bc0c906b6 0x10c219472d82da 0x15844184747807e) (w 0x1d4e2b8880a8ea3 0x4723abc3650829 0x10a420a475b81c2 0xf6c2a182e50b6a)) (q (w 0x132c187835b0e2a 0x75c28087510192 0xc54399872f0e12 0x157c2b985750aee) (w 0x10a63a9810f05ee 0x10a43cbc3150d91 0x1ea610482e28853 0xfaa3dec5431195))))) (q (q (q (q (w 0x3243ab43eb88de 0x13ac23387510e82 0xdd428388f9113a 0x1d7c3f587130876) (w 0x1d062b886c10aea 0x7a413888a907c9 0x25fc4ab821f0436 0x141402981d70632)) (q (w 0xcfc2af87410e9a 0x1d8c38987590852 0x3433643e58ae2 0xd5a2afc015002e) (w 0x323a0c015002e 0xfd424d475187d6 0xf944a784288eaf 0x1df442b86e68ec7))) (q (q (w 0xc6437685b90ede 0x15cc21487630e22 0x1afa1f2c3e50aee 0xf962b983e50ec6) (w 0x5400680170031 0x5400b866e8ec7 0x253c3ae47c1801a 0x1c94156854e8f8b)) (q (w 0x1a3c18783d706a2 0xf9421485bd0356 0x1fe62b886c10ae2 0x15cc2dd87b90f89) (w 0x10a41f287f90aea 0x15cc4a786d687cb 0x15c41f286d90852 0x81c17682e287cb)))) (q (q (q (w 0x1d4c1f287eb0853 0x2a40da46d98e26 0x2a60ac815d02ee 0xe1a3dcc203012d) (w 0x5043b147c58786 0x1fe6284871c8fd7 0x1ccc3848809840e 0xf942b98577062a)) (q (w 0x10a41f2481d8db2 0x54e0a986ac8853 0x10a62bb881d0852 0x209e2b985750eb9) (w 0x1bde17688550ded 0xbb42dc82b50699 0x10a42b985770e22 0xf9636c83e5103a))) (q (q (w 0x1c52214c30f0e3d 0x13ba36cc8db062a 0x73c2e7481d8a92 0x14242a184e89053) (w 0x20ee24585b09063 0x4ca430c0d30d01 0x19c04b48698342 0x21a60338868913b)) (q (w 0x13aa44fc8550ca1 0xbc444f42098412 0x1db6151876c913f 0x25a22cc83308b1) (w 0x19404b48338342 0x22a6096813301fe 0x24ca45dc0150ce1 0x66c04b48c58a12)))))) (q (q (q (q (q (w 0x123404b48cb835a 0x23e62018836891b 0x1c4c08089930ea5 0xf9435285750ebe) (w 0xf944b847138ae2 0x24a618a872e8ea7 0x68409549338aea 0x153c49fc0d900b6)) (q (w 0x256622d849c928f 0x215c43189470d01 0xfa436c842f10be 0x1cbc38481010e12) (w 0x1d4c2bb8575062a 0xc5421e869a8ea7 0x1d4e499875307ca 0x22ea389c713129e))) (q (q (w 0x264a45dc00d002e 0x12342d849338202 0x251e0e785c4891b 0x1a8c08089930ea5) (w 0x15cc2bb871107ca 0x22321f2c713104e 0xbaa388c46708de 0x3e43df420b8416)) (q (w 0x26ac32085a48e27 0x81c28484ea8ea7 0x258e18a8672904f 0x1b6a0c3c1870939) (w 0x18fa4b2c315062e 0x25644b3c0db10ae 0x26dc4acc9650686 0x1c1421e86ff08ee)))) (q (q (q (w 0x1aaa4bbc90f062a 0x25de4bb898b87d2 0x1c0244bc3df112d 0x25de4bb8993862a) (w 0x259a061c1390185 0x1c524d6c42f07b6 0x25dc37a89ad11b6 0x1fd24bbc9770d62)) (q (w 0x36433949ad85e2 0x27262c285a6938f 0xbac1818285041d 0xbac0e08302841f) (w 0x227601e889c8383 0x272e35583130d51 0x83a4e6c36d0d69 0x5b449841c18382))) (q (q (w 0x27460ca8154841f 0x12724e9c939043d 0x275e40989d58686 0x109c20580f1114d) (w 0x1be41b6842110f2 0x11dc4db8329088e 0x1b1427d843d0dfe 0xc5437d87050e06)) (q (w 0x264c4bb82cf021e 0x17f4051884881e3 0x229e4d5849d0936 0x111c19c820f0e51) (w 0x117c22e86470c46 0x23ec4d588a70a66 0x10f43978477136e 0x1cac167810f061e))))) (q (q (q (q (w 0x1cd439885850e66 0x3c64bb80f10dea 0xc0c17182851309 0x158c2cf84dc841f) (w 0x21543dc82e08b3f 0x261606c89628f73 0x1aaa419c1951065 0xc5437f49d9862a)) (q (w 0x1940d0812893b7 0x277e21e86fe93bb 0x3c24f0c47713b5 0x24c437f49e38fce) (w 0x278418a87030df2 0x111c4f180e10202 0x65404b49e192ee 0x17c06c89dd0252))) (q (q (w 0xb840f4893693c7 0x1ca427c836d13cb 0xbc421e84470e5e 0x27844bb873301e2) (w 0x111c498872893cf 0x279c07081010e5e 0x24c64f089770e66 0x4042208379086d)) (q (w 0x24c423884770e5e 0x8c2498c97713c2 0x24c44da49e18546 0xa6c15480969263) (w 0x260a4f3c1e30462 0x1a3c4f0498383ca 0xc4c4f386ee93c3 0x7a44f089830cca)))) (q (q (q (w 0x494212856909be 0xbc407080f901fa 0x1d341b684f90d1e 0x1d7c3f38765088e) (w 0x1cd44bb80f10fd2 0x3c649887051262 0x1f24248845302b1 0xdac3f082ea824b)) (q (w 0x13440e043138866 0x1a0442f842e8e6b 0x1b6435880d901a6 0x29424f474d8dea) (w 0x19cc004854e8ebf 0x116c42f88110e26 0x11dc4eb89650d56 0x13ec07883130dfe))) (q (q (w 0x1aaa189c3150d8a 0x108c2b287b312b2 0x38408086ff08ee 0x1aaa189c3150626) (w 0xc4e18a831301b6 0x1f8608088f10861 0x1bfa408c3130db1 0x1bcc18f88a10fc2)) (q (w 0xc4e18980f11022 0xfd20e0c1010381 0x5b424f842706da 0x189c19c807f0bfa) (w 0x11742e185cd0c96 0x26ac453853308be 0x1cbc23b89b711f6 0x1344167810f0382))))))))) (q (q (q (q (q (q (q (q (w 0xc4c2c282f90e56 0x70618986f50db2 0x83a189c4b31331 0x7044da420f89a2) (w 0x1f8609e89d08383 0x2594417871112cd 0x1c46487898b062a 0x25a408c9390439)) (q (w 0x247c0b08359127e 0x16a44d588790faa 0x10c439484710a0a 0x10cc3e9820b06d6) (w 0x19fc39582cf0202 0x1c4e06d871305f2 0x229c22d8967085d 0x1614389872f08ee))) (q (q (w 0x1ccc39580f1021e 0x1b2437a86d90d62 0x7064da87110382 0x13e41b6809313c9) (w 0x3e4069812e8127 0xe6c3d5879e8e23 0x1c4e035850d0546 0x1ee23e9c9ad0381)) (q (w 0x1ac09881a1032a 0xbc423b80930e52 0x1e4406e83588f73 0x22863f481c08f23) (w 0x1e643888985025d 0x21a404b48f185e2 0x1c44478898501fa 0x2594035882d10be)))) (q (q (q (w 0x1c0c04986f9121e 0xbc44ed8477062a 0x70417880f110aa 0x1c463e989d91142) (w 0x3e407e87130e51 0x1cbc23b87b90126 0xbc407887e906f6 0x1ac4399867f0382)) (q (w 0x70417887110fea 0xf432840f1936a 0x3c440541c180ca 0x22da078c0f10e0a) (w 0x17cc48185e30526 0x14dc23d80f30bde 0x1dac16287c707c6 0xc940f9877b011a))) (q (q (w 0x168426e40f389f6 0xf8c44445a18ade 0x1c4644c83868ca3 0x107a389c0a10ebd) (w 0x13ec4c8808d1386 0xf1c267441f83e6 0x1dae18a86f08ebf 0x23fa3dcc52f0e05)) (q (w 0x3ec3df47d388ee 0x36606c88608f7f 0x1bc201ac03506d1 0x10f44ed4855937e) (w 0x215607888550fa6 0x133c26485690449 0x161445381d70b32 0x1414087872b08ee))))) (q (q (q (q (w 0x1b2439786f50e52 0x10f407888550e12 0x1efa112c9b5088e 0x14c4277485581a6) (w 0xb6c0f485670b4e 0x9f416c486185ae 0x10d4070886090d3 0x27043e1443586ea)) (q (w 0x241c16c48618b22 0x132a444c27104ea 0x7cc43b48a191ca 0x4fc4c0801490ef) (w 0xc9420f80f291e3 0xb6c162877281e7 0xdac070887905ae 0x10b4218801b0df2))) (q (q (w 0x11c423d8673086a 0x243c409885510be 0x1bec38189c512ca 0x43c07983250d56) (w 0x147440940f38de2 0x3c4079441f85b6 0xc543628315044a 0x19a41f885d081e7)) (q (w 0x1bfa1f8c5390c82 0x3cc21ac6f10fa6 0x1a02079c0f1062a 0x107a28ec85510be) (w 0x5043a847d38576 0xc0c182851d0492 0xcbc38a851d885e 0x1d4638486f50fa6)))) (q (q (q (w 0x14040eb8599099d 0x161423b88a711ff 0x1bd41ad810f0e56 0x11dc453845b082a) (w 0x36c2c287510e5e 0x1b243958225021e 0x3cc35880f101e6 0x8964e0870a81e7)) (q (w 0x1d4627e836d126d 0x26ba48fc8630031 0x3ce079870101e6 0x9ba498c29b1345) (w 0x29425049378f26 0x61a0c7c18f068e 0x6dc0fd418788f6 0x1fde27987f6927f))) (q (q (w 0x24de03c81e5126d 0x10f421ac3150869 0x1f2c37184c692b3 0x169c2b582c3058a) (w 0x13fc47e8475083e 0xec1ad83650df2 0x6c02f81e500f2 0x25943df885f0ce6)) (q (w 0x36c2c286fb121e 0xc5437883250d56 0x10d4078895901e6 0x173c2f2441f81e2) (w 0x108416a88e6886b 0x1efe27c836d084e 0x127a473c4ff0f95 0x239c1f887890752)))))) (q (q (q (q (q (w 0xea6395835b09fe 0x14c4399850909c9 0x11dc4db896f0f7e 0x111c397872906ee) (w 0x1f4c39744e5887a 0x1c5428e86b08fa7 0x139439787d3065e 0x1ca43df83a88a3b)) (q (w 0x161423b89ab11f6 0xd5a1d4c9b7066e 0xd94217885f10c6 0x117438a84150752) (w 0x229c197845b08be 0x147423b86b1136e 0x1cac087874d09ca 0x3cc37a85850cfe))) (q (q (w 0x3c6078841f0e12 0x3ce0f182010465 0x1dca078c0f11369 0x3c440543a980a2) (w 0x1d7a078c0f10e0a 0x11d42d4441f8786 0x175402c44e58b1e 0x114119451d8b8a)) (q (w 0x153c15887788bab 0xaf4207856e8e9b 0x1de649c811c8ebf 0x13723dfc5310aa9) (w 0x193c3ab47d384f6 0x166a327c5d11126 0x141410f47578a46 0x41421848a780a6)))) (q (q (q (w 0x4fc05480c692b3 0x259e29087d08153 0x31a069c0d3138d 0x23c2063c1030276) (w 0x872081c46508da 0x40c0ac413b80a6 0x4fc3394103827e 0x217c0af815900f2)) (q (w 0x60e0c188cc88cb 0x1722236c13d0c99 0x7ea466c1d1038e 0x12dc4e186470c0a) (w 0xb6a4bbc4c711d2 0x41c04b49819206 0xa1404a4983807e 0xd61e98034812b))) (q (q (w 0x1c2a142c3e51071 0x15fc3fd43d387ca 0x1fee2dc834e8e17 0x279a403c3e5100d) (w 0x13dc43b48398022 0x15762ae859e89ef 0x261a2cfc00913c5 0xc541ed487790be)) (q (w 0x1d462bf875087b7 0x2a1f8c3e307e1 0xf94112400b8116 0x193e468864e844b) (w 0x2a27bc58109ed 0x1f1c16d400b875a 0xb6a0b4c16b02d2 0x58e0b185fd0ace))))) (q (q (q (q (w 0x5ae2be89070ff9 0xbaa2b3c13f0cd9 0x149c2634907840e 0x11bc23388f0930b) (w 0x19c2054c0a9130f 0xea24ccc0d701be 0xe41ab43a98096 0x5ac42082d68073)) (q (w 0xd7c1c4416b81d6 0x268e26283889083 0x26b622784090841 0x1ff24dac4090845) (w 0xd420a492b9256 0x35c06f80189383 0x271e296855a938b 0x24aa4e8c0df02bd))) (q (q (w 0x11dc48b492b81d6 0x7dc0fa8800922f 0x19c24ebc2d905b6 0x1692338c00f0012) (w 0x93418147bf8f7e 0x27663a188f0849b 0x22b2126c24d0ca9 0x90410648ad8b0a)) (q (w 0x90622b878c841b 0x16d23c6c18d1161 0x1d3c3c449db8a86 0x22e60b288b893c3) (w 0xac61fe82b1138d 0x271e0be8457091d 0x9b24f1c2f705c9 0x153c376446d88da)))) (q (q (q (w 0x24aa4f2c7230d1a 0x100c32b492b8b06 0x1740f2803a8807 0x17649184c88077) (w 0x248e02184370d11 0x25124d1c3731345 0x76c27a494583be 0x119c3b144f58a52)) (q (w 0x81c41849e788de 0x263e233898e9063 0x29a4f4c14102b1 0x1cdc29d40a7809e) (w 0xf0c263453b87c6 0x1cb60b2872c8e6f 0x137a019c0370065 0x27ae2ba836d09f2))) (q (q (w 0x1624f6c4f30cd9 0x1da41c1837103e6 0x240c06882dd0816 0x3ac08c811d003a) (w 0x15d418a830d067a 0x18ec2ef84a10902 0x19742e585eb0bae 0x5c445885e30c4e)) (q (w 0x15ba19ec18d093a 0x7406880bd0176 0x20e205dc119023a 0x140c3ba448183fe) (w 0x37c06b86808a07 0x108407788968baf 0x210c37345eb8846 0x92414e826c8c4f))))))) (q (q (q (q (q (q (w 0x1da623b84268cbb 0x1d5a41cc85f0d29 0x94449b47578b0e 0xb7413f892c9087) (w 0x2360f9808d09ee 0x109a09dc4fd0275 0x62c08e486d90da 0x162c2b7492d809e)) (q (w 0x23662c888d8926f 0x24fa430c32f10c1 0x211c35542138426 0x27be18a8678927f) (w 0xd8c3a049f18cfe 0x25cc4c2474186ca 0x26162058409120a 0xe2a4f9c56f12fe))) (q (q (w 0x177c1f785c50096 0x10ca4fac8790f12 0x1e4409740fb81f6 0xbc408089510f32) (w 0x8d23c8c06b087a 0x1a0211ac06b0a16 0x57c0ac8079027e 0x1a7418149f790be)) (q (w 0x3644fb846f08ce 0x1ebc41949f990be 0xc64370867f13f2 0x220c0fe49f98db2) (w 0x47413887310872 0x229c22e84150436 0x23941ad860500a6 0x1f4426785c50b82)))) (q (q (q (w 0x107c2cc88bd0992 0x140400d89570e56 0xff400541fd83ae 0x9bc121869d012e) (w 0x19fc290864d0d96 0x166a302c14100f2 0x1814264856303fa 0x84403c815d02ea)) (q (w 0x14040eb83190dc2 0x218c34041fd8302 0xc64370885f03fa 0x119c34e830683fb) (w 0x175c0fe815108de 0x7f618c86e110be 0x1e4290846d02a9 0x2a434e868100ba))) (q (q (w 0x116c235846f08ce 0x1a6c2eb81fd13ee 0x1b64370885f13f2 0x75c280867f0632) (w 0x217c06c89f68153 0x27d206cc6d9085e 0x270c16e827f01da 0x11e42b584bb0972)) (q (w 0x1d444f5881509c2 0x14142ba81f306da 0x11bc1b1895a83fb 0x2a605486f488db) (w 0x13425080a5043d 0x35c33644b98316 0x1386313815a8977 0x40a2ebc07913a1))))) (q (q (q (q (w 0x217c2eb866d01ae 0x1afc39181ab08d6 0xc64187852f0dda 0x1464330823e8207) (w 0x1ed40f582ff0b4e 0xcbc2be82c10b0a 0xbfe152834c847f 0x1d9a297c27110f9)) (q (w 0x39c08c88b902ce 0x12840c585d082cf 0x11ec1f8864108be 0x181629c866908ea) (w 0x166a2c8c5910f15 0x1ee2330c58908ba 0xf943af469d867e 0x90c0a7826c8ea3))) (q (q (w 0x227a3afc6e70c4e 0x1c8a1aac5b906aa 0x1c0c35f830f10c6 0x1b9c23385d68f17) (w 0x14b429589310abe 0x19b442181e500f2 0x1afc376885f0f16 0x1a3418783190e46)) (q (w 0x1e2e34e87330e06 0x1c8a3dcc98702b1 0xc643814843861e 0xc644f248838dda) (w 0x270e35f82f90e06 0xbfe1a782ff0dcd 0x1ccc35f81a71385 0x10f421849c38d3a)))) (q (q (q (w 0x1ccc3be888293a3 0x1c0c42189c30d3a 0x79c016877e9087 0x1484016c74d0a9e) (w 0x75c346856b0992 0x1d3642f87030dae 0x1c8c42f868d0059 0x1afc18c86ed061e)) (q (w 0x1c0c3c5869d0e66 0x5043138158805b 0x14b42cd855f08b6 0x32401685210a56) (w 0x1614346874d059a 0xc6437685b90eca 0x140418787230d7e 0x75c34e87331086))) (q (q (w 0xb6381878b0dae 0x11dc351843d0eb9 0x3243a98957082a 0xd7425a897308b6) (w 0x19842cd886506b6 0x161449288bd0992 0x14041f285b90eca 0x75c3aa802d0e96)) (q (w 0x210c381878b0dae 0x159a016c69d0e66 0x159e42f81590bae 0x19b42af80790cb9) (w 0x1a344c3846f08ce 0x12ec2b3455f90be 0x14843af855f0bae 0xc3c391885f005a)))))) (q (q (q (q (q (w 0xc6437686bf055e 0x1c0c346869d0e66 0x12ee17682e4805b 0x23020a6c14d0c4d) (w 0x1c0a2afc79d128e 0xb601687610206 0xc12081c2b506a1 0xc0a009c0130482)) (q (w 0x16bc2d88013049e 0x32c07180c28027 0x189431185c90bee 0x104175867b0676) (w 0x215c33d40c3807e 0x4ac0d189f0849f 0x19ac01e803f01b6 0x159e0088009001e))) (q (q (w 0x17de07381850231 0x93c33c89450f39 0x102c16e827b0b96 0x125c21187670ada) (w 0x59c08d81190136 0x93c2bb868501d6 0x188e2dc85b082cf 0x131c0db85230dc5)) (q (w 0xd8c34184ff1142 0x1d0c18182490772 0x19ac32a830f0cfa 0x117418c88e505ba) (w 0xaec06680cb08be 0x3c20a867906b6 0x22434280110012 0x3ac22d8091011e)))) (q (q (q (w 0x93c2bb81670192 0x3c00c87470d12 0x442b386710012 0x225c1bf88e682cf) (w 0x102447d84d907e2 0x126c211818b0aca 0x11dc3b483370f0a 0x3ac15d82dd04f6)) (q (w 0xdfe1278577134e 0x150c021804109dd 0x59c33c837f0cca 0x3c00c85670ce2) (w 0x2432336c0110012 0x11cc061867b819a 0x269c13d842308f2 0x3ac15d82dd03ea))) (q (q (w 0x742e440c3849e 0x62c3128119023a 0x1a7634288450676 0x1a740b881850939) (w 0x7d418780c30816 0x9ec1bf866d005a 0x19e415d89a705ba 0x15dc004800f0032)) (q (w 0x19c412780eb02ce 0xcf2061c0110ace 0x177a0b8c24f0642 0xb5c4c0834704e2) (w 0x74239809f02e2 0x46408e849d0942 0x30c0c683230f0a 0x3c00c868501d6))))) (q (q (q (q (w 0x442b386710012 0x27e0b3824f0aee 0x27e04f87470d11 0x20944d2850b0ce9) (w 0x1364298868d112e 0x15b42b282dd11f6 0x1da42118335066e 0x93c0758477122e)) (q (w 0x1041c840c386fa 0x27c34681678a86 0x1f4401384c682e3 0xcf60c587788647) (w 0x22e4396801d0a39 0x7c01084ca86ff 0x8c01284ca8723 0xdfc42d83910236))) (q (q (w 0x13540f981f5067a 0x19941be842702e2 0x2400780190186 0x9ec20585690022) (w 0x15b43fe80eb05ba 0x19fa0b8c24f0aee 0x3c332818d0c46 0xdfe23880110012)) (q (w 0x16d20b3c167013d 0xb44f6891b0a62 0x5c4238841902ce 0x64061866501d6) (w 0x15dc0088009001e 0x152c2da4167849e 0xf41cc81718b62 0x19d428684130086)))) (q (q (q (w 0x30c3328685011a 0x59c211847908e2 0x3ac04f84170896 0x6412785770ce2) (w 0x2360088009001e 0x199404689db0d19 0x59c21184710186 0x3ac04f84170896)) (q (w 0x6412785770ce2 0x2360088009001e 0x108c046837f0239 0x112c06180eb02ce) (w 0x64338809f082e 0x24007824f0aee 0x10ec04f408d8022 0x2112061c08d0d12))) (q (q (w 0x4940b3c59d061e 0xfc08d80c9086e 0x60404780430d0a 0x19ac0c681850316) (w 0x23413d86790d12 0x93c2bb82db05ba 0x2400780190ce2 0x1a140b3437f8022)) (q (w 0xd7429383c882cf 0x14cc3c483ef08be 0x11340ad806f12de 0x4943e484910822) (w 0x59c347843708e2 0xdfc08b879d0426 0x182406186830cf2 0xb6c16e827b010e)))))))) (q (q (q (q (q (q (q (w 0x23c0218685007e 0x1a241278577013e 0x6140c58181011a 0x64338866b031a) (w 0x30e004800f0022 0x1f2419783050cf9 0x23c04481670d1e 0x2132092c24f0122)) (q (w 0x208410e4167854e 0xc6432a81670cea 0x49413983350cca 0x19fc004800f05aa) (w 0x1a2421d824f0022 0x17e2092c09f011a 0x59e127868503aa 0x24344eb85090d19))) (q (q (w 0x8ca109c24f0d0a 0x59c33a8213056a 0x10401e8125050a 0x19fc0c2818b0302) (w 0x240078019031a 0x4443ce81c5022a 0x15dc00886710186 0x10c01f8437049e)) (q (w 0xf633c808d0d12 0x86a020c8e50991 0x14c45387d70a5e 0x30e029886e8087) (w 0x13fc22e85990081 0x248c238849d0766 0x1e740658685007e 0x240078019038a)))) (q (q (q (w 0x1a0c12786791102 0x234344809f0876 0xf601e80110ce2 0x1f7413482490771) (w 0x1d0c33e403f855e 0x10604780890122 0x224048867d007e 0x1041dc403f811e)) (q (w 0x195401f852b0a5a 0x19ac4f8830f0632 0x2400780110cf2 0xaec33c403d807a) (w 0xee201ec24f007a 0xee201fc46708de 0x57c0ac807b0282 0x36c0d1882f007e))) (q (q (w 0xc64335867d0caa 0x2440478089061e 0xf40088009001e 0x86a01ec9f10cf2) (w 0x19fa01fc219013a 0x19da01ec03d109e 0x19ac33c803d0632 0x27bc0088009001e)) (q (w 0x3e26883788013 0xb2008c4d106f5 0x13ac016403d8a86 0x226273802c8083) (w 0xb2046c4e90059 0x141c016408f89de 0x27e268850e8123 0xb2092c50b0059))))) (q (q (q (q (w 0x138c01641678a12 0x81e103802c8427 0xb210cc53d0059 0x1514016424f8a92) (w 0xdd61ba802c86f3 0xb2100c2010059 0x1e8c0164205840a 0xdfe406802c86f7)) (q (w 0xb21c8c8370059 0x205c016439990e2 0xf26470802c8773 0xb2208c7a50059) (w 0x250c01644139282 0x1136401802c8833 0xb2265c94f0059 0x206401644d189da))) (q (q (w 0x138e4c6802c89ab 0xb21edc3db0059 0x1ef401642098412 0x13a640e802c89cf) (w 0xb2275c76d0059 0x23e401644ed918a 0x141e3d4802c89df 0xb2105c20b0059)) (q (w 0x3cc0164509904e 0x142e3fa802c81e7 0xb2287c9070059 0x20c4016416b82d6) (w 0x14be38e802c8a3b 0xb229ec7f90059 0x8d401645439012 0x4260848432805b)))) (q (q (q (w 0x8d623d85fd0939 0x26e22a2c1530e11 0x2c04b454986ce 0x1a84133826f0486) (w 0xf5403c813d02a2 0x22ca005c009079a 0x2404b415186de 0xf36004854e812f)) (q (w 0x19322a5c0090aa1 0x24343454f8012 0x159e004868a8aa3 0xa721d5c0090755) (w 0x243cf429d8012 0xd5e00483568bf3 0xed2326c0090d41 0x2415143b58012))) (q (q (w 0x19b600486e68547 0xc2338c0090df9 0x2427540318012 0x19d600488a889d7) (w 0x18fa33bc0091195 0x2401c463f8012 0x19e600488328073 0x189a33ec0090e81)) (q (w 0x2432e46278012 0x138600484e08cbb 0x123233fc0090ebd 0x2417f448d8012) (w 0x26004814c85ff 0x53610d82550439 0x70c139809d00ad 0xb7441f816d0fb2)))))) (q (q (q (q (q (w 0x15e0f982bb07ca 0x1f0a04ec04f1009 0x81c016427381d6 0xbc4285402d85e2) (w 0xba617486708d07 0x217c4e2468585e6 0xed61da83048d0f 0x1a263c8800f12a1)) (q (w 0xdea098c6770261 0x59c046468b8876 0x3ee1ba80fa8d1b 0x1a3e1a6819b0a95) (w 0x193412e813d09c1 0xbcc407425d853a 0x1a86176850a8d3b 0xdda351c66d0aa1))) (q (q (w 0xbc428e84eb00d6 0x1b5e18c86ea8d7f 0xf2371c2c1126d 0x1b9e21685b3001e) (w 0x4a29ec2010a79 0x4e2dc876f0d46 0x257a351c6d70e01 0x217c48f46d78a1a)) (q (w 0xc3c38046eb8d46 0x14b429587ea8ddb 0x1bf6351867f0c4e 0x14ac3b189e713d1) (w 0x1a8c42f89c50a5a 0x1c7609f87b88e07 0x271438182c90032 0x217c39882a70dfa)))) (q (q (q (w 0x264c37687210d46 0x12363b7848c8593 0x100e201896709dd 0x1e6a164c2c90d79) (w 0x13be33b82030fc6 0xa6e154829b012d 0x1a8c0aa865d0fd5 0x1e44ec80188553)) (q (w 0x213200cc6a310be 0x1f7400c46ed8346 0xa7200cc6a304de 0x2c154425b84b6) (w 0x1e433f815f0066 0xce351803704b6 0xc3c35e86870e41 0xe0444a425b8d46))) (q (q (w 0xa5a14ec7a10fae 0x60e05086110306 0x217c00c803303cd 0x1c8445286bd0a42) (w 0xabc16486d5061e 0x6638089af0d46 0x1a8c295852d0ec5 0x96e12d87008067)) (q (w 0x1bf421e80b10369 0x1d8c2a783eb0a92 0x175c4c787b10066 0x138c37589e700f2) (w 0x1a8c35e830f0e42 0x2c6380825b0032 0xfdc0b880f10895 0xfac1b385490dfa))))) (q (q (q (q (w 0xcc3b189c70a9e 0x175c4c7815d0f62 0x138c37589e700f2 0x2c435e830f0e42) (w 0x6412d870107ca 0x106c2b740198d46 0x2c645c89608067 0x1282053c3f3014d)) (q (w 0x1cb2078c3ef08be 0xf8c26d417180b2 0xad434e41b587be 0xf9427981b484b7) (w 0x15a40da42a98966 0x141446942c98842 0x12142db86e687d7 0x22b43ac441b8e9e))) (q (q (w 0x18461f288ac8a93 0x116c20a80db0d6d 0xf841ee843d0936 0x75c2cc84c88cff) (w 0x10842b483dd0936 0xf841f2867f0e9e 0x1e54395468787be 0x75c16683150192)) (q (w 0x1084213856d01c2 0x1a1c00c84450836 0xf841ef86110eb2 0xe1c02283e506b6) (w 0x14141f5869f0716 0x106e1be83df07ba 0x1a1e2a8830f0e35 0x19fc34ec37706fd)))) (q (q (q (w 0x1a1c395878d0d3e 0x59c3ac837d0d6e 0x604154841b0d9e 0x10ac175467f9162) (w 0x1d3c103851d0b6a 0x15b415d84210e1a 0xf41f083df07ca 0xf741c346878552)) (q (w 0x13fc33f835b07be 0x1a7233fc3e5115a 0x59c308875909ce 0x106c367837d0552) (w 0x10220dc67f0032 0x3431544e786ea 0x19b2308c017002a 0x622a8c5510ede))) (q (q (w 0x6ac00c44438886 0x16ee2dd80188357 0x62222c4450031 0x6a400c45bd8b7a) (w 0x6960d280188353 0x62235c46b0031 0x11a400c45b78b6e 0xfee1fd801888d3)) (q (w 0x62242c4850031 0x129400c44898912 0x121e2438018894b 0x621ffc3ff0031) (w 0x128c00c44018802 0x101620280188947 0x62224c4490031 0x10e400c44a7894e))))))) (q (q (q (q (q (q (w 0x6c60d880188873 0x62231c4630031 0x67c00c44838906 0x6760ce8018833f) (w 0x620ccc1990031 0x6bc00c41b38366 0x12c62588018835f 0x62254c4a90031)) (q (w 0x12bc00c44ad895a 0x662558018895f 0x1242247c493091d 0x124c20344918926) (w 0x112e249844a880f 0x24fa249c4930b7d 0x15f42c844ab85f2 0x16fe2be88d88b23))) (q (q (w 0x96a07dc44101f5 0x15ec3b4425b8a1a 0x15ee2bf89348883 0x142a33fc2ef0d1d) (w 0xbcc277450b85e6 0x5a62be816889df 0x58a061c4fd0185 0x160c2f5416382ca)) (q (w 0x24e2bc809282cb 0xb2227ec48513c1 0xb262bf83e107be 0xb222bcc3751275) (w 0x147436742c989fe 0x3ac3ac80530e1a 0xb2421388ad0716 0x1d141bb857509fe)))) (q (q (q (w 0x1114221874f0d3e 0xf841ef83dd0872 0xf7e20d86fa8593 0x14761fd84690951) (w 0x15221efc3df0e89 0x8643a785b30aea 0x12a423186110832 0xb2428e83df07fe)) (q (w 0x12cc2b981b48433 0x86610c81b589e6 0x1d62164c5711159 0x2042b8857509fa) (w 0xe8c1d080850106 0x19f41ca4081874a 0x110c24183750832 0x153c217408387fe))) (q (q (w 0x1d6424483910a96 0xffc1548081115a 0x86437d841b0e8a 0xb242db87588103) (w 0x21646880818102 0x86622d895b0d6d 0x2043c684cb0e55 0x6d60da88ad0eb2)) (q (w 0x6d434f82190109 0x89c34f408587be 0xb743a780d701d6 0xe3c0f4862b0e1a) (w 0x150c34386b7089a 0xf41bf852f0a7a 0x25bc45887590302 0xd9404083e107c6))))) (q (q (q (q (w 0xaa420d87450122 0x24942cc849a836b 0x1bec0da86cf0a02 0xd6c04083e107ba) (w 0xf9437d4081810a 0xb4c26f40818102 0x19fc42c40858ad6 0x8664bc86aa836b)) (q (w 0x1e0a113c3fb0961 0x20440042a98102 0xb4e04085ca8593 0x17721bfc0810c85) (w 0x204043438f8102 0xe4604085de810f 0x17421d0c0810bc5 0x20432443a38102))) (q (q (w 0xf760408646874b 0x170a1efc0810b99 0x2041d343e18102 0xf8e0408788874f) (w 0x23021fdc08108c1 0x20446744198102 0x113604088c28837 0x179a0c9c0810325)) (q (w 0x20442244618102 0x13f604089048997 0x25ca28ec0810ee5 0x2044a9452f8102) (w 0x150e04088488a7b 0x23922a4c0810fa9 0x20448e45838102 0x172e040899a8b87)))) (q (q (q (w 0xea214ac0810529 0x2044bb43a98102 0x174604085f08b9b 0x228a2eec0810ee1) (w 0x2044f945df8102 0x98e04082628bc7 0x7f22f3c0811309 0x2042af41fd8102)) (q (w 0x17ae04086048abf 0x60a02bc08100ad 0x26c0c940818102 0x60e2e482d28137) (w 0xdfa0c9c62f06c1 0x18161b085f18c62 0x18460d982b906a1 0xdd449d80910105))) (q (q (w 0x18ae22b84908107 0x8ca317c6630a71 0x6ac1a8406980d2 0xa3414882c88c87) (w 0x30c09d887f03a2 0xe7209dc1f300a6 0x6cc04b428d87fe 0x153c2ab41b3833e)) (q (w 0x191e2b888128523 0x24a324c2ab0cad 0x6a404b409388ee 0x198e27c89128caf) (w 0x104a33fc27d0a75 0xe7a343c167040e 0x19c21cfc50d07fe 0x11bc4be468f8f02)))))) (q (q (q (q (q (w 0x1972270c4e108ce 0x764447465d8a56 0x1e443186648d3b 0x199234fc85f04de) (w 0x25f442f813f0016 0x984270400b8282 0x1a7a005c00b060e 0x1162005c00b055e)) (q (w 0x2c1ea897d08a6 0x90c018897c8017 0x5d4336814f0282 0xc600588770c4e) (w 0x90c1e780b5012d 0xdc133802b04de 0x56c09f813d0cca 0x25f2015c85f00f6))) (q (q (w 0xc4004802b0e86 0x1972004c00b04ba 0xedc478866500f2 0x2642f8009075e) (w 0x2e156807304dd 0x160c0e582c31095 0x7ac2e2402b8b92 0x240c4c082d901c6)) (q (w 0x17bc2f480d08063 0x5420bac0b901ea 0x39c16982c90c76 0x3343ce415181d6) (w 0x2436041d583aa 0x2618783d70e4a 0x26e08c809b0235 0x1c4a12ec2931201)))) (q (q (q (w 0x6c41a9426188ee 0x19dc1a542678b7a 0xad40b3808d040a 0x2042156c53105e6) (w 0xa5a1a9c47704c2 0xe0c10e821b119a 0xe3c169849f0c1e 0x1a9c28283530a86)) (q (w 0x108c07682d5055a 0x43c19f89350842 0x26ac1be841706ee 0xcdc47d857108ee) (w 0x53414b42ad8f66 0x265418d414d843a 0x12c2e481bd038e 0x14e42b48519029a))) (q (q (w 0x199c2e188fb055a 0xb4c1d9861d0c1e 0x150c1d0838f010e 0xb4416a869106a6) (w 0x226c23b80eb01da 0xcd419b81fd0a0a 0x231a025c3250d62 0x199c29c88f3052e)) (q (w 0xe3c043851d0c1e 0x1dd418d41bd8752 0x9c2e4861b03ae 0xfcc130838d043e) (w 0x23ec0f583a9037a 0x15942b4840b05ba 0xcd402584230ada 0x11dc2bb8325066e))))) (q (q (q (q (w 0x12e0fe85051136 0x6f61c683c30c81 0x9f41d483f10936 0x163407780ed05b2) (w 0x1d9c2d587c70b1e 0x14140fe804b0f66 0x18ba025c4770aee 0x163421083710c76)) (q (w 0x11dc3d985ab0aca 0xab6051849a838f 0x13c40e389390379 0x7a4298836b011a) (w 0x108426c83f10936 0x1f1c16c827d0aca 0x16ac2c6876701de 0x11dc2bb87b30b1e))) (q (q (w 0x15400181fa837b 0x18241e1838d0752 0x21c0b285c30ba6 0x13c424d81bd071e) (w 0xdac26c808d07e2 0xb6421081e904fa 0x15942c7858d0a62 0x16ac3e380ef01da)) (q (w 0x11dc2bb87670f66 0x111c0994055922e 0x135c47d40ef80d6 0x10742d041658ac6) (w 0x15a40b28420837b 0x6f416e416588ee 0x15b41688422837b 0x13ec0b281bd038f)))) (q (q (q (w 0x9844e942d183e6 0x21fc2e2435388ee 0x74610a829703a2 0x23210ac5130a71) (w 0x2360f482d5122a 0x127424d80a30a85 0xab6156849c8707 0x15423b857705a1)) (q (w 0xe363c787ba85a3 0x219c15685270c9d 0x3ac2a143a98eae 0xfd41b8849f0882) (w 0xf8c325863d0a66 0xdc623b838f0746 0x1a5c4ad87430cf9 0x24404682dd01d6))) (q (q (w 0x14c40e385110a66 0x109a1d7c32f0de6 0x13cc0de82d509b2 0x11dc02a81c702ca) (w 0xebc32042d58aee 0x117c35582d5066a 0x23ec1d4845b08ba 0xcd419b84770aee)) (q (w 0xebe1be858500aa 0xfbc07589b507c5 0xab424d85130a86 0x11dc2bb8867093a) (w 0x15419a8337064a 0x59c28186c4876f 0x14cc16e808d0636 0xf8c30c80eb0a2a)))))))))) (q (q (q (w 0xcbc19284190a86 0x14c40e38335066e 0x1b1443d86da879f 0x1a5c06d838d08ca) (w 0xf3c49c82610316 0x1bd419786f30302 0x116c3558477064a 0x1541db845f08ba)) (q (w 0x1be42bb858511f6 0x141447943cf875e 0x1bd40d1838d0d8a 0x1a5c07580ba871b) (w 0x186428a831b071a 0xfcc20c83e30bd2 0xc9423b83cf093e 0x117c22e86ab065e))) (w 0x15419b8335076e 0x1be42bb858511f6 0xbb875e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220454363217924),(4,139650929770549),(5,8707732492637753712773),(6,128657491853445),(7,13423403111),(8,14362927207),(9,140200686084268),(10,128657491853459),(11,128657491853475),(12,8191345279406278180960),(21,982951594827686087702188539908),(22,7416415369282788204646),(24,118781315487992128087465988),(25,36876591371252581406228503),(26,13423386765),(28,108312969625746),(29,59243748495756043683463301),(30,17114718310),(31,468396903785332753),(32,127556637737062),(33,17281708413190526589696146536373886992),(37,47152792874862257549795369),(42,572010484828979255),(43,2109625636190560646051899203846148),(46,59380607975460),(52,70125113921492577663877265),(54,900812294115631236),(64,14610042008051426533401),(65,118210989703264),(66,35667149065308140458106903),(67,222654191878160),(68,130857454321766),(70,4827787925514401215155794359017511),(71,130855172620390),(72,15638012006),(73,55617339782617703767531593),(74,100067035119783),(75,11678236816),(77,29016581061174612226916372),(78,3837359656632313913361),(79,128106527785063),(83,29319144566479895058849804),(84,105563652882473),(88,38387896309796545851760660),(89,8560230603689764896913),(93,572010484828921908),(97,3800358072196287201305),(99,824246153520513171),(105,729669461565677620),(108,66498004349191171386900533),(119,7416419872882147139732),(120,53331481927712),(121,70124191570778093102628966),(123,716157013416116371),(125,968384431072108646),(129,140750441750688),(132,7969961822626277163154),(133,117658147291287),(134,117659959255191),(137,31433584114150981452881941),(146,128106594902118),(152,65289115531160426537730184),(155,1783474932475453458),(157,257522660704686531363129729047),(166,752698978318211617057430175752),(168,160630559239894627827267003932194306654212),(169,12953501750),(177,572022027553349663),(178,4686004476109749231703),(179,15637749862),(180,571991241227755547),(181,574464024742419781414476505113),(183,53332488216599),(184,653654103731903762788488708100),(186,25993897604278162729115652),(193,1697253593662491852804),(195,572010485164548127),(199,436899745752399889),(200,713082782474065925818514866192),(201,1769956439830863876),(204,88521357631584),(206,88521357598816),(207,106113677910112),(210,88521223381088),(212,88521223315552),(213,106113677893728),(215,88520954880096),(216,106113677860960),(217,106114550341728),(218,140750441865369),(222,21103888014941432006625822990829764646),(224,100616656593033),(225,468403501056442376),(227,4353854987593411125299),(232,534974393573084163096935488125231522005008),(234,247727119315181573),(254,3800466176181677776937),(256,92919941062758),(258,96218610196582),(259,100616656707686),(260,1044943977483362406),(261,100617059221606),(262,6044420522707795552963828151255075),(263,842274297670336615),(265,131407277514854),(266,1648378493828644910),(268,10872856628),(274,65289926931165897587875893),(275,9445723876418326364256),(276,828762947891437715),(282,4686022498754461663263),(287,314467599763850286837285593114),(288,122606016749714),(294,8670811982341606506540),(295,140203773485158),(301,905329639316308121),(302,31435871632023757810442248),(303,122060220711065),(304,572010484828872721),(305,30829600855720030204313616),(306,572013781484757033),(307,869295894964674656),(313,572004985391734809),(322,34088551882790),(326,8560262138234951237728),(328,9445804952206936744094),(330,1807988108998335512592),(333,97318390276254),(334,463910897484898340),(336,8560158545546373832840),(337,11879653534),(340,21762362033678585266511876),(342,53332622934033),(344,1153049061714403473),(350,218256615301124),(356,16624427273292065200537604),(360,4685936918815998140457),(361,217706389553168),(362,4685972950912223338551),(363,34088551759894),(367,866596112242180292797012377630),(371,1801468439659954180),(372,58337460022481032725184665),(383,140750441873565),(384,102815747006621),(388,234205873730371588),(393,6912581673),(401,486445941273673733),(405,531457195314110505),(409,572022030372134943),(414,436900842579345425),(420,108309143945252),(425,38387232132428803246161937),(426,1148524020133863577),(427,108312768168068),(428,109412279795844),(436,112163609419908),(439,179226167279687),(440,1416248421596322547346268540783939535981756432),(441,179227241136199),(442,118210990497894),(443,14362935495),(444,16040452198),(445,972895730502123622),(447,217710416576588),(449,29319919527906968059756568),(455,213858098855952),(456,215507366297616),(460,8781442908838841098342),(461,1044945627757355141),(463,7969898771131109802080),(464,220455168622608),(465,224853215133712),(466,224307486343244),(467,222658218901580),(468,38386973864503723289853982),(469,112710814679172),(472,1842001386934575125),(473,53332622811168),(474,120409073926276),(475,38387490386848587046264887),(476,11745435750),(484,1071984266945257574),(486,102815948316816),(489,34088551882774),(493,995401083315339317),(494,216061149134924),(495,220459195646028),(496,213862125879372),(497,3911115109377417396240),(498,974901),(499,574470677118281420653844545669),(500,12886179893),(501,360328107062009881),(506,1513254010118275088),(507,8707854107422362206348),(509,477434343301267532),(511,14027399264),(512,114912455172192),(513,77380661200134152519819300),(514,14026940512),(515,941364485729419361),(519,1787978535861379090),(520,17181958246),(521,129208186880102),(524,1765480877145907216),(525,292172589650920822259486687236),(527,57180846399524),(532,117660227125301),(535,12886310965),(538,3320801288467687555076),(540,14564384864),(543,633902075020948267349203140680),(545,14564270176),(546,14563876960),(548,119310501748832),(549,977398780306587745),(550,65134747899657533583067453200170876932),(552,11073847399),(560,19608344260406572436241149817239355408),(561,14832853088),(564,14832738400),(565,14832345184),(566,112713432015001),(576,55617339989819574940057736),(577,122610245099616),(578,140202699579488),(579,122609976205408),(580,140202699120736),(582,1153061706769375376),(583,1004422578033639521),(584,1144036915529629793),(585,141304291393633),(593,122609573568608),(594,141302210764896),(595,141301808111712),(596,9445732885817342951520),(597,1278011),(598,9445732885817342558304),(599,9445732885816805687392),(600,9445723876418527690848),(604,31435650392684366317953041),(605,106115154387094),(613,38083524784860919274651664),(616,8781618563517892575334),(618,842268249416818790),(625,129205167038566),(626,572022030372397118),(627,1044953324540182630),(628,1148547110884655206),(629,6789226070776260657254),(630,9445804952204587901030),(631,58337423097463289532391577),(634,56629748211757),(635,60480052191273),(638,3911101602428839280644),(643,101167352012902),(644,108863933456486),(645,869295344739098726),(647,100616656568422),(654,16624242828372074685399044),(663,3911115107729693491218),(668,1648378493627318318),(669,4649079464410648657936),(670,66469431937921276612810667208194015250),(671,17181958379),(673,2361390425161636970512),(674,12214337590),(676,19345137664825822487494672),(677,12953460894),(678,6912581668),(679,11879686302),(680,140200686084253),(686,4686026994657910317094),(687,314455812589526070118504857604),(691,869295345007591577),(700,122060220735590),(701,463922444504809545),(705,445905846233350148),(712,69825297080375),(719,55617007930405251917725829),(725,69826371108926),(726,468414498119122961),(731,17249067104),(733,141304358510688),(734,17248559200),(735,69826370822199),(736,2804229396312455528452),(738,216056316706820),(739,3320567072149536391172),(740,218255339962372),(741,25993897577256564964868112),(742,17946687566262115707295769130835492904),(743,224852409729028),(744,38387305887873854989656080),(746,8560081976655523119113),(747,990887036516016261),(748,3350793),(750,3911115109376611991556),(751,3911115112128210075664),(752,1801489334743490578),(753,20273120522527921974657373832468643874),(754,1837518131762454546),(755,262474724015764295886441824260),(756,3219733),(757,314470321581150059905082048537),(760,178677753790540),(762,3350807),(763,436879402505281556),(764,70125667436400930001584260),(766,572024230804463647),(767,3350817),(768,3252517),(769,3285285),(770,3911115109379162546180),(771,3252519),(773,3350823),(774,3219755),(776,140750441554016),(778,3350833),(780,3219773),(783,3350845),(784,3187007),(785,17114579137),(788,3350847),(789,1144036911503073377),(792,3252549),(793,3285317),(795,3187015),(797,3252551),(799,8117409660680814141588),(800,4095654622005155168302),(801,1153027619291373664),(802,436879402505281544),(803,8523595838),(804,9445795929614049452201),(806,106114751766686),(807,2576128492271936313337056757792784),(808,4095654622002202001424),(809,900808995714924616),(810,774708206148550700),(811,783714856452989024),(815,756693807639068712),(816,7248552027),(817,4353927053985891147849),(818,1144003375592931454),(821,89070912028804),(822,106114550341789),(823,963859390498111574),(824,106114751733918),(825,89070240825396),(826,534855083523274103454310801556),(827,106114550341785),(828,95668317429913),(829,29140413784069),(830,128657491828933),(831,4649079464410178895888),(832,864780198695960640),(833,100616656592998),(834,7121267468501817540761),(835,129204898570342),(836,968374536541249639),(837,118210990096486),(838,1071965574308085862),(839,869297544299356317),(846,468396903785242629),(848,106115154387046),(857,1153052362061488304),(860,128657491853468),(863,77076917031147808721412198),(869,8043573144790947397772),(872,981896881503576211),(875,7416419876731041906841),(876,12886425653),(881,531478637602889783),(886,1148524019664003225),(891,869297544702009501),(899,30829600855720030204215300),(901,56630687899686),(903,94569274712101),(904,2576128494387741050672339195822126),(905,53332622581777),(907,118753497489429),(910,6899861494274374926483),(915,92369446150181),(918,34636696854536),(922,842273746907742311),(923,486445940938088525),(924,21103969179243074370805425244981051396),(925,549504032906559538),(926,62870636635070970534658181),(927,14698373267),(929,14698373277),(936,982961267046057394155825545220),(937,314473646569893875051563532364),(939,876636),(941,83015275585544),(949,12214345782),(951,17114341551),(955,59380540481577),(957,463904850171019305),(958,140750441783456),(962,572010485164728352),(963,100065961246871),(969,97318120980524),(971,105564390989864),(972,828762948092846230),(973,869295345141883030),(974,30240126828564),(976,6912770084),(979,572022031244599351),(981,8560118009301034098824),(982,7416311779893550694536),(983,12550791341),(984,12550676639),(985,572024229395619902),(986,69822948237350),(987,9371810715761507786807),(991,584377823914875376269286883422),(992,1053962173935091798),(993,69822948237334),(994,3837341646082565283910),(997,61030076842052),(998,10846928735012479344649),(999,35738288791561),(1000,7248601124),(1001,35667370430758769427734575),(1005,328785314464317460),(1007,6161744002556537618502),(1008,6899798442230055862412),(1010,90713266470932),(1011,100616656593046),(1012,118209782292633),(1014,8117436673482216865932),(1015,328785314934104084),(1016,3579096243393221804052),(1017,463906499706937385),(1019,64878568857670),(1021,140200686059680),(1022,391847256133091353),(1023,30240126869524),(1027,30240126844950),(1029,139650862661685),(1033,69826907979838),(1034,531478088451285062),(1037,6899875012220888047756),(1039,999917878961954969),(1041,869289847181017241),(1044,1842001387135844356),(1045,995415928669397190),(1046,101167352111273),(1047,15772115117),(1050,8560262142083443769353),(1052,842262750716854296),(1053,140754602909911),(1054,106114214789273),(1056,468414498118631429),(1059,12483526709),(1064,38387305910397901178519568),(1065,102266124541996),(1066,968376734759198867),(1070,1004372544080232510),(1071,12550774947),(1072,7969961783589318647863),(1073,12550643859),(1074,486445937917722644),(1075,8523710556),(1076,4353931535042644164655),(1077,11274821672),(1078,9408911399180210585622),(1081,4353823444802960932889),(1082,869295345208991904),(1084,3837359656632314044433),(1086,3763523139640452431888),(1088,328791912003870725),(1090,1053962173263740972),(1091,8191327264456268013720),(1092,4686004453566807679023),(1093,1053962173263904832),(1094,128657491853364),(1096,436871705521192977),(1097,38387305919409498479771664),(1098,56629546901545),(1099,3763460089245669244944),(1100,38387305919409498815537198),(1102,905319193217540233),(1103,100616656593040),(1106,59380540547113),(1107,328789163828871193),(1109,1053962173263708200),(1111,292768063391211537),(1114,3837251552646923583513),(1115,468400752277372933),(1117,1053962173263577112),(1118,59380607557667),(1119,486445937917763604),(1124,468400752277266437),(1130,14905257468874591666192),(1131,4686022466316049661978),(1133,1572923),(1134,688320655740185639014228967432),(1135,10201030680),(1137,257510570782376071020819980296),(1140,59380809400388),(1141,4095654622005155168305),(1142,499956736397221924),(1143,140750441676859),(1145,58830851776553),(1146,544755278848768290661585780868),(1147,4501537039771236974642),(1149,572024230268117079),(1150,572024229194113079),(1151,51131854528553),(1153,216057726263300),(1156,38387305919409498479984711),(1157,571992890495377430),(1159,1523777),(1160,436884902143983641),(1164,572022031244836955),(1165,4058752127208035762198),(1168,108309143945314),(1170,486445938924494889),(1171,59380607975492),(1172,117660629778485),(1173,391851654649405465),(1174,436889297707253777),(1175,4381532824272802590414346522083366),(1176,6899870508621260685452),(1177,118210453495961),(1178,4353895523839958990921),(1180,53332622319625),(1181,122060220735686),(1182,17114710209),(1186,218256615186450),(1188,7969822189595405746312),(1189,65288746528717261757423752),(1190,572022030170857527),(1192,118210789040281),(1194,572010485164761120),(1195,29139809804307),(1196,999917878961954963),(1198,3578997148809330630676),(1201,89070240825409),(1202,1409089),(1204,572024229798092847),(1205,1409083),(1206,35667149065317487313469462),(1207,69826908110942),(1208,105563317248024),(1210,436899746289295377),(1212,89070979162164),(1213,67405547480326508163293320),(1215,468428242215673861),(1217,968374536876777616),(1220,47152018080079915230937104),(1221,1573020),(1224,4685936917165052977193),(1227,10201079832),(1228,729669461498568728),(1230,10256777044239291965461),(1231,144128933380644872),(1232,684600474036846640),(1233,807169852680034619656717508616),(1234,436871705521209361),(1236,15772115119),(1237,572024230804963375),(1238,531475889428029510),(1240,833265997897244821),(1241,129205166956698),(1243,69825498636350),(1245,90716957900898),(1246,6494033130149181718626),(1247,105565330522165),(1248,990910678700294285),(1252,69826908110910),(1253,11544002625),(1254,900805694293991495),(1255,531454995149824019),(1256,122060220342422),(1258,436900847075991615),(1262,55616823408919120069165201),(1263,119307279974452),(1265,864791745044611222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2287575,get4 s2287575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2287575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f2025c04b0d4d 0x225c0b284d309b2 0x11dc0e38335066e 0x3ac19e842702cb) (w 0x18ec1bf41bd88ee 0xe3605486b0838f 0x46c20c80490b89 0x108c205833d037a)) (q (w 0x20e44cc43af88ee 0x201a1e7c6990d22 0xf3c07583af036e 0xcbc064879d0632) (w 0x15dc23b896f00aa 0xdac04743af8176 0x201c213836d03d2 0x14c402a80eb037a))) (q (q (w 0x15dc05d847712de 0x20541d98370811f 0xc9423b81650a86 0x1a520b2c335066e) (w 0x2640dec3cd0632 0x15dc23b896f02ca 0x1a4402a832f0d32 0x57a1b8c0bb011e)) (q (w 0x10540de8035034e 0xdf41db844b08b6 0x1a6c34c869106e2 0xc9420b83af011e) (w 0x11dc4b78055065e 0x108a047c0bb0aee 0x2ea076c40b01da 0xe0c22d863f0e1e)))) (q (q (q (w 0x1541928337066a 0x23c06d8477021e 0xcbc0eb86c6837b 0x20f40de80bb00aa) (w 0x23c41e8727011e 0x23410b41bd8176 0xb4449c82610122 0x12c35381650d6a)) (q (w 0x14c4047810f00aa 0x12e2bb847712de 0xd4c10b84f10119 0x14c402a893904c2) (w 0xb442bb847712de 0xa5c00e821e811b 0x17a43078505019e 0x23420c838f02ca))) (q (q (w 0xc9419b83350632 0x23c087896f00aa 0x15dc3ce847701da 0x1c7432f408d8176) (w 0x1b0c363885f0bae 0x1e74064804b011a 0x116c197883d037a 0x23c08783830632)) (q (w 0xc9419b83350176 0x1ac2046c47700aa 0x116c04680cf81b2 0xc9419b83350706) (w 0x2ec047810f00aa 0xb541cc408d88ee 0x1b24155824301b3 0x1ac4054842f0cf2))))) (q (q (q (q (w 0x25bc298832f0e2a 0x2ec0478477011a 0x2a602a83250aee 0x90c152853101b1) (w 0x25bc18c86a90cee 0x68c357857708ee 0xcbc047808d0152 0x12a02ac0bb00aa)) (q (w 0x2a40d180550e4e 0x12e05d808f011a 0xc6435485bd0ef9 0x1aac02583e90362) (w 0x6042de834e80ab 0x147417a804d023a 0x1a4440382cf0422 0x16f4081408d8d56))) (q (q (w 0xc643d786a8811f 0x23c308819f012e 0x33404686a70b7a 0xcdc19a809b0196) (w 0x1aac48583d30d62 0x1a4407587c30d5e 0x190a02ac04b00aa 0x26c40ac408d8b7a)) (q (w 0x6ac046854b027a 0x23c2de82ff08d6 0x1df436f408d8356 0x16f40d586f30632) (w 0x236167804b011a 0x2a622183ff0961 0x2340d585bd11dd 0x184095408d8096)))) (q (q (q (w 0x804273406181ba 0x6bc0ce80968177 0xf141e0838681b3 0x194c049866481db) (w 0x3c4a880d50cde 0x1a14277834a8207 0x15cc4b6416585e2 0xd2a0dec36d09f2)) (q (w 0x1f9c100c0fd0ce2 0x594101867705e2 0xbc411082e082cb 0x19dc094421782ca) (w 0x4c2094c2f10f36 0xc6437241318f36 0x8860b281e5043f 0x88432981e3043d))) (q (q (w 0x59411182f10452 0x3e406a8128843f 0x87e10f86f88443 0x88e0d884450265) (w 0x24c14bc3190dd1 0x794007895105e2 0x246a168c50b02ca 0x1bba16ac96d0cfe)) (q (w 0xd540f282d109ea 0x1c12168c50b02ca 0x88c16886ff0126 0x594178803706aa) (w 0x142c0078951043e 0xb4617880928447 0x8b417882670a16 0x78c14b422d82ca)))))) (q (q (q (q (q (w 0x594116866f0dfe 0x142c0078951043e 0x1c12116c2230442 0x78c1aa86ef09ea) (w 0x1992133c50b02ca 0x88c116826706aa 0x4c210fc21f0442 0x143410f413185e2)) (q (w 0x17e433887aa843f 0xbc4223839b1296 0x4411082a10cee 0x6f2111c50b0d12) (w 0x8dc329866f03d2 0x252c07086710f56 0xa8433b82f10262 0x88c110850b0d12))) (q (q (w 0x4a41aa81028263 0x194c17881bd01c2 0x88428586890cde 0x1114178823703d2) (w 0x40e15a82230262 0xbc40df82e90f55 0x804094413182ca 0x5941788103006e)) (q (w 0x87c09882a10cee 0x85c090834a806f 0x59401b822b05e2 0x40e178882c806f) (w 0xde37f80371251 0x2772090c9290dfd 0xda069c6ab01a6 0x31c33940378fd2)))) (q (q (q (w 0x34c2cf8979012e 0xb8410182f10d56 0x1142063c2f10f32 0x19416a82310a26) (w 0x109c23c889f0132 0x1c2c1b681e91236 0xbc437c86bf0546 0x31c07e80e1082e)) (q (w 0xdc2ba84f10b3a 0x7fc05940d38a1a 0x111c1cd839d0ce6 0x8da059c06505e2) (w 0x1be438581e9056e 0x105c17880110166 0x19401b80c701f2 0x22629880888167))) (q (q (w 0x3f420b80b30d7d 0x227c0698037018e 0xbc4151823681a7 0x24c10441298406) (w 0x17c1bb86f90ce6 0x105c178812900d6 0x143437c405f806e 0x17c094c6830126)) (q (w 0x31c07e80f905e2 0x17e01b80d30e0a 0x34c38282f10251 0x2cc27540d3806e) (w 0x17c04b806501a6 0x17e06380fd05e2 0x2ce03584490519 0x25c10182a30461))))) (q (q (q (q (w 0x11144a48133035e 0x272a063c2f100be 0x4cc0d280c703ca 0x31e178805f088a) (w 0x31c33984811395 0x252409980f9034a 0x17c22282f1025e 0x3f40ce812c818f)) (q (w 0x31c0328103012e 0x17e02f844505e2 0x272a032c60b0749 0x1f9c07e848101b6) (w 0x17c06e80d50ce6 0xd2202fc1c105e2 0xaac36b40c7838a 0x2ce28680b281a7))) (q (q (w 0x3e606080eb081d 0xdec216817f0921 0x24cc37440fd86ea 0x49405d41038d2a) (w 0x25a42ae85aa8177 0x4a629b81f1064e 0x131a097c09109cd 0x10bc36d4131878e)) (q (w 0x137c13e81f882cb 0x1b7a0cec36f09b6 0x594354855112d6 0x6f62a58350835f) (w 0x1a520dfc6a10d85 0x19841d885bd036a 0x14e432082cd0cd2 0x1324476856b096a)))) (q (q (q (w 0x59438788bd083e 0xec408141c18d86 0xb341fd83a511f6 0x16942b584b5089e) (w 0x70445e841f0992 0xf9435086c30e1e 0x1bbc2c281650b36 0x1bdc3874103835e)) (q (w 0x1b7c35481650fa2 0x6fa081c10312d6 0x40c0b2850109e6 0x32c2e480808207) (w 0x3843ed811d019a 0x7a40f681f105d6 0x1a5402988a70436 0xea20dfc1651266))) (q (q (w 0x23ec23b82350a6e 0x11ac05441c18b0a 0x1182054c5bd0356 0x12e411a864f0a6e) (w 0x70437489330d2a 0xf941be85990152 0x14040d786ef0b0a 0x12cc0b285230a4e)) (q (w 0x24d423e852e8383 0x7b42f185e7057e 0x6fc4bf86e90e16 0x12cc3d081c10dca) (w 0x1aa429185010b0a 0x1bbc081870f0d86 0x1a520dfc3e5035e 0x190c0da828b114e))))))) (q (q (q (q (q (q (w 0x15220dac1650b7a 0x26dc1a988ed046a 0x204a0e0c58511f6 0x86c13888930a92) (w 0x1a5402988a70972 0x70437482351266 0xcfc16781b50b32 0x149c2c2816507ca)) (q (w 0x10ec07e41b58a46 0x23b411a864e81fb 0x3f437488fb06a6 0x6d437280a90b32) (w 0x1aa436f8743037e 0x1c3c2938523061e 0x5941f286c30a02 0x40c0d786ef0b0a))) (q (q (w 0x1aa437b88528153 0x2a636d80a902ca 0xd341a782830cd9 0x40e2a5834a81fb) (w 0xd3c1a6819f0a95 0x141445a41658b7a 0x6be20c841a833f 0xc3c21785510dbd)) (q (w 0x6fe0d286a8836b 0x7600e80230435 0x7060d187fb0ddd 0x7fe2c3858906fd) (w 0x1aa20dac1b50d51 0x16f4370420181b6 0x1bbc4a686e08407 0x12c423884850362)))) (q (q (q (w 0x2a436e85770952 0x161447e82028413 0x1b7423884850dde 0x6fc00c42178152) (w 0x1aa20dfc209042e 0x1b6c0da84930fda 0x55c35442098402 0x6d4248819b02fa)) (q (w 0x84c2ad4157885e 0x3fc007854b0aae 0x10bc0ab8431085a 0x80436d81bf0412) (w 0x10f401a83d10796 0x10520abc3ad06fa 0x55e21e81570402 0xa24430824b0dbd))) (q (q (w 0x22140f482a50a82 0x201c04b86ef085e 0x38407f84850906 0xe1c1b58433085a) (w 0x1b6c0df83ed080a 0xd6c05486dd0aee 0x13fc0ab8201082a 0xae405a419b887a)) (q (w 0x3fc0de41ad835a 0x68c35441bf8256 0x66c104842f037e 0x105401a8369005e) (w 0xdf40ab86db0402 0x2343774157887a 0x1b740da842f0d52 0x1ba436d808d8152))))) (q (q (q (q (w 0xb4a0abc1570337 0x2341b941bf8c0e 0x171428e8639013a 0x255c061864503d6) (w 0x1b0c38780530386 0x1b7415d867b09fe 0x7fc4d5408d8152 0x251424c86ef0592)) (q (w 0x1e7408f81b5039e 0x38c15d867b0aee 0x1272061c0a90dba 0x16542cc86ef0e72) (w 0x12dc26481b50a46 0x1b7415d8577039e 0x160c29e41c38152 0x1bbc4d584750403))) (q (q (w 0x1c16481ff036a 0x30c08881c30b92 0x15dc33d84ff01c6 0x30e05486dd0576) (w 0x15bc26488290bc9 0x1614433845f0b06 0x13c08b855e8223 0xe9208bc2bb0cf6)) (q (w 0x70e3ab859b0a4e 0x125c1f1853312dd 0x15bc20681c308be 0x18242c281fb0966) (w 0x9ec1d180870996 0xc5408c83d3125a 0x273c07185f7061e 0xaec2bb80050196)))) (q (q (q (w 0x11742cc811083ff 0x8540fa88068223 0x45c33485c50186 0x204c4b783a30722) (w 0xab424d849d1356 0x166c11a85270e72 0x12c2c281110eae 0xaec2bb867b09fe)) (q (w 0x1b74046821103fe 0x1241c4408d8152 0xdcc16185c90a5e 0x14dc31d89cf05b2) (w 0x11d42d3837f04fa 0x15dc0258893066a 0x5f431540c389fe 0x45e014807c8223))) (q (q (w 0x1b7c3f089a91139 0x57c2338885061e 0x1843d6806700fa 0x36c0d1844708da) (w 0xc0424740618db6 0x13a412780950b6a 0x1b7402581fd0dde 0x1b7c37486c30152)) (q (w 0x1f617986db061e 0x1b74374804b0381 0x11bc442807d0152 0x1b941bb815708ce) (w 0x256222843d088e 0xd2c23780ab022d 0x2a4086815902aa 0x36c04a812d0266)))))) (q (q (q (q (q (w 0x3fc08140ab8346 0x68c06d8095025a 0x26a404b40ab8156 0x16c1264103827a) (w 0x221436d88530206 0x214a02dc46f08ce 0xa432a410390aa 0xc3c36f89b302aa)) (q (w 0x36c0d1810300b6 0x11bc23388850db6 0x1b941bb807c8053 0x2ac091802900c2) (w 0x11bc233888508d6 0x93c1b5886c8053 0x201c0f481f309d2 0x1b742bb804b0dde))) (q (q (w 0x93c2da405b8152 0x3b4449838280c3 0x1843778867066e 0x10ac372850510f2) (w 0x1b74288836b06ea 0x13a424840618152 0x7bc0f98061085a 0x1b741e9880703d2)) (q (w 0x38402d86e90152 0x38402d86e901fe 0x11bc44280290256 0x43c19f846b08ce) (w 0x1b0c04a80db0346 0xa605586db05e6 0x7a40ac812f0219 0x1b9405486dd100e)))) (q (q (q (w 0x19c47a405b81c2 0x75c3d0805b0256 0x1b941ad836306ca 0x68c0148157082a) (w 0xbcc361809501b6 0x23fa014c0ab0db6 0xa422d841506b6 0x2ac17986c30db6)) (q (w 0x47a014c0db012a 0x861b080250042 0x39c0b4847b02e5 0x17144a2820c804b) (w 0x5b41c882d30c1a 0x16e15d8807050a 0x23da030c32110d1 0x17140d740678a2e))) (q (q (w 0x2562b485e680fb 0x2ae3c9850d0aa5 0x72c16e803f02a1 0xc42e2890304fe) (w 0x22544e7836f0c72 0x14042bb81f309ee 0x61419b80248063 0xfe4b28202804b)) (q (w 0x1b7c1828111110d 0x1aa401486db061e 0x259437080a90b3a 0x16e4377403f807e) (w 0xfe4b286e1007e 0x19b424882870b5d 0x10c434783510c86 0x3f409e878705ea))))) (q (q (q (q (w 0xfc3a18303060a 0x1b84014896b0dbe 0x10ec35480a912ca 0x132422f8582807f) (w 0x3b616580cb00ba 0x147201fc03f0335 0xbd40b240fd9192 0x1b8405480290422)) (q (w 0x23a054c6a912ca 0x1aa44b286e10356 0x1bba054c0a90d86 0xa434a808d036a) (w 0x2594370803f0dca 0xa605486db0d52 0x7e201fc1990cad 0x9fc3e9408d84f6))) (q (q (w 0x2fe05f84248153 0x246207fc44f093d 0x3fc250410388ea 0x43603383dc81ff) (w 0x109c20480e907c5 0x47208bc36d0af6 0x28e027838b0146 0x193a091c0e10679)) (q (w 0xa2096c2ad1356 0xabc014412f8562 0x286050811c8267 0x5464d582ad0721) (w 0x5562b8847f0b51 0x55e1d286290671 0x1be20b2c3170de9 0x1604497416d89fe)))) (q (q (q (w 0x3400a835882fb 0x58c0b94185802e 0x11ec19b816f02d2 0x5a602f86f082c7) (w 0x1a420b7c5730fed 0x1a5a0b9c8bb08ce 0x120c256419992e2 0x100c0e280688337)) (q (w 0x21c46a40698a1a 0x6d616f849e835f 0x760eb801d00ad 0x1c1202bc31d0f6d) (w 0x3ac35d41c1861e 0x193432181f98d22 0x16ec2d984850912 0x10e4242843083ff))) (q (q (w 0x190c34842038e5e 0x16ec2d984890a96 0x7fc4b542098d36 0x14c410480eb0406) (w 0xb0416e80e10fe6 0x4ec01441ff83e6 0x3ac2de843f0efa 0x1b0427d846b0356)) (q (w 0x13dc0ff86a500ae 0x1dec0f982dd0f6a 0x70202bc5770582 0xbc036413b8f6a) (w 0x10540958393015e 0x111423580db0962 0x16ec0d886ab005f 0x6942db802e80db)))))))) (q (q (q (q (q (q (q (w 0x844187806d0d62 0x4ec16082dd01c2 0x15dc0f987f300ae 0x13438988e2805f) (w 0x1fcc2dc838c80af 0xfd4029814c80db 0x21c1c786130c96 0xcb424f83b300ae)) (q (w 0x184c0e8405783e6 0x21c1c8821d0436 0x15c057c18b022a 0x273c03685b308e2) (w 0xcac3f984f70a62 0xb043bd832d05ba 0x15dc27d81f3005e 0x13ec057406d91be))) (q (q (w 0x3e408640af83e6 0x3fc32d865908be 0x3fe07581b50942 0x14ec02680a511c5) (w 0x3fc24a859b0a26 0x273c2c580af00ae 0x1fcc27b806d0d4a 0xcb416e87b50656)) (q (w 0x7cc01782c10ef6 0x4ea026c57709f6 0x1fcc1c6405783e6 0x29618786fe80db) (w 0x7cc16084b302f9 0xa2c37640af814a 0x3843d68045043a 0x7cc16082dd0346)))) (q (q (q (w 0x43618786f881ff 0x7f4057843d0149 0x13ec25580ff021a 0x13402b806d0aee) (w 0x24405402f805e 0x1c2401b86c88013 0x2ec1cd85f8806f 0x3ec1ba806b024a)) (q (w 0x7cc00e87fe809b 0x15e1218028803b 0x1b6495836b02d5 0xa2052c2ab0051) (w 0x79401440af83c6 0x3ee29680288177 0xa207fc52b0051 0x9a4014410d84de))) (q (q (w 0x1de03b8028822b 0xa203dc07b0051 0x9ac014412b84da 0x53615380288277) (w 0xa20bec2470051 0x924014407980f2 0x6d614f80288363 0xa20e0c2450051)) (q (w 0x1d4014407380e6 0x7463d7802880eb 0xa20f1c82f0051 0x206c01441e58a9e) (w 0x7fe2b3802883fb 0xa2101c64d0051 0x1b4401442099046 0x84e3be8028841b))))) (q (q (q (q (w 0xa210bc85f0051 0x1b2c014421f937a 0x88e1f380288443 0xa2115c25112c9) (w 0xec014422d9262 0x8c627680288077 0xa211bc4e30051 0x3cc014424389aa)) (q (w 0x91614d802881e7 0xa2009c2510025 0x1924014400b8016 0x9261488028848f) (w 0x258a014c0d30051 0x1062006c015001a 0x5c00640d38316 0x5e0048704801b))) (q (q (w 0x1cd2125c0bd0bc1 0x4ea126c3050216 0x4ee0f280ff0362 0x93e19f82bb0a89) (w 0x140401881f30d39 0x1acc04c84068063 0x1c4c0d742518ab2 0x9a64d5854884cf)) (q (w 0x19da135c4e508ea 0x9b6423831903a2 0x1dc137c1d1012d 0x211c0a18319041a) (w 0x15421886ba841b 0x6b40888009024e 0xd2c1fe85bd0b72 0x15c35c809706a2)))) (q (q (q (w 0x50c106812b0362 0x7fc2a28133018a 0xcfc423831904da 0x1544e886ba824f) (w 0x5ec1a885b90012 0x151409982410296 0xcfc18c826d03fe 0x3fc07d86b88287)) (q (w 0x49e18c8143024e 0xd6c35d843d0829 0x2449280c900aa 0x1a9c2dc85010ffe) (w 0x1514099883d06a2 0x148419f826d03fe 0xe400541438632 0x10f40e88415012e))) (q (q (w 0x2402a80dd0d76 0x85c0a185b90cd6 0x51c22a814906a2 0x7fc2a28133024e) (w 0xcfc423831904da 0x2418288468013 0x140407688be8013 0x60416581188017)) (q (w 0xb941a587d101c2 0x54201cc2ed0d42 0xf9411a83dd0e72 0x14e206ec37f057a) (w 0x1524333805b03ea 0x54415680870b8a 0x139423a810304fe 0x16e1f2823501ba)))))) (q (q (q (q (q (w 0xdcc29b80a90b4d 0x126402c8989070e 0x176431c81510316 0x70c1ee81190236) (w 0x15bc205840d0182 0xb3425f84c3098a 0x16c15f80cb12ae 0xc3c18c83e5046a)) (q (w 0x149c29185950b32 0x37613881ae80b3 0x49e1f9819f114e 0x38c4a280070401) (w 0x19842a2845f00aa 0x1640e782ed0b36 0xf9419f850d0472 0x71418c81330b0a))) (q (q (w 0x7c0228119058e 0xb2c0048691023e 0xcd429a82808287 0x3d414c823d036e) (w 0x18542e783a307be 0x3042f285e10bea 0x38c25d854481eb 0xcfc07a856f0b06)) (q (w 0x26da07ac0e10422 0x1614025847704d2 0x3d422e8954828f 0x1ad4078804f028e) (w 0x46408f801f0286 0xc3c18c83e5067e 0xb2c00486910b0a 0x1c5c2cd40f1858e)))) (q (q (q (w 0x1cea0a1c2cd124a 0x241f441478b26 0xde402b83988013 0xfec1df87c48293) (w 0x4a4449414b935a 0x16cc189803c82f7 0xad42a586a70912 0x6b64c585b90266)) (q (w 0x6b42dc81b306a1 0x6b64c5876f1316 0x262a0d7c6231315 0x8bc08640138026) (w 0xd3407d812f00ee 0x1ae425586af0026 0x14fc0d7848b091a 0x4e4c582b50b72))) (q (q (w 0x10ec1cb80ad0425 0xd6c2ad809f0626 0x1c9c45287a10a42 0xff415c80130d4e) (w 0x14fc41d86b9091a 0x16bc298816f06d6 0x1aac4c585b90822 0x2b649e898a8027)) (q (w 0x189408c80cb0b91 0x584265833b0316 0x1ff433d8069012e 0xad412d869103f2) (w 0x13dc0fb81f50d4e 0x16e42ce833f0576 0x27342a381ad1316 0x12cc26e81e902de))))) (q (q (q (q (w 0x14c400986bb0aea 0x1aac056803d09e6 0xbbc176824c80d3 0xbe403486ad05c6) (w 0x12cc26e81e91316 0x14c400986bb0aea 0x211c056803d09e6 0xc6435540138d56)) (q (w 0x93c06284ba80d3 0x6cc10940ad8cd6 0x198400540c58b7a 0x4c360833f00b2) (w 0x1abc03481d1018a 0x24348898b0956 0x2c406e400b8d56 0x33434e88c91122))) (q (q (w 0x15c419f85010016 0x1a4400986c10b0a 0x74435580c50012 0x262c25586af00d2) (w 0x6c056867a8017 0x1a410b83051316 0x2434884ab0d5e 0x2b600586a70d56)) (q (w 0x201c4b781e90111 0x1e7407880f5092e 0x59c27f80ed013a 0x10ec1b5800f0d6a) (w 0x9435d8431086e 0x1ab4127878700aa 0x166c330803908be 0x2c35380ad00b2)))) (q (q (q (w 0x31408880090d22 0x4cc0e886ab060a 0x12ac357858500d2 0xcfc00986c10ae2) (w 0xbcc36240099316 0x4e0d580088017 0x2201cc1a50011 0x36c004405588d6)) (q (w 0x1e74089880680b3 0x1052034c1c903d6 0xd6c044c45b00b2 0x31605d822c815b) (w 0x1bd206dc38d0d91 0xfc00440dd8632 0x12d429284c8807f 0x3d61bc803e81e3))) (q (q (w 0x22088c50f13c5 0x70428f41138352 0x37e06f8008825f 0x220b0c1a30011) (w 0x161447d41a388ce 0x18941878338834b 0x6ae3a180088353 0x18420afc15f0011)) (q (w 0x111c02641ad8b7a 0x4741f68834809b 0xdec23880e1093e 0x10ec048857906ea) (w 0x6ce2db8016835f 0x1fbc08e80b90b95 0xf400b41c180a6 0x7264318008807b))))))) (q (q (q (q (q (q (w 0x91403980bb0219 0x31c086408b8116 0x10c203bc07707b2 0x22063c107090e) (w 0x14412e40d781ae 0xee039803a80a3 0x198a039c5610109 0xcd444440858afe)) (q (w 0x7e62b885a4820f 0x10a100c4b30645 0x15f40b140438a0a 0x54611a815082c7) (w 0x10c20a1c1d70285 0x16e400b420d8876 0x8e62a38016845f 0x5a11ec5bb002d))) (q (q (w 0x16c400b42418b5e 0x9362ce8490802f 0x22127c59d0925 0x53c004413f827e) (w 0x4f609e8008829f 0x220a0c1410011 0x1ec004425b88de 0x6860d0800880f7)) (q (w 0x220d3c1a70011 0x1d4004407980f2 0x65e0cb800880eb 0x220cac1950011) (w 0x574004415982b2 0x260ad800882bb 0x9220adc2390481 0x100405a423981fe)))) (q (q (q (w 0x1e406280970226 0x2bc05d8680818b 0x1a0403180c4815f 0x4f409f8245042e) (w 0x1d405a4063860a 0x2ee0be8680816b 0x932062c13f0d01 0x926219817f82fe)) (q (w 0x93602c80550829 0x97606b80df0d01 0x57a134c36d0711 0x1d4004426d806a) (w 0x9fe18b824284f7 0x5fe345817f0af1 0x5e4140c1a7012d 0x540a280f682f3))) (q (q (w 0xf41178240802b 0x516006888a81ef 0x902141c4f70079 0x59c20941b38366) (w 0xa1e09f81588483 0x128443e84d70261 0xe8c1d288990e22 0xc5437941318f96)) (q (w 0xa461de8604851b 0x143c18284d10215 0xc94378805f040e 0xc9408886f0852f) (w 0x9b41264299867e 0xa6e2b5897e84db 0xa7e15981a70695 0x1472150c9c102bd))))) (q (q (q (q (w 0x3ac10d80431082 0x10e02980e301ce 0x199c1be800f0429 0x26ac15680870c9e) (w 0x10cc21884710b4a 0x12643df4087846a 0x11d40e340e787da 0x71e1f5849b06e6)) (q (w 0x2ca096c2350259 0x105c00886c50f66 0x149c39b81c2842b 0x11fc23e88510746) (w 0x6401c86968437 0x662218055115e 0x16f402a8013095d 0x661ff80190dea))) (q (q (w 0x14bc04a80bf0add 0x1c2c2d681ed06be 0x86c00c86f906da 0x14cc29b847108fa) (w 0x13ec2b989c90b52 0x93200cc4b30f66 0x86c2d6835b088a 0x16a429985370966)) (q (w 0x13e41b689b71392 0x642b982150df2 0x2fe09e83048033 0xc3c18c82370e29) (w 0x1d404b4215862a 0x7443d88280849b 0xa9e2bb88728547 0xaae182813d012d)))) (q (q (q (w 0x26e04d85fd0231 0x346001800501a1 0xabe12d807b02bd 0x6b41a882a50555) (w 0x4c0de41ad8026 0x14c414141bd827a 0xa9600983508507 0x161422e84750259)) (q (w 0xace00982128563 0x154222805904d9 0xade0a6887484db 0x9be0d0819504dd) (w 0xaaa15cc013011d 0x57a14fc82d053e 0x93605f81d1049a 0x19ca164c1d10555))) (q (q (w 0x6ca169c217027e 0x25a01ec7d1007a 0xb4a05ac89d016a 0x44c13d815f01be) (w 0x74405f809700ea 0x74c01e41b38de6 0x3ec0a2427b8a52 0xb1c2cb856e85ab)) (q (w 0x8b415542c787ca 0x1a0406f80790076 0xd742c485dd016e 0x7140e781df06b6) (w 0x174493859b0eae 0x8b61878715042e 0x44c34080df02bd 0xc1404b813f00ea)))))) (q (q (q (q (q (w 0x85c02a81d1017e 0x9b2089c6f50db2 0x76c01e41d18072 0xf608986f50a52) (w 0xc5402a830d0365 0xf601e831502ca 0x84a089c23d0359 0x6b601e8013047a)) (q (w 0xa920d9c469044d 0x9ec0d641db847a 0x44c18886c68427 0x44e0d68213007a) (w 0x44c01e82b503b5 0x44e0a0888c807b 0x9bc0f18305055e 0xc54115890f00b2))) (q (q (w 0xc220d6c0db132e 0x474071804303b2 0x140418a80530fde 0x17c401041db831a) (w 0x133c264845f096a 0x249a109c66100ba 0x198425087570522 0x35c06f8962844f)) (q (w 0x340a0815c81bf 0x4ec11380fb08b6 0x7940e281d9021a 0x63445e81db0426) (w 0x47209dc3170a02 0x10e28080530086 0x177c04884730061 0x15540e280430df2)))) (q (q (q (w 0xa0c0f283ed021a 0x149c2cc84a1093a 0x37c09d85210a46 0x2fc164809900ea) (w 0xc5c378890f042e 0x15e2021c315031a 0x1be41fc836312f6 0x42c0228053001a)) (q (w 0x384182811d0282 0xb2410782e503c6 0x10c4878315021e 0x63418b810f05ee) (w 0x360d680db007a 0x34021c86b0d91 0x4fc04583aa801b 0x6ac18282c91116))) (q (q (w 0x85c116852103c6 0x3b443240918dea 0x3ec1fe8076817f 0x78c0d582c91116) (w 0x1de048845b0b32 0x78c048c1ab0289 0x17401386050776 0x1763ab8661124e)) (q (w 0x19f403a825b07ed 0x78c0d582c91116 0x176394805d0a42 0x19f403a80fb07ed) (w 0x78c0d582c91116 0x1ca402e845b0277 0x51202ec79300ee 0x1ca409d825b0346))))) (q (q (q (q (w 0x17427984ff046e 0x3401e86f50db2 0xb4c1b3803a807b 0x37c0f18305111a) (w 0xc5410b82c90356 0x3601e800d121e 0x81c11480af0059 0x65404b402d85e2)) (q (w 0x384088403b8342 0xc5c06e800c807b 0x164077400d801a 0xd440bc801680bb) (w 0xad400bc22f02b6 0xc642a681d30d8a 0x65c1404077801a 0x1dc07b800c815f))) (q (q (w 0x3ac34586fe80ef 0x160c26440dd81c2 0x3de18783ce81df 0x75c280829d0039) (w 0x5e0998016803b 0xc1a066c0cd017d 0x5c0064111829e 0x64c474400d80ee)) (q (w 0x56200bc3e30722 0xaa203bc1a308ae 0x3e41bf413b866a 0x10f41dc867482b7) (w 0x5fc39f810882f3 0x15e2084c3750876 0x1f203bc17f00ee 0x15c415d806903aa)))) (q (q (q (w 0x58441e86c480d3 0x11dc4ef841480fb 0x23cc267875306b6 0x219c22d845d08be) (w 0x1f40e985010fa2 0x1614294857100b2 0x1f618c8165001a 0x1bfc279810902d9)) (q (w 0x5fe00686f10096 0x11320c9c5330a35 0x38c09c81f7125a 0x18142ee85fb139e) (w 0x94c0c983df07ba 0x153410084c7039a 0x15c418885850966 0x34433845f08ba))) (q (q (w 0x38c49641398a52 0x1d4c29781958186 0x132407884cf096e 0x1772078c00d0ae2) (w 0x342b88753032a 0x7ec49681be832b 0x29a0d0c9cf01c6 0x6840c140a78316)) (q (w 0x29c25a851b0a6a 0x95412b8253032a 0x1be407881cd03ba 0x1bfc0bf81390212) (w 0x1614378804b004a 0x1bcc433845f08ba 0x1f434b85710622 0x3c6294800d0632))))))))) (q (q (q (q (q (q (q (q (w 0xa7a057c82d015d 0x1bcc36280f105da 0x3c618c81650622 0x18ec109837307d5) (w 0xdfc23b8497092a 0x14043bb88f30ea6 0x117422f80f103a6 0x1614294857110ce)) (q (w 0xc6403e8697001a 0x8ec0e9825880fb 0x2418386c500de 0xa940de808f0516) (w 0xc5c37a80130b7a 0x219c188845b0de6 0x1f400685290632 0x4e06081188013))) (q (q (w 0xcac2df84e50c81 0xee401f406f865e 0x1760b0805c80fb 0x23e2be84191025) (w 0x10b202ec2f300b9 0xb6a078c82b0492 0x242407c816f0b46 0x149c158812d06fe)) (q (w 0x12cc2b788670eae 0xaec00685850ae2 0x38c3f8896e8213 0x73c30285c10a66) (w 0x16643e880ed098e 0x13cc084845d08be 0xaec33d85710966 0x168c4954109801a)))) (q (q (q (w 0x14cc04a4139884e 0x155c11c82d4812b 0x128c24181f90a62 0x10e4063842d08e2) (w 0x1bd20b2c009001a 0x60e36c817f921e 0xfc0cac0570511 0x1c2c04281e90a62)) (q (w 0x12cc00486f90357 0xc540d58728835b 0x12cc0048121035a 0x16140b281ab8306) (w 0x340078009014a 0x10140978982835b 0x51429880ff0472 0x10b4238848303f2))) (q (q (w 0x10e40d980c70866 0x45a063c00d0012 0xfb41c5804f0436 0x219c29085270aae) (w 0x3fe29885330296 0x1be44b4836d010a 0x12cc2c281210dea 0x4be279800d0ae2)) (q (w 0x1c2c042827d01fd 0x4bc18a872906da 0x3c0d680c70242 0x2942c284b309e6) (w 0x340cc85710012 0x256414c885c818f 0x88c1ac80ff820a 0x5fc0b2827f00aa))))) (q (q (q (q (w 0x15c405285850dea 0x81c0048167001a 0x652097c439018e 0x2436c803f06f2) (w 0xddc07a868c82cb 0x240528165025e 0x3d615c80c7040e 0x6cc0a284630335)) (q (w 0xddc284412f8872 0x1a1c07a812f032b 0x6aa063c2b9018e 0x3c25384a5085a) (w 0x1bcc18f86f481eb 0x37a097c00d0db2 0x51403d82af03fa 0x1ee00486f503c6))) (q (q (w 0x78c06482af0289 0x4bc03d83150136 0x11c424188131356 0x10e4219842d01c2) (w 0x66400785850012 0x1ee07a800d0ae2 0xf7c08f835f05cd 0x102c204804f0b5a)) (q (w 0x204c2bd81170686 0x16142b884f312d2 0x12cc042853306da 0x344297404f801a) (w 0x16b42f6811f01ca 0xf7c0c487cf0146 0x13c2d1847d0436 0x14cc0a588670a4e)))) (q (q (q (w 0x1be44b4836d010a 0x15c425985850dea 0x55a027c4f3001a 0x15ec213840901d2) (w 0x26e1b685711026 0xdfc05182bd0065 0x149c04d847d0436 0x14dc299814b10ce)) (q (w 0x1ca4042897f06da 0xbe4090804f062a 0x12cc279807b0306 0x340cc85710b0a) (w 0x3fc3394033859e 0x1bcc12180550446 0x161400486f5061a 0x10e4103800d0ae2))) (q (q (w 0x1a0406b828680f7 0x1b6412180550446 0x1ec18a809b82ca 0x240b380a50872) (w 0x31c0198195040e 0xce15c8009014a 0xdb404280eb0271 0x15c4394872f0e12)) (q (w 0xa9c0f4804080f7 0x59c37a87090576 0xc940b540418332 0x66409080410ed6) (w 0x1060b38377001a 0x10e421987870609 0x31e00781830147 0xd6420280750e79)))))) (q (q (q (q (q (w 0xee409f813d012e 0x90c03e80a3060a 0x2405280c70306 0x13e027812080fb) (w 0x664259807b062a 0xcc03e8041001a 0x120c33e40338572 0x106221893b072a)) (q (w 0x88c082821706b1 0xdac26f81e905d6 0x1c54020c1e30082 0x29437a8055061e) (w 0xffc00685710012 0x13cc259850d0886 0x1040bf407b8106 0x29403d831500aa))) (q (q (w 0xffc00685710012 0x13cc259850d0886 0x19404640418106 0x13742d281b708fa) (w 0x149c2aa85311392 0x1e8426385210a46 0x13cc008839506b6 0x342b885850966)) (q (w 0x81c04d86f48023 0x24052872f0022 0xb3c286844307fe 0x19615c80330082) (w 0x88c03dc1c912c5 0xc3437980550486 0xc5437f8011040e 0x294167804100ca)))) (q (q (q (w 0x110c1ff82b90012 0x1c52008c0330a1a 0x1bd4004830f00c6 0x113c1e186048083) (w 0x14842cd84c70402 0x272429885330aaa 0x16143b588fd064a 0x3427984b30ae2)) (q (w 0x294041804100cb 0x14341ff837d0012 0x1c54004806280fb 0x1cbc006870904e6) (w 0x1dac192806c80c7 0x194036c1990242 0x1434008807d00c6 0x664019837d07fe))) (q (q (w 0x3415c8009014a 0x62019c1d10023 0x660b486ff064a 0x1e840e287df0465) (w 0x2232031c4b309e6 0xc343798237076a 0x10403180f306c6 0x15c4059836b06b6)) (q (w 0x294286800d0572 0x1ac1cf83650012 0x1060088033088a 0xee400a80d90169) (w 0xd5c06a8041042a 0xd8c1b2806301e6 0x2cc1cf836b06b6 0xcc1ff850d00d6))))) (q (q (q (q (w 0xae42b88011088a 0x46004800d014a 0x562de80090565 0xc1a008c0110086) (w 0xce02b820b0216 0x57c0ac80790189 0x4fc03c89628083 0xd5a021c15902be)) (q (w 0x10540ac8079027e 0x202031c21702be 0x1fbc4bf8271057a 0x15ac00488a7033e) (w 0x75c166850103ae 0x1ae03686f480cb 0x1bcc0218033007d 0x15446d86f50432))) (q (q (w 0xcc429b89c88067 0x11f42bd406d8ae2 0xd7c297835d09fa 0x1c2c134853303da) (w 0x140400684b3010a 0x53c095407d80a6 0x6d402b83050a42 0x1041ad803f124a)) (q (w 0x140410b825d082a 0x1bd4187871500aa 0x20600480150022 0x15428381650081) (w 0x24187871505ee 0x10e4397895700fa 0x229c14580650192 0x110c394819f03d2)))) (q (q (q (w 0x75c10881990102 0x19600880150dea 0x151407580a100d1 0x1ca402988a700ca) (w 0x20421c84430e5e 0x66437a81d712ae 0x5400680110a02 0xe406786f480cb)) (q (w 0x19602a801500ca 0x86420a836500f5 0x86203dc055042e 0x88203ec009042e) (w 0x5740da80570282 0x10541508035007e 0x1540bf807b00fa 0x440328211062a))) (q (q (w 0xca01ac0150012 0xd1407e40338a0e 0x55416b811d058a 0xc9407587fd115e) (w 0x1be402980330de2 0x110c17b86ff009e 0x66418a80350872 0x8442c280150012)) (q (w 0x44006850100ca 0xa34185817e8023 0xe4222806500c6 0x2402a801100b2) (w 0x4440954011802a 0x11d40a8401580ae 0xd61fa81908067 0x3419f804b0a89))))))) (q (q (q (q (q (q (w 0x26416440398022 0xf842ff864b006a 0x1d5c29382b10386 0xcfc22d886702c6) (w 0x342c280110ae2 0x10f43a440358012 0xd4031403f888e 0xfc02c81610012)) (q (w 0x1c642bc871e806b 0x16640968471006a 0xfc0a185230a4e 0x140418782bb0b0a) (w 0xd600685710022 0x6143e0843d01e1 0x3400881a3046e 0x240b08059055e))) (q (q (w 0x50411b87c0807f 0xfc0318159087a 0x240b08059055e 0xe0c43c8892807f) (w 0x148c293859906d6 0xa840788337066a 0x1c7c21e82250286 0xcfc01a837d007e)) (q (w 0xaec02c858502c2 0x340088501061e 0x186401983de806b 0x1d5c18d85270c3a) (w 0x442b8800910ce 0x18a019c00d0b0a 0xbe4019845b13be 0x1640b08009067e)))) (q (q (q (w 0xcc293806e809f 0x342b888670eae 0x146403740558022 0x4d437988d70b7e) (w 0x15422d845f02b2 0x16140b08571009e 0xcfc02c8011001a 0xe419f8545006a)) (q (w 0xe612d8172806b 0xd2a027c1411175 0xbd434c81330546 0x1a5c1088009061e) (w 0x19d201ac03500cb 0x1b1c12082f3040a 0x3c41878185046e 0x10f403b82a10346))) (q (q (w 0x1641578011001a 0x10a2037c00902c2 0x44025806f007e 0x5e437f403f801a) (w 0x1640b086c50016 0x44006804b007e 0x2e01a833f0a8a 0xe4157804f02b1)) (q (w 0x69c0a480968073 0x1a6411b8039032e 0x3dc004814d061e 0xd400586930d2e) (w 0x5840ff400b8012 0xe201fc009006b 0xc3c34c81e30546 0xf3a027c0090d2e))))) (q (q (q (q (w 0x13e004804f11be 0x79a005c00b007e 0x85c08a822100f2 0x742a2403f8362) (w 0x3c4031401d867e 0x3437f86f3087a 0x1640b080090022 0x12c017889506d6)) (q (w 0x44006801d02a6 0xfc455401d8016 0x148410480090d8e 0xabc22d81a310ce) (w 0x4cc006816100b2 0x18c363402f8012 0x1640b0805d088e 0x10f41648428807f))) (q (q (w 0x57c03a803f0542 0x164025830f005e 0x34008800902c2 0x3c07882a0805f) (w 0x1b1437f805d087a 0x1640b08011001a 0x740a9804b005e 0x76005800d0022)) (q (w 0x53c10f402f80ca 0x69c04b8057060e 0xf3c0f18039032e 0x1a5c0a6830f0d32) (w 0x74279802f0d26 0xd400584b30012 0x25a005c04f0012 0x65c0d38203002a)))) (q (q (q (w 0x160c2e084c6802b 0x46c0c5813a803b 0xbe071811907a6 0xd6008800d003a) (w 0x3ba003c0070a79 0x12e422e845f0b32 0x255c2a281d500d2 0x44280833f03ae)) (q (w 0x93201cc00d0016 0x116c02a403f8546 0xcfc01c8009007e 0x132201fc0390de6) (w 0x148c25a85c703b2 0x7ac07185eb047e 0x1f0c2c8832b09ca 0x2419785bf0f6a))) (q (q (w 0x15c400880250a02 0x85c379404f801a 0x24027803f0432 0x177201fc00b0072) (w 0xcc0e5845d08be 0x1a744e7819f0a66 0x9940f984f70062 0x140419f804b007e)) (q (w 0x342b8800b0022 0xc619f85450072 0xf4a01ac1cf0069 0x38c1ee811901a6) (w 0x149c02d82b10196 0x15c400488670eae 0xaec33d830f0b0a 0x2fa01cc00d0022)))))) (q (q (q (q (q (w 0x117c2cc80ed006a 0x19ec012803908ba 0xd615d800d0022 0x38c0d0833507a5) (w 0xe6008800d000a 0x219c3ab852700b5 0x4418785850012 0x2514003403f801a)) (q (w 0x166405f8583039e 0xe401f845d08be 0x940258571006a 0x3400882bb0cf6) (w 0x130c065879c800f 0xaec33d8867007e 0x18cc1b04035801a 0x160c3a884cd0a7a))) (q (q (w 0x12c2b8879d0196 0x3400882bb0cf6 0x15bc01784348073 0xe40e782cb097a) (w 0x9402585850ae2 0x3400882bb0cf6 0x117422f859909fe 0x1e0088007006a)) (q (w 0x103449681f707c5 0xfc29380e3139e 0x19ec01288670eae 0x44259856f0212) (w 0xaec00685850ae2 0xf8c29981f8805f 0x46449681f7092e 0x73c21a80e3139e)))) (q (q (q (w 0x117c2cc87d101da 0x4242b7802f08ba 0x19ec00384b309e6 0x15c402580250576) (w 0x1e00680110b0a 0xbe005833f0a8a 0x1ed42c8827d0bd5 0xd600680110b7e)) (q (w 0xd8201cc7570066 0x12d447484c9004e 0x186c30e863107be 0x235c07c8136804f) (w 0xd428c806701c6 0x15c416085bf0f86 0x3400880250b0a 0x106429a89c8806b))) (q (q (w 0xf7c1b9809d0742 0x187430c80270c76 0x15c4004831b0c36 0x3400880250096) (w 0x8e011811e809f 0x16640274055803e 0xe422e803508be 0x17942b7404f8022)) (q (w 0x13340f080050372 0x342b8800906c2 0x62c24b808e800b 0x133202bc011001a) (w 0x1402b802100aa 0x18c430083df096a 0x186c30e86190c3e 0x12c2c280090636))))) (q (q (q (q (w 0x117401a845f001a 0x13c27f80110072 0x3e41258118800b 0xabc089815880ab) (w 0x563798237002a 0x32408c80dd0df1 0x148c3a98497002a 0x13c27f80050a42)) (q (w 0x116c22e845f006a 0x16142b880090072 0xc4017800d0022 0x47200ac33f0016) (w 0x8403987a1003e 0x34008804b06de 0x8c3d0401f89e6 0x172400f835f0092))) (q (q (w 0x1542b782c3058a 0xf74318863b00ae 0x16142b883df06fe 0x1174259800d0096) (w 0x187200fc01108be 0x6ec0f0831b0c06 0x1f4410084dd0b7e 0x2429185330326)) (q (w 0x12cc00685850ae2 0x13940ad402389e6 0x149c19787c30dc6 0x8c00f88670066) (w 0x15c419f80150966 0x440058031005e 0xada00ac153001a 0x2722011c2ed015e)))) (q (q (q (w 0x148c299819305fa 0x12cc00685850ae2 0x8e0048022805f 0x1b4a018c0150d8a) (w 0x3423884770af2 0x72432f40358022 0x1fc0b8401b8036 0x18d431885d90352)) (q (w 0x2514060833c8073 0xb1c05881a90a92 0xe41b084cd0596 0x14c425a83c90036) (w 0x25bc40989ab0ea6 0x13fc3668599006a 0x15c4167833f09e2 0x1b1c22f845d0b0a))) (q (q (w 0x34008800b061e 0xe601a86cc8037 0x130416380c11289 0x220407680bf0232) (w 0xd41b986cd070e 0x117423b8495092e 0x18ec00680110b32 0x16142b8837f0ea6)) (q (w 0x34008845f08ba 0x125c0098434806b 0x4e008800d08ee 0x15240c58939023d) (w 0x2c400988131356 0x73c0ef82cb058e 0x166401a84b50992 0xcfc22e86a10036)))))))) (q (q (q (q (q (q (w 0x16142b88015059e 0x440058031061e 0xe4096401b801a 0x19ea01ac011001a) (w 0x5f432f40398536 0x126086811500f2 0x32c02482bf0fc9 0x13fc01c803f016e)) (q (w 0x4cc35086c7006a 0x166c3ab85210a4e 0x2419f830f0036 0xc42c28571002a) (w 0x55a00dc00d0016 0x7e440989ab0a66 0x73c16380b10026 0x16643e8820101da))) (q (q (w 0xc3c2c2845d08be 0x44259857109e6 0x25fc0ce4013801a 0x122001c4b30006) (w 0x2dc06582cd038a 0x11dc001803f057a 0xf74305863b02a2 0x2409981c306fe)) (q (w 0x166c29385210eae 0x1b1c2c2833f0026 0x2c2b884f3061e 0x9aa001c00d0022) (w 0x8c0018475055a 0x6c1878013046a 0x54167833f0062 0x161400580110ae2)))) (q (q (q (w 0x11c46e4003801a 0x15e437c40018002 0xdcc1f5801b8dfe 0x442388477092a) (w 0x18ec3a98023801a 0x342b8858506fe 0xc6008845f08ba 0x14c3f7899f0b89)) (q (w 0x125c011801b0c72 0x34008847108ee 0x14c39683388047 0xc6c30b80270c42) (w 0x2692013c5010012 0x22f400e80170182 0x1f6a01ac5010022 0xe42024c0c1017a))) (q (q (w 0x171421a821d04c2 0xd402980490e0e 0x9c19982fb028e 0x76401188131356) (w 0x148c25a88bd0992 0x161422e845f0062 0x342b880110a02 0x18ec4d181268063)) (q (w 0x6c1bf8053038e 0x24238847708ea 0xd600680110a02 0x7e44d582ad0ca1) (w 0x1d5c11a8527006a 0x442c280310b36 0x1d6a018c00d0ae2 0x8343d081f10f9a))))) (q (q (q (q (w 0x242437c836109be 0x11c425985710a02 0x3400884770dfe 0x1fbc0ba811c806b) (w 0x1824000803500a6 0xf841d385f30c5a 0x4423d847707be 0x9dc0134001801a)) (q (w 0x14cc01781931392 0x342b885850a46 0x4422f845d0966 0x4424b8000804f) (w 0x1cb4133402f859e 0x140400480471192 0x166426340358022 0x29a023c4b30a02))) (q (q (w 0x14c39683e30e26 0xd403880470c0a 0x176c01788131356 0x117422f802707c2) (w 0xcfc16780310b0a 0x2c008800d0ae2 0x62c00040278012 0x4400684751126)) (q (w 0x27c0734001859e 0x4b424e849b06fa 0x1484293806d0002 0x9c2cd87570066) (w 0xb3c19f80310266 0x2c00882110b0a 0x6004800d0ae2 0x11742cc80cd117d)))) (q (q (q (w 0x9e280801103ae 0xf8c46482710d39 0x12e401f852704d6 0x9c2cd8757046a) (w 0x40eb8957061e 0xb3c19f80030a02 0x2c0088571002a 0x2242000c00d0b0a)) (q (w 0xf8c2fa89a5133a 0x149c11a87570386 0x15c400885850b36 0x11c400d4003801a) (w 0x14c40d2896f0017 0x15c400880090462 0x14843628015801a 0xc540038708804f))) (q (q (w 0x30c2e88708800f 0xdfc31d8373013a 0x27240d281f90206 0x15c400482310a62) (w 0x13fc00685850022 0x149c00380270d8a 0x9e29080010a46 0x14c437a87a70de1)) (q (w 0x15c400486c50462 0x40068011049e 0x1041bc803a805f 0x36c12183db0462) (w 0x16401783150db2 0x2429080270332 0x40068011049e 0x1c0028708804f)))))) (w 0x58002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193),(1,27808614652408996592689177),(2,6715101287669421113369),(3,864791187570360345),(4,45),(5,459419394566062132),(6,126),(7,13423403111),(8,96),(9,3800448149137509490713),(10,9445795908166928105524),(11,2190757755926186935596306390974468),(12,529889419575297186524377391156),(13,999855198141218868),(14,267426483877708366160853090308),(15,477438191591677977),(16,11953832472922518978585),(17,252568483433762030955190755332),(18,572010482681241625),(19,100062873829416),(20,7416419872882415575084),(21,982951594827686087702188539908),(22,497709930984333896144040493100),(27,7084238822330750910504),(28,468414496977920005),(29,11678261401),(30,864791743970459671),(32,544751652624720777833869738028),(33,66497819890759282478030892),(37,69825498636343),(38,968384432145899622),(40,31435871668058053327265809),(44,1253525),(45,1416263395515990553143316945655291979585699844),(47,824251650809536564),(48,4353931536691911606319),(49,8117540272766790565932),(53,574468862844135293222097043508),(60,9463439404),(67,294039691064753466240760421615930132103244),(68,118760410390621),(69,1062942430523858988),(72,128656552231099),(73,55617339782617703767531593),(74,2576140873788355229380673441906692),(78,3837359656632313913361),(82,11879653420),(84,4353900032388126728239),(85,77380034168475377247715372),(86,118757524217925),(93,58035339193981577246277676),(109,12886278208),(111,10872856641),(118,267426484136025823141605580804),(125,15906480172),(129,572022031244861531),(131,572022027553480751),(134,1062946280089681964),(138,1062946280492531756),(144,14362869846),(145,680096876355330065),(146,128106594902118),(148,4685941425712683933737),(150,2576168112700570601904410454491208),(152,11601907079246143818437164046351135148629163229200),(179,15637749862),(180,761192454027657268),(182,13422633012),(183,7382818886),(189,21103644626026188149723283420910788624),(195,572010485164548127),(199,436899745752399889),(204,12886147096),(210,69826371133527),(215,7933005231301811503129),(224,1744467981481975171897052941721616),(237,240182432915896190416885850128),(252,69827176546398),(256,59380608065541),(259,100616656707686),(265,32644834489251067993522201),(280,9445804952204318916652),(282,4686022498754461663263),(289,842266049990410284),(290,97318121750572),(291,9445795929614049419308),(295,141300130111585),(296,77380034150460429452451857),(302,105563989123136),(303,122060220711065),(305,30829600855720030204313616),(311,102815142977580),(322,34088551882790),(330,1807988108998335512592),(331,4827711194088407922264015131631668),(332,45944715740591253635981364),(360,453137137139603599034868752457),(388,234205873730371588),(439,179226167279687),(443,14362935495),(444,16040452198),(447,217710416576588),(449,29319919527906968059756568),(454,12885426217),(476,11745435750),(489,34088551882774),(493,995401083315339317),(497,3911115109377417396240),(521,129208186880102),(538,3320801288467687555076),(626,572022030372397118),(635,60480052191273),(647,100616656568422),(701,463922444504809545),(742,17946687566262115707295769130835492904),(744,38387305887873854989656080),(746,8560081976655523119113),(770,3911115109379162546180),(795,3187015),(800,4095654622005155168302),(803,8523595838),(807,2576128492271936313337056757792784),(816,7248552027),(832,864780198695960640),(837,118210990096486),(838,1071965574308085862),(876,12886425653),(937,314473646569893875051563532364),(941,83015275585544),(962,572010485164728352),(971,105564390989864),(985,572024229395619902),(1000,7248601124),(1039,999917878961954969),(1075,8523710556),(1097,38387305919409498479771664),(1098,56629546901545),(1100,38387305919409498815537198),(1111,292768063391211537),(1115,468400752277372933),(1118,59380607557667),(1140,59380809400388),(1141,4095654622005155168305),(1150,572024229194113079),(1156,38387305919409498479984711),(1160,436884902143983641),(1168,108309143945314),(1174,436889297707253777),(1198,3578997148809330630676),(1204,572024229798092847),(1207,69826908110942),(1210,436899746289295377),(1215,468428242215673861),(1217,968374536876777616),(1224,4685936917165052977193),(1227,10201079832),(1232,684600474036846640),(1245,90716957900898),(1247,105565330522165),(1252,69826908110910),(1258,436900847075991615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2287575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1ac0d782510529 0x2400680a502ce 0x41c298810f0022 0xc9401289a11392) (w 0x140c686c50de2 0x93c2b8810f000e 0x9c000800d0022 0x173413a8346800b)) (q (w 0x23f41ad84971392 0x219c22e845f0112 0x1bfc21e804d02da 0x1bd437883250096) (w 0x161400885710d8a 0xea017c00d0002 0xf6c21e80630772 0x1c2436c804b0e5e))) (q (q (w 0x1640088009062a 0x40028199005e 0xbc3cb8027001a 0x401380050332) (w 0xb1445b802a800b 0xdfc03081ef04f2 0x272427288eb0c82 0x15c40088501064a)) (q (w 0x1bc42938523001a 0x4002838d062a 0x11c40ed801a804f 0xc9402588fd115e) (w 0xae00680110de2 0xa3c149835b0261 0x10f400d83470112 0x1bfc238847b092e)))) (q (q (q (w 0xc9402589c90c8e 0x198401581990de2 0x9c43388bd062a 0x15c40028501071a) (w 0x3400085850022 0x6e00086f4800b 0x944d0818f0529 0x25a43788325003e)) (q (w 0x2408780070036 0x1400685850022 0x63a012c0010a46 0x191c4b488930b32) (w 0x4400d86f1064a 0x149c29180050b0a 0x24244b74027801a 0x1ca4055853102de))) (q (q (w 0x342b880110012 0xae29385230a42 0x13940fa80c10869 0x12c2b8828507a6) (w 0x97a017c00d0022 0xbc054838308e2 0xdf44bf800f046a 0xaec397856f0056)) (q (w 0xc544df80db0096 0x940cc80270b32 0x1614008824f0ae2 0x1427984b3001a) (w 0x14448440258002 0xc9444a89911126 0x9e00681290022 0x941c683150de2))))) (q (q (q (q (w 0x13cc00085230a4e 0x14cc4e44025800a 0x219c3788325003e 0x9400d800d0ae2) (w 0x2484044401f800a 0x1b1400c843d10ce 0x161400d801f0332 0x13cc259800d0002)) (q (w 0x2b200cc025000a 0x12c39784c7087a 0xc5443381990e12 0x440068019000e) (w 0x1427984b30002 0x14cc0134007804a 0xc5422f86f109ee 0x94003838d10ce))) (q (q (w 0x34000800509e6 0x38449640058022 0x40c2e88299000f 0x8c400a85311392) (w 0x148412780090d8a 0x15c400085270a46 0x4400d800d132e 0x660b486c4802b)) (q (w 0x6c00282cf002a 0xc9c1478910802b 0x1e1424e84750006 0x34008818d0b32) (w 0x11c421e881e8007 0x443d986470dfe 0x3200fc00d0b0a 0x21a012c0110f0a)))) (q (q (q (w 0x9437f843d0202 0x6642cc801f0686 0x442b880150006 0x342c28005059e) (w 0x6c00085270a46 0x1b1412386f88007 0x127425083ed1132 0x265c0c689690b32)) (q (w 0x1614008824f0012 0x6c2918521001a 0xb3c00c80010006 0x5ba00ac01b000a) (w 0x4b4484818f0b46 0x340c385710c9e 0x275432340198022 0x161400c897502f6))) (q (q (w 0x166409485270a46 0x54008800d09e6 0x1a02001c01b0006 0x143c4c181050116) (w 0x69439786d90486 0x4406d800d0012 0x8c429883790002 0x4406d800d049e)) (q (w 0x2ea00ac0090002 0x714086811500f2 0x2dc15f80cb059a 0x1484008800d00b6) (w 0xda00cc0090002 0x25fc00c819905a2 0xc3c36c802b0b32 0x342c2824f059e)))))) (q (q (q (q (q (w 0x2941c685270a46 0x12cc004801101b6 0xc000801509e6 0xc18a80050a42) (w 0x1ecc29882968007 0x5b40d78121034a 0x440c680010b0a 0x66006801b132e)) (q (w 0x443d9800b0c8d 0x1752005c00d0b0a 0x3840bb811d048a 0x714092800b0532) (w 0x63400482130df2 0x9600689970022 0x1a3414a836b0139 0x11ec29880110012))) (q (q (w 0x268432389c904ea 0x4400689970ae2 0x12d44dd8232804f 0x9141f1804502ce) (w 0x3840bb892d023a 0x9c19483270532 0x90c06f8043004a 0x1b1410386f30032)) (q (w 0x117422d830d0012 0x265c0c6886708be 0x3400880050036 0x48c00b40198006) (w 0xca419382990046 0x1174109800b03b2 0x22f40c6886708be 0x344cb80110a02)))) (q (q (q (w 0xa3c23d81c08017 0x1ecc4d088af0c8e 0x14c08e80e10532 0x440c685850016) (w 0xb3c00c800d132e 0x2e002801b0006 0x5e02c826f00c5 0xfcc1c282630439)) (q (w 0x11dc3a9849f11d2 0x111c21e86f90dfe 0xc9c1a18341002e 0x117422f801f0652) (w 0x219c18686f308b6 0x15c445e8585059e 0x17c36280030a02 0x2c00480050036))) (q (q (w 0xdba005c011001a 0x18b40b781a50c6e 0x4430280210a66 0x1c14a4019801a) (w 0x484238847b086e 0x243d989a10c8e 0x344cb85850022 0x10dc1c0875a800f)) (q (w 0x11dc2d1812102de 0x3c006801108e2 0xfcc2e8401f86fa 0x7c0fc849f0a66) (w 0x3c2c28969000e 0x12cc263801906fa 0x117422f84f30402 0x440c6800310ce))))) (q (q (q (q (w 0x4006801b132e 0x2e418440078016 0x14c4ae81cb023a 0x8042638019000e) (w 0x1f44433845d08be 0x440068997031a 0x13cc259801b0006 0x2542bd40078016)) (q (w 0x1be437f8477034a 0x1bcc00b8447087a 0x7640e5830d08b6 0x17c36287d110ce) (w 0x6c00584f3000e 0x14008800d0012 0x3ec04840078006 0x81c2788413002a))) (q (q (w 0x436c800901b6 0x394345872e8017 0xb2c00e811901c2 0x84c39481cf03be) (w 0x44433845f08ba 0xf408c400f801a 0x2c007803901da 0x90c12e80410302)) (q (w 0x219c36c845b08ba 0xc00680090332 0x400880db000e 0x14c4346400b800a) (w 0x105c23b837703f2 0x81c0058037005a 0x161400282cf0012 0x4406d838d001a)))) (q (q (w 0x4c433400b8002 0x1ca2007c00d0332 0xdc17880930052 0x2c3e881c5001e) (w 0x44004838d01b6 0x340008005059e 0x1c18a80070006 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h44 h50 h56 h58 h60 h62 h64 h90 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u106 := (R (R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2287575 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z947,Z2055,Z3491⟩,⟨(R u7 Z306 7),(R Z1151 u151 151),Z2408,Z3914⟩,⟨Z529,(R (R (R Z1494 u89 89) u94 94) u95 95),(R u60 (R u50 Z2662 50) 60),(R Z4027 u90 90)⟩,⟨Z758,Z1822,(R u57 Z3014 57),Z758⟩⟩,⟨⟨(R u1 Z39 1),Z999,(R (R Z2191 u44 44) u171 171),Z3606⟩,⟨(R u7 Z342 7),Z1213,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3950⟩,⟨Z577,Z1558,Z2753,Z4058⟩,⟨Z795,(R u37 Z1873 37),Z3226,Z795⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1047 u5 5),Z2258,Z3663⟩,⟨(R u1 Z402 1),(R u57 Z1248 57),(R u50 Z2551 50),(R Z3979 u14 14)⟩,⟨Z635,(R u30 Z1608 30),(R u120 Z2836 120),Z4094⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),Z3317,(R u65 Z849 65)⟩⟩,⟨⟨Z182,Z1108,(R (R Z2351 u14 14) u42 42),Z3820⟩,⟨Z493,(R (R Z1388 u89 89) u95 95),(R Z2619 u179 179),Z4002⟩,⟨Z705,(R (R Z1734 u33 33) u42 42),(R u57 Z2922 57),Z4148⟩,⟨Z885,(R u37 (R u7 Z1973 7) 37),Z3385,Z885⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z958,(R u57 Z2076 57),Z3505⟩,⟨(R u71 Z319 71),(R Z1177 u95 95),Z2418,Z3924⟩,⟨Z540,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u120 Z2680 120),Z4035⟩,⟨Z775,(R (R Z1842 u44 44) u164 164),(R u62 (R u57 Z3111 57) 62),Z775⟩⟩,⟨⟨(R u65 Z62 65),Z1005,Z2203,Z3612⟩,⟨(R u71 Z362 71),Z1220,Z2482,(R Z3961 u14 14)⟩,⟨Z593,Z1563,(R u62 (R u50 Z2771 50) 62),Z4067⟩,⟨Z799,(R u101 Z1889 101),(R (R Z3234 u64 64) u191 191),Z799⟩⟩,⟨⟨Z156,Z1058,Z2267,Z3670⟩,⟨Z440,(R u30 Z1294 30),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3984⟩,⟨Z644,Z1651,Z2843,Z4106⟩,⟨Z866,(R Z1931 u166 166),Z3322,Z866⟩⟩,⟨⟨Z186,(R Z1124 u94 94),(R u106 Z2366 106),Z3825⟩,⟨Z500,(R (R Z1392 u95 95) u123 123),(R Z2643 u113 113),Z4009⟩,⟨(R u7 Z716 7),(R Z1761 u114 114),(R u57 Z2926 57),(R u7 Z716 7)⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3413,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z970,(R u106 Z2156 106),Z3547⟩,⟨(R u71 Z328 71),Z1194,Z2432,(R Z3939 u14 14)⟩,⟨Z547,(R u62 (R u30 Z1509 30) 62),Z2700,Z4045⟩,⟨(R Z779 u14 14),Z1852,(R u57 Z3118 57),(R Z779 u14 14)⟩⟩,⟨⟨(R u65 Z66 65),Z1017,(R (R Z2219 u105 105) u123 123),Z3635⟩,⟨(R u71 Z369 71),(R u120 Z1224 120),Z2487,(R Z3965 u14 14)⟩,⟨Z597,Z1568,Z2806,Z4072⟩,⟨Z803,(R u101 Z1895 101),(R (R (R Z3260 u95 95) u123 123) u125 125),Z803⟩⟩,⟨⟨Z160,Z1076,(R u37 Z2281 37),Z3701⟩,⟨(R (R Z465 u14 14) u42 42),Z1353,Z2594,Z3989⟩,⟨Z682,(R (R Z1656 u94 94) u95 95),(R u120 Z2903 120),Z4117⟩,⟨Z876,(R u101 Z1937 101),Z3328,Z876⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u7 Z1135 7),Z2382,Z3896⟩,⟨(R Z514 u3 3),Z1428,Z2647,(R Z4017 u90 90)⟩,⟨(R u7 Z725 7),(R (R Z1788 u3 3) u33 33),(R u60 (R u57 Z3000 57) 60),(R u7 Z725 7)⟩,⟨Z924,Z2026,Z3425,Z924⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z992 u28 28) u148 148),Z2181,Z3599⟩,⟨Z334,(R Z1208 u56 56),Z2444,Z3944⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u62 (R u30 Z1518 30) 62),(R u37 Z2716 37),Z4053⟩,⟨Z788,Z1867,(R u62 (R u30 Z3178 30) 62),Z788⟩⟩,⟨⟨(R u65 Z71 65),Z1022,(R u106 Z2250 106),Z3644⟩,⟨(R u1 Z389 1),(R u120 Z1228 120),(R u57 Z2499 57),(R Z3970 u14 14)⟩,⟨(R (R Z623 u5 5) u14 14),Z1574,(R Z2829 u56 56),Z4083⟩,⟨(R u1 Z819 1),(R u101 (R Z1904 u69 69) 101),(R u120 Z3299 120),(R u1 Z819 1)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1099 u150 150),(R (R Z2325 u105 105) u125 125),Z3752⟩,⟨Z477,(R (R Z1363 u28 28) u155 155),Z2613,Z3998⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1698 65) 101),(R u120 Z2910 120),Z4130⟩,⟨(R u50 Z880 50),Z1957,Z3359,(R u50 Z880 50)⟩⟩,⟨⟨Z290,(R u7 Z1145 7),Z2389,(R Z3904 u90 90)⟩,⟨Z522,Z1447,(R u60 Z2655 60),(R Z4022 u90 90)⟩,⟨(R u71 Z740 71),Z1814,(R u57 Z3010 57),(R u71 Z740 71)⟩,⟨(R Z938 u3 3),Z2050,Z3445,(R Z938 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z948,(R u120 Z2056 120),Z3493⟩,⟨(R u7 Z315 7),(R u71 Z1158 71),Z2409,Z3916⟩,⟨Z531,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R u50 Z2663 50),(R Z4029 u90 90)⟩,⟨Z764,Z1825,(R u57 Z3015 57),Z764⟩⟩,⟨⟨(R u1 Z43 1),Z1000,(R (R Z2193 u44 44) u171 171),Z3608⟩,⟨(R u7 Z343 7),(R u120 Z1215 120),Z2470,Z3955⟩,⟨Z580,Z1559,(R u62 (R u50 Z2758 50) 62),Z4060⟩,⟨Z796,(R u37 Z1879 37),Z3231,Z796⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1051,(R u106 Z2260 106),Z3665⟩,⟨(R Z410 u137 137),(R u57 Z1250 57),(R u50 Z2554 50),Z3980⟩,⟨Z637,(R u30 Z1609 30),(R u120 Z2837 120),Z4102⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1910 37),Z3318,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z183,Z1109,(R u106 Z2356 106),Z3821⟩,⟨Z496,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2626,Z4004⟩,⟨(R u7 Z710 7),(R u106 Z1749 106),(R u57 Z2923 57),Z4152⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),Z3386,Z891⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z961,(R u57 Z2080 57),Z3506⟩,⟨(R u71 Z320 71),Z1182,Z2420,Z3926⟩,⟨Z541,(R u30 Z1501 30),Z2683,Z4037⟩,⟨Z776,(R (R Z1843 u44 44) u164 164),(R u62 (R u57 Z3112 57) 62),Z776⟩⟩,⟨⟨(R u65 Z63 65),Z1008,Z2214,Z3613⟩,⟨(R u71 Z363 71),(R u120 Z1221 120),Z2483,(R (R Z3962 u14 14) u90 90)⟩,⟨Z594,Z1564,(R u120 Z2783 120),Z4068⟩,⟨Z800,(R u101 Z1890 101),(R (R Z3235 u64 64) u191 191),Z800⟩⟩,⟨⟨Z157,Z1064,(R Z2274 u124 124),Z3689⟩,⟨Z443,(R u30 Z1305 30),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3986⟩,⟨(R Z647 u69 69),(R (R Z1653 u94 94) u95 95),(R u120 Z2893 120),Z4109⟩,⟨(R u50 Z868 50),(R u101 Z1932 101),Z3323,(R u50 Z868 50)⟩⟩,⟨⟨Z187,Z1125,(R u106 Z2368 106),Z3854⟩,⟨Z503,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z2644 u113 113) u123 123),Z4010⟩,⟨(R u7 Z720 7),Z1765,(R u57 Z2927 57),(R u7 Z720 7)⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),Z3415,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z973,(R u122 (R u106 Z2157 106) 122),Z3550⟩,⟨(R u71 Z331 71),Z1199,Z2435,Z3940⟩,⟨Z548,(R u30 Z1511 30),(R u37 Z2703 37),Z4049⟩,⟨(R Z782 u14 14),Z1857,(R u57 Z3123 57),(R Z782 u14 14)⟩⟩,⟨⟨(R u65 Z67 65),Z1019,(R (R Z2220 u105 105) u123 123),Z3637⟩,⟨(R u71 Z370 71),Z1225,(R u57 (R u50 Z2490 50) 57),(R Z3967 u14 14)⟩,⟨Z598,Z1569,Z2817,Z4074⟩,⟨Z804,(R u101 Z1896 101),(R (R Z3262 u95 95) u123 123),Z804⟩⟩,⟨⟨Z161,(R u30 Z1081 30),(R u101 Z2304 101),Z3703⟩,⟨Z467,Z1355,Z2600,Z3991⟩,⟨Z683,(R Z1657 u95 95),(R u120 Z2907 120),Z4119⟩,⟨(R u50 Z877 50),(R u101 Z1938 101),Z3351,(R u50 Z877 50)⟩⟩,⟨⟨Z285,(R u7 Z1137 7),Z2383,(R Z3898 u14 14)⟩,⟨(R Z515 u3 3),Z1437,(R u60 (R u50 Z2649 50) 60),(R Z4018 u90 90)⟩,⟨(R Z728 u143 143),(R (R Z1791 u3 3) u33 33),(R u60 (R u57 Z3001 57) 60),(R Z728 u143 143)⟩,⟨Z926,Z2029,Z3427,Z926⟩⟩⟩,⟨⟨⟨Z35,(R (R Z994 u28 28) u148 148),Z2183,Z3601⟩,⟨(R u7 Z339 7),Z1209,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3945⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 (R Z1521 u14 14) 30),(R Z2722 u181 181),Z4054⟩,⟨Z790,Z1868,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z790⟩⟩,⟨⟨Z87,Z1023,(R u106 Z2251 106),Z3645⟩,⟨(R u1 Z395 1),(R u57 Z1239 57),(R u57 Z2503 57),(R Z3972 u14 14)⟩,⟨Z626,Z1577,(R Z2830 u56 56),Z4084⟩,⟨(R u1 Z823 1),Z1905,Z3300,(R u1 Z823 1)⟩⟩,⟨⟨Z178,Z1103,Z2329,Z3753⟩,⟨(R u106 Z479 106),(R (R Z1364 u28 28) u155 155),(R Z2615 u179 179),(R Z3999 u90 90)⟩,⟨(R Z702 u94 94),Z1712,(R u120 Z2911 120),Z4131⟩,⟨(R u50 Z882 50),Z1958,Z3372,(R u50 Z882 50)⟩⟩,⟨⟨Z293,(R u7 Z1146 7),Z2392,Z3906⟩,⟨Z523,(R u30 Z1448 30),(R u60 Z2656 60),(R Z4023 u90 90)⟩,⟨(R u71 Z742 71),Z1817,(R u57 Z3011 57),(R u71 Z742 71)⟩,⟨(R Z940 u3 3),(R u120 Z2051 120),Z3446,(R Z940 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z950,(R u120 Z2057 120),Z3500⟩,⟨(R u7 Z316 7),(R u71 Z1167 71),Z2414,Z3919⟩,⟨Z535,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u60 Z2667 60),(R Z4033 u90 90)⟩,⟨Z765,Z1831,(R u62 (R u57 Z3106 57) 62),Z765⟩⟩,⟨⟨(R u1 Z44 1),Z1001,(R (R Z2194 u44 44) u171 171),Z3609⟩,⟨(R u7 Z344 7),(R u120 Z1217 120),Z2471,Z3959⟩,⟨Z581,Z1560,(R u50 Z2760 50),Z4064⟩,⟨Z797,(R u37 Z1880 37),(R (R Z3232 u64 64) u191 191),Z797⟩⟩,⟨⟨Z141,Z1053,(R u106 Z2262 106),Z3666⟩,⟨(R u65 Z424 65),(R u57 Z1251 57),(R u50 Z2560 50),(R Z3981 u90 90)⟩,⟨Z638,(R u30 Z1620 30),(R u120 Z2839 120),Z4103⟩,⟨Z864,(R u37 Z1911 37),Z3319,Z864⟩⟩,⟨⟨Z184,Z1112,Z2359,Z3823⟩,⟨Z497,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z2641 u113 113) u123 123),Z4005⟩,⟨(R u7 Z713 7),(R u106 Z1753 106),(R u57 Z2924 57),Z4161⟩,⟨Z902,(R u101 (R u71 Z1988 71) 101),Z3388,Z902⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z964,(R u57 Z2083 57),Z3519⟩,⟨(R u71 Z322 71),Z1183,Z2427,Z3930⟩,⟨Z545,(R u62 (R u30 Z1504 30) 62),(R u120 Z2692 120),Z4039⟩,⟨Z777,(R (R Z1844 u44 44) u164 164),(R u57 Z3116 57),Z777⟩⟩,⟨⟨(R u65 Z64 65),Z1009,(R (R Z2217 u105 105) u123 123),Z3632⟩,⟨(R u71 Z365 71),Z1222,Z2484,(R Z3963 u14 14)⟩,⟨Z595,Z1565,(R u120 Z2795 120),Z4069⟩,⟨Z801,(R u101 Z1891 101),(R (R Z3236 u64 64) u191 191),Z801⟩⟩,⟨⟨Z158,Z1067,Z2276,Z3690⟩,⟨Z454,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3987⟩,⟨Z679,(R (R Z1654 u94 94) u95 95),(R u120 Z2896 120),Z4113⟩,⟨(R u50 Z871 50),(R u101 Z1933 101),Z3324,(R u50 Z871 50)⟩⟩,⟨⟨Z190,(R Z1126 u94 94),Z2370,Z3866⟩,⟨Z509,Z1425,(R Z2645 u123 123),Z4012⟩,⟨(R u7 Z722 7),Z1773,(R u57 Z2928 57),(R u7 Z722 7)⟩,⟨Z921,Z2011,Z3417,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z982,(R u106 (R Z2165 u105 105) 106),Z3551⟩,⟨(R u71 Z332 71),(R Z1205 u56 56),Z2437,Z3941⟩,⟨Z551,(R u62 (R u30 Z1513 30) 62),(R u37 Z2712 37),Z4050⟩,⟨Z785,Z1865,(R u62 (R u30 Z3167 30) 62),Z785⟩⟩,⟨⟨(R u65 Z68 65),Z1020,(R Z2221 u123 123),Z3641⟩,⟨Z386,(R u120 Z1226 120),(R u57 (R u50 Z2493 50) 57),(R Z3968 u14 14)⟩,⟨Z599,Z1571,Z2821,Z4078⟩,⟨Z809,(R u101 Z1898 101),(R (R (R Z3263 u95 95) u123 123) u125 125),Z809⟩⟩,⟨⟨(R Z162 u3 3),(R u30 Z1087 30),(R u101 Z2311 101),Z3706⟩,⟨(R u106 Z470 106),Z1358,Z2604,Z3992⟩,⟨(R Z699 u94 94),(R Z1658 u94 94),(R u120 Z2908 120),Z4122⟩,⟨Z878,(R u101 Z1939 101),Z3352,Z878⟩⟩,⟨⟨Z287,(R u7 Z1139 7),Z2385,Z3900⟩,⟨(R Z519 u3 3),(R (R Z1444 u90 90) u124 124),(R u50 Z2650 50),(R Z4019 u90 90)⟩,⟨(R u71 Z733 71),Z1799,(R u60 (R u57 Z3002 57) 60),(R u71 Z733 71)⟩,⟨Z932,(R Z2034 u56 56),Z3430,Z932⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z995 u28 28) u148 148),Z2185,Z3602⟩,⟨(R u7 Z340 7),Z1210,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3947⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1554,(R u101 Z2742 101),Z4055⟩,⟨Z791,Z1869,Z3211,Z791⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1036,(R u106 Z2253 106),Z3651⟩,⟨(R u1 Z396 1),(R u57 Z1244 57),(R u50 Z2545 50),(R Z3973 u14 14)⟩,⟨Z628,Z1579,(R u120 Z2833 120),Z4088⟩,⟨(R Z833 u145 145),(R u37 Z1906 37),(R u120 Z3310 120),(R Z833 u145 145)⟩⟩,⟨⟨Z179,Z1105,(R u62 Z2332 62),Z3754⟩,⟨(R u106 Z481 106),(R (R Z1365 u28 28) u155 155),(R Z2616 u179 179),Z4000⟩,⟨(R Z703 u94 94),(R u50 Z1724 50),(R u57 Z2919 57),Z4142⟩,⟨(R u50 Z883 50),(R u37 (R u7 Z1962 7) 37),Z3382,(R u50 Z883 50)⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1148 7),Z2394,Z3908⟩,⟨Z525,(R u30 Z1449 30),Z2657,(R Z4024 u90 90)⟩,⟨(R u71 Z746 71),Z1818,(R u57 Z3012 57),(R u71 Z746 71)⟩,⟨(R Z943 u3 3),(R u120 Z2053 120),Z3469,(R Z943 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z952,Z2059,Z3501⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1171 71),Z2415,Z3920⟩,⟨Z538,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u120 Z2679 120),Z4034⟩,⟨Z768,(R (R Z1839 u44 44) u164 164),(R u62 (R u57 Z3110 57) 62),Z768⟩⟩,⟨⟨(R u1 Z45 1),Z1004,(R (R Z2195 u44 44) u171 171),Z3610⟩,⟨(R Z360 u136 136),Z1219,Z2480,(R Z3960 u14 14)⟩,⟨Z592,Z1562,(R u62 (R u50 Z2770 50) 62),Z4066⟩,⟨Z798,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z3233 u64 64) u191 191),Z798⟩⟩,⟨⟨Z155,Z1054,(R u106 Z2264 106),Z3668⟩,⟨(R (R Z436 u89 89) u105 105),(R u30 Z1293 30),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3983⟩,⟨Z641,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2841 120),Z4104⟩,⟨Z865,(R u37 Z1913 37),Z3321,Z865⟩⟩,⟨⟨Z185,(R Z1123 u94 94),(R u106 Z2362 106),Z3824⟩,⟨Z499,(R (R Z1391 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z4007⟩,⟨(R u7 Z714 7),(R u106 Z1756 106),(R u57 Z2925 57),(R u7 Z714 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 (R u71 Z1997 71) 101),Z3390,(R (R Z914 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z966,(R (R Z2086 u33 33) u42 42),Z3545⟩,⟨(R u71 Z327 71),Z1187,Z2430,Z3938⟩,⟨Z546,(R u62 (R u30 Z1507 30) 62),(R (R Z2697 u114 114) u124 124),Z4040⟩,⟨Z778,Z1846,(R u57 Z3117 57),Z778⟩⟩,⟨⟨(R u65 Z65 65),Z1011,(R Z2218 u105 105),Z3633⟩,⟨(R u71 Z367 71),(R u120 Z1223 120),Z2485,(R Z3964 u14 14)⟩,⟨Z596,Z1566,(R (R Z2804 u114 114) u126 126),Z4071⟩,⟨Z802,(R u101 Z1892 101),(R (R (R Z3259 u95 95) u123 123) u125 125),Z802⟩⟩,⟨⟨Z159,(R Z1072 u69 69),(R u37 Z2278 37),Z3696⟩,⟨(R (R Z462 u14 14) u42 42),Z1341,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3988⟩,⟨Z680,(R (R Z1655 u94 94) u95 95),(R u120 Z2898 120),Z4116⟩,⟨(R u50 Z873 50),(R u101 Z1934 101),Z3327,(R u50 Z873 50)⟩⟩,⟨⟨Z247,(R Z1128 u94 94),(R u106 Z2373 106),Z3868⟩,⟨Z512,Z1426,(R (R Z2646 u113 113) u123 123),Z4016⟩,⟨(R u7 Z723 7),(R (R Z1787 u3 3) u33 33),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u7 Z723 7)⟩,⟨Z922,Z2022,Z3424,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z991 u28 28) u148 148),Z2170,Z3598⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1206 u56 56),Z2439,(R Z3942 u90 90)⟩,⟨Z557,(R u62 (R u30 Z1515 30) 62),(R u37 Z2714 37),Z4052⟩,⟨Z787,Z1866,(R u62 (R u30 Z3168 30) 62),Z787⟩⟩,⟨⟨(R u65 Z69 65),Z1021,(R (R Z2222 u105 105) u123 123),Z3642⟩,⟨Z387,(R u120 Z1227 120),(R u57 (R u50 Z2497 50) 57),(R Z3969 u14 14)⟩,⟨(R (R Z621 u5 5) u14 14),Z1572,Z2824,Z4080⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u120 Z3298 120),(R u1 Z814 1)⟩⟩,⟨⟨(R Z163 u3 3),(R u30 Z1093 30),(R u101 Z2317 101),Z3746⟩,⟨(R u106 Z473 106),(R (R Z1362 u28 28) u155 155),Z2606,Z3994⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),(R u120 Z2909 120),Z4123⟩,⟨(R u50 Z879 50),(R u101 Z1940 101),Z3353,(R u50 Z879 50)⟩⟩,⟨⟨Z289,(R u7 Z1143 7),Z2388,Z3902⟩,⟨Z520,(R (R Z1446 u90 90) u124 124),(R u50 Z2651 50),(R Z4021 u90 90)⟩,⟨(R u71 Z736 71),Z1813,(R u60 (R u57 Z3003 57) 60),(R u71 Z736 71)⟩,⟨Z935,(R u120 Z2049 120),Z3443,Z935⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z996 u28 28) u148 148),Z2188,Z3604⟩,⟨(R u7 Z341 7),(R u120 Z1212 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3949⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1557,(R (R Z2748 u113 113) u125 125),Z4057⟩,⟨Z794,Z1870,Z3225,Z794⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1046 u5 5),Z2254,Z3661⟩,⟨(R u1 Z401 1),(R u57 Z1245 57),(R u50 Z2548 50),(R Z3975 u14 14)⟩,⟨Z631,Z1606,(R u120 Z2834 120),Z4090⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),(R (R Z3313 u124 124) u126 126),(R u65 Z840 65)⟩⟩,⟨⟨Z181,Z1106,(R u62 Z2343 62),Z3756⟩,⟨(R u106 Z484 106),(R (R Z1366 u28 28) u155 155),(R Z2618 u179 179),Z4001⟩,⟨(R Z704 u94 94),(R u50 Z1728 50),(R u57 Z2920 57),Z4146⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1971 7) 37),Z3384,(R u50 Z884 50)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1149 7),Z2401,Z3910⟩,⟨Z526,(R Z1473 u157 157),(R u60 (R u50 Z2661 50) 60),(R Z4026 u90 90)⟩,⟨(R u71 Z749 71),Z1819,(R u57 Z3013 57),(R u71 Z749 71)⟩,⟨Z945,(R u120 Z2054 120),Z3475,Z945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
