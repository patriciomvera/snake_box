import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644833376) (lf 57349) (lf 57349)) (lf 11437260579666835947558) (lf 69825498701915) (lf 3244363)) (node (lf 82814444134824463330082835) (lf 565315) (lf 136905372803303) (lf 3408255)) (node (lf 18143888236565) (lf 15906513101) (lf 1085498367650955440) (lf 10469802012)) (node (lf 8265006124671624773776) (lf 999917878962176198) (lf 3211535) (lf 13423370312))) (node (node (node (lf 1122439) (lf 17047683198) (lf 1122439) (lf 1122439)) (lf 12819325083) (lf 1843297) (lf 3359067)) (node (lf 47832447000599) (lf 117111747322053) (lf 15906726115) (lf 1597575)) (node (lf 1302559) (lf 62127843418185) (lf 16712007896) (lf 15435874348)) (node (lf 1368201) (lf 136904298930389) (lf 3277083) (lf 2064579))) (node (node (lf 42334217805837) (lf 35738356211743) (lf 1013430876934635680) (lf 3506533)) (node (lf 7896026205551489900678) (lf 12101532530700077023240) (lf 138554573168844) (lf 2031751)) (node (lf 14966579351) (lf 1728595) (lf 139105000063196) (lf 131953610063926)) (node (lf 1351139265060642858) (lf 6376104027) (lf 3391789) (lf 14362992726))) (node (node (lf 1140957193) (lf 140200551833775) (lf 61029808136231) (lf 3482023)) (node (lf 118757994471574) (lf 876623) (lf 140203773452463) (lf 10201366552)) (node (lf 53330676293649) (lf 12544200348022960848916) (lf 3252619) (lf 139650460008506)) (node (lf 62126769446957) (lf 53332555767885) (lf 3375425) (lf 14227898452)))) (node (node (node (node (lf 1597587) (lf 16107044964) (lf 1597587) (lf 1597587)) (lf 11437260579116744491030) (lf 69825364451415) (lf 3375445)) (node (lf 15944596496403) (lf 1614019) (lf 16712016103) (lf 3539327)) (node (lf 51129237069837) (lf 15906611405) (lf 1007667) (lf 16912711708)) (node (lf 10699552943005631823907) (lf 999917328870719638) (lf 3326223) (lf 14362001475))) (node (node (lf 1122313) (lf 1532061) (lf 1585320401457250336) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 56630687899719) (lf 15772442795) (lf 14227767303)) (node (lf 2080595991) (lf 62127843385361) (lf 8523833403) (lf 17046683692)) (node (lf 1908913) (lf 136903762026649) (lf 3490077) (lf 116561655005256))) (node (node (lf 647185) (lf 69823216705591) (lf 6778806307) (lf 3424615)) (node (lf 31337759301653) (lf 128107132035271) (lf 69826572574823) (lf 85772107743256)) (node (lf 35736342749213) (lf 6107619411) (lf 1720444884831944766) (lf 105565599039546)) (node (lf 91277957943850287122169894) (lf 104576584825608357357961242) (lf 3359031) (lf 1695844))) (node (node (lf 11879456909) (lf 9371810785588751548574) (lf 13208364209366475784230) (lf 3391859)) (node (lf 1269787) (lf 1925325) (lf 1974385) (lf 16912678936)) (node (lf 106113677910169) (lf 118761551708356) (lf 3424517) (lf 12885549120)) (node (lf 12953460881) (lf 139103322218715) (lf 3506497) (lf 16913170516)))) (node (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 12752183446) (lf 123710025195735) (lf 3490133)) (node (lf 46731190542357) (lf 1613893) (lf 16175145161) (lf 1105964)) (node (lf 10478164982626875818004) (lf 778319) (lf 1666398938913718322) (lf 12885426220)) (node (lf 56628540203047) (lf 119311441764505) (lf 3277079) (lf 819267))) (node (node (lf 40133852274697) (lf 2072769) (lf 123710025179345) (lf 3440993)) (node (lf 118207768879251) (lf 7896134315035445444742) (lf 59930565189677) (lf 15033171975)) (node (lf 10805829787) (lf 123709085556881) (lf 16980599019) (lf 13087719478)) (node (lf 32438613270563) (lf 136903761928345) (lf 3359011) (lf 126457259802696))) (node (node (lf 1187975) (lf 106115691372719) (lf 128658297348290) (lf 3457387)) (node (lf 10330320810210796666888) (lf 119310502109321) (lf 69826438324271) (lf 10201096216)) (node (lf 35736342732825) (lf 14295916691) (lf 140204511707358) (lf 116560715481146)) (node (lf 12819226791) (lf 14967070931) (lf 3506487) (lf 16107823216))) (node (node (lf 11879587985) (lf 11806208975238511067168) (lf 1044962122311188646) (lf 3539315)) (node (lf 10404368998033204142098) (lf 1679437) (lf 111225344864161882050265136) (lf 102265050841116)) (node (lf 123705863938193) (lf 1540282755446358086) (lf 3522821) (lf 123158187999296)) (node (lf 3959873587) (lf 123709890928797) (lf 3227975) (lf 126458199326806)))) (node (node (node (node (lf 73735) (lf 16644964464) (lf 73735) (lf 73735)) (lf 171527639580696) (lf 140202699612375) (lf 3424599)) (node (lf 30238247673875) (lf 55531042086981) (lf 7449960491) (lf 12885426183)) (node (lf 10537361549) (lf 1827023) (lf 16712007896) (lf 14227767340)) (node (lf 15503646887) (lf 136903762043081) (lf 3473689) (lf 16107724912))) (node (node (lf 13490135177) (lf 1564735) (lf 1013431976714764496) (lf 3375461)) (node (lf 118209782145171) (lf 44535120453701) (lf 139104396091627) (lf 15435874311)) (node (lf 10671579287) (lf 132506252353681) (lf 17114816731) (lf 117659958689846)) (node (lf 15704998059) (lf 9150562459341049888920) (lf 3260711) (lf 139651399532616))) (node (node (lf 1433735) (lf 105015911309487) (lf 1603338648727339076) (lf 3375473)) (node (lf 10330428900450345582600) (lf 8560262142083443769480) (lf 140203907735783) (lf 13892780056)) (node (lf 53330676293661) (lf 1744981) (lf 1148555359906676926) (lf 126456320278586)) (node (lf 1450033) (lf 1810525) (lf 3440955) (lf 2064591))) (node (node (lf 1204243) (lf 11806208975238511067168) (lf 62129454243941) (lf 3219847)) (node (lf 837756402579759250) (lf 5167947789) (lf 132507192107217) (lf 13892812828)) (node (lf 123708011454617) (lf 1540282755446259734) (lf 3211529) (lf 16644571200)) (node (lf 1499191) (lf 139103053717661) (lf 3424585) (lf 139652339056726))))) (node (node (node (node (node (lf 155653) (lf 16913268832) (lf 155653) (lf 155653)) (lf 11437260579666835947542) (lf 69825498701911) (lf 3342667)) (node (lf 10403111059) (lf 581699) (lf 132506789404873) (lf 3441023)) (node (lf 18143888236557) (lf 14832738501) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 8265006124671624741008) (lf 999917878962176150) (lf 3244303) (lf 1597519))) (node (node (node (lf 1237127) (lf 17047715966) (lf 1237127) (lf 1237127)) (lf 1126004372998013082) (lf 1585320401457348688) (lf 3211615)) (node (lf 47832446984211) (lf 112163609419970) (lf 16040943843) (lf 13422878792)) (node (lf 2214846487) (lf 62128917192781) (lf 2056315) (lf 16107044908)) (node (lf 1908903) (lf 123709622493337) (lf 3326235) (lf 17047249022))) (node (node (lf 9887797121270329483268) (lf 69823350956087) (lf 1859683) (lf 3539301)) (node (lf 7896026205551422750854) (lf 12101532530700077006856) (lf 1957999) (lf 2064391)) (node (lf 14966841503) (lf 5839167571) (lf 2089087) (lf 16644489270)) (node (lf 1351139265060642828) (lf 6241869851) (lf 3440941) (lf 15033172047))) (node (node (lf 2214731785) (lf 140200551833759) (lf 13208364209916567371846) (lf 3506545)) (node (lf 118757524684936) (lf 876635) (lf 8855513644349823500462) (lf 126454038577176)) (node (lf 88521357631641) (lf 1531274456545656852) (lf 3326211) (lf 12885450816)) (node (lf 62126769446929) (lf 53332555767837) (lf 3408193) (lf 126458065109076)))) (node (node (node (node (lf 13020315782) (lf 2031716) (lf 13020315782) (lf 13020315782)) (lf 105015642742935) (lf 69825364418591) (lf 3391829)) (node (lf 46730922074131) (lf 1630403) (lf 15638257865) (lf 10200743943)) (node (lf 18143888187405) (lf 14832738445) (lf 811091) (lf 139648446742556)) (node (lf 1368103) (lf 123709622509781) (lf 3522835) (lf 14362894422))) (node (node (lf 13745036271621) (lf 2072763) (lf 1585320401323032608) (lf 3342687)) (node (lf 84023517546408279781031942) (lf 98530627489893313900199942) (lf 1941613) (lf 14228185172)) (node (lf 6375596059) (lf 62128917192721) (lf 8255266875) (lf 102266795671606)) (node (lf 1908873) (lf 136904298930377) (lf 3522845) (lf 117661166649416))) (node (node (lf 647199) (lf 69823216705583) (lf 7181492323) (lf 3457383)) (node (lf 31338296188949) (lf 128107668906183) (lf 62129856897071) (lf 10200907800)) (node (lf 53328528793629) (lf 5839151123) (lf 1720444884026638398) (lf 13087752250)) (node (lf 12819243183) (lf 14967087323) (lf 3408183) (lf 15435874383))) (node (node (lf 10805715081) (lf 9371810785588751483038) (lf 131407277777063) (lf 3424627)) (node (lf 32437673631771) (lf 1925315) (lf 62129856946257) (lf 139648178307096)) (node (lf 123705863954585) (lf 120960574963908) (lf 3449251) (lf 13893107776)) (node (lf 16174817457) (lf 139103053766869) (lf 3522881) (lf 139652204838996)))) (node (node (node (node (lf 4630618117) (lf 16644882534) (lf 4630618117) (lf 4630618117)) (lf 12282282134) (lf 140202833862875) (lf 3539285)) (node (lf 46730922074117) (lf 55530505183301) (lf 16712016073) (lf 12214255623)) (node (lf 10478164982626875817996) (lf 909391) (lf 2056403) (lf 1597484)) (node (lf 10847144907794593103878) (lf 123709622509769) (lf 3375385) (lf 1597540))) (node (node (lf 9740205138888510980100) (lf 16980123805) (lf 123710025179297) (lf 3490145)) (node (lf 100615985504407) (lf 8486430125394151096454) (lf 62129722662989) (lf 15033491552)) (node (lf 10805829783) (lf 132506252353737) (lf 16980599003) (lf 109963377180726)) (node (lf 58827831877675) (lf 9150593986187843240136) (lf 3391779) (lf 131954818023496))) (node (node (lf 1302673) (lf 106115691372703) (lf 13134568226422340206660) (lf 3506539)) (node (lf 10330428900450345598996) (lf 7969930299079227113608) (lf 69826438291503) (lf 13087473688)) (node (lf 53328528777241) (lf 14698602707) (lf 140204511707326) (lf 117660227125306)) (node (lf 16040452263) (lf 16846151899) (lf 3522871) (lf 2031695))) (node (node (lf 14027071633) (lf 1441187619047669808) (lf 1071984270166769830) (lf 3252619)) (node (lf 10404369013426501148690) (lf 5436448837) (lf 13577312605488242360368) (lf 105563585773596)) (node (lf 123708011454621) (lf 12617996332616565440534) (lf 3547567) (lf 12885721152)) (node (lf 3691405347) (lf 139103322218701) (lf 3342663) (lf 131955757547606)))) (node (node (node (node (lf 188423) (lf 16913399920) (lf 188423) (lf 188423)) (lf 34638576050203) (lf 140202699579551) (lf 3473751)) (node (lf 47830433718291) (lf 46734412128261) (lf 7181459499) (lf 12886007872)) (node (lf 14832345243) (lf 1958095) (lf 2040040) (lf 14362001452)) (node (lf 127005875364007) (lf 119311441666201) (lf 3490073) (lf 2031683))) (node (node (lf 900803498022609030) (lf 35738356244535) (lf 1013431976714764448) (lf 3391845)) (node (lf 118209782210711) (lf 44535120437257) (lf 139104396091597) (lf 15436144742)) (node (lf 12819095707) (lf 8265082710607389065360) (lf 17114816699) (lf 123157516910646)) (node (lf 26941055131661) (lf 9150593986187843141784) (lf 3309863) (lf 14227767375))) (node (node (lf 1433759) (lf 140200551866551) (lf 1603340847750594628) (lf 3408241)) (node (lf 119307817394327) (lf 8560262142083443753096) (lf 132507192058031) (lf 116558433779736)) (node (lf 35736342700049) (lf 1531274456545771588) (lf 3195139) (lf 131953878499386)) (node (lf 35737416622125) (lf 53332555817045) (lf 3506491) (lf 17047347326))) (node (node (lf 1543675923) (lf 1441187618644951072) (lf 57731273498697) (lf 3416479)) (node (lf 981886983952629915) (lf 7315628109) (lf 1085498367919587536) (lf 116558702215196)) (node (lf 7084274890716363292816) (lf 12617996332616565440534) (lf 3227913) (lf 16913006656)) (node (lf 34638441930791) (lf 8265136760400524181660) (lf 3457353) (lf 15033204832))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653010145376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11437233557518980268054) (lf 53332690001951) (lf 3178833)) (node (lf 14161207443) (lf 680003) (lf 16175145191) (lf 3473791)) (node (lf 51129505521691) (lf 15906480325) (lf 1007715) (lf 131951865233436)) (node (lf 8265006124671490523280) (lf 972895731106496662) (lf 3260687) (lf 14227767363))) (node (node (lf 1368199) (lf 1581243) (lf 12986944728738600452128) (lf 3244383)) (node (lf 47832447049751) (lf 116561924366530) (lf 16846282987) (lf 1105999)) (node (lf 4228128799) (lf 62128917192777) (lf 8523833451) (lf 2031660)) (node (lf 15637815463) (lf 136903762026697) (lf 3391773) (lf 13422420040))) (node (node (lf 13691486349) (lf 69823350956079) (lf 6913040483) (lf 3359079)) (node (lf 1253401) (lf 119310502125765) (lf 62129856929895) (lf 2064519)) (node (lf 1318945) (lf 6107603027) (lf 1720444884832075870) (lf 16912924726)) (node (lf 1433647) (lf 6376087579) (lf 3522861) (lf 15034081376))) (node (node (lf 3288473609) (lf 7084410014100092207262) (lf 13208364209916567371814) (lf 3539313)) (node (lf 972865490711134344) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 131951596797976)) (node (lf 106113677910173) (lf 990910679573217476) (lf 3350935) (lf 13087801408)) (node (lf 12953460911) (lf 53332555702301) (lf 3440961) (lf 131955623329876)))) (node (node (node (node (lf 872488965) (lf 2064484) (lf 872488965) (lf 872488965)) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3424597)) (node (lf 46731190509587) (lf 1728707) (lf 136905372803273) (lf 10201653272)) (node (lf 51129505521685) (lf 663631) (lf 811059) (lf 12214255660)) (node (lf 56628003266595) (lf 119311441764553) (lf 3211543) (lf 15033172035))) (node (node (lf 40133315338245) (lf 16980074653) (lf 123710025212121) (lf 3375457)) (node (lf 87421443301523) (lf 98531217821735768159698950) (lf 62129722712165) (lf 14362001415)) (node (lf 6375596055) (lf 101553901283135817486237712) (lf 8255135803) (lf 105565330604086)) (node (lf 127555161342088) (lf 123709622395033) (lf 3440927) (lf 123158724870216))) (node (node (lf 647215) (lf 69823216705567) (lf 6913024035) (lf 3506535)) (node (lf 31337759285257) (lf 119311039013061) (lf 69826572574767) (lf 102264782405656)) (node (lf 35736342749209) (lf 14430150867) (lf 14093884496544365527102) (lf 109963645616186)) (node (lf 16040468655) (lf 14832853203) (lf 3424567) (lf 15436734566))) (node (node (lf 11879456905) (lf 1581121) (lf 1071984270166999238) (lf 3473779)) (node (lf 32437539397651) (lf 1925339) (lf 13577312605488510992464) (lf 10469343260)) (node (lf 88521223381137) (lf 1761367) (lf 3482023) (lf 116561118134336)) (node (lf 16174686353) (lf 121510733455517) (lf 3547567) (lf 123159664394326)))) (node (node (node (node (lf 9592613174099549683717) (lf 16913317990) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 104465886920854) (lf 140202833862871) (lf 3359063)) (node (lf 46731190509573) (lf 55531042054213) (lf 1925227) (lf 12214919222)) (node (lf 10478164982626875768844) (lf 1712335) (lf 1859795) (lf 13422362668)) (node (lf 12282355879) (lf 136904298930391) (lf 3408153) (lf 15435874371))) (node (node (lf 10268844169) (lf 2072733) (lf 123710025113761) (lf 3514795)) (node (lf 118209782161559) (lf 8486466157489704943750) (lf 62129722662957) (lf 819207)) (node (lf 12819112095) (lf 123709085524113) (lf 16980598971) (lf 13893025846)) (node (lf 10994736874783114616866) (lf 8265118743802991411352) (lf 3211559) (lf 16644636744))) (node (node (lf 1433745) (lf 140200686117047) (lf 1603340847951945826) (lf 3285391)) (node (lf 10330428896601853558792) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 109961363914776)) (node (lf 35736342732817) (lf 14430134419) (lf 140204511576254) (lf 123157785346106)) (node (lf 16040583343) (lf 14967070875) (lf 3211577) (lf 2031823))) (node (node (lf 14027202705) (lf 1441187619047669792) (lf 1071983720075411622) (lf 3449251)) (node (lf 87421711769747) (lf 6241787981) (lf 13577312604388730732592) (lf 13087506460)) (node (lf 106113677861009) (lf 1540282755446358038) (lf 3383707) (lf 126456722931776)) (node (lf 3959840803) (lf 139103053717709) (lf 3375433) (lf 16644751446)))) (node (node (node (node (lf 319495) (lf 139654083887216) (lf 319495) (lf 319495)) (lf 11585104751532957909034) (lf 8265145767599913156766) (lf 3490135)) (node (lf 30238650343447) (lf 55531042021381) (lf 109412288176133265261609002) (lf 1597447)) (node (lf 14832378013) (lf 1712209) (lf 2040024) (lf 15033172012)) (node (lf 1035927981531652230) (lf 136903762043033) (lf 3522841) (lf 2031811))) (node (node (lf 24740957921293) (lf 69823350956091) (lf 1013431976714698912) (lf 3424613)) (node (lf 6715326495144419672198) (lf 12101532530700077023300) (lf 138554573168874) (lf 16107233392)) (node (lf 14966579355) (lf 8855378520966094717072) (lf 16846250171) (lf 12214632502)) (node (lf 59926672416781) (lf 9150593986187708924056) (lf 3326247) (lf 14228774996))) (node (node (lf 927837191354318982) (lf 140200551866543) (lf 1603340847951945796) (lf 3441009)) (node (lf 119307280507017) (lf 647245) (lf 140203907735727) (lf 117657945423896)) (node (lf 53328528744465) (lf 1531274456545771540) (lf 3219847) (lf 16644522042)) (node (lf 62126769446959) (lf 53332555816989) (lf 3522875) (lf 117661971955796))) (node (node (lf 1812111379) (lf 106115624206496) (lf 62129454243913) (lf 3359103)) (node (lf 981886983952621714) (lf 14027432133) (lf 1085498367919587504) (lf 117658213859356)) (node (lf 8264866511433774596240) (lf 122610110881943) (lf 3195149) (lf 139650862661696)) (node (lf 34638441930775) (lf 1826911) (lf 3490121) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 15435874404) (lf 1204359) (lf 1204359)) (lf 11437260579666835849238) (lf 69825498701855) (lf 3211601)) (node (lf 115459056910483) (lf 811075) (lf 136904835915977) (lf 3506559)) (node (lf 51129237069845) (lf 13758931085) (lf 1007699) (lf 16644276252)) (node (lf 2886000675) (lf 999917878962077846) (lf 3293455) (lf 14228676692))) (node (node (lf 1630343) (lf 16980123835) (lf 1585320401457348640) (lf 3293535)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 16040943787) (lf 1695879)) (node (lf 6375612447) (lf 53331750363153) (lf 8523833435) (lf 2064428)) (node (lf 1450121) (lf 119311307448473) (lf 3440925) (lf 13893173320))) (node (node (lf 253969) (lf 34638576148511) (lf 7181475939) (lf 3408231)) (node (lf 13745439023113) (lf 119311039013063) (lf 69826572574827) (lf 17046757502)) (node (lf 18144022470681) (lf 5704933395) (lf 1720444884832075838) (lf 139650191573046)) (node (lf 7449468967) (lf 6107586587) (lf 3457327) (lf 819279))) (node (node (lf 5435957257) (lf 9371810785588751548590) (lf 13208337187768711561254) (lf 3359091)) (node (lf 118757994471560) (lf 1794253) (lf 9372022478413690945710) (lf 16644243480)) (node (lf 123705863954589) (lf 120960776315090) (lf 3416479) (lf 109964048269376)) (node (lf 16174686383) (lf 51132995575837) (lf 3473729) (lf 16644735060)))) (node (node (node (node (lf 1409359877) (lf 17046683748) (lf 1409359877) (lf 1409359877)) (lf 12752183462) (lf 105785658223678075989245982) (lf 3473749)) (node (lf 15944596496389) (lf 1859779) (lf 16712081641) (lf 10470088732)) (node (lf 10477894764999764770828) (lf 647239) (lf 679987) (lf 12482723884)) (node (lf 56628540137507) (lf 136903762043093) (lf 3227927) (lf 15033983072))) (node (node (lf 40133852209157) (lf 1581213) (lf 123710025212113) (lf 3408225)) (node (lf 100615582834835) (lf 127008023060679) (lf 62129722712109) (lf 14362402902)) (node (lf 86441664369572614550798358) (lf 132506252353741) (lf 17114833147) (lf 12214362166)) (node (lf 32438747504683) (lf 136904298930329) (lf 3490079) (lf 13422592072))) (node (node (lf 9961593105864873607174) (lf 140200686117051) (lf 15772475619) (lf 3441003)) (node (lf 31338296188937) (lf 128107668906181) (lf 69826438324327) (lf 105563317338136)) (node (lf 53330676293663) (lf 14698586323) (lf 140203773386943) (lf 13893058618)) (node (lf 16040452267) (lf 16846135515) (lf 3473719) (lf 16107044943))) (node (node (lf 14026940553) (lf 35737953509409) (lf 1071984270166999206) (lf 3506547)) (node (lf 50031738724379) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 100066027552796)) (node (lf 106113677893777) (lf 52232641372183) (lf 3514795) (lf 117660629778496)) (node (lf 1080969475564880016) (lf 139103322218709) (lf 3227973) (lf 14362116182)))) (node (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 35737953558553) (lf 140202833862815) (lf 3408215)) (node (lf 1237015) (lf 55530236715013) (lf 7449960547) (lf 12483354682)) (node (lf 10805813403) (lf 1695943) (lf 16779067602) (lf 647212)) (node (lf 15503581351) (lf 123709622509721) (lf 3424537) (lf 15436636262))) (node (node (lf 13490069641) (lf 138551351525532) (lf 123709890961617) (lf 3539297)) (node (lf 100615985488019) (lf 1646665) (lf 59930162339885) (lf 1106020)) (node (lf 14966595743) (lf 132505178546321) (lf 17114816747) (lf 116560447045686)) (node (lf 15704899755) (lf 9150593986187843240088) (lf 3227943) (lf 16913072200))) (node (node (lf 1302663) (lf 140200686117023) (lf 13134568226422340206660) (lf 3342703)) (node (lf 10330428900450345598984) (lf 8560262138234951729288) (lf 140203907735787) (lf 10201194520)) (node (lf 53328528777233) (lf 8043744303020015894674) (lf 140203706269886) (lf 12483067962)) (node (lf 8781505959783715651750) (lf 9224371956933029675162) (lf 3359035) (lf 2064463))) (node (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 1908841) (lf 3187075)) (node (lf 120407194820755) (lf 6241755205) (lf 132507192107241) (lf 109961632350236)) (node (lf 123705863905425) (lf 1540278906820018198) (lf 3178761) (lf 131954281152576)) (node (lf 3959840787) (lf 121510330736797) (lf 3408201) (lf 16913186902)))) (node (node (node (node (lf 581639) (lf 2064632) (lf 581639) (lf 581639)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 3539287)) (node (lf 47830836387863) (lf 97926681115943859833552900) (lf 16040960235) (lf 1105987)) (node (lf 990879889489084556) (lf 53331750395977) (lf 16712007896) (lf 819244)) (node (lf 1450151) (lf 123709622493385) (lf 3195163) (lf 2064451))) (node (node (lf 24740957888517) (lf 35738356211759) (lf 1013431976446263456) (lf 3457381)) (node (lf 7895918115861830975622) (lf 12101532526851584983048) (lf 131957302051020) (lf 2031623)) (node (lf 12819095703) (lf 8855446076609906966672) (lf 16980484317) (lf 126456051843126)) (node (lf 1351106279510458380) (lf 1794139) (lf 3195179) (lf 14362001487))) (node (node (lf 1187857) (lf 140200551866527) (lf 1892455) (lf 3457393)) (node (lf 87971199107208) (lf 745551) (lf 140203773485287) (lf 123155503644696)) (node (lf 53330676293657) (lf 1531270608053633044) (lf 3227907) (lf 16912957498)) (node (lf 35737416605713) (lf 51133398294557) (lf 3350935) (lf 123159530176596))) (node (node (lf 1812127763) (lf 1597507) (lf 62129454227529) (lf 3383707)) (node (lf 1286173) (lf 14832771277) (lf 1085498367919390896) (lf 123155772080156)) (node (lf 8265006124671624773784) (lf 122609976631495) (lf 3162383) (lf 13422362691)) (node (lf 31339772698647) (lf 53332690034775) (lf 3195211) (lf 131956428636256))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fe297863f0f72244441049178bd609da48ac19911ed244e0cc820e9223124c28d463f8a5e18fc407490f90f210aa31fc52f104218fc28d4903864a10aa44fc0b9042518fe297863f1041180630082e490bb054413a460b90ba182a31fc51d052a14bc44f863f0ada183c48182350e16024437583af073a20143fc83e306860d6a481c363120620141f1890d846a1c2a485c44508a5227e2978477052a11642228489102d199e222834306be227c304867f0ccd242614a847f08b9241e0af80d281fb020c07e490587c623fa481c3ab072a1ee43fc8901852a22f247fc29506c523f61ce851c91f70ebc28e48f9816a084207ec13901f9166e31a859a91ef084c1078097047223d60698271108f211c2cb485982d62162479c0b5042523be1f588ee91e3132420184f306e2196430ac67f0c2923be1a7836a8823104421c48ed89ae12e427d46f581660172347c6f50d1e002a475c1e700b9237612a855291b714bc46e48b98922140a452c33700b9226626484030a95225e1018201014606440c785608e630ad424582b0830b04ec07c417f82fe014c0c2406380ca018c13c413d827a0f5420f46d386860dd2306c2bf00ce0af22ffc18b0332204c2e1c44508c916a6294821c8b4b19d4306459f8492080a2b7c1d10359159e26484ec805b12d4365402b8bfe0b92008c2350d9100060158001001e018c01686d50022019c37384930ace0e9436d456b8ade16a22b3c49306b222e42cf86c88a67159c305835e84bf1cc4005425d84ba097c02e4361882a15520fec34d06cd06fe29a853b1045011e20185488003000404b806500c600b40078011001a00a41b08047112e22cc3bc810f8462207a023c0470a66043c2d285670bc6025c0df8277047207f410887328a67025c02388b3114a043c2d3856b0c1a038c1d6836307c6200222bc25b0421086e0ca8259041906fe46d810e800300ac2998063012e03a422b86c90d1a1b4c032800d11321b6c000860b0c1a159c2b585e30b8608a411786cd0d961b3c0df821b04ed23a634686d30015167e11a86e88a6700a4016809708ae14ca2aec2310e1114ce023836181c60d841d883c7846a207a1b0c2350f6d011e37b88b30e0d000e298853305dd000622b802b008e003c0088003000222f4054858d0aba167c07883c707860d82443c8870c89239e0ca805c91c319ec2d24457805a00ac22b86d511c2124c37348e18056115c47086e682f710e4220813702f52396131821091c70c14181854091c300ac22b868d0da600b436a80e9012e019c031800f0022226445cc6db0a3e0eac45c86de91bf14bc2a048dd89b2154a46dc8a904f5236604b802901c5088e29d8222918b0abc1c2489390aa1172420c85108cd115e032802d0022003442088930f6a115c38a48938922122c249880b118a1c92420c097005a00a44498840915f214422c48ab91b222fa449c6a1004e1a8c3608893076222fa420c02d108200a40068011001e018c04b80e9115e1e74452800b01c622ac04343a5874a148246cc2d905ae0a8419f417982f20ebc07248d780162356144828b05ad234e31f86610c1d23360ca88cc88af123c24487af0f66115c3d848d190ea10920e5c1cb119f04d402e48cd84a20832465c315062e0b622d5c5730b5523260f2805c918f196c31dc67b0c75231640c84571025230e11887e8918308c440148ab875a0d041af88ab100122fe16c82d705fa0a9245cc8b907c622b245ec34306bd22ee20a838291730f8c1b148b78cf2167a45ac5e30b8319ec2e048b3892622ba458c231103522be1d88520915b10ac43ac8750c15215642a863a91570f8c306856b0b4e04522dfc6790b7d22a642a85a4914f18ec2b3865b09e9229644987e691470e94450c4930a411e1e3c3800a913f0d0c288489d87620e9c3f3489b8d561ef402e489980161d2e1a8808688af111425a84790386115c2e1863d8cea18f234bc74b0d2e002a44bc82f0ecd225611886ce91270e9c071489187620e6c3fa45b98caa16e2447c67d04ed22362a2888b90de18b2444c38f0a39221e33f86588b93080c06985c90cfe164a442c04f05ca1604441c6790bfd22061078213027e02fa3c0c6a30f02002a43fc275109a080a43ec3ef06cd21ee21388798bd218ce31a863290ef0ea428f48758cf618ba439c34d0709218643786588cfb218433e46498cea19222e9c5730ba521c61f18159084d21be33f867c90db192433a868290d704e404180bc8b9b19d42e648698332083c2388473089e0754272486786ea219634186198cea1862431c34f0a2d218633f85e090bf0d341c0485d8cf6165242dc35106cd21660bb805c8b13199c2884577809e00cc2bf86770aed159602785650b1120e641c835c90af07b401a81ac8c2315bc30848558cf6178a429c3a90a39214631c884f8cfe1912426c5e1109719fc2e44849891e146a423c6750bc9211608a8111007e03b40758561800a013c2ad86790b01157e00285610abd210e330863e9083146c3da483f8c2620f613885eb8ae617aa41dc3eb07ea0bba41cc5e3106f19ec305483580a601541324833800a0b942af86730c0120c61f78540905f08c43db482d867207b428041718ace18ec22a416782e2059c02e482b890a06640d642eb85d6002a414c32307ca10aa413c3dd07fe109a412c1e104e5) (ReplayFast.packedGroup 6 0xa34147851692d70c34188842885ef0d7417b835e87930d1407783df12d60f224b6c96b05590a16142828106bd25ae1a283c106b909361a283db08020f22093c529025a0932092c125024e15224b4c529080e0932125c529049613342a3496786be0a742ad45b98b5e1a0a2d0c529047607c413a85e11096175c43784d5040216a410f89650a92151c04c809d038e061c1e280f1032616e42d04965847a1d9234fc15307c60c9434f44878756121a126c24d0a91218643084ee92c708f442e49618986154a33dc76b0cf5035600d801901a902ee05d8384927b06cc44249218c7617da48cc60f1086116246ac64308b11e86294823d008d1e7624f84e28f33057c0a886fe84bf1cd4004825e8f2f18542c94793918e13ba05dc0bb083e0e0234fc69f09e51e3e31986628f1702441f1835c8f0f021428b47838a52011a3b2c5290d391c4e2a2886506e11ace0e684e28d570f6c1f086028d4f14a411e82730d4b19f434e46a1864e0c7c33f469f8cc618cc215469d8992151a348c44508cd19fe2008407110906260d8844d031119ee004864e8cf312d448445998b8e166233bc32311091206240851a8ceb0024347467384720ff42aa467180121942337c1e109e919b626f846c8cd7144c1b342b58aca18aa13fc27f056a1582111c25b04450c26184830506d519a622382688cc30a241b5400b8d7a002a32fc6b30cc1194e362865e8ca31b04329425f8d2a097a327c69b0ca1192e35587868c6b1abc32746298d76192a313c6b70c69177e348862885170c5c14542ef8d4e0bba15ac6a50c4d005e00b85de84ff1a7c13f42b3862e0ad2158c31705610aae18b82b2803f0c3c00f4283861e0aaa00fc283003d0aae14182aa85df1a84177400980120bba005c799001519863c7800a8cbf1e8400546538f3a002a328c7650015193e3c5800a8c971e5c00546358f26002a314c7130015189e3c1800a8bbf1a74005427f84fe002a146c28d00150a26144800a851f0a3c00540058bbe00122dec5df0b79168e2ef85a2809f18a402745f18c52189a2dbc6730b6d163e339858e8bdb19cc2f8402b8cf200aa2adc6790ab515f633c857c8ae319dc2b840818bda020200ac5ed002917162f685c48b5f19d42d745638cea158a2fcc6750bf116b633d85ac8b0719ec2c1457f8c6a15fa30ec6350c3917f631a85fc8b0f19842c341c98cc20722310c6610cbd17ee330864a8b8f19842fd43c98cfe0f220c4c67f0311144633685108b6719bc28845b18ce214422d7c66b0a2116b63348510893b193c24e458b8ca612722c3c65109390f2631083c88393171c0e441898b6206222c1c5b3031104be2d6812e8aff16bc09740818b160202027c587009d15c62bf804e8ad3160c02740158ae200522b1c569002900162b180049157235445548bf80362462398c2871241167e46a88be8aef00642bb44e7892224f2145c28b0e6113560f8859e814f006c0534193803a064a196c30d0659103e18984d4881b0c4420742ad8622103214fc281053d00ce00c8032803f007c15642ab803e0aaa055c01b015502a600d80a88077008401d433d862a0cf219dc31506750cfe18a833e817f008c05f40c38046030a05ec0230179030601180c089c70c6c271419d804a067220fc319083d0d5e146835685470a2415144e586361392228c28f08a1107618c841c856b0a2c15a42b185160ac2253c31b09cd0ace14582b2839f073c253413d863204f2435c02310d5170e26485c292bf095413e495d868602841ba45858b0a013a441c40d05cb0b9444186228ab7156c00245dd8bda17722ebc67f0bad072e03881ca92b702e41084589882a0ccc1c9843884d319fc2c4426784d2016c1334959817608421e7c3cf079615524abc03901cd255626b855292a70bfc18484fe8cab102c20488848573108c15c83708b0b19542c249518eaa1d842018752854b0a24152448389061364280494f81620e0a4a6c34306b9239e108820f0166239a4a5c4c30a8d0946129825100b923260f488c8894b155c2aa831b094a083c0cc84e292930984131805c928f02d4072494583d201724a1c34306ed250619284f4927f13642a844a7894e06da49ec1ed127700dc0d645ef8ce617ba49cc039035924de04b83768af719cc2bd4935857a0dc4499c6150be924c624785208c07180c172484d8b2e213413a484781ae211c13d492f87562282496c34d12570e341b34929864e0b02467c2130422074446749278efa08c4411492583420832491c343052a0d7c469845285af0ec4249803905ad2486225844d1065247e10b823b03e209c44268596923b141c1ae4919813a02642b0490b8316084a3d1c2951215191636387a3001516761ca851c8b2f028410145758552119a2b9c6750b2d15b62b9859c800714bc00188050c7e1fac410853587421472001c0030a5e18fc3f585350ec2208448f891d0926122424787b9101e205c40e8325088a22243fc823105521df439484b503c213d432c865f0aea15b432285e708ce09dc0c589188b031604027491f88ee2476297851b1041246e154883b888a118a001c52f0fb614c43d1863f0fd620ec0018145123a1bac48d8805046a1c2c0ac82310ef9247629782310efa0544486491b8a260e8c22082fd06c9121e2438518923308e411d820f0e8d17260a880910b91)) (q (ReplayFast.packedGroup 6 0xbb41f584bf0a8109be44384ec825b0c94320863d0c66197427a84ed04de130c4e489da8023147428d84770742167436d86dd00220aa41a18295088a1b4434586d70d9612d43d189210c72190419083290c2a213c308894306e2118c1ad812d098a132c1ef88849493154c2a881430839291e1a8828c86070c0c1b44a45804600941094a438e8a085c3bd4a418ece085c3994a3f832a09841074a3d88f6111414a863d08b128ee251851694730d441b5499193220dda269c199042504e60418138848b09142698546946f02dc47249c782b20f8c4e34a3587c625d2352c6a504ed28ce11580a70f4208f444745b98a521e840f885b894630f8c517c2350ddd073e0e78222945b0c1415248678ede078438d43758686100c1ba84c90316219a515c76d03c21c62514c77503c21c82513c77303c21c7a1bac4c908ca0dd432480970d06084411c8898942b085c50a4a258efa085c3a34a23804200940d64a218c5a287e30a86d290eb0d0c20183e302a621d222ac44508f2115250ec529143708ac05349c7938e109a50cc8371299285e29489fa8a8b0c6c18c855082fb05f413e437588061324232864d0c921874341854506e908260f8824904111196222847908c9285638681e10e81284e11582310eba08f43bc4a1188061fd209cc139017d21f61c5887c938b104c29c85548ceb1be433a471393aa108a282c2a908062714282850b0e25283e3ea84bb097219c24c4c539131128361af850b08a5282e1ee8401084d262e223898a82df07a40f2825100ba02cc10a413381ce04cc071416582de0592452c0ad01bd05960b2805c8907120c50388a4941310542a84a0789b215440a18552940b0c742804a0389221402500c03705a927fe1c7851e933f07640d6451382be09ea01dc0550075081605082a90a260ddc287850b040a267c23345138c3e186c2e985fb040a143423340bd882a0e041c3851306aa02f409f855493fb143c1bb49fb8a92222c21349f9869a0e3c4d4887302820d9c1e5841e93ef02844fac2a912852186430854693e71a0431d84528117022c049855a93e31a74264886093df18544a1492188a6248415e49ed8c8e27ae41b835a93d317ec307499d87fa26724f3c5370a72083c20e855708d6123c27149e5826608424f1c37d0421133626684c7110924ce49982be8acf0c9423e856693c3215413b49df891211ca4cbc9970585271e4e3862e8d3f0e6445040a78d3e1d7a03dc07b014d277623e82a905810ae631982b906b520ee23c84c91075170e23c85c29237132448d49b7936e0de24edc3250851276634e850508c5011e2e885cd0c3a1a0c023487990f210a243ac78b10ea109a433c20f042608e404b88670a95275e244851e93ab21d41ad49d386860dc24e8c2bd08c6213c2fa49c3812e03924dfc34d06c926f634089518c76116248bc50b08c523c622785168eb30fac1b34677865619da3a9c50b08b51d464278462839b140c27d81cd094d1d364c185e10c2a21bc023c3750a0e011a34fc69f10921d6a34fc2310e921a7c0f0870e8d3f24443a689cf0eb211f44de8755064a08c43a484e90ea61b340af88f109e6198c319842908560ff41ec89170a86254444487510d3e26fa48bc761000615442aa8541093e270a478c2310e9226f43aa87530d9a057c488874d139e1d6419284c309921d8400185510aa60ff411c84290eaf245c31b4753939e1d643ab84450a3a24443a6847d137a1d541928853073a1d443a9829505520d0c4e6893511e2130c1fe8951000615424e7c4890a35273644384f2939715442a983fd047210a443c827893930ff42a844ef896a13ba4e3c83706b9221e4438462938b118c32686490c3a1a0c1b885458a0e1512456c09102a60f8c45649c383aa138a4e0c45311a7234c1ad49bd937a14d43a8460b8c16034a4dec51b0eae14741d783ab0d9a1d3414a89bd137f08d437849bd8b3a1d4c1a189bd01220d7a4dec4890eb2183c4218477088a116414a84930e991e3e1f1832502b21e3a3cbc3750f2e034a4ddc52f0a2d26e60a980d2936f1874326478f88561e3c27a430386ce0c0c15149b591c60a8a4cec99d0aa126ce04b83fd070526c61d38368935f09dc27a89ad8c42179a4d5c84b040126a61c7885e83a707440e98552934f165c4cc895c91d707b447549a388ee02444d1848f1036124c24487b7102a2034275859d0fed1586017856089d70a5422282a9124622f4304860f109e171c23184eb057926962f6860093470244401815307c6123c249881b0f6e203419288ad915a23fa4d0c33305b5267e2fd85ce8deb14242a3419b84a2083c108819b0de9255628783708a7b14f412d8954933b130c2314545880615124cdc3950a31266630e85d0911b223421148c581720d5446249978b8e183a0a3c0eb028e0442126c0ef0499048e091812d084d26560fa84490b59264e2678462848f07c404e82469323142c233498f89ae14dc2a8498b8c0211242af44d1882a262a142c4d10a8d035606a8285110926363e387910d6a22124c5c393087526261a98516930f13142314247848e080a4c2c7d90012194a4c1c15f04e9260633d84bb0eed25fe04b890a92fb0ccc21e497b82ae10aa4bcc15904e925de1ed84268033006c00c80d692eb08c44b9c2350de50bce17a82f306c525c611a86ec92df) (ReplayFast.packedGroup 6 0x2594116874e8fb7273c3e644b383c6077425684b30cfd15163ec87db0a5e1512528c22b0fb1221e154888692f70cac4bd4a4f84621f62526ca470605214648d88510f45292e222847908a50dc615483708983066424484c0911f223c3b24a43815e084a520c36b06ce0b3c15149e383e2278a51ac3ef0871285631d87a29083111415488410f45232e01c88ca8fa31f4442487d493df054448f48a788fe0c944534863900e218c3fd49eb87560e5412c47938f2611524f4c8dd1029279e3b887770ece1df446e877493cb0e741d8825893c70924100479389921e4a4e4c501060213f24dec4d709fd253e0ea84fe8b230d544a745858b0a164405549b9847208ec2aa89b78a761d724d7c34d060526861d7893090fb000c1f585408e9b00d406f45a1842e1682193c031064d1a861a6887c89830c5c18d8472897b12f417484c08cef100c3a645838502160a32ac3110d41133618984cc861b0c3433b43c98622195213fc52d0791005e00b827e8cff0c4433f48ab919622aa4c3c51506cd05f623c817c89d711f427548cf948a233a48dc47912350936296824c831307d40c447a388f61e8a016c0c5005919b6227866c8ce31f54338428b804e0a2a159c02705650aae01382aa8ebb029c3ae45f3875a2682141c345068e00142f986030506261a2d8c5970ba616c24cbc3d906b52586222834305520a54233894593d20d7a46cc2a90686111423d829508b218e432086150bfa0ddc46c82be9267062c34849178c7211622ccc9eb0bed0c9e193815d0582166406b48ff8266030a450c0a11371221e192847d05792206450830290c71ebc46e87ee8da31f9c1a687f48b8f1854427891706ed0b2e1c482cb07050b0e32486830ec90ac6522888084b3009c15840cf832a096410740c9888a26f2016c849002224445208a25110e273c161802d01921b4419288dd019e22242e388ad148608d443140c988fa1674067891b0552032429a85c681930a5406448dd88fa132428248d18122241245ec443031611c2443c741042e1dda431c6ef042e1bca348c47b0d211a2e22885168cbb04ec135464d86aa02e41c4461b864e10a22bac47b088a15d22d9c1ff08cd160e14982971065148e222847b052a27dc0b28458893b0a5422c443185520a5423d84450192119a065c213027e083a064c6470c9a20dc30e88bd0192250a016c773042e1cf2008c849005a206c118802d1036273c28e80110eee085c0658740878711641098639012e27ba161c775042e1cfa0f4c1f1088a063c0d884670b06191a0f2c3770c3a16ca066c4c503661272016c02d101a08c4016880d139e147427480110ee6085c39e80cb87860e541c78431086500b628e851b08ee273c0088911005a07a42918a410196033c16187750e5a0aa405081e50ee20e842e3829509d6250c066893283cb1dd415484450a5e13a421083b50cba186c2a884c308c6191c31d877503ca1c4230dc3fd083a08540a189608587273c06580cf0a5e146c23b851d09d2085c39f8a2f088a0aa40be873707421b44192868b09d228544e640cf8ede085c39c40cb8a3a146c23b84e9072a0e3c21983fd0b8e1b440658a31042e28d2065c3250196033406788d111fd032e19282950c360b0c06585f90c621092368c73b042e1dc230dc295064a265c47f45c78e6e085c3b644338a5e15542a881d50865148e29789cf0a3a13a41e18a3f072a0e3c21885510867138c17482ed093e150411a83fa8863147428d837d0346084a1e1c52f0a8a273c28e851b046a068c0d481ab041e084c1318023017e2524042851708a20ba417684a3008a154420e8433086201da0f4c02d0a36273c28e801112221edc40a877b148607a412bc1a3041d07a611c81e904ae1fda137c4b50181095e0d1821303f702e432941e988ee068c1098727012e0aa40f084b50182200c1d087e90f46250c0b2c61d0c8103060af8325135d00b628d89cf09d20044016816504ae093c118822f0e12268c3f488890182194c3a580fb05da14e4228886283cb12d422a41bf88c60de40d2c4c3139105f604884ea82cb13a4016851d002224440b281e504fa069429782330aaa10cc0be41a58a3a146c008822f02fa1c241d089a30fd1059627489cf034a146c23b854303d2148c00181bf0a6e14e436187d70f3e1edc40a8745014e138c4c2844503e2155c17883fd0e4e12d40b287f70552028410a8379098a132c30f86170c3618542ee863b0b8e17ec31687a308ce1fa40fd8535100610741928121058200c40678885084a0f0c10f41658fb214740b2851a83d3273c0d2851d0a3611dc2a285550aa60ff426182310f6e20543a28445042a1fdc0b2c38f08361fa402e89a303d21c240b2827c842b0aa405089b708c5069611886c4805b0954016812d8046009410a402d84aa28fc25283190a3606940168165025a09f20d2c51d147e095425283190866105c4a2895e805b09540be84a5063200b20bec05500b607940be402d84aa146c252802d025b07a40d2805d02820832016c255094a147428d827d13ca00b44f189e6805b095413e89e5094a273c28e88dd09c60bb44f1841c8023273c371884912221ba411886e10dca1b54008802d0daa1b9436f83250d9e14bc37084450a3611dc09687a30db6222436e82a904de1a2e26185530aa2050c20e865d85ce))) (q (q (ReplayFast.packedGroup 6 0x5641f1822b0eba14a40748a1113f503a6115875d03e214a411a870707c60564121839b0f6a202c14a865106aa02c404380e9043e17642ed85d70b4a18f42b585e106b6044c13b850b037a116a536c1e112d31d5c481469386260c442a5424d827a1cb439b8a6d045628bc05386f914e224c43a0824d03c21c32126c3e302b209dc2f0886f049a25a43494a71873a1cbc2018738914f12d40f088a70cf129be1aa80b10a3e21dc1c24a6d827a1d0a535c25908e526ce4d9854891d723ac27e4a1d84561d72397c3e302b228744fd459988fe0a542cc82bc81530d0c1a380a88d2714a4397869304ee17842f4886f0c66151c12584c7061a10aa033c0670855041e083835a94d309243a4822b0ef522f60f8852913c622f42d64a678986062c239472b8e3e0a5438a46f9848608f4395413d827a147437c4a6189920c9425a84ec94a729345298a64949b00e40108a4c8df3298401a813d0ca202bc37c80e094cb038c011828d05120da23adc75b0456206a530c13d14bf1944529c0af01c5285e247874f035927b624889ec9413279c39049d38df628244e949ed866e0b624f3c71b0e2a237439142f585ea209c44245af816a038c070806b0df10dd6200897682db16bc2ec413d93da04f4402881706ea1fe44f383a90fd60d0c1d887b9101e11ec469816d07c61c2a0b6c3b10f720aa41d487eb02da025c4a186170c76203c24ec44508f612720b6c16d0342084a4f3c13d104122be115882286eb0e74410413d93da04f41ce83b107520dd43fe87ed0f5a1f7c52f821303161fec222847b052a22bc2ba494586860a544a2891a91331ffc314c4450a23246c2fd851086eb04f41d889ed11320dd442489e686eb100c1d483b106ea1f8c3148a53130202bc381822b042205641f180a70472285a1bac3a90762294c1ba87a911ba28f642487e486eb0ec41ce8981045621240538a610f420dd43418a3d0f65294e11a8a530fd122661ce8635015e084410981a101be05b452c889894c723743f24899826a22641354a6190c6202252fc0af0cbd04f64008779130a27b409e4a5d9426207a09ec13d113a224420183c70e0e21c4316886f0f42296e3ae89558456207a09ec81305561ed409e87f50766100c15486510e9603a440f822b14261d743c185290d121a1c2ee861d12aa087a09ec13d0ca1296611587f682db05b406f4a578456203252ac18b0ae919861468660919700d4463416382c6232a469c445052a234c22c4a5384521d743d08687102a1edc30e82a913a5294618f8422949f1c1c1d486fa946b1fd41d487dc94131c0c15486f693db29140cc8213041e032c05a80af01ba2314147828b03aa0bac272461b82ae186a4eac14902aa15a24e9c40313a51bc637e87a10de126d63fb87a10ebd053e0a78426930b02bc328498188060d0c38487b7101a05641f1829513aa109a085c4b50cf2190c32085eb0b8a184413b81c302160d7a4adc4030f06219436942b986861a0434388370c3a0ae24acc9790cfb19f43d0416d82da1be209ec3550172021c09e864c8a6314c447848e5816623920b7c19902dd05a60ba816900b901a6034811e929314e420c855091d701d419d48e78162038a467c00911d1232e0b6805c919314bc2a948c782da037a462c74f105522b602e873512b11c4e52287350e25226602a818090f308e426183fd0aad21de2448493055521a64ad865088eb2714338446f905a1cd2145c475051611ba42fc48509b211ca18dc4df089e11d2162c367058a0daa18cc35906320c6a336c53709ae15621d2c3810cda10641d2836690b30bbc00482888fb7136450447d987e60fa433847d58a76145a3e8c777097226023e6c7350aaa154c20d87c989ba01723e2c7fb0f461ff23e0c3d90956237a3dec52f0aa11e9e0f085128ed7057c43c8274808f011c464416f808e05ba241c0470905066e023819a8e9f011c4754009808e0022128c04704a1072e02381ca8e6b011c4a4425d808e0972389c04711cd1be602388ce8db3011c42c4675808e21a202ec04700b9059e02381668a8b0e4c462865089830fac1d2c3f50ce10d964da836480df01bc03a81ac862f207c40183950fed02ee40987f50e861b443f387b5055e0c5c42f80bb07a6145a17ac42705ea10a218dc7e90e120fdc1f6898486330fe41f583f50ce90c5e28a82af071a217c05d83cb130d0c56409848f1021011e3ea87d9062a0c6402387c5062e1ef41d08a34862f273c3e687c1008e1f1428d83170db21f643e884930f921e9c0be82350df10c5e3ec85450fa20c5418c83af0fb6273c21c87a70f9a0f641f782a90f921ef441d8295068627b2023c7c10a8a1f44527876b0fb20c5c18d8403074a1f34260848908da1f2439a8443008e1b643ed82090f4e1ef4192829506861c4c2dc83e30e9e08b437c4047874a1f3426087350f8202840234209891221da023ca4f0ed615141d287cd09821cd412183170636277c0c587c1008e2944104874e808f100c02343a58f8215143e888dd0f4e124c44c83a50f7922663e88545149e1dac3e088dd0f4e1f6c36c88990e6a0dd43e448998806090c4ae886511311f6e24983b111951f063e088fd0fb513b63d188c709d91f6e3e086d90b3a1f143ed869f0f4e1f44192847d062e0c644d487bd0a8a293c3b587d90f920a5445680c90df2) (ReplayFast.packedGroup 6 0xf8411c812d047a086c34b80af041a06840ca833e843704b4115821b0ca50f86366822b0dd10dd625a8792843702bc106821b03420cfe36c80de865719e4370431184561c9a005c54304da07ec005880282b7056c2c0427b82be02441f1827a83f7150c136800b03f6244442487b71036203445387268037006c2c242f386aa02e41c141fb8016207a068c1fb04210066470859480170cfc005801901a205441918849139e1ffc38e87fd03c209dc2f0886f0eca286a15dc0a111e903a615685f10b75034600582350dfd0066400800b867e057c11580e9014e14a411e82bb01220f8c4fd83fd062210042018019005a0bcc06888491222273c3f982ab0c9a002a179c8491222273c39187150e42240c445869c80330f8c048823d00310aee11580a7047a14a411a815f12e221244e787050e06078435240e9845608d419f815f0e0e0f8c07482170e86284c3ae852913f6100c3fa81138ca221a405c8355113e021c0e8865c81d308d43838a1307c6024400cc15f00310346294815f07c6044c0f08a6d04ee17842f185e50bd221bc47088370ae618cc125811506c6055c01f803d050203a42bb801b01a100664bc80670bd218cc0af81130031019e2f285e90ae618cc03380d8850b078c195890f04f1044e203811313f618bc41b891c803310ac1ba85e10bc6179443788370ae6006434980d906c624741798281050909ee13d88a902210a1615d80e90509018e03180d6850b0cb43038605005615c42928284867f029437383230dbe212411a89110dca1b2436a815907c629b43654323847a286a15cc4c70c010a6e45b858081d3151c074854882af0f84191842a81d3101c26640a5814a208c09e80a50e8e1df440280e902ae214c3f5420984ee0a444494157909208d4115881d0e161ca43b081e102b20f8c11d82770bd218cc48188b30f7103a641080a581d2200c074813d014a082440041058992213c43789d8814b03a43b8813d0e76090c052810512620a6c3ff89d70ffa19bc3d6847d04561d543fd852913861c72052c0e90ee204f439d8105073a0ec44f287ed04561d5411a86ff0e3a1fec3d687df068614a40f880a50296273c3fe414b855211ec22285ad03ca191c2d940a583e214a43ef83430f5a090c358878d0f861fec14a814b02ae1ffc24087fd055211ec22286670b5a079404a85cb0bee0294306889682af07c4294824303c218a413987fd0bc2178c42588bc8297122424788990ff9041640080e985721dec07482b90d36291c09e872d12ea08ac3a48711049207c4082833f09360d9c3b783d907ea19ec24a84030a521a643b187690f061a2434389fb0bba18cc0a2814b02ae087c2d4842301ce03bc0d78039110a0c7c3b341058a521a643b1876907220e9c3b7876708061e0c34486870bba18cc10f85a90c3603ac07781af03660bd4442810514a1126e1a78758857303a415c845b90a6207a16bca4706cd0ae6074813d05ae08261d4820912620a6c15c830d949a29941a8830285af03a409e82d70e86090c19f822b0fa61e6c35f82350fea1c1c3ae840302b214a40f887a10e4a1a2434385eb0bba18cc13b85a9043e077c0ed830c867f0d341b383eb067e116c2c88a4d14c9116e09b841e867f293407342d781d20d6409e8391074e1d0c1218a3508060b5c0ac87d30f361afc3da822b0e4a1d7429481f10f4227ec344868707ca0f742f585dd0c6609dc10f85a90c36076c075893c85af03a41ac8235149d0ae61d4803909260b5c16c82a1067d03c614d869f135221cc0a0841f05ce0fac15189be81d303c407487e881e303a43bd845b1166116c074851f11fa1fdc1a184030f6e1f5c3cf82430c7a029c4da852903e2256c2dc86890572028c05285dd07c60f6c2d4821f093603c42d186aa8c7b08a44c0451f827a1d1222dc0e9103d0e0631e85a50ea60d6a126c3fd08b50406058865081d30934080876d048603a41c089310fca275c3f1823504561bec0538a2b02b2223a1c0c2430f761e14354839d0fba100c11a822b0df6029c38c81590a5207c43d08a330d121a1c0ef81db0bba18cc2d4821f061b06cc07582f4853721dc28f410181d209341c087690ec61a6437889310eee275c3ba822b12ea13243a487110a5209240f8869d0d121a0434385dd106e18cc2d4821f035e06c40d980eb01da03bc18683e3111a10ac0ab81010cfe15a41b1829b0abd1bc61c080e9049a0e741d8876f0ece100c11589750e920f8c53482b90f0519be01c849305ae0b6417e833f867e01540ce806e8703093412180e90cde0564378893113ae0e04397822b0806029c38d87f30fe20784447438184861a7c53782ab0e5e0ff41c049c383c2239e25a89f08de3090c0ac83e3073a0ec439784030e361eac53688490fe519be126824301d219bc49889d70de208d437e87050e0608ac4b881e111ba029c51986f712b6051401c89c28de303a4337893113ae1a7c28f8477046a1bdc38287030e0229844b8466f873a0ec411a822b12e21bdc37e86f10d0e1a1430e862113a6120438087050ad711fc25a83250cdd0e1e37b869f0df90e061c3838100460a32074c7e70ef203a412682350e0e08ac2b5875c8bb7239c328456b8a520f8c0ac824313f60ff420187f508b71644328414f85560e1a089c407029d03a63f38779049a090c39282350e0e)) (q (ReplayFast.packedGroup 6 0x182c480414d939e24bc3d840638016018c0f9410b82a2024447a4063852a002c00289cf0b3a1f2c35c879510221fc423f8343054a1cfc12180a10216029c29481f109aa099c4d385cb0ba2212c2e68449081620dc2cd85e10d062404125808b029a018c2c0410b8b3a273c3f88343052a09b411687031452042c39042a5939e09b428d82a514521c8425a889304e507ce4e788fb0dc5056e0e681f31092056a133c1f10b61056e005859d000a002c0ad8267057624bc39987b30486132423c83210a12165c18b85ce8653128422843218486151c34283178c4213bc38a42bb925e1eaa133c15b04ce148c3a08a2f012225120adc00b125e146c23b815b0f660dd438a415b8a3611dc1338343052a11140ad8916854b08e412b42678fe6132413341f383e6002a133c2670e3507ce424892f11f61b5437284c904ce1b2a0e6c8490399056e1548615126e101a0a6c14d02b5073640d81f3000a002c152880d014e08f42948005001610842a182bb102a12241f089d70e8a27ac18b81f1068607342cb42bb814e13244b284790d0a18842778726854b0a94210854304521c9c40a870903c20f844eb815101221d1415d8316854b24bc15242bb84860aea0f9c00b125e07cc4eb881b102a0a963db880d09921c9c133c47d0be107ce1d786e883af1a74436891a839b16c42e684430d06252c23640c98ad2212c2db8597040e07cc0c9403b843a061c0c940058016032410b81cd0e86075c00287b500761244199821b84ce066410d4267866612442a181030437139c2114103832a067c08141c591c60a92081c5010a0612e4253403b839a032400287b5042e1d0c0eb87250fa61afc3cd800b0a8609b440c81e10076204c0cc848b0cea1514107821301960a9c3fa8239012e08ac1a1875d04d608d44a18529038a1c1c405861f0c2e12d44ca810280771c940f0880b096a11e43c940058192073410b874303ae1c9436080c50a8609b415b821b1032202c11a822b0e0e1d7432880050332083c06588c5007609aa002c091052a204c2048445002a11640028641113e184448087f4802b00fc017801511a9001614a844512320a540c582670fa61afc3cd836306be0f9c1ef8347037200143238603099e17fa133c4450312245a10dc72503c2297411a8707101605444f08678843308f444740f5816e03d404341d7903e073613680c9005a002c28e851b0b3a0eac23b8849139e073440887b30fe620241548295088a10c40c583c2839b002c4e7851b08ee14741d581cd0f621c541ba87ae839b09b4064802d001607344e788490a3611dc2ce822b0346029c11a8213047a025c0eb88070fe21c845148703052a0d0c08541d7847a1d9434386850c3a18844fa832a839b24443db854300160324136802d10920f8440d8815101a1c9c23e837483730a542228950820f283c338810587e61502070c8490dc9032610d8219019204140e687430d7e1e6c360800b06b2202c40f82350e0e08ac3ae87250a5207c408387b5075a122c01c81b9035a19442cf85db03b20a9c07080e301ce121c0e281e7012e142c1a188190bc2178c25a861504d217040e1837b088e010401e83c8837300e41d681970db2039a083c81f0456150c13682670d82002c1908819090a041c32880e1032e136c0f381d709fa12e40dc40e18db2039c0708035015a0172083c00b103e0c8440c874310160a5415b822b0eba07c429482350e0e1b041cb82590fea0d0c32883290986151c34486810bba20dc10f810712010ca6242882d08e6065c0d086d9114a0172190c2b70e86207c115875d03e214a439282350e0e202c35f879b001611fc0f084b510c2130c28f812b04ee051432880e701c206ac0d080b114d504ae29488610bc2179c2eb886f0c42087c2a484f501de04ac19483210999147e14a83970fea0d0c2b889088a17051436c8277032e267a126c453141a14342858107043d073600580c9020a0ebc4eb4105939e1b9a064c2190436041428f88130bee2064005854306b203243da814b8072124419985f3145a0a9417481cc8193002c40f8743101610242dc822b0eba07c4306814b0fea0324126854881930a54064460d872e1fd40a5c3430295181613f88328bef207c40584790e4a078425a85b913e1147e28f81048be313bc25a8a150cb50cae3f984c90fde13bc38d41058436002c37186e70a3a244436a88490dca11f41ca86dd0552041431c832b0d9514ce01a80e689df07842774409902611ec4054407909e242c348407b881610241a1802b07921634306807b0a6617da10cc40704321752081c5eb0bba171413b81c313aa040c01f855f03ee087a243c7f5090e1eaa2eac00b11f6204c0cc8985042515c632186410bd6184413b835f021a0d6a10cc4070ae208642c2800a8b670f9c14c835a82ab05542d945b98a5228722d9c1df04ed08662b8840703f2002c40f8219046a175438385a30b221fd22d1c3970b5d1646405829508f611143e9879b06860aa422c88d30c720f9c1ef884f132600aa2c2c7b5075a00e452f4571880e147e47d800a89030d0c1b84407880e1b9a211ca45041e032c3a7805d03aa14021bac1e106e9101e00585431092244437286d507c21b8c2ce86cb0dba1b8425a885087c312244eb89eb0ce90cfe23d89608437090c10d86f904561d1210dc23d0016) (ReplayFast.packedGroup 6 0x160a480630f6a013c3fa87d30d7e1e6c2a1826d01e21d7411e8529000a04b411a87250e0e05440818743042e07c4050891f0b2e076c0ef85cd0ba217642cd85a9043e035c06981b101d601f42b0410387de1b04523836b054612ec1978103041e032c3a7894f04d504b6078875d00c62064095c063047a1ed4405847f02921afc3cd804f046a1c9438381e1096a054413b812b0bc614340b8400581e21d7411e814900c6202c3da804f0fea1f9c00282350e0e024448086130bd62172078c22b0291018e03181490a8614d40788849025904f632a8583057904b6027814900c614d4152812d0f661fcc40487ff0806057c115875d0a520aec3d089fb040e1a041ec8a450c76291c1b58291139e2044222847b08b104b60a480630a6a0a94027822b0eba04b43d587ad0f42057c34485eb0e2a078413b412d8a6a09641368279005a075c22f812d030e0cac09e87ee830f057c2d08a2e827b0c940af8529065621743df87890d5a1ce43b585e10bd2061c200886f0c66007c2a388290bda0ae2096c48904da00b43f6873b027a178442e812c84f309642a181d7091219d20ebc52910c609e423f84b503c2239c06087fc80c70a940a4804f03ae212416b822b0eba14a403187e10d521e143ef87e502be0ab44e787e2830f07c423f83250a5221742f085e50ed6212c2eb886f0bf210044f184d50b52151c15e8099030e131c2c142ad88fe0c94264869d0d0e1a14319862113b6159c25984f283af0a940a4859d139e0ab403187dd0fc21f8c115875d0a52075c51e42d78f5202743d942bb8fe61ffc19582350e090ab603187a8854b0c8c0a4427994121c72134c38910d60f5a0a4c149103d093643487f48497112c23141c78142212c30a81c6840f09b401641498292052c103422d93661352103c7f70f6e081c40188491036273c4f442078a6a05220f1c61506e1071e4fe859682db090c050867682970e3c4d7414980c61fa209ec0a110960dbc533820681530d3c507407b89360fbc507866b1061013e03d854304da013c05487e70d8202941d1881f07de0b5a054c04f10a601ec02780a90a8609b439b8243014a0ebc4d089d70fca1f843f184790fd208ac3ae8719145614a447340a980f6150c136804f01521f9c52983a3027902a6027826d0a8623ec09e404f80f6150c36d86e711461b5437488490a6a1b944e786df01e21b8c46e86dc807702bc31a400183e216a40d881af0bc2179442584d5007616d42dd855b009e025401f829d0002158a03dc063054a01ec3a1881f0152018c005809d04561d740f88725046a1c1c2dc87d30d7e108400281250bc2055413a82730292076c2b2804f0c56195c2dd814b0d12174c2ee803a8297151c2a4840f05c6126424b82ad0b520d0c0b6412583e2212c2eb886f13c616a42a381c7093200ec20785bd0cad02a6031800b013a2064115875d03e208d438385b90fa61afc37380050a860d6422f814b10161ed4222815d08f60a542f185cb0d0209d426a8245024a27542c780a904d2245a03dc0630dce002c15282bb0eba078c11682f50e4a168c03188130a521b9c0fc800b0fea1614204807b0a922194240407b80c6202c14a82a9068614a43e9879b0d7e102c12585e10bc6175c30a886f106e18ec1268943048a0d6c17d84b100f5092e03187d30d7e0014139815503b616442c041e388be17520c9c12900fe006a096c82512e103a6108812d017225ba064c4a908a10276116806305ea027422f80c906da0c5c0318743001610841218193042e0aec3ae81f10a5221742f0884b0bae21bc123821f0496152407780e900750776312857b00650276116806305ea0c5c03180c906da1d0c40987d30f36053404e410b842e172204ec19301220544264800b0842090c10b810b04f202742f085e310de20dc34e854b0a0e1494293896d05ee0b92064c31700c61d0c3e986bf045a1fd41e4845f05ea064c05083430486085c0a880910216099c3cb81e303ba164c20580c88793018c3fa822d062e018c3a18193042e0284121881309920dbc2c983c384ce0bd21b7c84b10de1bd42cb431780c608b411a87070a8609b400283170fea08ac0894317832608b403182850e4a07840a88091021609e42f0884f10de0c5c48a8812862f13242a5836f1076202a142c23d143907360cc889f0ca106d61f1815912d1064e116819300c60bd201dc1f10a5200ec4f1419385760a141528063000a1d0c3ae86bf0f361f4c0f88529039a17842f1884b0bae21bc47089e309aa087410f824b12ca151c0c3807f093203bc0c985b50b6e16fc2ad802b13aa06d401f83e7012a045217ac2350e0d0a1618b82bb039a1784437875d12ca17520e6c005054a09cc0f081cc85070d0c14141038346040a00ac08f002905860b08284852f11ec46940cd895e03320dcc96b05e9057623d81b8820706640814015852e0052033c15d00cd0dee23e84ec81e30e3c0784287850e262a1bac47b1081033629580cc865708f44ac4321806e27b20bac1750e990c1e18382a2862f018c37342bb845608b2152c22d00c6284a133c1510122034a116c063103d0736031872482b71a7422289f2829b078439240a78b2e26644fb406380c6273c40380a710922022053c063039a0014136822b144e1a9c0534063801607340ad814d1092018a0f9c1510122)))) (q (q (q (ReplayFast.packedGroup 6 0x3a400080670472064c0c38103139e244410788170f72062c218880e830f061c000819301d2019c4118239039e08ac1f18761100a08ec3a382110a3a025c1d587b903e6203a0e7c187012200040748067104608e4115876104761d1c108809704ce28642ca419380ce0004410418780ce0004486882282f70d0441c411182a20244088412d812215b40bd80d881d3019c0008823047218fc09680e90ff105ee04881510ada16ac1338111022a01840c9412d8002019c3a3823b115e1d82068c8c908ae04e40e7406580ca15da05dc9db006202ea033c0c500ce03c408182170472056c1088097000218fc0628913017e09340eb85550c5a0ff450f40bf81a220042aa8553082e02fc042812d0a2d03c6008881e81770ad4206406780ce03c405d41558a36147424983b4824f0f4428b40f181e208e4000863f02b60d0c2aa83fd046a1c1c0a880910422025c3cb401982be02441338019037103c6078815481e70bbc0c340f1800218fc1a18239014215541fe82350dde03cc078873a81e70284000863f0e8608e4464855501e62714093849f11be10b428e4127800218fc11a826d04be0fcc2a0873d0602273c377809109d2031439f84e309d6015439983ab02f503ce11c80f30422025c093815b1031049e000863f06860db41ac80c5024e08d42aa870707fa074a079c0f302ab08e4000863f0686155411a83fd02aa074e0a880910f2d0556377812584762872079c0a101e502ee03380bb103e08e40ad40bb8e8a08ec3af89b7014208e42aa83fd12ba187c2b68267017503461b0873b024a2002033c067047608e4068873902b61fd2093c5530aaa049c28e851b085a13dc2a040d181a2019c11c823b02a9061e004896e82ab000431f8361030e0554092814d1002144c2f2857303a5075e2aa83fd10e20bd20e9c211012e0f0a0aac0010c7e0d8439d815f0aaa28c41fe84270c6e17ac0aa4187800218fc079812510d103ce09e874281a3019c11d82390fee03443a240678eba019c52c89b7047203a2033c1870456074c36187d70e8a200c11f824102be0c4411487a703c21c242f285e901220f8c13d85730c66241c033842700fe0f1414d80f283a726dc11c836114b106e61f18110830f1d6c4248a5a82e308ac05d416d801a15da0aec79b0d7e1f4c33882f1110902f61ca80bc82b7083c0d1851a82ab1e9c38641498aaa154c20b87c8827b21243a0412d89461142093c20f042215542a9851b0a3a074c0a0846b076a107424682ed09c50496108855506fa147204ec1d90139040e10b82070e85034e39480110e4902ee1148708813b00dc03b404f812e134a015c89f0f01006e00388e8801708041018191031e22fa000c01b00561d0c121804f042e002c1ac80d3000208ac3ae8529013a0fbc400816d13061fd436885e1071a212c437822c813b006c0158743009e085c005835900020274400816d0fea1b44495409d8002002c1cf801b00561d0c069822b0eba07c411a87070486013c10b835912c6178442585970da20d9a015c01b01a60bd400d880b013a006c39280bb0036200402781510056040a089c2f30ca1040e069800b0036150c1368a1304561d7429481130fea100c4fd83d910b61942015c01b001600041c687f5080613a4027815101a61f4c3cd82b7142608ac081875d03b2077c29487a113f61a1c342865107b20f941ee863306a210a41b5832d05a2181c415802b1026111c25881b3099e161a05dc01b100220642a1812501a60534027815103f2002c1ac8001056e08ac081875d043202ea092c01b001600041c687f5029a013c0a8810381a6006c509822b04ee19f43ae409d8036034c0058001073e027403d8818813b0004005839f01a60fbc02781510036040c0a6822b04ee1d742f08529043221bc2a388130986261c0cc85450515002e00d87e701a6049417a801b0e86013c0a8801b013a2064000800b0666034c12182170b7208ac3ae872503e204b409389a70fea04f409582710bc221bc2a684c3092213ea09eca0f0a7e1042096c393021602843fa412580361f9c005801b024a1f9a093c33302a20ff409384390bc614fc138812b83b222e2093c83711c2108404887d30f360ff421c83d907e60fa44a681470222045433880ef0082125444141258036027440c80010666034c248821a82070a1406940f18122271a069c01b103d026628988b5038101f6150885880c711e40ad401b92220002002c01b015606bc2c6821d03ea156a000c063029208d4383872504561d74509804f0f6a0004400815f000a1f4c35f879b0a8609b4405807d12f217842f285e70bd217e43108633141615ac08987430a5221bc2a38549109604944f184d508f6091423084cf031e026409e400180c6052411a87070e4a08ac3ae8a13000a01f4350804f10ba17942b985e3106e178443785d700c6202c0a88529000a0db43da87d30d7e1e6c3f382950122099c06c835f0062143c1a3821d043e05740938001035e064a03ec14904560014031804f0a8609b410b81130e850016031880b0f6a013c3fa82590d7e1e6c0a480c5000a20041dd81fb02be100c3f38a5d045608d43ae87250e0e14a43d0812b065627ec34486871032085c1ec85eb0c3a18cc3a1815504ee076c03e8813090a06644c3847080fb100c23d82a90a0a0de4267809f0371) (ReplayFast.packedGroup 6 0x54440c800511b6136450382610aa20ff43a784d907c61b0424187b5101623442d28631090a28142124005803e00cc40083e30122054403380050fea086440c8813000a1fd4009800b0002007c019881f0c7e2004360826d01fe03140bf8019131e15542a8825b0e6a130c3ae80290ce20f3434540198796107413181410421004e00f8033103e20041f187d30122054446f84ab10161c944a681db03be184c307856d0b56210c13380d9022a1e8c04f816c800b206400581f90002007c019881f0c7e20041f1879b0fa61b0435f809102a2019c1b687cd00be006413885e10bc617942eb88e1106e15cc0dc8115123a0d8c133812900fe0be400980ab0b1a15f4021800514390066000801f01fe00cc40f863f0016206400686c10f9a0db40fc880107c61f4c13680c502fe05440308551003212ec27c87251016076c096861311a201143da40198016000400f8033103e18fc2aa825b0eba1544261898f03b203fc00686c10f9a017c409880107c61e6c3e986bf04da03140bf809102a20d640148671077e0d4c04e809704ce00644c485950b3603ac22188e1106e045448e836305f2024a04ec383071207d41de82c70a0500a60ec805f07c61e6c3e986bf0122054417882ff061601dc01480d90b2a166c4708837037204540a3891d06c603bc07680130e62024e39281db037a06ec2c5888480c3076400f80331032002c07f835908320fec4a9854f10d1003646f84b903f6283a005c01f0066207c40083e3012205440338001014e0db4005881902c209d42f185e50bd223842b986330372045413380d91206109c091800d078a0774206400b803e00cc40f80a7000218fc36080ff06b209b4027800b09b2281c4a483fb0e9e254a005c743003e00cc40083e30f361f4c048815100ce204c04982710bc2178c2f2884b11c220dc2b9811501b20034030800b0a1e1e2a049c01f0066207c053881301ee263c049867106a6000431f855109ba130c2aa874310020f8c3cd87d30d7e02440a8806704da07644aa875d04ca04fc1c481f507060a9c15582c70a0612ac392880b03b6077c222809d0b96173c47085fb108a063c234409d83e20244100800b031e0a7442283810b4d0116022809c8127204c07b874304da007c07f8033103e000431f80a7009e20041f1879b0fa602440a8806709760bfc09582710bc2178c2f2884b11c215cc08a80d9001a018411580928257000440f863f0aa213742aa826d018a0d641158265027e04ac1de814e81ef007c01983fd10020f8c0a8887b02a2019c13a40938eba07c4005404f91be283c4a48353083213741eb85550442061407b82648067007c019809300ce05440bd872503c209c42f28573009e099a0c6c1af031a07220bdc01f012602440a8806702f61fd411683d9029a0862116c81f11be12ac409801f01260544033880b0e4a0784138821b8bc618ec22a417b8002007c0198093103e18fc274809102a2019c20a83610aa20984271849f094615041ec872503c209c40bd85168293072c03581ac81f31cd40a440938066007c07f80011032207c31f8093082624fc0744093803e03fc01980010c7e03e43fa8105012205440338a0f020e024c2a084d706720f6427f81d9043309c450c85e281d303e415986c106b203141f48413138a237c07485510e6a13dc27c806b08720ee40e282d481f3041410c841506c2263c131810707d203e210cc53d04b611d20fdc451131103e61a987db082a16241eb82ab0c9a03e20fac38905960aaa019c01f103e00cc053c06703ea1d0a019c001003e029c40f863f06c210543de81d504da08ac3ae808b04ca0f641f983e9024219c426f8743102607c43cd87d301220544033872503c209c42f085e30bca212c47088370ae6080408a836301b206440308013006615da045c08b11bd041625d810483af212c2b681d6814f007c0338001018a1d0c40c881f0c7e029c0fac7f5045602843ae81f10215029e20a87db131e041c1f485890556029a0ebc03301b1007e00f80c501e2004417a41d384c61072068c25b01a1022e1b08415011604d43de81d504c9022e1b0841509a220d43de843d09f2022a0e7c4c31395061e19d84fe814f0d4c20c826881170c0419e401f8116029c03387990e0e031400f835910921c1413a85e70c4225c437f815506da0e1c2b5870082af04d413240a7846a007a045c01f00ce08d438388490e0a1bb428e83ab0dee07844e7870101161c0a049c6c10ce21cd429b8148806700c4017800a803f1c2400f881f0e4e08a43af879f0d8a1b0c424881b03c2029c401815f0f4e178c2f385c1106e18ec31080bb056e1a7c3fb8343101a12d43298455038201e440a81b1030e134c0cc89130af2025c47b8735108e024c02f803281771edc2b5880c814f207c39388491036078403389cf125e20543db880d011712d43d1885504e5007e40f8709014e200c0af87450f3e1f5c0338001045221243af881b03e209d42f085e30bca17a4425863b0ae617e4319859702ae1fdc34f87b7064a240c1ed808b08be203423f829512120af425689a5003d022e4ed874503e2165c3cf87d70d8620541238201081a063c0c886230176022c06c40a780ce1d14114859d125e273c3af87f70f6e029c40a419384b6083a053c1f1014d061e045896681d325f41dc843a80cf)) (q (ReplayFast.packedGroup 6 0x9b439b8a2b01161f72047c00511121c64032c0050d3e1ea42ce87e101261f7a030c04500be007c03f80050df61bb437780ab03c2057c444808b0df9013e48f875c808b017c00f852f000a04f442489cf0a3614743f2831508ee124c1c78809045611143d987f30eba011405082a903e2165c2e785d10bf618740df401f80be01fc3928707003e07840a88743011e1d0c027880100ca1e9c2f386210bc618ec00287e7069a202c25a856b0f6a0e3405d881308f2018205dc38d069a0abc1d2406583c20544032808f8fea022e48f8a1c80cb11dc3d385e70c42178c31d80050fce0d3440584b50ad61ed41c6806186d20a4422e404f83c208ac00287e707de1d0c297826d0eba022c4f787f4803f00143f388190e0e007c21087430fa609b406280bb0456013c3ae87f500c20adc050815113de08ec0f881db040617442cd88a101ae023c03280a9880a03ac2bf40618a5e01841fa83eb0982283c47684d711d501862a080a900c1013e360852f009e0fac2608a0f09ae263c27e841b0e9d02ee2108707000a1f9c3a1826d018a11dc24284911016204c3da844501760eec3fa80a105520c9c102818f0322108400287e70f361f4c35f852f008a071c2c988a1011e022424d855f141e15a446f8121098210744c740bb8d8214bc02783f507d6130450784d7131e154c20d822b106a1d3c0c3401f800a1d0c400801f143a054411d81f110fd017e40f80a700be1c9c3d385e70c4200143f488a3017502ae37d85350dfd029e40f88491035027e3ef838f0fd902762a980330aa901fe11a8727078e019c451884900fe206c3d385e70c4202ea049c7a7135a15aa03fc5351005019e00287e880c30eec1b24013871a004c3da405f9006001429a87e8808b08e44dc855300670ff42618214803f1f9c04b80a10fea1b441c588ba8033076c03240138ad6202a002c001000a20844248911103a1ee400982350e521c2c4e781e10122205c23e880f096a13ac3c787f90b3a2012009c001000a208a005c25b10d10016062800500220014005801306b203140aa4013800a273c00c800b003e0544033835900261ff440a83e308660ff401940138032002c002801f02a2019c1ac869f0a36268c21983fd00260f8c019c87b04e9004e3d687fb0ffe1c740f08012801700144e7800b000a291428d84770a3a0eac2ce801f018a006401989a302b6034439a875d00be0d0c048815100ce011403087b10f4a1c543d781e104e223dc2f085e30bca062c42788370ae6119417b827f04ce1314265809f01a90186048815100ce09b403084eb120228a441f4061868602440a8806704da1ad43c88a27100e1f1c13888f7055217842f185e50316185442788370ae6119c4a180d9089a112c04d802f05ee1812022c0910f66204440481f312fe0cfa019c019000a14741d5859d003e054403387f30f561fc413687ef0e36219c009c4b504e221543d1400b800a273c002892f018a09b40028001001618fc00c8033003e024402280130e7e04f439984eb0e79004e0098a1a808b001428d8477003e02440a880670e721efc3c487f30f561fc43f78445052a08ac3ae81f1008a0f641b1860903ae184a022c26d11be12ac2298867107a190a019c415072a02f44cd83610f7a0aac0ea82c9087e08ac0ab401990920012009c06703e20284085400b800a007c4d1851a800b001408186c1003e02440a8806706b2031400c880107c6002c0cc891309a6032c39a80131032053413b81b50bc61ed441b803709160d8c03782910ca20b6c05c83b680271364242874f00de1402005c01f000a006440083e302060544033800106b20314009863f01a6002c40c843303c20ff43ab84268017204c360809106b2031400584ab0972283c405844500661cd40fd83b70fea0acc19087b508f6248a019c5550652049a005c81310021b0407f8359018a150401482630e6a1d3c00585510986202c22280430f6a00cc23d88d10fea1824154875080870cdc45c4033877a044a014c3cf042215540a088690839006600281030d82007c048815100ce00040628019103200a40cc891309a6096c39a80970eba017c078863f029a034c01987d911be12ac0e687f50562021428b880b097e110c1738331008a052421e854f068602442a8847307fa0a9c1b98617106e25341ef8042808b11dc24589230f69010e30f86190b8a070c0e08109036606bc097815c8067137c2278531063615441bf828a8053001400c88190842040c51f86c1042e007c048800106b2031440980f10c7e00a439a80330f3a154420a84130fea0acc405832909d6145c3da8357066a00dc04281c50426068c16a4033800a040c36080c5042e108400f801901e2000431f80290e6a017c12d875d01a620640a688130f361f4c35f80910a820f641f983e90ce21254019809102a2019c309860f0b56044408a814701da03bc01f8041110a20cc265818c80670fa41f9867107b225341ae87f50682105428b84a30f7900a605f82108033001408186c100321364489848508dd006600286c10206007c07f8001002618fc07c80e9067207b450789bd020d004e00280c501e1002e2a783cb12a60fea002c01f0066054403383591002207c005800509d209d42f285e90ae618cc1338871012e0ff42698432800b002c000801f0066207c31f88010d82) (ReplayFast.packedGroup 6 0x1b0401284930036014402c80571136197c3c08021064a189c1bd812c803f001c360802509261e04313805100b2015c44d8295003602f41da801111d2002c327865f00420c94096844508ee02ec00f84c31292034c177875d0a6e07c42a9823901b21e8c490863908c226aa06cc0070c4e008406ac4b50bbd02f6003801b0cbe0084360802509261e04192812d0c4e111423b805900ae014406c839d075218d444d88dd05520a5406a8343017a1912096c6c101fa0092011c6c1004e008c1c788728193117c359409f88be0322006c00d013d04ae22f83288253134c04f41279226027a090c531013d047e0b7809e823b117c3e2411b8516027a08cc45f0865045e4e7809e822b066c04f4113832e027a088c2af013d042e270809e8213137c04f41078332027a082c485013d03f6244809e81f3122c04f40f788be0672078c4d9013d03a622f845081c7113c04f40db88be0aca068c45f055502fe415809e8043034435e401f85d20b9c3608059000e034400d80210c9e0004322800b0d1a007c24484e30d8a14bc28e839d1491007e02c801e8017001c00086450d8202ec0fc82070015008636080210d46124c012c51b0d81008600d82e700ae008420e86af000e197c06882e900b2009406d84e3019e1542012c6bd0d82016401380250d8e139446e89df0d750086360801b01a2036c01086a3017e1a341ce80d880431b0402880270042124c1cc88aa81b7273c36040bf81a21af436086b708fe001c444864b052a027c2228459000e1b0435b88890c96006c32f86410c22234405f401b8d821674357801b0a6a1b0200dc6c1000e192c06d83ab075e006c05d86a30d82273c07140db800e192c36080bb0042008c06d869b02f224bc290801b0d461224071c09f0a461ada06dc0070c961b0400288fb0d19036628e86c081ab18fc36240d3849e14ec2a940d190921b02067c52f0d8902fe34782330d8902f649a81a513a102ee5228694816300e405a80b1119a05a205cc16901b62332058c39b128d02ae1a6839106cd02964ff88771351027e409809f0ffa029429a87e2814b147404f87fd075e1b8c00280ab0ee9027e04f87e3014a02ae1188814813f205411887750002205c429809e814b20543ba80050dc614741ce87f1068608d438183e302b20ec43d8851b100e0a541ad85a50c62240c18a409f8dc60266008800a811f01a43bc408b86aa02c41c2407f87520c3203dc5371476154a03bc4b703860be422e4071800a002c3f5806b8ff22224410406990921dda032c40501d60de430c812e80c3028430a81c70b8e21e41bc404f809e214c3b6404f91661dcc47d877b014a1d9c3b882950a3a0e743b7834300c20d6c4e7804f0c1101861f18972809f0d64027405f898a092a029c20f09ce1cd2027c6150eda1dd424083fd109210ca022c3a9110100a647f80e2803f01440f78a228027007c5228013148e0daa009ca45003e004c1508289147e014c52380f506ce290402e838d074e0b441cf82cd008a06640cf802900ee04643a5804f0416002433684a4808b084c0d6813900d1004e114801f060e0a8c17382fd00a6004a00fc01f148a291a00fc11b07ee0fb41f880ff00c203d4004874b0a6e017c05c85170052128c2ac8045003d018618c85370a2e2914147404582360fdc1f683f1148a018414480090e9614dc05c85170052128c2a8401f84c60d441b58369008a007c05c811b0e95007e1f883f9045e046c3a580af003e0eea022c35106d60fdc1f680090a6e145c25183f106d20e34022406180ae03d4144405f8a6e23c2029c22f147e291411a8117023a058c0b38a4706ce0dac330874b01ea007c05c8183077601c403582cf054206b4105819900521294027866d0011013e29c83d6805310741e982ed0d15007e008877b00161ba2009c11f01fa08441098a450e6a067c0d08076801700a40058013003e273c02f852f0a3614d42a18a45148e068c28b80cb0652114443e84a3008b10742a8402980162224009c00500fe002c00f89cf00261f743f186fb02a21c6406287e1088a019c0aa851b147a24bc23b81e10f520aa40ad823904e2178430a884f0aea118c0c584c304261ef404b83fd06f1004e0028719001600140328a3c8017007c03f800b00261c1c39280050fce14bc3fa81510f361f4c36086bf018a08ac3ae8a470ca201e440580291032078425a804510021e9c04c85e30bd206c40d985c10c66070c4138829007e20ca022c3ef10620d9c1b58309008900a629786c1148e145c0278053077601841f5802880c3237c162800d0651014e29786c1148e013c1b3849b0053130401481d3131d013e1f7810500f60dac022c39f0545004e005807f000a1f9c00f826d018a1b0411b80cf08ae04e41118a47036e12a43ea400d8332217a005c72500fe007c00287e70016003440c804510021e9c2f38621002628fc36088ad00a600143f3822b093603ec32880b90e95011651f852f082a20c40e6879d0f79003629786c10f9a07b40e6800d098214fc26b84fd0ca2068c44f400b84da002c11b401f80be007c022806102a2023c045852f139e146c29a822b0a3a228c23b804f0e1a1ccc39c873f0e761cf40f0844505520c940e789cc809f1d7411d81f1009e213438d404f8eba08ec00281e1009e1eac04f826f0fdd022e0478151000a))) (q (q (ReplayFast.packedGroup 6 0x18424f84a10235018625e84c1097e00d61828a390561003640c81070ca2227c087877900022084006805304b1002e01a88190016041c08280d0801700d440c80770f6a1244068819500c201941b680db000e1de4000882111ca02cc02c801b066e002c516850280ef00d403b806100ca0db440582b701661f9c0c688d88167001c3bc80011042239400980bb0ca208dc057874b0a5e03ec28b82ed01d101de40c806506da036c40580070ef2000441080b30f6a01dc3898213012e02d409c81650fcd034600387790002208442b87128167124405940778316202c03280070ef2000441085750c8e18ec38980b5027212743f3403580c2001c3bc875d000220840328713006a19440578a430422041c11c880b015e231c3838a43031601e439281e10d7e1e6c25a847901be05140b782770bc2178c2f4884f0312170431d863308ca070c03b8827098a00fc0ce4061800e1de4000882100c2194205fc2f5103d02e60a4816d02f102d60b78532816700e40b18154813b03bc07580d280cb019405a80b9073602740688128813b019405980bf113e065404e40bf80ca02e41ce8650817316bc03240b391f2019204ec5af02ce02d41aa80f5010e193409d83d502fe115c07d4065813a068c032409d8a361fd2032ca430c6900ee1d38a52804f0a4c25b8920804b14b41a481e4800f02fc0038025038e1e02003c0270072001c24988a30762036c2cf4025807602d4012403b804a02bc32880250166039405c80dd013a009c023895f025a0ea404b803b01c601940b2c2a91286059424e409d808e0274105827c807700ec01240e58a3a02fa071c80f11ba202205fc9850049019653187ea80bb00e40b180e4804f019405f810700ba015409381c711e60954013805709ca046a058c0e3093e02c408d417382de05ac00d401f8aa21554010801f03aa055a0adc15b02e5075e09c812f10b5074e0b18956839f08ac1188748839b00e41d380e6836706cc0d780d283970d0c1548598808b0114407406b86ce0dac08a82a2808b208402286eb124e00143f5806b0176072c3948849114620743dc830308fe078425a838f023a250406087f90cb208e4154884f1266083a0e5c1171041072611d81f1109905a60b481fc80d7208c02286eb03921fac1188a250efa1d1c11582350ec21c2c11d81f110ba1784425859700d5072602286eb000a249a022c045104102362298095011a0662022c9270e52011445987b90fd6203c28e8849025a229c40e40458176011441041c7815e009207ac0af119603d400d41bf825e150205bc253016e08320dbc7e7109206dc461876c8373124c0888520836f1f9c00087eb036e026436d41b78fc206e43f380010fca1c6428e812d113a1ea42b586650cc617ac31987e90e321fac0f081b7037b09b407f8159046e09dc4ed80030ce506ee2b589ad04ed06e611587e882ab055416c41b7846a1bea0bfc3d502fd069608e851c818b17bc06241a18156216c014407385520c942fe861d13ba0ddc1bc802f069610142af8072809304b428e4019809200620cec049106506660248286832f012414140d380922212062c0490c0101ce2b4804980921f5a026c17700e605d2025c11f0a390126062819700921f1c22280d3109e1964025804d0f9e1f4c24987a50e2e15ac0cc404d8fa6123c025c51b0fa501263e9804910921f3a024c0c505c20b7c16e804d0096012423c898c833713e42a8419984621da20cbc7d30a3a04b408e86d70f7608c40028768818b045c3e94099818a0262045c39b0115063621083b2830310840c0418788420eea0c2c4210769060e210833a82ff108420f417b8842107206cc43f01b105e621e80d882ef10ec06c4175887203620b9c44101b105be0bb80d882d705ac06c416d87d203620b4c38b01b1059e1cb80d882c70eb406c4161886e03620aec43501b1056e19a80d882ab0ccc06c4153885e03620a7c41701b1052620980d8828f105406c414187e6036209ec42d01b104e61d180d8825f0fbc06c412d875e036208fc39501b104761d080d8823305cc06c4115873e0362088c3ab01b1034e187831308c502fe06980be80c302bc22b4025919a05d40308025124a037a06cc8011092200446087710002201406c885301321b7a06cc7fb0ffe1c7425a880111821dc4000880510061f7c00286df11fa14743f683b106861eb408b8119023a0ff40f186388117044404540d581e21542069c127006a0092067c2a9128605943d14031806224a205ec615109e2642058c34d0a2d001e00380b08173001c05c4053800e014a05dc007148d02760038a1680cb001c08f4061800e05a2023c007008d0176003811480b3001c3a74057800e0a3a028c00711ad009e00382ea804b001c1284023800e072a010c0070e69007e003825c8037001c02e4017800e25ba008c0070ca60a34147800113761912005c491066e2802003c6c10a3a1b04003801b0cbe008401284930f020c94313812d00b2015c02880270016150c26488dd0c6a27e444d80d506f5002e01286c1000e02f4474800b0c9e006c32f84930f020084192812d0c4e111423b80bb0c8a0044067801f004618d40508205055202741938191031e01843298239049e164c2fa82330eba2774347802f02a622840328089002d007e0038627004203540038645003e) (ReplayFast.packedGroup 6 0xadc08b814b0ede23740d2402d8a36013c0db851d023a222400180fd005a02ec28b812b01d2068c43e84a3019600c60bd8044805b03f43b984450a3a11dc02781b7023a214c36788890ede228c3b3800300d21d8c34c872d005a00cc01882390ba2165c0f881ce806703d401980f2809f045c488804f0ece00340348773096a1e8c06386410ede1844048804b120a047a048c04f0122047e4ba877a818f12d43d186410bfa0a5423e82a909d6047c06382be823f12d4067411994aa083a088c0591405042e06a84fe81ff03fc11b410981fe060207dc0ff01f5008611a8020820f08bc01040458aa2011207ac555008903ce2a9804481e3155c02240ef829e0112076c109008903ae085804481c7095402240e189ba011206ac4d70089033607880448187096c02240b98a6e011204dc1e101c5020604d808080f3085c0e44071800201c2021c1ed008501064248a0e805b040c0168778807f1e1c061403d81f224e200fc009103212d43bc81e1046a08ac010875d03e208ec32881d70fce0d0c22a86390c86175c06685c50d7e1e6c32881c3038201e401e8041007e06c400f852d033902c63da88490f6502be0a48044813b03843734083828e0112028c7f511220142033c1c3038201040d9404d815e189a01bc0670ef500261188009008a2124075401f843a087c0d7809c801308c400f80090282237a00fc4bb00130024076852f01e605240b68177009a007a004c0ed09d200dc0a48083097600243e84083806e04f446f40378a5e00dc0b0855109f2237a01bc03710921de201bc0ef01da212401b800500ee05bc0bc80b9010500de0768037016206da01bc52f01aa03b425d80090a5e06dc1a7803681df03b442480850a5e007c0bc40ed81da14bc26b855081db12e426b88df0972053c0a9805909fd03ae000877881cb05e418084be81c7011433286630bd618cc0de40bd855202f206ec4c906f503663db88dd0fed034e424807481a3046401040cd8a5619a2062c3ff12ed00860108706813307540b94021822e157437980010e16026436488530e02157437980c500021c2c04c86c90df6008445986f68043212438283250e1223f401086fc818b157437980010e16026402486c8816f1ba43fb874501222404304861513ee045a058c54310fa02c4004406780ce1ba205ac6d5000a1ea2059c0f7035901b603e87e080230a7403640098012004204fc1030e6607243d5407d80fa1dca044c33d01b101d640c88b10eee027c04c86e51036146c2978853022e22cc47e84770fca1ecc3f98809068602cc14a8445095601d446f8609132d02060fb80ed01120d2c040861f06ed022e16185c280a3022c01c80f900a1009e18f802680ef1b9c0068077034a1b6a03bc07703721b5203bc0770dca08c4367800100061bac370847f096a012c36e811701671114062407780ee1bac000889480ef02d403b80b311da058428c86e680ef14bc37088df097612e4467814901aa111425580b5016e05d4373811100ee047436a86dd0db611ec062c7a300ea18e205bc4bb0972233c0a4852f033502d624786e6816705b40a088ce81630fd446f409f903a0004034408582da020e0a0867080fb0014370406f8a0227240c1806f00aa03da027c04f0d9d01ee22580cc80ef047c28c407585521854427899d090101ce18e817880630aa42fe8031040a02840c7819100e500861548479088a0a5401081ca80db111414a8299032d01ae14080c5053d018621583c10851014e1a283df06b500d60058742802702ec181400d8e4e08c4009800d0e21004e3658725002600d4394401380261c94029871f09261c54247872300021c44030806b0e321c9c003870d088a089c47e870f0e3607c429483430a2101ae096830c80c323f44f340538a361c9201ac1170e3e22cc38a847b088a214c38c872b109223f428e87230e3604b41548343064a1c9c2cc80218f822482006c00d0e49004e08b8724801b000404c87288017043c01a80210ef20004410800b0dce064c00287e7002600343288237113e0d44181852f030e00de28b812b037d00d63bc80011042004451b800b0dce1de400287e700022084009800d0ca20d4401a823708ae1f54041809f044500d61a880130a5e08ac28b80e905da03ec3a5820b00f5008600586e70ef200044108a3f000a1f9c0098021001a064c065801b006e06b43288237113e0d44297851701d20ba417684a3148204bc0bd85508043003400586e703b200843da80350ef2000400288210fce067c0098053147e032c10787071032006c11c81510e4a01b403a880b096a11e40d48651113e036c10482d48043008401ac047033e02dc3284021833e032c0108059103100860ec87790002208400586e7032600143f38013046e14bc392820f0472084c006847d101612d40608651025e02140df830900d5003600586e7020e0034274810f0ef2000400288210fce004c0948127032608e4010806103b2008c03a8725046e14bc40584b500ee1ed423f80c1025e06fc0bc80b1097e051c01a40778ef2000432880850242130451c82a100fa12fc43e40618ef2000441081270042041c03087b501f224ea030c6e70ef200143f380011042041c0c98013046e1b9c3bc80050fce049c11c8001104213a40a6852f0e4a202c25a847f018204bc0df8169020e)) (q (ReplayFast.packedGroup 6 0x6dc451881e80170d6401b4005800622cc40f4003804200340048159005e000c00b800b096a07840028019036e006c08b88890a3608ac3ae80bb003e1b5404f8517034603a406582ed094600c200fc09b0ad5006e01a86e70f6a085c049401986b202d4007c47f0f1d001600680090042005c005802f12221b9c00281b7143a1b9c01a82170f4e178c31d800503c212d40ac891f0da21fd41c6892d06d213041488a4b0241002e0ac807501a602740278035001606dc10b807104560db4050875d123e07c411d81d90b2e17442cd80d71142003c0548019056e04a401f849b0081005e010800d00120564017801b03c2007c00b81b710a608ac01a87b50eba08ec0dd4017803e003400d81e1005e12d400180210012008c08b851b045611e43ae878f00521ccc0d18a43002d008e27481150f1e1ed200fc00d00360784004802f096a00840ac8039004606dc44e88530176073401d81a1026608ac01a89b1098204243ae8291106a08ec00f827708f2224a011c1e1005e12d40ac83e3116600d43cd86bf04561d7411d82770bc2178c2f486150b8218cc0148051004603144bd8066805307840ac823b00ae09da00dc07501a600a400d81b70176011402c81a70ca222940568131010d006e01480b10012000c03a80d3001608ac00d802107c600cc01782970682000c0a340338162034c03a803300b2069c01e4033804200241f183590006002c115801b005e010c0d5829700de0d0406a80328087002c41a803d0212037c0738101031900f609f813501bd00a603a8021001200e401481b7113a073424d81330082010c084402980ea002400180d3001608ac00d802102b200f401483e3092200e400580b300aa016c0708109022203c407380df063a0ff444880971442109201ec4910072002c01e802983ce03dc0144045801201d4069800b045600fc25d8041054623ba01fc0030a8200fc260883501aa03ca01fc0030a820fd42608183021500f62b780b28037041406680fd008a20d40a180590036030c4e48113007a060a014c039092206b402c8651114a04dc09a80f480430084053802d001a002401784b503c200a401a803f006e228c37487450f6e11fc2b58013018219641c78239109e1fdc08c8126805300b40048029007e207c44481710eba1ba43fb815f00f100fe22d8029805a06dc00286e9036e00b40068009103e00bc45988a70f6d008e09184050da500260048231005e002440f80d3034a06e43f4804b0f6e1fdc0118047000e045c0be86e88047207c02581b90f6e06943f48107009202da00fc0b901da03ca004c01f007e00b4011800d001200a403b8021042e04b450e402983f2007c011812f027202ac0148012807f069401a4023803e069440f401f819200b40db800500ee0124001800b00da032401681b7000a01dc024800b001a000c01787f5007e07140118053003e1d0a011c03902c6074c0ae807d02e600e402480f9017a044c01181ac80af12d410d40538092000c05e8045013205ac02e403f819200b40db800500ee01240058743001201d400687f504561d7411d81f100ca1afc0f0802f096a000c3da81150112024405f80530c2e196c01f8045098603ac07684f102e60214039403f8fea06dc1fe80ef015e1b4c07d809700ae03bc005803f00c2020a02bc515010e015a029c295068620dc31d890100a616cc0464091812a09c2044c0c9001200b40db800500ee012408a87b500ea00343fa822b00ca00bc25a8003028a028c2218445007e01140768085012100fe00580ef010603ac01f808881470a541a189c1021a248a04ac295068617842f1884b106e18ec101890100a616cc22980a3012a066205ec00301ea03cc077809880db08ac05e806c819300b40db800500d6012440f40c3819a0414280409181ca1502044c74d0035020e079811b03a20992036c0090006020c0b3806d012203d40a081d502ae20d404440bf819e07fc1ba40bd8106024407a81d502ae099402ec13f00b902660b180eb01da05cc00d808502b501f606d82d280db000c041809102ee026407a406b80ee1ba2032c049017d00b6016877880c303ac0b9404d818604f41078097031602f2023c0d101c609f40f5804701de03d407880b90192049a017c02f0ee608c4406402f805e0134370810300e204ec006880b109220240f0804d0dc200bc39e89ef14ae1d72026c02f0e7a003440588491012078409d8049101a214c0db851d07621ebc09281b4805f00bc3f78065101609b4444806c805f202c4248809027600bc2f48633009a01240ac8853036e14741f1890307621eba026c80b10922024000813b04da1b840368151122202ec3d78303023a240c40683d90006150428b812b022d00be405800d109220240f0813b04da0134370806d00fa054413b82391222049c05d8211041e1ebc23e8303012e062c154811d017a0c942fa862d0cb213d403082c1110e20a4257802f00d50136405800d109220240f0813b0092056413b82390099051e28b80f301aa03a209ec0c3042104ee010880c809b0134108412d80ea01c40f089ee8253212440f81870011045603a880b08fe1ed207ec0cd01e500a608a803903ae00a2048c083008901a6424881e809f2124274809d000a1de2019c0e90a2d00b63bd802d0ece013c45181b6805b00b402781b700d2) (q (ReplayFast.packedGroup 4 0x12c0db800b018e08c43fb400b800600040168009105d001e0078117000600040168009001e001c002888904620362003c003001e00040168009036e0044005851b0e66001c28e81a300560612008c005001e0c9408b802f000a12d406e80028017003c0018001005a00243bf87a9022e002c00c40098012228c0074009801e06e4001800f0012000401688b30d3e08c43f486e910ea1fda005c02f000a000c124808b003a002a007c003103e0004118802c801700bc0028479088a07c40018529096a1d9404580630d021a140c785ad0bf60042004c1070006000408f4005814e000c0008231011d000e006800f0006045c40f4003801e002c0018009005e005c03a8019020e1ba440f851b0f3e00143a280e304ad001648889a3036e22240f88479088a1b0c3db87f701420aa40f4801b010200540138004803701ec324805e803308943ae40179092003c40f400b805e0024001800b001e01a403a87b7020e0c9440f885311fa06dc3fb83e30395003e11880028017000c459810e800b00940ce4003805a00840068009005e000c00280a7103e002c0f084b5003206dc0ac86e90f6e11fc2b58325018219643328663047217ac31985130852040c1fe8127014a03fc02687f68017002c03f81b68017078425a800f0f6d001600180050016) (ReplayFast.packedGroup 1 0xd001e00240038001023a004a000c02f000a003c0018001005a001c08b804900d6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h44 h58 h59 h60 h62 h64 h82 h84 h90 h92 h94 h122 h123 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4150 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1363 u59 59),Z2385,Z3665⟩,⟨Z410,(R u37 (R u1 Z1666 1) 37),Z2678,Z3882⟩,⟨Z653,(R u101 Z1934 101),(R Z2910 u128 128),(R Z3974 u114 114)⟩,⟨Z808,(R Z2217 u123 123),Z3384,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4166 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1476 94),Z2435,Z3733⟩,⟨Z503,Z1749,(R u101 Z2732 101),Z3914⟩,⟨Z705,Z2023,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4012 u86 86)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2261,Z3446,(R Z4100 u62 62)⟩⟩,⟨⟨Z267,Z1559,(R Z2487 u128 128),Z3782⟩,⟨Z544,(R Z1843 u44 44),(R (R Z2805 u86 86) u114 114),(R Z3934 u60 60)⟩,⟨(R u71 Z749 71),Z2064,(R (R Z3205 u122 122) u128 128),Z4046⟩,⟨(R (R Z1098 u18 18) u30 30),(R u37 Z2278 37),Z3528,Z4117⟩⟩,⟨⟨(R u7 Z335 7),Z1597,Z2613,Z3830⟩,⟨(R (R Z595 u74 74) u92 92),(R u37 Z1880 37),Z2850,(R Z3954 u114 114)⟩,⟨Z778,(R Z2142 u58 58),Z3322,Z4064⟩,⟨Z1197,Z2340,Z3614,(R Z4134 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4154 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1367 u59 59),Z2394,Z3707⟩,⟨Z441,(R u101 (R u65 Z1692 65) 101),(R u84 Z2682 84),Z3886⟩,⟨Z661,(R u101 Z1939 101),(R u57 Z2925 57),(R Z3978 u62 62)⟩,⟨(R Z833 u18 18),(R Z2222 u123 123),Z3390,Z4087⟩⟩,⟨⟨Z141,(R u94 (R u90 Z1532 90) 94),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z515,Z1773,(R u101 Z2745 101),Z3921⟩,⟨(R u7 Z716 7),Z2030,(R u57 Z3118 57),(R Z4016 u86 86)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2265,Z3456,Z4105⟩⟩,⟨⟨(R u7 Z306 7),Z1566,(R u57 Z2497 57),Z3787⟩,⟨Z549,Z1850,Z2811,Z3939⟩,⟨Z761,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64),Z4050⟩,⟨Z1151,Z2299,Z3572,(R Z4121 u114 114)⟩⟩,⟨⟨(R u71 Z363 71),Z1602,(R Z2620 u59 59),Z3835⟩,⟨Z599,(R u101 Z1892 101),Z2859,(R Z3958 u62 62)⟩,⟨Z790,(R (R Z2167 u74 74) u122 122),Z3332,Z4068⟩,⟨(R u84 Z1225 84),Z2358,Z3618,(R Z4138 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2409,Z3713⟩,⟨Z453,Z1712,(R u84 Z2692 84),(R Z3902 u86 86)⟩,⟨(R Z675 u30 30),(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4002 u86 86)⟩,⟨Z935,Z2253,Z3427,(R Z4091 u114 114)⟩⟩,⟨⟨Z159,(R u94 (R u90 Z1539 90) 94),Z2466,Z3760⟩,⟨Z523,Z1813,Z2760,Z3925⟩,⟨(R u71 Z733 71),Z2052,(R u121 Z3136 121),Z4037⟩,⟨Z1028,Z2269,Z3477,Z4109⟩⟩,⟨⟨(R u71 Z319 71),Z1584,(R (R Z2537 u81 81) u114 114),Z3806⟩,⟨(R Z568 u44 44),Z1859,Z2821,Z3946⟩,⟨Z770,(R u121 Z2100 121),(R (R Z3258 u123 123) u128 128),Z4056⟩,⟨(R u71 Z1172 71),(R u101 Z2313 101),Z3578,Z4125⟩⟩,⟨⟨(R u71 Z368 71),(R Z1627 u30 30),(R Z2644 u123 123),Z3841⟩,⟨(R Z621 u5 5),Z1905,Z2882,Z3964⟩,⟨Z799,(R (R Z2191 u44 44) u59 59),Z3338,Z4072⟩,⟨(R u57 Z1248 57),Z2368,Z3645,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2420,Z3719⟩,⟨Z496,Z1729,(R u37 Z2716 37),Z3909⟩,⟨(R u94 Z686 94),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4008 u86 86)⟩,⟨(R u84 Z952 84),Z2257,Z3436,Z4096⟩⟩,⟨⟨(R u84 Z187 84),Z1553,(R Z2482 u128 128),Z3775⟩,⟨Z535,Z1819,Z2781,Z3929⟩,⟨(R u71 Z742 71),Z2057,(R u121 Z3143 121),Z4042⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2273,Z3503,Z4113⟩⟩,⟨⟨(R u71 Z328 71),Z1590,(R (R Z2565 u18 18) u58 58),Z3826⟩,⟨(R Z572 u44 44),Z1869,Z2837,Z3950⟩,⟨Z774,Z2117,(R Z3263 u123 123),Z4060⟩,⟨Z1182,Z2329,Z3593,(R Z4129 u62 62)⟩⟩,⟨⟨Z387,(R Z1631 u64 64),Z2648,Z3868⟩,⟨(R Z646 u69 69),(R u37 Z1912 37),Z2888,Z3970⟩,⟨Z803,(R (R Z2195 u44 44) u59 59),Z3352,(R Z4076 u60 60)⟩,⟨Z1341,Z2374,Z3654,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4151 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1364 u59 59),Z2388,Z3670⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1672 1) 37),Z2679,Z3883⟩,⟨Z654,(R u101 Z1936 101),(R Z2911 u128 128),Z3975⟩,⟨Z809,(R Z2219 u123 123),Z3385,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4167 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1499 u89 89),(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z509,(R (R Z1761 u66 66) u114 114),(R u101 Z2738 101),Z3916⟩,⟨(R u7 Z710 7),Z2025,Z3105,(R Z4013 u86 86)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2262,Z3449,Z4102⟩⟩,⟨⟨(R Z270 u5 5),Z1560,Z2488,Z3783⟩,⟨Z545,(R Z1844 u44 44),Z2806,(R Z3935 u62 62)⟩,⟨(R u71 Z751 71),(R u57 Z2067 57),Z3211,(R Z4047 u60 60)⟩,⟨(R (R Z1102 u18 18) u30 30),(R u37 Z2285 37),Z3530,Z4118⟩⟩,⟨⟨(R u7 Z339 7),Z1598,(R Z2615 u59 59),Z3831⟩,⟨(R (R Z596 u74 74) u92 92),(R u37 Z1885 37),Z2855,Z3955⟩,⟨Z785,(R (R Z2143 u44 44) u58 58),Z3327,Z4065⟩,⟨Z1202,Z2342,Z3615,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R Z4155 u60 60) u114 114),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1384,Z2401,Z3708⟩,⟨Z444,(R u101 (R u65 Z1698 65) 101),(R u84 Z2683 84),Z3895⟩,⟨Z663,(R u101 Z1940 101),(R u57 Z2926 57),Z3979⟩,⟨Z917,Z2250,Z3410,Z4088⟩⟩,⟨⟨Z152,(R u94 (R u90 Z1533 90) 94),(R (R Z2461 u44 44) u64 64),Z3757⟩,⟨Z519,Z1787,Z2753,Z3922⟩,⟨(R u7 Z720 7),Z2031,(R u57 Z3123 57),Z4034⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2266,Z3458,Z4106⟩⟩,⟨⟨(R u7 Z315 7),Z1568,(R u57 Z2499 57),Z3789⟩,⟨Z558,Z1852,Z2813,(R Z3941 u86 86)⟩,⟨Z762,(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64),Z4052⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),Z3574,Z4122⟩⟩,⟨⟨(R u71 Z365 71),Z1603,Z2627,Z3837⟩,⟨Z602,(R u101 Z1899 101),Z2862,Z3959⟩,⟨Z791,(R (R Z2168 u74 74) u122 122),Z3333,Z4069⟩,⟨(R u84 Z1226 84),Z2361,Z3619,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4159 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2411,Z3715⟩,⟨Z455,Z1724,(R u84 Z2693 84),Z3905⟩,⟨(R Z676 u30 30),(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),(R Z4004 u86 86)⟩,⟨(R Z940 u20 20),Z2254,Z3432,(R Z4092 u114 114)⟩⟩,⟨⟨(R Z164 u20 20),(R u94 Z1542 94),Z2468,Z3762⟩,⟨Z525,Z1814,Z2765,Z3926⟩,⟨(R u71 Z736 71),Z2054,(R u121 Z3137 121),Z4038⟩,⟨Z1032,Z2270,Z3479,Z4110⟩⟩,⟨⟨(R u71 Z320 71),Z1585,(R Z2562 u58 58),Z3808⟩,⟨(R Z569 u44 44),Z1866,Z2824,Z3947⟩,⟨Z771,(R u121 Z2102 121),(R (R Z3259 u123 123) u128 128),Z4057⟩,⟨(R u71 Z1174 71),(R u101 Z2316 101),Z3579,(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1628 u30 30) u64 64),(R Z2645 u123 123),Z3854⟩,⟨(R Z625 u5 5),(R u37 Z1906 37),(R Z2884 u64 64),Z3965⟩,⟨Z800,(R Z2192 u44 44),Z3339,(R Z4073 u114 114)⟩,⟨(R u57 Z1250 57),Z2369,Z3651,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4163 u62 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1461,Z2427,Z3721⟩,⟨Z497,Z1730,(R u37 Z2719 37),Z3910⟩,⟨(R u94 Z688 94),(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4009 u86 86)⟩,⟨Z961,Z2258,Z3437,(R Z4097 u60 60)⟩⟩,⟨⟨(R Z189 u66 66),Z1554,(R Z2484 u128 128),Z3776⟩,⟨Z538,Z1831,Z2793,Z3930⟩,⟨(R u71 Z745 71),Z2059,(R u121 Z3144 121),Z4043⟩,⟨Z1079,Z2274,Z3505,Z4114⟩⟩,⟨⟨(R u71 Z330 71),Z1592,(R (R Z2566 u18 18) u58 58),Z3827⟩,⟨Z579,Z1870,Z2839,Z3951⟩,⟨Z775,(R (R Z2138 u44 44) u58 58),Z3319,Z4061⟩,⟨Z1184,Z2330,Z3595,Z4131⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1632 u30 30) u64 64),Z2650,Z3875⟩,⟨(R Z649 u69 69),(R u37 Z1913 37),(R Z2906 u128 128),Z3971⟩,⟨Z805,(R Z2196 u59 59),Z3353,(R Z4077 u62 62)⟩,⟨Z1346,Z2377,Z3656,(R Z4147 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1365 u59 59),Z2389,Z3689⟩,⟨(R u65 Z428 65),(R u37 (R u1 Z1677 1) 37),(R u84 Z2680 84),Z3884⟩,⟨Z656,(R u101 Z1937 101),(R u57 Z2923 57),Z3976⟩,⟨Z810,(R Z2220 u123 123),Z3386,Z4085⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 (R u90 Z1527 90) 94),(R Z2457 u44 44),Z3753⟩,⟨Z512,(R (R Z1763 u66 66) u114 114),(R u101 Z2740 101),Z3919⟩,⟨(R u7 Z713 7),Z2028,(R u57 Z3116 57),(R (R Z4014 u60 60) u86 86)⟩,⟨(R u84 Z1003 84),Z2263,Z3452,Z4103⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1562,(R u57 Z2490 57),Z3784⟩,⟨Z546,Z1846,Z2807,(R Z3936 u62 62)⟩,⟨Z758,(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64),(R Z4048 u62 62)⟩,⟨Z1129,(R u37 Z2291 37),Z3534,Z4119⟩⟩,⟨⟨(R u7 Z340 7),Z1600,(R Z2616 u59 59),Z3832⟩,⟨(R Z597 u92 92),(R u37 (R Z1888 u5 5) 37),Z2856,Z3956⟩,⟨Z787,(R Z2164 u122 122),Z3328,Z4066⟩,⟨(R u84 Z1213 84),Z2344,Z3616,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4156 u62 62) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1388 u89 89) u92 92),Z2404,Z3710⟩,⟨Z447,(R u101 (R u65 Z1703 65) 101),Z2690,Z3896⟩,⟨Z665,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),(R Z4000 u86 86)⟩,⟨Z930,Z2251,Z3424,Z4089⟩⟩,⟨⟨Z154,(R u94 Z1536 94),Z2462,Z3758⟩,⟨Z520,Z1791,Z2754,Z3923⟩,⟨(R u7 Z723 7),Z2034,(R u57 Z3124 57),Z4035⟩,⟨(R (R u84 Z1021 84) u92 92),Z2267,Z3463,Z4107⟩⟩,⟨⟨(R u7 Z316 7),Z1569,(R u57 Z2503 57),Z3791⟩,⟨Z560,Z1855,Z2815,Z3944⟩,⟨Z764,(R u121 Z2093 121),(R Z3237 u59 59),Z4053⟩,⟨(R u71 Z1165 71),(R u101 Z2307 101),Z3575,Z4123⟩⟩,⟨⟨(R u71 Z366 71),Z1606,(R Z2641 u123 123),Z3839⟩,⟨Z605,(R u101 Z1901 101),(R Z2880 u64 64),(R Z3961 u86 86)⟩,⟨Z795,Z2170,Z3335,Z4070⟩,⟨(R u84 Z1227 84),Z2362,Z3620,Z4140⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),(R Z4160 u62 62),(R Z61 u18 18),(R Z61 u18 18)⟩,(R (R Z1392 u92 92) u123 123),Z2414,Z3716⟩,⟨Z458,Z1726,Z2700,Z3906⟩,⟨(R Z678 u30 30),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),(R Z4005 u86 86)⟩,⟨(R u84 Z948 84),Z2255,Z3433,Z4093⟩⟩,⟨⟨(R u84 Z184 84),(R u94 (R u90 Z1545 90) 94),Z2470,Z3763⟩,⟨Z529,Z1817,Z2766,(R Z3927 u114 114)⟩,⟨(R u71 Z739 71),Z2055,(R u121 Z3138 121),Z4040⟩,⟨(R Z1046 u5 5),Z2271,Z3500,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),Z1586,(R (R Z2563 u18 18) u58 58),Z3823⟩,⟨(R Z570 u44 44),Z1867,Z2829,Z3948⟩,⟨Z772,(R u121 Z2106 121),(R (R Z3260 u123 123) u128 128),Z4058⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3582,(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1629 u30 30) u64 64),(R Z2646 u123 123),Z3861⟩,⟨Z626,(R u37 Z1907 37),(R Z2885 u64 64),Z3967⟩,⟨Z801,(R (R Z2193 u44 44) u59 59),Z3341,Z4074⟩,⟨(R u57 Z1253 57),Z2372,Z3652,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4164,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1469 u30 30),Z2430,Z3722⟩,⟨Z499,Z1732,Z2722,Z3912⟩,⟨(R u94 Z694 94),Z2011,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4010 u86 86)⟩,⟨(R Z969 u81 81),Z2259,Z3439,(R Z4098 u60 60)⟩⟩,⟨⟨Z261,Z1557,(R Z2485 u128 128),Z3778⟩,⟨Z540,(R Z1839 u44 44),(R (R Z2801 u86 86) u114 114),Z3932⟩,⟨(R u71 Z746 71),Z2060,(R u121 Z3149 121),(R Z4044 u114 114)⟩,⟨Z1092,Z2275,Z3506,Z4115⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1594,(R (R Z2567 u18 18) u58 58),Z3828⟩,⟨Z581,(R u37 Z1873 37),Z2841,Z3952⟩,⟨Z776,(R (R Z2140 u44 44) u58 58),Z3320,(R Z4062 u60 60)⟩,⟨Z1191,Z2333,Z3596,Z4132⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1657 u92 92) u128 128),Z2653,Z3880⟩,⟨(R Z651 u69 69),(R u101 Z1932 101),(R Z2907 u128 128),Z3972⟩,⟨Z806,Z2203,Z3373,Z4078⟩,⟨Z1347,Z2382,Z3658,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4153 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1366 u59 59),Z2392,Z3690⟩,⟨(R (R Z436 u74 74) u89 89),(R u37 (R u1 Z1678 1) 37),Z2681,Z3885⟩,⟨Z659,(R u101 Z1938 101),(R u57 Z2924 57),(R Z3977 u60 60)⟩,⟨(R u1 Z823 1),(R Z2221 u123 123),Z3388,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1530 94),(R (R Z2458 u44 44) u64 64),Z3755⟩,⟨Z514,Z1765,(R u101 Z2742 101),Z3920⟩,⟨(R u7 Z714 7),Z2029,(R u57 Z3117 57),(R (R Z4015 u62 62) u86 86)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2264,Z3454,Z4104⟩⟩,⟨⟨(R u7 Z304 7),Z1565,(R u57 Z2493 57),Z3786⟩,⟨Z548,Z1849,Z2808,Z3938⟩,⟨Z759,(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64),Z4049⟩,⟨(R u7 Z1148 7),(R u37 Z2294 37),Z3540,(R Z4120 u114 114)⟩⟩,⟨⟨(R u7 Z341 7),Z1601,(R Z2618 u59 59),Z3833⟩,⟨(R (R Z598 u74 74) u92 92),(R u101 Z1891 101),Z2858,(R Z3957 u60 60)⟩,⟨Z788,(R (R Z2166 u74 74) u122 122),Z3331,Z4067⟩,⟨(R u84 Z1215 84),Z2347,Z3617,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4157 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2408,Z3712⟩,⟨Z451,(R u101 (R u65 Z1704 65) 101),(R u84 Z2691 84),Z3898⟩,⟨(R Z673 u30 30),(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),(R Z4001 u86 86)⟩,⟨Z932,Z2252,Z3425,Z4090⟩⟩,⟨⟨Z156,(R u94 (R u90 Z1538 90) 94),Z2463,Z3759⟩,⟨Z522,Z1799,Z2757,Z3924⟩,⟨Z728,Z2051,(R u121 Z3132 121),Z4036⟩,⟨Z1025,Z2268,Z3465,(R Z4108 u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1583,(R u121 Z2525 121),Z3805⟩,⟨Z563,Z1858,Z2817,Z3945⟩,⟨Z768,(R u121 Z2096 121),Z3257,Z4055⟩,⟨(R u71 Z1171 71),(R u101 Z2310 101),Z3577,Z4124⟩⟩,⟨⟨(R u71 Z367 71),Z1623,(R Z2642 u123 123),Z3840⟩,⟨Z609,(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),Z3963⟩,⟨Z798,Z2188,Z3337,Z4071⟩,⟨(R Z1232 u86 86),Z2367,Z3635,(R Z4141 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4161,Z88,Z88⟩,Z1400,Z2418,Z3718⟩,⟨Z493,Z1728,(R u37 Z2712 37),Z3908⟩,⟨(R u94 Z681 94),(R u101 (R u71 Z1997 71) 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4006 u86 86)⟩,⟨(R u84 Z950 84),Z2256,Z3434,Z4094⟩⟩,⟨⟨(R u84 Z186 84),(R u94 (R Z1550 u86 86) 94),Z2472,Z3764⟩,⟨Z531,Z1818,Z2772,(R Z3928 u114 114)⟩,⟨(R u71 Z740 71),Z2056,(R u121 Z3142 121),Z4041⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2272,Z3501,(R Z4112 u62 62)⟩⟩,⟨⟨(R u71 Z327 71),Z1589,(R Z2564 u18 18),Z3825⟩,⟨(R Z571 u44 44),Z1868,Z2834,Z3949⟩,⟨Z773,Z2112,(R (R Z3262 u123 123) u128 128),(R Z4059 u114 114)⟩,⟨Z1177,Z2325,Z3589,(R Z4128 u62 62)⟩⟩,⟨⟨Z386,(R (R Z1630 u30 30) u64 64),Z2647,Z3866⟩,⟨Z638,(R u37 Z1910 37),Z2886,Z3968⟩,⟨Z802,(R (R Z2194 u44 44) u59 59),Z3351,Z4075⟩,⟨(R u57 Z1254 57),Z2373,Z3653,(R Z4145 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4165 u60 60) u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1470 u30 30),Z2432,Z3724⟩,⟨Z500,Z1737,(R u101 Z2729 101),Z3913⟩,⟨(R Z700 u74 74),Z2022,(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z4011 u86 86) u114 114)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2260,Z3443,(R Z4099 u62 62)⟩⟩,⟨⟨Z264,Z1558,(R Z2486 u128 128),Z3780⟩,⟨Z541,(R Z1842 u44 44),(R (R Z2802 u86 86) u114 114),(R Z3933 u60 60)⟩,⟨(R u71 Z748 71),Z2061,(R u94 Z3204 94),Z4045⟩,⟨(R (R Z1097 u18 18) u30 30),Z2276,Z3519,Z4116⟩⟩,⟨⟨Z334,Z1595,Z2594,Z3829⟩,⟨(R (R Z593 u74 74) u92 92),(R u37 Z1879 37),Z2843,Z3953⟩,⟨Z777,(R (R Z2141 u44 44) u58 58),Z3321,(R Z4063 u62 62)⟩,⟨Z1196,Z2336,Z3613,Z4133⟩⟩,⟨⟨(R u1 Z398 1),Z1659,Z2659,Z3881⟩,⟨Z652,(R u101 Z1933 101),(R Z2909 u128 128),Z3973⟩,⟨Z807,Z2207,Z3382,Z4079⟩,⟨Z1349,Z2383,Z3663,Z4149⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
