import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2479467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (lf 88521357631641) (lf 17114259631) (lf 53332690051105)) (node (node (lf 918828892453732493) (lf 125355600674856) (lf 918828892453732493) (lf 918828892453732493)) (lf 56628540203047) (lf 43985364615176) (lf 131407143297191)) (node (lf 702645114753925252) (lf 216197523944275980) (lf 50583239802948) (lf 1007699)) (node (lf 120409073885339) (lf 12550824083) (lf 1810525) (lf 572024230805094494))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624741008) (lf 17248559281) (lf 9445746397715736690848)) (node (node (lf 5436219409) (lf 1753174) (lf 5436219409) (lf 5436219409)) (lf 1035927981531660455) (lf 6241787981) (lf 8255299691)) (node (lf 10256777031044749778962) (lf 3154468903) (lf 9003002017000365523092) (lf 1108019663920054450)) (node (lf 51131384569877) (lf 9076626847213796245654) (lf 68725718491165) (lf 141304291885280))) (node (node (node (lf 40133852274697) (lf 3277149) (lf 40133852274697) (lf 40133852274697)) (lf 12013887651) (lf 11953940561512800755716) (lf 1053968771944571042)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 128105521160329) (lf 6510223437) (lf 139104127393965)) (node (lf 18143619768341) (lf 4362477615) (lf 9076770979996205891734) (lf 17114783975)) (node (lf 6375596059) (lf 12550824091) (lf 121510330736797) (lf 3227913))) (node (node (node (lf 900812294115631236) (lf 3219847) (lf 900812294115631236) (lf 900812294115631236)) (lf 95119098552453) (lf 1630279) (lf 9003074083391570215076)) (node (node (lf 15944596496403) (lf 139653010145376) (lf 15944596496403) (lf 15944596496403)) (lf 96218878664867) (lf 5704933395) (lf 140203773485287)) (node (lf 7969714099905612644488) (lf 97318390276241) (lf 1008925627905540248) (lf 8389607516)) (node (lf 35736342749209) (lf 11658900734477227884572) (lf 12913153249393756520478) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 1144019870683611294) (lf 53332622934048)) (node (node (lf 385055) (lf 1409068) (lf 385055) (lf 385055)) (lf 96218610196643) (lf 7969930299079227113608) (lf 9076843046387410583718)) (node (lf 954848893111279748) (lf 130304007577765) (lf 50583239688212) (lf 679987)) (node (lf 981871590655615122) (lf 30239925518358) (lf 68725718605909) (lf 69826908110942))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (lf 6644080675) (lf 141300197630113) (lf 7181475939)) (node (node (lf 11879456909) (lf 2064508) (lf 11879456909) (lf 11879456909)) (lf 22542605918217) (lf 14832771277) (lf 16040960235)) (node (lf 118207768879251) (lf 1450159) (lf 52232641372183) (lf 138554908639444)) (node (lf 121506572230797) (lf 106115288604825) (lf 139103322218715) (lf 3162371))) (node (node (node (lf 9740205143287027277828) (lf 3277151) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 24741763391523) (lf 125908377215173) (lf 6778798116)) (node (node (lf 3025491222364862709779) (lf 116561655005256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560118005452542083208) (lf 6510223377) (lf 1135037413527748780)) (node (lf 17593863946260) (lf 35737416605713) (lf 119311441764553) (lf 16577781943)) (node (lf 10805829783) (lf 35738222026797) (lf 8265136760400524181660) (lf 3162383))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 774711505958748292) (lf 179227241136199) (lf 61029808136231)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 129205167038635) (lf 14430150867) (lf 139654017630382)) (node (lf 7969822190145161560200) (lf 864788446912512144) (lf 6241869907) (lf 8389361724)) (node (lf 35736342732825) (lf 12953542815) (lf 140202833862875) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (lf 106113677893777) (lf 4362567728) (lf 141302345490649)) (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (lf 127005338443943) (lf 8560262142083443753096) (lf 128108608659625)) (node (lf 47830433718291) (lf 8707655931444491223180) (lf 117112149942421) (lf 2007251)) (node (lf 15944730714125) (lf 64874877337622) (lf 68725987057749) (lf 17249067231))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (lf 3615787041520735256611) (lf 55530505183301) (lf 7181459491)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 216195324652584968) (lf 15906480325) (lf 15772442795)) (node (lf 100615985488019) (lf 16040452267) (lf 531476438915268630) (lf 974935)) (node (lf 990879889489084556) (lf 105565532782744) (lf 139103053766813) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (lf 55528357437477) (lf 117111747289221) (lf 125909316706469)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 32438747504683) (lf 123709085556881) (lf 7449960495)) (node (lf 88520954929301) (lf 4362477609) (lf 119311441666201) (lf 8389615707)) (node (lf 14966579355) (lf 68723570860077) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 15436792007) (lf 531485236082032678)) (node (lf 10182981046450943836164) (lf 837765199746654370) (lf 14430134419) (lf 7382630448)) (node (lf 50031738724379) (lf 3691405347) (lf 4501428942933745877018) (lf 139104664527069)) (node (lf 53330676293661) (lf 17114341559) (lf 140202699612319) (lf 3326241)))) (node (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (lf 123705863905425) (lf 35738154827808) (lf 9445746397716005191888)) (node (node (lf 3288473609) (lf 1523770) (lf 3288473609) (lf 3288473609)) (lf 127005875298467) (lf 1925339) (lf 128108541313192)) (node (lf 30238650327059) (lf 1433647) (lf 9003002018649834406084) (lf 2023603)) (node (lf 33537319477269) (lf 12282388647) (lf 68725987057693) (lf 141304359002337))) (node (node (node (lf 22541666164741) (lf 3244369) (lf 22541666164741) (lf 22541666164741)) (lf 15235063971) (lf 55530236715013) (lf 15369789603)) (node (node (lf 7674638256168252833928) (lf 109963645616186) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716705222823) (lf 8707854109071898083468) (lf 139104127639725)) (node (lf 963857191877664914) (lf 1450033) (lf 122609976533143) (lf 8523800631)) (node (lf 2214846491) (lf 549472143847866394) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (lf 10773348923200854310916) (lf 954875284611965060) (lf 9003074085041039229124)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (lf 10994520702001000833058) (lf 123159329734800) (lf 69826438324327)) (node (lf 119309428007061) (lf 97318524526761) (lf 123709622395033) (lf 8523833403)) (node (lf 1318945) (lf 68723839311901) (lf 69825498701855) (lf 3277077))) (node (node (node (lf 112710479093893) (lf 100066832859176) (lf 112710479093893) (lf 112710479093893)) (lf 56628003282983) (lf 44535120437257) (lf 131407277777063)) (node (lf 86321931657349) (lf 1417261) (lf 51132995625029) (lf 974947)) (node (lf 102815008792731) (lf 12550856883) (lf 14967070931) (lf 140754468831452)) (node (lf 53330676293649) (lf 12550856863) (lf 1144037465621446814) (lf 3326245))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (lf 123705863954589) (lf 17114259615) (lf 53332689952801)) (node (node (lf 918828892453707908) (lf 126455112319016) (lf 918828892453707908) (lf 918828892453707908)) (lf 10846928735012546469922) (lf 128107668906183) (lf 9076870068535266394310)) (node (lf 954848893111279762) (lf 270240719472721932) (lf 50583239802900) (lf 1007667)) (node (lf 102815008776339) (lf 837769598262853778) (lf 53332555817045) (lf 69827176611950))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 17248559265) (lf 9445746396616225063072)) (node (node (lf 2951695242168969035784) (lf 1835104) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1035927981531652258) (lf 6241755205) (lf 7449960491)) (node (lf 10256777044239291965458) (lf 7449468971) (lf 9003002018649834291348) (lf 16980549861)) (node (lf 3394471143134332141580) (lf 106115288719529) (lf 105180088500219139439820828) (lf 141304291885248))) (node (node (node (lf 40134926016521) (lf 3162463) (lf 40134926016521) (lf 40134926016521)) (lf 15235113123) (lf 11953940565911115702276) (lf 1876069)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 6789194545579406164104) (lf 6510223433) (lf 1135037413930598604)) (node (lf 13745439023113) (lf 35737416605737) (lf 9076798002144061472918) (lf 17114783959)) (node (lf 6375596055) (lf 12550758555) (lf 139103053717661) (lf 3326217))) (node (node (node (lf 1155085) (lf 1245208) (lf 1155085) (lf 1155085)) (lf 125905692598437) (lf 56630687899719) (lf 9003074085041038983332)) (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 102816082665643) (lf 6107619411) (lf 140203773452463)) (node (lf 7969822190145161576596) (lf 106114751766673) (lf 1008925627771322520) (lf 8389607484)) (node (lf 53328528793625) (lf 11658900736126696652828) (lf 12913288357932669026334) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 1144016572148727966) (lf 53332622835744)) (node (node (lf 148437157003280) (lf 102266124582956) (lf 148437157003280) (lf 148437157003280)) (lf 100616656707747) (lf 8560226109437932765320) (lf 9076870068535266164902)) (node (lf 1237015) (lf 130303739076749) (lf 121510599237843) (lf 549504032302579762)) (node (lf 981886983952629915) (lf 64874877435942) (lf 51133398294557) (lf 17249067255))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (lf 2886000675) (lf 1153027619828400288) (lf 6778806307)) (node (node (lf 14026940557) (lf 2080894) (lf 14026940557) (lf 14026940557)) (lf 26940786663433) (lf 15906513101) (lf 15906726115)) (node (lf 100615985504407) (lf 16040468655) (lf 531476438915366982) (lf 2023543)) (node (lf 720662262378037388) (lf 105565532897448) (lf 123709890977949) (lf 3187075))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 55528088969251) (lf 117111478853765) (lf 55531914428452)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034123400) (lf 12396644407632368042000) (lf 1957999)) (node (lf 13745371906056) (lf 4362477613) (lf 119311441764505) (lf 16577650871)) (node (lf 1319071) (lf 35738222026781) (lf 9298167940976811278492) (lf 3211535))) (node (node (node (lf 9887797121270329483268) (lf 1277980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1026915284316102818) (lf 127008023060679) (lf 531485236082262086)) (node (node (lf 46730922074117) (lf 139653412798566) (lf 46730922074117) (lf 46730922074117)) (lf 129204361715875) (lf 14698586323) (lf 7449747505)) (node (lf 1269787) (lf 864788446778294416) (lf 6241869851) (lf 141304224719085)) (node (lf 53328528777241) (lf 17114341563) (lf 140202833862871) (lf 3326235)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 4362567712) (lf 123709890961617)) (node (node (lf 11678236816) (lf 125355869110316) (lf 11678236816) (lf 11678236816)) (lf 127005875314855) (lf 181426532859980) (lf 128108608430249)) (node (lf 30238650343447) (lf 1062946280693907596) (lf 134704738771093) (lf 2007219)) (node (lf 51129237069845) (lf 531454995955236886) (lf 53332555767837) (lf 17114783967))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11208532131) (lf 42336097181701) (lf 13060772241828668530722)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 22542538801160) (lf 13758931085) (lf 1071986469458690218)) (node (lf 118209782145171) (lf 1433767) (lf 122610110881991) (lf 974903)) (node (lf 990878240020267148) (lf 1531963) (lf 123709890928845) (lf 3260675))) (node (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (lf 55528088969221) (lf 125907840311429) (lf 134706081112293)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 32438613270563) (lf 123709085524113) (lf 8523735143)) (node (lf 84122774184073) (lf 3288670225) (lf 123709622493385) (lf 8389615675)) (node (lf 1302679) (lf 68723570860061) (lf 53332690034719) (lf 3326223))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 25841275035683) (lf 1646665) (lf 131407277777123)) (node (lf 86321931657363) (lf 1053937981860438178) (lf 14698569875) (lf 7382630448)) (node (lf 10404368998033204142098) (lf 3691405331) (lf 14967087323) (lf 1153060609204256988)) (node (lf 35736342700049) (lf 17114341551) (lf 140202699579551) (lf 3178789)))) (node (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (lf 123708011454617) (lf 12953526449) (lf 8302034753247350751392)) (node (node (lf 5435957257) (lf 1572928) (lf 5435957257) (lf 5435957257)) (lf 127005875364007) (lf 15705260236) (lf 128108407095464)) (node (lf 47832446984211) (lf 3288719403) (lf 8117540287063797563540) (lf 1859795)) (node (lf 51129505521685) (lf 12282388631) (lf 68725718556749) (lf 141304359002305))) (node (node (node (lf 40133852209157) (lf 3342673) (lf 40133852209157) (lf 40133852209157)) (lf 11476983971) (lf 55531042086981) (lf 15772475619)) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 128104984289447) (lf 1712209) (lf 139104127590605)) (node (lf 963870386419859607) (lf 3288719405) (lf 9076798002144061571270) (lf 7986798679)) (node (lf 2214846487) (lf 549472143847800858) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (lf 95119098552483) (lf 1026932878649892996) (lf 9003074085041039229092)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 10994736874783114616866) (lf 1728595) (lf 69826438324271)) (node (lf 119309428072601) (lf 106114751783085) (lf 1008925627905638600) (lf 8255266875)) (node (lf 18144022470681) (lf 68723570745373) (lf 69825364451415) (lf 3326229))) (node (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 43985364631620) (lf 128108608413863)) (node (lf 117108525703317) (lf 33538393350181) (lf 51132995624981) (lf 974931)) (node (lf 120407194837147) (lf 12282388643) (lf 14967070875) (lf 139104597410012)) (node (lf 87045020344130017658339344) (lf 17114292407) (lf 1144036915530088606) (lf 3211559))))) (node (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (lf 106113677910169) (lf 864793395251757214) (lf 53332555735073)) (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 10847144907794660253730) (lf 114912455598217) (lf 9076870068535266394278)) (node (lf 954846693886673028) (lf 270242368941490188) (lf 46734747664404) (lf 811091)) (node (lf 120409073868947) (lf 1499191) (lf 68725987057755) (lf 69827176611934))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (lf 2617548835) (lf 141300197695665) (lf 1859683)) (node (node (lf 9731940489) (lf 1867876) (lf 9731940489) (lf 9731940489)) (lf 1384489) (lf 414375151351136268) (lf 7181459499)) (node (lf 87421443301523) (lf 7449468967) (lf 1761367) (lf 16980549845)) (node (lf 86322065875085) (lf 106115288719513) (lf 105181121531399715726917660) (lf 141304291655872))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (lf 8338730055520019054755) (lf 117111747322053) (lf 55531981545509)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 53331750363153) (lf 1135037413930598572)) (node (lf 18143619768329) (lf 26941055115281) (lf 9076798001593970114710) (lf 17114783927)) (node (lf 423355959239458838) (lf 102816351084699) (lf 139103053652125) (lf 3178765))) (node (node (node (lf 24740957888517) (lf 109961363914776) (lf 24740957888517) (lf 24740957888517)) (lf 125905424130181) (lf 179226167279687) (lf 1892455)) (node (node (lf 46731190509587) (lf 138553766936676) (lf 46731190509587) (lf 46731190509587)) (lf 102815948431523) (lf 5839151123) (lf 131407344877742)) (node (lf 7969822186296669536392) (lf 106114751733905) (lf 1794139) (lf 68727664771132)) (node (lf 53330676293663) (lf 12953542839) (lf 12913288357382577635358) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 1581121) (lf 53332488618016)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (lf 127004935774371) (lf 8560262138234951729288) (lf 9076870067985174806694)) (node (lf 17044108140563) (lf 792728653582860428) (lf 119311307530437) (lf 2023669)) (node (lf 981886983952621714) (lf 64874877435926) (lf 68725718605853) (lf 141304358887647))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (lf 6644097059) (lf 1613893) (lf 7181492323)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 26940786647049) (lf 14027432077) (lf 15906726059)) (node (lf 118208171548823) (lf 11745452199) (lf 531476438915366934) (lf 1040503)) (node (lf 8117288054694580748428) (lf 105565532897432) (lf 139103053766869) (lf 3195139))) (node (node (node (lf 84122371432581) (lf 3342687) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404707) (lf 125907571875973) (lf 6778552356)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034107016) (lf 123709085556937) (lf 7449960551)) (node (lf 17593863946248) (lf 3288702993) (lf 123709622509769) (lf 8523849851)) (node (lf 10671579287) (lf 68723839311931) (lf 1826911) (lf 3244303))) (node (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (lf 1026913085091496068) (lf 14362935495) (lf 531485236082262054)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 129205167055019) (lf 14295916691) (lf 901200)) (node (lf 32437673631771) (lf 1466419) (lf 6376087635) (lf 141304224719069)) (node (lf 35736342732817) (lf 12953510063) (lf 140202833862815) (lf 3178785)))) (node (node (node (node (lf 2483101701) (lf 3309885) (lf 2483101701) (lf 2483101701)) (lf 123708011454621) (lf 35738154827808) (lf 141302345441489)) (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (lf 100617059360931) (lf 1794253) (lf 128108474212521)) (node (lf 47830836387863) (lf 1062944631225090188) (lf 134705007206597) (lf 2023651)) (node (lf 51131384569883) (lf 12416639143) (lf 68725987057741) (lf 17114718431))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 11476967587) (lf 55531042054213) (lf 15504023779)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 26391030841352) (lf 15906611405) (lf 139104127639781)) (node (lf 118209782210711) (lf 16040452263) (lf 122610110881943) (lf 8523800679)) (node (lf 990879889489035404) (lf 270248416591036442) (lf 139103322218709) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 110512261111941) (lf 110512261111941)) (lf 55528357404677) (lf 125908377182341) (lf 130307766132933)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 58827831877675) (lf 123159329734856) (lf 7449927727)) (node (lf 119307817394327) (lf 4362477585) (lf 123709622493337) (lf 8523833451)) (node (lf 14966579351) (lf 35738221912093) (lf 69825498701911) (lf 3195157))) (node (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 30239321546787) (lf 44535120453701) (lf 135805726957799)) (node (lf 117108257235091) (lf 1053944579064430763) (lf 981902380739747986) (lf 655408)) (node (lf 10404369013426501156891) (lf 3959840803) (lf 14832853203) (lf 140754468897004)) (node (lf 53328528744465) (lf 17114341535) (lf 1008928926708973726) (lf 3227941)))) (node (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (lf 123708011454609) (lf 12953526433) (lf 9445746397716005191840)) (node (node (lf 3288604689) (lf 1638472) (lf 3288604689) (lf 3288604689)) (lf 819750800968704162) (lf 1679437) (lf 1925227)) (node (lf 47832447049751) (lf 3288719399) (lf 9003002018649834406036) (lf 1859763)) (node (lf 51129505521677) (lf 12282290327) (lf 51132995575837) (lf 141304358772929))) (node (node (node (lf 40134925950981) (lf 3227987) (lf 40134925950981) (lf 40134925950981)) (lf 12013854883) (lf 55531042021381) (lf 15504007331)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 101716168319113) (lf 53331750395977) (lf 139104127590573)) (node (lf 963870386419851410) (lf 35737416622121) (lf 8191327264458147414166) (lf 7986798647)) (node (lf 6375612447) (lf 4501275802401721630746) (lf 139103322218653) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 125905424130211) (lf 1026937276696404100) (lf 8707908163813707907236)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10994736881380318609451) (lf 5839167571) (lf 69826438291503)) (node (lf 119309428007049) (lf 106114751783081) (lf 1008925627905638552) (lf 8255135803)) (node (lf 35736342749213) (lf 11658630518499585654812) (lf 69825364451359) (lf 3211543))) (node (node (node (lf 918820095555379332) (lf 116559507521576) (lf 918820095555379332) (lf 918820095555379332)) (lf 30239724199971) (lf 40136872591368) (lf 131407143526599)) (node (lf 117108257235077) (lf 2213825486369090469900) (lf 46734814781461) (lf 974899)) (node (lf 102814874558611) (lf 12282388627) (lf 14698569883) (lf 2089087)) (node (lf 87046200935750735069642768) (lf 17114292399) (lf 1843297) (lf 3227943))))) (node (node (node (node (node (lf 141839281831940) (lf 3260715) (lf 141839281831940) (lf 141839281831940)) (lf 123705863954585) (lf 1144019870952046750) (lf 53332622934096)) (node (node (lf 385041) (lf 139649252048936) (lf 385041) (lf 385041)) (lf 10847144912193109418018) (lf 8560262142083443769540) (lf 8781695141208057757862)) (node (lf 954848892909928580) (lf 95119232770189) (lf 414377900465750036) (lf 811059)) (node (lf 837756402579759250) (lf 30239992635415) (lf 53332555816989) (lf 69827176546398))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (lf 2885984291) (lf 141300197695649) (lf 6913040483)) (node (node (lf 10805715085) (lf 1884262) (lf 10805715085) (lf 10805715085)) (lf 26940786663461) (lf 14027432133) (lf 549499634860179498)) (node (lf 100615582834835) (lf 11879702695) (lf 52232641470535) (lf 16443547861)) (node (lf 121506572230805) (lf 101717107875993) (lf 123709890978005) (lf 141304157438144))) (node (node (node (lf 9740061028098951421956) (lf 3244383) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1351717) (lf 125907840344261) (lf 6778798148)) (node (node (lf 5570224147) (lf 138551351017536) (lf 5570224147) (lf 5570224147)) (lf 8560081976655523119240) (lf 5436416017) (lf 1067481769849749676)) (node (lf 18143619751945) (lf 3288703017) (lf 123709622509781) (lf 16577781975)) (node (lf 10805829787) (lf 102816283967642) (lf 9298167940976811344076) (lf 3244301))) (node (node (node (lf 42334217805837) (lf 92369446043676) (lf 42334217805837) (lf 42334217805837)) (lf 125905692565637) (lf 179227241021511) (lf 61029808365639)) (node (node (lf 15944596496389) (lf 139653278580836) (lf 15944596496389) (lf 15944596496389)) (lf 129204227498147) (lf 12470404365078758055954) (lf 139654017663150)) (node (lf 7969822190145161576584) (lf 864788446912544936) (lf 6376104027) (lf 68727664771132)) (node (lf 18143888220177) (lf 12953542831) (lf 123710025195735) (lf 3244315)))) (node (node (node (node (lf 10872832132) (lf 3195197) (lf 10872832132) (lf 10872832132)) (lf 123705863938201) (lf 35738221944865) (lf 123710025212113)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (lf 100617059377319) (lf 8560262142083443769480) (lf 128108608659657)) (node (lf 30238247673875) (lf 1062946280693907620) (lf 121510330785989) (lf 2007267)) (node (lf 1286173) (lf 531454995955236886) (lf 53332555767885) (lf 17249067247))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (lf 6644129827) (lf 46734412161093) (lf 6913024035)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 26391030841380) (lf 14832738501) (lf 16040943787)) (node (lf 118209782161559) (lf 1433771) (lf 531472590289027094) (lf 974951)) (node (lf 990879889489084564) (lf 101717040758936) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (lf 24741763391493) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 1400875) (lf 114912724066449) (lf 8523735147)) (node (lf 17593863929864) (lf 35737416572945) (lf 123709622509721) (lf 8389615723)) (node (lf 1302683) (lf 33539064438813) (lf 53332690034775) (lf 3260687))) (node (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (lf 1026915284316102788) (lf 15436677319) (lf 531481387455791142)) (node (lf 10182728842672787832836) (lf 129205167022243) (lf 14698602707) (lf 901168)) (node (lf 32437539397651) (lf 3959873587) (lf 6376087579) (lf 141304224653533)) (node (lf 53328528777233) (lf 12953510047) (lf 140202699612375) (lf 3211553)))) (node (node (node (node (lf 4630585349) (lf 3326269) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 4362469408) (lf 141302345441441)) (node (node (lf 2214731785) (lf 1490998) (lf 2214731785) (lf 2214731785)) (lf 127005338427555) (lf 1925325) (lf 128108541542600)) (node (lf 47832447000599) (lf 1062946280693858444) (lf 121510330671253) (lf 2023635)) (node (lf 18143888187405) (lf 12416639127) (lf 53332555702301) (lf 1153061708850118878))) (node (node (node (lf 22541129293829) (lf 3211601) (lf 22541129293829) (lf 22541129293829)) (lf 12013838499) (lf 46734143692805) (lf 15772459235)) (node (node (lf 14027202705) (lf 138550679928886) (lf 14027202705) (lf 14027202705)) (lf 26391030824968) (lf 14832738445) (lf 130307900350637)) (node (lf 819742003801809042) (lf 1958063) (lf 118211661586583) (lf 8523800663)) (node (lf 1302559) (lf 549472143847866410) (lf 123709890928797) (lf 3293443))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 10773096719422698307588) (lf 1026937276964864197) (lf 134706081079493)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (lf 58827831861283) (lf 114912656949392) (lf 8523735087)) (node (lf 101715094446217) (lf 91880723694654925561987088) (lf 119311307448473) (lf 8523833435)) (node (lf 1826975) (lf 68723839311917) (lf 53332690001951) (lf 3227925))) (node (node (node (lf 95118293049477) (lf 1376296) (lf 95118293049477) (lf 95118293049477)) (lf 30239724216359) (lf 44535120453641) (lf 131407277777095)) (node (lf 117108525670547) (lf 1053944579064422562) (lf 1744981) (lf 1007735)) (node (lf 87421711769747) (lf 3959840787) (lf 14832853147) (lf 140754468896988)) (node (lf 53330676293657) (lf 12550856879) (lf 1144037465621479582) (lf 3309861)))) (node (node (node (node (lf 2508919334607006007301) (lf 3227973) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8265006124671624773776) (lf 17248559289) (lf 9445746397716005126304)) (node (node (lf 5436088337) (lf 1736788) (lf 5436088337) (lf 5436088337)) (lf 1035923583082487970) (lf 5436448837) (lf 7449960547)) (node (lf 10256632915856673923090) (lf 7449485359) (lf 9002984002601856041108) (lf 1728691)) (node (lf 51131384602653) (lf 16577388695) (lf 68725718556701) (lf 141304224555201))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 22541666230281) (lf 22541666230281)) (lf 15235080355) (lf 11953868503918762827780) (lf 15772442787)) (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (lf 128105521160357) (lf 5436448841) (lf 130307497500845)) (node (lf 1253401) (lf 3288719401) (lf 9076798002144061571222) (lf 7986667575)) (node (lf 2080595991) (lf 549471593488007194) (lf 139103053717709) (lf 3211529))) (node (node (node (lf 900803498022609028) (lf 3187075) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905692565667) (lf 1026937276964839556) (lf 9003056068993060733092)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 6107603027) (lf 13503584176538450182190)) (node (lf 6789122479188201341064) (lf 106114751766697) (lf 977398781112287384) (lf 2072701)) (node (lf 53328528793629) (lf 11658900736126696767532) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540137507) (lf 43985364631560) (lf 127008828350631)) (node (lf 117108525670533) (lf 270242368941539364) (lf 51132995510293) (lf 1007715)) (node (lf 120407060603027) (lf 12550824099) (lf 999920078253867162) (lf 69827243663455)) (node (lf 87046201075363972919820304) (lf 17114292383) (lf 53332690051153) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2479467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206442947e785ce09123d7c173000e1ebc3f34ad58b9a1e12569c5cd0a752b4625a84b706252b3e097853c959b01740b44acb847e2b2611e8720958f0ebc2154ac58bbe176c4ad4ac389fa1402560c6cb0dd91fb63f6808a957f1b2c34641fb811607ec3f6c7c910be1fb255eca4511790b0616084888a8710b4555453d8a7a1c5c2a14abb8e8e11ac2a14ab98f56206a3e7c8570f9d2ade294866e956b091c1634ab388c2122a558c7310e6622d2557c07103552ab61d4842a9557137428044fd8e0a13f43254aa9825214fa32ec2630c6a1972553c6cb0f052a962ba85730a752a8e085852c92871b2c4a149778856074c4bb4aa187de0fb40494a9f86ca25da54ec4010806024a54dc12f02cd2a6626e84630a5d2a5e02b80b8952b1d94549c7010a01198e331870f0cb92a4637d8502951f1184546c4dd0a5d2a2e24c85c69513130c37a49ef80aa27ba543c74d0ec92a16085853e9507042c2e6853e95031abc1794a7f8e46099432d4a7d84b60b941864a7b85ca091253cc4e30b9e14aa53bc74d0f0929d6038820b03691ea642f87a9000d207e42e881e94e7045c0a54a7180ba0b2a537c10f02951f0642e87c094db1d0431e872094d706bc0d58575096e171a534c5410a8613bc2fb4a678ea629962cc8764906720cc2494a638e2e1462530c5c30a39297e27485490a3929762d6857e92f3131423f452387420ccc4bc451b8a361c442914a5b89ba296621a850494af01742464a558c5a18bc4864a538b22140a524c035149129463808502949f044c0878918949b10d45144a4b89861202524c2710569291e1458956948b045c39f838c9017118c337435b86c60d6c049435786ae202c0454a4383d61832520c34b08311f2e3e5808a947f0d2c51a4a3d88c628ee313866a947307440c64a37811620d442f87c894171b045054a3583e21062519c4dd0a05285e0748a169463130c3064a2f82660e82516c3cb145520b64168492945707a42094a298c4e191a513c12f0a81289621a864c944700d415b4a2183ee0522502c0d31409287e2c98a18943b192c50dc7050a09286621a8508942f07ac50ac045029d284e348865a9423113c3304a0f849e0ada506c3c9082120be42087b589261ed44174a0b80f60c5a504c2770715281e196823b05ed28160e6818c940701140a54a01889a197a3b3c76713ff1bfc32449fd85d20c524f0c6350d2227824fdc9e704ca0b2432d865f0962009c22c4937840e24da4fcc4c308fd27de09783a093eb18d43a3846b0d1e1a22495c73d125527ce34882c48a23144422c49eb8c921bfc3b1482984f60aba3e2c27b056501a626084c9092601a4414885f0f8909be2d689ea84d709ac005826e93e303342bb818893df099416449ed889e14624f5c4eb0a4127a631a84490d1e197a4f3c72704ca115432f49e58256024a4f1c4eb0a31278612e865a93bf1d343b049dd8c6e19624edc0fd0a3d2766029844b09191eae3d588290925275e097846b0a81275636985d50f0d274e313864893a30e341c5811b050209fc48c49cf90c21eb24e6c3551397132437a49c988e21a4c23649c78d520cdc37349c58132025c20b49c38d3e191a4e0c1d10af617da3c4c4dd0a591e1e3c486f70f0d26fe37e87030f0926b61af89ac937b1ce41c649bb89b614fa4dcc3f707f2024a1aec35d136f0ccc16549b5889219624d9c6d30dd926c62358544905720ac24949af87fa0ffc04949ad84b60b0a4d5c2e5078d26a607d85c30e4a13a428e497d87ce25f24d3c5d50f0926961e38995839626524d1c359012526863a588a0933f1c6c28e49538e4a254a4cec9651149266e1f983f50125266616582330599265e1478092932b0cbc049499384ba0b224c8c6bd0cb5263e25884af0ee5263614982c893172584450498988d61d1c2a049878e9a1d8a4c2c3d50831260e3a9876493031c9c224865e92ff0a2c1bd83a092fb0fa4049497b865225e60e5809292ef0d74049497589d614724b9c48f091a129c22f49638e4e1c6c31c89630a3d25c63ee87e590c21f924b7c7230d7a1dd24b6c2630d2a0b1a4b5c55701ea05924b4c5930a11259e1d4889a92cb189c325496381ea003a4b0c4dd0a09257e27680dc900f215c403495d8daa1b344adc08b09261f2c4acc8611055255e1d081d30271255638d850d0cbd254e2e1877692a313a42a0494f8b2625360f88608929718d43488684929307340698136928f1b4c377494583d210624a1c5cd0f012506274853e927f13a429d493d81ea13b428e493b8b3e1d9249cc247059924de10c8092926b00d40a649338116012c3e4885f0f7924c603883168fa7209c3ddc08b0f761f4a497c5990c1124b611d82a2925709ec1c54929885a141247fc73d11fd249e01a80b8924b0c5c189823505ed248e0fb8412924307c4209491f89e61c8248ec627123709443244919800e022c3d688610f951ec600387af8f621eba48bc4ef0a8924562d689138b7e126a488c08d011e1012487c43b121b001c24987af10ba20b2485c7530ec5242600387bb0f71241e3a983cd0ec5241608e838c90171f2442f880a9207084c1018092920322e445f88bb086a140247fc27b0cda23f6383838a91f70a0436a866c91f304742eb88f78a5a1c241c648f58982165c30648f38b0e173c30448f188921462477c34b0821) (ReplayFast.packedGroup 6 0x1e6c44d48e18d7a1c8c3bd479f96ee1f2c3db8ba50f5a20940228a030986120423f84e1022210bc2348b9f0e15028e5d588e101be03a4075889710d626f44fc8bbd0282226c3cf88a3036a018c05148e191c200fc59c814f03e6226c5dbc79f114523863968b3f176e238259fc75917462e9c0a448e18e5a1d643be889711360dbc4de89f90f3e1e143c1838b021e000c4518bb90d9e09dc4708b3f172a1f2a5d5c72d0eb22eac5168a910f061b2c4358889177a2edc06f80e301d606d40d7807b00ee2efc3d68bc103c22f0e1a8841697832e4c3e54bbf82d6088c1ba800f077e05fc167849b0d721acc387877a976f1cb45de87590f0a2eec5db4bbd869e07cc20b4bbb83c2070c0a44bb78e5a1d643c28bb90f062edc5c986cf0f961f3c41588490bc228cc25189609773137c2b38502976f10345dac77d176317f43d24bab870a1cb43ac8bab0e46226c452879f11462e6c5c98b970fba1f2c01f81f509922ce40a6860b01c617540914b979712038c0758b970f592e265bb8b8897571cb444d879f11462e6c5c98bab01be03a407180eb10d606d40318bb10f962ece0fa80a297631d6445180df035e05ac5d787ad172a2e5c4448b8d11492ebe26f85830ba215c25d6c3750492089c1f183bc97571cb45c988a317361d645bb8b390f962e244528b95171a22225d4c5d511411ebe2b787ae974f1d640e18784974b1f243e5881b0f5a13842818505094611025d1c1bd0f092e863f681fe8f5f03143d74b9f8c5a20aa5cec9f5114d028e01f83530992028a5cbc375172d2e1e0a4814f16ee2ce401c87cb0f9e20745c487e1170e048a5cdc759173317643c24b97849618ac27e870a972b0d1c5a5c6f50dde13045a54b938eb22e4636b878297132e24384837506ee2e3e282843d0f592e3635e877a97132e345bc8b8914392e3612582530f5a138438586450a092e2e5bc864d171310ec4154b8789c2140c2828b858b1e11025c1c6cb0d092afe1388abe97031b4c39a878096ff11ac3464b7d819a04125bdc60b0dd61e1a5bcc6290c912dde26f85830a052dd620f83a096e71bcc301878696e31b3c3774b6f885a12e25b6c4470d1e19625b5c6b50ef52da60f1814896cf10ac1f7835a96cb162c2814135826a15025b1c4610d961a0a5b0c6bb0d6a126a5afc6a90dc904d609a85f70a752d7607485930a052d6e06b872096b31d644d34b578eb22b825aac34715112d4e2c1858f10652d462e68b4f8976187a5a6c4c5097a2cea5a5c6cf10552d262168b4788c211ea4d3c737134d2b8639a8ae0968b1edc41284669687189c3374b41886a287259fc08b0f9e20243f482db167b05cc1df4b3b8ba217644ad4b39807e2cde0fa814e966b180c37a4b33808a0ada598c14f029200fc5274b2f80720aca596c4e1021e0322470c5fd03d62382595c4e10a052ca636086b909352c9e0f581e303ea0f8c40787ca964b042c4de4b238982256a590c5cd08c214f258fc6a3163b001c40482da92e303140b9897102412c6e235868316331c6c29d4a91868628324fcc73906de26f458a838a91c303a40a78149007200fc4708593162a2a441c548e191c22c5458349bb8b9a26ea032c04513f1007e0768065086e00f4127801e962b09dc58a4b178976124258ac275149d2c4e21b850896230d1c37a4b0f84ea09241594b0d8fa611a2585c34b0de92c2632f865b09621162583c73907152c160e680d302792c0e038830c82af0b1c0ab82c496031b8431d86b2933f1c3c4cf4aff8c461e4430d49a386c2268a57ec37905ca096c14582450e2a0e8409583f70126015c1b082c2830703d4093818302be0fdc57dc057012510861e1842106252be629e853f0e8e11ba57bc72715eb18dc3904831870220c2478c72711e12bce25a84b10a412bc602780b895df0d8c4be4ae78c521c2a430c62b0e15217e393866083070e0427681250306037242ec7690ec616342d0874f1059212e2bb884b10af0dfc1e3485182d2057c2a5813c909f1c4c38f85209097003c4218381078d1a1e34387150d15210e0c2800e907b0ba424d483186fe003a40cc73f15cd14460178510902f206440b4801903220023fcc8190ff11fc640c87f08fd720643f547e390321f8a3edc8190fb51f0e40c87c28927212c249408b9096022a003c84b000d208642588208f67215c3d947cd90ba1f32273c85d09cd1ff642e87fc8feb21743fa47df90ba1f7a3ebc85d0fad209642e88249057218441547ad90c21eb240ec8611039203e430880e8fab21843ea47c990be1f22401c85f10051f4642f88428c67214431947cd909e18ca273c83d09cd124e418849281171f4404547c98f92022a3dbc7cd0115001e3db80068f671ecc00349d18e762742329c6350ca523e639f88f8947f0f5451f48fb8e7a23ea32ec6910cb929762758a5c93b3155c4ec49fd8d7227f24dec36f137927a639389e884df1c94137492d865a24b2540c331150127c60d389f095db1b4c575c6270cd92ba63a3846b0d052b9e26e81170a59295e2358a568f9f1f3c04549cf8242001c4e787dc95cb138438549598926256442247ad8f5a001a571c04f05852b8636987828ca71d2434286530e412b7e37686f50d9e0d4c4ad4add8b221d8256dc43508f525ee059897a95b318e41224ad78e0e1922429c271071d1ee600386330f72)) (q (ReplayFast.packedGroup 6 0x1ec260fc4610a892fe62f58bf8982b305444c4c1d8b222a1a5c8cb9112b5306e3a4863d05321a1260acc1510c5306621e825314390ac614382b0982f0dbc1df4c1597f6227c3a98763182a0f4c43583d11112304c206875318021d842c88589114620b43ce88ab0e5a1fc406f80e301d606d43d8807106ea20d455088968fe31d4c3b085890b2230043f88adf0189305660987530ec21644451879d11561cb44174c13920e226a608c3cd1135303e1b7892a981b02740a74bb389be14023f8c82b108a20cc3f88bb30e5a07fc50a8149029e1e1401c85e109ba258408882728db71b6c3c14c0b83e61062604c1e302260532602c36f180a256c603c33f04ee0ad2417c6cf0f05168e41785a2980b00fc01c8bf09807011423f40c58ea61d842c48c0118060312600c59b0ec12b7e1a9809f0de920d613a838a818b053c01f8039142a031441a849310561eac42c8823106e206c26584410dda1bd42828961067e0aac37d870508ca19bc36f4835829e00fc0a48a1515be0dd431882d70d4e1b445d287c9106a132c37a82ad055608c25d2c1bf077d2b7e0a7803f0072052450a8c01067e2e945a881bf0f52206c41a844109961414376870917a906e65f18c05067e0d4c5d081bb0372280c0a58039055a19245bc864d0e0e1be438280c904e503163968b93142a053c5d9803f018a2b7a601c7530ec216442c4859b17c6300c07180eb09fe191c314890c9807300c5f1c62b17c5301637a86ef013e30140dd81b91406052c265803910721ec41bb84e1019130160ff8ba10fde1b444154c03942a05240a78039007e300419f82ad0c922de432686f90e0a256c5a8827298031bd437784cb107220dc41a87b11056043436887c897ff18d4347865a97fb037c4944bfb814621da5fcc54d0c3926c63a389b097ef1b343354bf597e61ec4507c039141d2fce1248275055d2fc61c58b15071909663f9825897df0dbc1c64bed8c7219825f5c03904a60ada5f4c7010eb61d744208832979b01dc0194bc1856e089415a4bb38e5a2cfa44ac34311292ebe0f58148972f0c9415a4b95850e0ad2051c0a311512d46071810d02912c9e37786f5064a031651b84ca8147227c43180a3018a22621a2c345056d27e601f81e7029d1a9639188a48a671cc43c440c5818a1cb435280df01d227e4435853311452a4654888888a6706d40d78b2711361ddc387870d0e4614cc19c8347085622241d78b3d80e22a82299c77d0dea1bbc25d86cb0da6188c30f88a70af607442fd854d0a661a6c3414b278eb20d4437a8b510f0927e607480df0e5a1d645c98b9b10d606d40d7877900c605ac5d98baf0f962e5c5ca88a50f3f1af444446a58e5a1d645c98bcd167e1f2c3dd884d0d4a1cb459f875917262f343e589f917821c245bb81eb0fca2e5c3cf817303ee2e5459383b88d4b1e143c18bb90bc21b3c26e8b3c818b031406f80e917d622ac4358779036a2fa43524beb915621ac0da8bbf0d4b226c1f8899b075e02a421540c58ef21ddc38688ab018a2fa444d8beb0d961a943774beb8f2e0fc42e688a3112e17ac40c88a097d30d4437a88a30976187c2f48a9117cf2ca444440c591562efc44d80c50d4b0ce421583f1075d03165df889b16ee22ac37a86ef09820fc435286d11056022444b873301891a9635281e30292044c44b46a596721a945f2c733112d028e051889897c7092c3244be1807e07cc0a740a38146218a5efc1ef0c192f7612382ae96971bd45a584c90f952f6e1e5892097b321042d24015855e005415a4bd78f5a1ec43e586d110592f5635183be97a301141594bad8b0618225c4c4a1093e14223f5c007102909ce41987ab1212206c1ba8861088103163f5833f104609cc381870101891fae19f804509860ad419286f2818b1bbc5bb88410f56206c282833f17aa1104419881716ba140c36a8323064a0e2c23382af04a21bd41f185ff0c0a0ed429580c5029109ce42287dd067e2ddc5c484dd09c217943f58bcf00722ddc41987ab103609ca3f5c14b056a09dc0914273902e1fac5bb890904e60ad41578045049611044b4817317592e2619f8b770a0a21045e88bd517121c2c1ba87b1105a2f4e36886ee97130cfc5e98b8897ab00e400e82b697a709cc11482ae97a30cfc00283770e162e265c4869f0ddd2e2619f882d0dde0cfc36a83250f9a191415746a596ee1f2c35287010eb62cf6420882a8d4b1f3c42487cb01161ffc3e4881b101a2ddc5c4879f0d4a1c241b783750a06141442087ad003a20ac01c82b3029e0a1c30286cd0dd91a965c487e516ee1a9426e85e5179e20ac59e8039029e07ac0b983bf05aa0f8c1dc4b3d8fca2ddc3d682d7167a285c2208968979f13042c786068d4b1f945bb8b5d0e1621040b9882b0d3e1a941de86ef068e0f8a3cfc00500020ddc3cf48418a06128c28245a58f6a21042d2483f97721f243e7883f1092178426e89610a06128c2d24bcd807e053c04f809d0de92f2e3d687fa970f1fec4228b87050d03165bb80c502461f743f2882b02e6163c4b48bc9893e18325e3c19f0a052f1626f81710b162ee42b84b878eb229143c28b85977217824fcc14f007228543e4881b0f961d643968b8913f22e1c5198b8512c12f065bb85030b1e181456f40a381462e7c455879911462efe0fb8bc297570cf42084b9f9156) (ReplayFast.packedGroup 6 0x8ec14f4bf7904e20cc2328bf69b130d441574d878ae617ea584c70d0e2a2c226c2c75d0e15360e05680609b030ba41e34d7f8892147a6bec6b90ee92ebe08b8bae9af7130c23d4d79811a015c09e81669aef21342f14d75913a342c4504d73894e135a29cc6b90ef114d629c8535091135c60eb85790bed349e0c28381001a126469383c69a5f1a542268d391a5e198a6b7c2930e9231aa691c3651a4535b635e831695c709845714d3799f634da241c545090614fa62bc5d50ba2315a4f7c69513dd34de14986931a6d35ae34a86589ad30cec3774d678892277634a89dc9acb01ec4924c6b8d2231aa6b1c6b50ee924a631287051252197a6b0cd1300be0b22685c6d31a15357e0058023197600bc166865f064e18d41514a1f81d2287a6aec63d051a1a12523c00d148d356e27881330a89131626281f90c193566262860a9aaf189c4054d55886210e44864d538baa269c380852a9aa3074c1d04d4f805e11626a6c10b1519352e36682d50d4d352601382c29a8f13d43904d4580da06aa6a1c5c10b5e126a6a0c51f0a3a12bc22d4d3f83d616643064d3d858a00941654a4786f6291a69dc361009e09841664c27984e14ba69cc055089a122a09cc0d3027134de165805b1541250e2358ae9128614ea69ac7350dba1e0a699c0551a6309941664d2f89561362696c74d15c134ae1eb89869a5312c422f4d27865e0bca5ccc73917321f2a336c6eb0cd9349639a8aec9a47016c1664d2196461bac35341cd8f9e1fa44ad81730eb60ee209cc1cd0271347e34284830d1934761bd82990741346e0b1802302cd346633d846e9a2f009c22f4d1586f6003a136c009001a09b2689c2c5015e0b22517c37d145d34461328d0f84ba003a686c3510821342e23187370baa19ac37f87809a131cb43c2468b8e8e1a4c235868a9a0f0cbc19982449a0b0f3c1dc4d0389e603342bf42a985520e3a680ca510ec133fe28287050c8d161e2c385d10c1133f62618606984718a46114cfb86ca2a8267cc12712d52546097874b0a9625423b2c58d0ec933de2c385d10c0d1ea63d4881b087d26361d3898c99eb03f40074cf382d207240b24cf18ffa1eda677c31f063a19b2676c63519d71c8c32c4ce988c23252671c5b119c527d631a89f518662ba2673c7230eed339604c809b0de9338e2e2849a998f331c3b14c4b88d6312a4dac727136933860bd857e99bf177c53b4cdd83ea053266dc27704ea2462154c2a90295335e39e811708c6335a66cc7070cdd335e1c78cd58e1214ba669c14b19a3038c07587ac999f038c0a54ccd8b0a1d963a8876499970d3c0fc84189993175c2e7895a998f1bfc3234cc59956191a661c34112b633063a78762997f13b40074cbd8dae1b3c4ad4cbb804600b41644cb9898626ca65bc26100ee0c5c18686ad05ed03de07b80ff001d24be0f5892e996b160406f8a8299671b543794cb1817a047a657c46308fd32b627287df023d28ee39a86d3147528f639b86d3147932ae37f8760995310b43234ca787ae1042652c4c30c15328e06f851e826f150429d81d5019604da650c4af08bd327e30186f2993b2b8437f866a99371bac59187550f05326620b8787134e079436b8c978eae2d2a534c53d03ae29a263ccc790cb132363aa8c8c992b13742954c938682105a648c4e90a31323e3698ae10f0e1d5459d4c8d8eae256a645c43108f5322640783e0990f18ec3904c8581fa147c0138164990716b428e4c818eae1e0263fc44b13b52c8e2648b2298fb045c52287090a5931ee38486fb17e131e6018845898ef130c37941098b5a1dda081c1030012042263ac365085531ce1a38b3298e323ec5274c6f86a22cca636c25f04ce003a635c6350d1131a60858c678b9a2be2632c71f0a39318e2ab851e98c322b43a988b698bf07942094c5d879a226262dc16702ca082c0834c59865a08ec1794c5788ca3156412882c8fa719b433582790fa52a0e0a48a830c111f4e3e9846498a7072409b4c518a32313e28e802f08b5035606a813c807300e4073814e989b1c0c3c14c4b8e9604bc4a84c4985de0912623c37b188b0df40074c43822a044448c4c4184a20d1c4144c3f86e20dcc3d64c3d887e20743df4c3b822e0e4261cc7270892197c61bc70f0e36147a61ac7370baa1e025b1c7370a562d8c3c04c33866a0a72618c435185f191c3828500985b16243b24c2b826613c44c4494586a2251234fc69f0e15257637a86ef099213044ae4c158b3e2a1a609c3d1150d258606f8960980b16443b240c5818a22625c3c62912350316431889f17f6242c5fd8c1518261fc443583d111121d4c60080c5075e225c215873306de07fc0dc836306b60e2c495899b039e09d445581af0f0a1e0c06f86cf177230144158b39170d2cf6016800e818b0f4444487f110d61d4c1f888ab081a30ac3c186cf018a037c59e81b498571cb4614c3f1115528260dd81c30c1121861ba886094070ddc572493b864a0c7c15747f18ea60f4c49d47ef8c52191a155c62d0e1507fe1b78a0883730dbc089838c818b1d4c3b0859b0b1216443b183d3018a1fc441587ab03722b7c41187ef106e215440d81ff011206f40dd85331406052c23284cb00721bb437a84410dbe0aac282872f184f1c143374259856e1ea412c4bd3867e2f4a612c0eb0f61308e4168c218c56))) (q (q (ReplayFast.packedGroup 6 0xa941a8875f044637644d7482991360d44414485784f636221b4c00b13560b946e3849b0c7e0da418a83130d66091c19c83291106215c37483fb1053229c414889690af0da4172885702f232245b9488385ca215c0bc8dc71bc52206123830d15de226a1b4c36911ce226a1b4cdc705ca215c0bc8de106d221da150c88111060a8437ec24713a50a86172837f048a341c15083fb110d0da637e8351081a002c4d5849b1b8e0b9442b81791bc218fc14b875f1baa0b941bf82231ba2091c1b480951b691bf600589ab093618fc14b82e51b8e0dfc6e183b11b8a0c244d7439184a610f4326438987221bf41c44309812a0d441118733082e076447486f50dde0c2412288ed04e2094c6dc8ad307220ad438183730c8e06ec3b0849f08f236ec3d44dc59912225a1d8c2971b86239c6f2863d0ebe371c17282f906fe063c6e283b106d30c34122832706d10ec612383b09b8b3224473808f011a10226e1c00b13560b946e38dd5114936ee2c48bd69b731ccc1c54c8985ca002c4d58dc71baa0dfc31e8299048a091c1fd8de5052e1d7c17c818f114a21dc1d8c3b11155239e1728dc7001626ac6ea8135052e2bbc186824707d6103417c83b3031e229444f88ab11ce261c2c4859b07ba204c5bc87b497d71cdc4504b7385ca371c189800b1356126c5808dba95ff12d40d84ad38e0e1be41c54a2394762e042308ad2924f2dcc20b4297801626ac1728dc71baa229414b82e5135e02546e383ff1bc20fec1f58135001626ac17c83b311522ca418a8313048e0ce44bd80b710ee226c5f282af0822105c0c7889f07c2225c408881304ee2fac3e78863037a06ec0f28533114622842de854f15fd23b6157864904e2189412248e9861a091c37a82b70976249a14bc00b13560b946e38297115623b419c88e9048e288c15784110dde1b5c36982e505f20dfc1d98223031e0f1c0e78dbb070a0a1c64487fa91db0ce4474825b10ed23a6511800b13560b946e3837f062a2ca447688e9110a37840bc83c691d31cb437a86ef0dae1b4c474863d048a09c414c82b5002a22dc04d838b0722105c61f81bb0f95288e44d800b13560b946e38aef052f0c4c59488a8826b370c454800b13560b946e38dd51b8a379443b837f026a18f414b8245048e370c17c818f114a0ec445583eb135e226c1a886f5082e12ec0ec8a2301710ec63be872d07621e8c44d89df06a2105c2c086f503b229dc25d86030b9a144e30f88a287631cb43a683b3081a277c4c383dd14ee1e0c40985670d9e193425187b4826b0dfc1728dc50c7a0a5c1228de51b8e370c00589ab1baa0ce4577830912f60ca46e581cf012602dc6f38135036a16042e083b11602126a1d8c9df115504d60e7863d048a091c00680fb13e204d4580849b097210b46dc4135876210243d1874912ae13a439085130c4604d42358dce9bcf370c45442979b8a37946e388771b860b941388233052e0a64186833915de372c0e780931152225c44d8733082e0e2c1c882b50e0605143b088630b0203ec53a4de5851a29ea6f1c8771bc3268c53e4ddf861a091c3244dc59b8e002c4d582e51baa37146eec30d048e37726e2cdc5001626ac1728dc71baa370c111833906522bbc6e581cf1bb2024a6e1c7251b8537166e38a7d06c20ca46e28dca9bb3025443b8db5914a22a444d88a71a5a1cbc31388ab082e0fec44b892b11f609ec1b98391037636d26e8cdd907f6374444d4ddd914e376e4e988a49bb3375c47289d311d1239e3b086ff0e9a19244734dd7915634b44534887910e34b44414dd584be36fc18a4dd19ba2374e1a888769ba3225c43b8829114d284612f86bf1421373e431889d166621da6e6c74d134d37266e484169b970b9442b4dbf8d6e36fa6e4c1f710c5371e172800b13560dfc03d8071093625f44d7863f10ae073c4dc84091a0e0cdc18586b29b8b073c0494dc3801626ac2e18dc196521dea6dfc6bf093536f657088a69b770ca457784089b7319344524db78eea12d43bb4beb97d60abc15b8275007e1ec41b98bf09b6b1f2c3d68351002925e602189789b6706bc0d980a700fd2a2e24b8a8a9357060441889aa9b6303ac60c4b2b81c62caa213c427018936be2de877680d301a41804dad98ae19aa6d5c455109d36a617788569b4f10d467f4da5830206c26d1c077062d368601f814c9b3f0b8c1864d9d817a0532554c4f11551048e3e787e10245366e2ca87689b333544122832f080d1fb63e1882683fb1fb40fe4d97937e24aa53dc37f0c7a096c53d4d959a8614725c1c2711705364e0c0857e9b231c942d687729aa70ea402b815e97231ce45c84c49807e3372596c04112f1275e3a589d68d93038c59646c58c7e31221b5c6c5092e1b221b3c367011e0daa64cc5d51931330e1aa8cc292871d1c4a14d378e6e354a47bc73f11ed31f639f8c7c98771cfc61d4bc58eba2f120c1c3a7030534be1328d2e996f0e8c69b4afd801632da051c2a5014504d63a5813493f70e9c57e49ef93de27ea4ebc55113ad299e1e98a6699670cfc6594d8f87a222624fac68f13e930b63a88c2c965b0dcc5964ae386c22b8a6b3c7271acd34e634a8d389a671a546994a278e96289a624c37f18912db631a8b6c945f1d2c5174d5b8e96356a5b5c72316d536363868715005600a43304bf789be13844848bf69b17) (ReplayFast.packedGroup 6 0x20943f18e6b0a16182446b8583105539ae3aa89a69a6f175464a4cb18baa269c69b8aab0c0e1d543ab8467093e3152285c4dd03ca32c44d38b7710821d5441640218042142c734c8ab1cbf22a44358e578b32393e1ec8a868a1700842858e4391322f6c435450b80421d241bc886b1c3a227c392850b172d387644e8df983e235ee2c98a309a3b0d0c157450b8e4a16b42df850b1cbd2eae2c08b978f4a1dda23bc5d5098a181c30484bd081e07944d38d370f0e323423b8b96951723745ac88c280432a2c01088ab1152227c2a588919b9a2282445c89116b2222a548cb5911412a2e010888f913e22163d28952907b2324049888f14ea16c42e2849b107a18ec35c8e1d0d6515de43b8a911131008645584f70ab604bc5d58a8b1cd22eac3a484f70ab604bc44287131c9e00840ae8576975713dc2ad812f1516221468e8723175622643ac87830d961a6c60d4bab9a3a1c8c3a484f70ab604bc3898e4f1756392c230889d114a10d46bd4bab801e1c8c29286651bf221dc5d58e429bf339d403b8d899bf2073c0d54d1d8e9213dc2ad812f0e26393c54587230e261c3c68e830904d6395a68ec12f072e057c6c489b8924f05f400743978e221c4c1cb800f0e461c3c27b89b900da39540da826b0b6217143b8849b05d20c4c35983390d96249a442c4f70ab604bc4428a8b82b203cc07c800f112b1d2468e48859cd6056c0ae8c311cd215de2bb830914d630742088895110929ae45483d7111115de732874909ee29ac27b889d001e22a42c883d7137222240368a7503562a2c2bb849b095e00cc12382671586229273bc759113139d644c83c91111390e452889d113210d43ac8b9b0f0a1044209809d0c06390a561c43515862862739c6b51ce31e943ba4e6f886e1402736c1e50c1139ae618802106f239a67328e6798ba22a2732cc1d1151008627b855b025e1d2473183a102be0a6c14c8021080e13dc1fc8a6b01263966026800e986322743d287770eea16042d88c3116c22292010c08d039e00826c4c04d014a3964007487391b236244394e6382aa3932730c3790e920c244dc8e5d00e2082c53a81ab0b6217140be84f51cbf321c24d4e5d81e638b2535c379024e05f406e8e4f14d5396e2758d929cb305f40d54e578532091436283c31ca13956105804d00da394e0da80330b8a115a728cce3035d393e0ad8e4d8416148a725c4f1026603744e08d5a9bef0df427881331bee0372715c63d1c552fae5f588aa9c9305f406e4c85825e152c642800e93df1c4c38e829313de311a723c47b090211a43f680469c8b171403981b49c872c3423d4e4189d21c9429f85cd0a3a16043044e3f81f2013471ec20b02c1276e39389da9c170df47054d3d874e0a4c69e8c470741276e22a89da9c770a4c67d82ca9c731154133885e9c6f085c10280929c6b04a40b24bcd81f22f324c8c72304c62642719c54b13512bee0b18169025a2bea718c20b012530161748b008def1bdc6024e1d8d963872717c6e31c2938b607c800e9c570a6434449938516264a714c26500da00ca10fc08f043d389e57b8e089c4b01340b44e2380b2387a710c0590125387e10581689c3b0d4463b4d3d80a20e9c14983a11a7a32ec70dc97b02bd27be34889ee9c33014468d816512f600b416148eb91d61cd439b88da9c2f1e643cb4e158d1a27243424b198a9a1a4c2358b190d11384e370863b0d192c860858b209c231ad43304d3d852634f46234e0f8d2218d44f38c470e413836251847a90eb13dc48a88749c1713c43904e09889e126a703c1eb029d381631c87209c07113c35f86629bff112c28d48d186f21c82437c8d10b7a21ba475cdff11d5380631a82630cbd37fe39d88de9bfb17bc48b450f8e36143c3304dfb8c1a159c2f24def89d237ba6fcc1ab036a15dc0c64df7938214fa6facd1113e535863488d609be71464017851c9ac318d468889ef1ac137c605880b7059537be2a488f09bdb16043bd4deb89de364a6f4c7a50ef1350e224851a91af1824250860a90eb235c6a188749bcf0de41d04a0d869628326f1c1f1146137862318d7a9bbb10b42454c0b86aa302a6ecc355082d2f7e2648bde9baf24244134dd58b02277a3fbc0070fee095a02fc05f05853746231852a9b9f01dc0d94dcb8876191a6e3c42d0c992bb62d0876881e31ecc3ec80f0928b0f644a2406184f62bb2010c1ab004201826e2c4c903de182a6ddc1eb0c1136e667882869b6b334441f4bc783322f1a6d1c701170136262ea894e853b08ec14e4b7f8b320f6c5434b73824e0e82583cb190d190e5e0be839701b92bfe0fc87ba952b10d454a4a6d84f60e224d5c2611b4523b62a5893e91d31d4c1e8876291cf0dcc087838e910f0dbc58348838b62126a440c6ef1a421bb2414cd5107ee024a1d8c5910ed10c266e1829706fe002c4d582e51b8e04d41508de511ce32241d889af10ee1d0431e8dd50ebe003444b889f11361ca46e9830914da0c5427a824704661bbc51286cb16fe22721d8c2a11bca0ec443b42a185420fec6eb829686d3076420b42a1801626ac1728dc71baa0a845778ddc85430da414b800b13560b946e38dd510520a844bd888104b6378418a817915fd2206414887685430b9453e830d04720a82414c297114e20a469688aa9053002c4d582e51b8e375441482971102)) (q (ReplayFast.packedGroup 6 0x3a2e2e68e8a9d5b395c4544eab97561822754c5d50a5a1c044d34ea78b9a29da752c7250e413a8e050860a9aff1c9c6bf4ea1915229ac60e4e9f8b0239ca74ec4db0e022b5429f4e3d8126388471e453d93aa2284010853d08c2327214fc74b0e3e0de414f853e975b17445d64e9b8e46197a29ec12f0a7932763698c9c944f04bc237853d944e35c429e4021804222aa74cc25b13460b0a74bc5d514ed087e0e5821f080d234e1e5886a90e721cc4694e9580a2294c1ac82611c530a3c16140218042228a697c44d1c5234ba0aec9ef02b90086010889a9d2714ac747c7010f09294e02880f913de057c0aec201012500860ae8e8f02ba00845298e919aea229a45ecba90f0a1c043ac852d11793a3e2ab889e9d1b152c4504a538a96227a4f7c0570416057a0aec021114e294c0ae855113dd398e1008e3093df1b4c4f7415d94a613dc0ae83a7004211bc2ad874b025e25fc74685cd0a8a356c38f800f1cc621ac45483d90b262a1a731c0f91cc53a365298e8b94ee22a2548ca9111b53a265458e6983e221aa545c8a10baa2a2a529c02114a6229a725ce750821294e52985511a2b27544504a8b9cd21822529c4f70042057468a8a5301be156c097874b08de2a2c73485029517136c3808ad50a89294e010815d1a2a13dc2ad812f0e9611bc1d38a8b0e3e0df41bd85450b9a39a45294d358f0634d436c8b3a951705741d384f70ab604bc3a583a1051609c4010846f1c963454007805102be07642918095114e22745458e698b2621aa545c6090c1a17342e885d9097a151426d850108ea19bc338862d1515345627b855b025e0e9c73480f301f234543a583a10516003a734c4f70ab604bc2378e691cc60df41bd800f074e01440af81d9082523064608e778eb21e12529c60903b2294a734c12f0e960e9c731871f06fa0dec1bc8545001e39d44e0805100ee057c0d982011ced398e097874b074e0e847318e4b0516294e0af8051001d0aae300841282bb226c451815d1cd2057401088ab1152224445388a90e9a34d40c7813f0e9604bc2a58551113e11bc44e8c1d0b22317453584c5054229dc2e685d10bb215146ad87cb09b6003c3ea8a530a020044077842f01820aac4ad4e87991a1c2a0aec15d11353a163f0811e9d0708040d54e778b6217da739c723172d05760ae88a29ce3175c298415d91560574097810b0042229c45085d50a6214cc231889f0aae22720aec8a302ba22aa72ac8a11ca32d6444c4d8b914227544534c998e4a2e5a557c70d172d057643b815d122d2a2e36e895a922f2284434c351193115de0be8aaf01250e564ea88d482bb00843a5855108de057438f83790a8a0a7e2e682399cee1e120aec15d00421544237874b07420ccc14f82391c8621dc0068868847321dc3a5815d07420084199829f047e362c2a8846f047215dc20381d70a8a1c441ca42398e96398c1d082710aa211bc15083f9078e27042a28711047227c45cb423982be00d415a834311110576010855108de1d2c0ac815b02ba1c7c1be837b06f215142bb8e43138239540d5415d90ee0564010855108de392c0ae82391c8621a63a583f910d20b9448b83c6847305740ad815900421544237854b0e962a2c2bb82390e1e1c442a285cd138206bc728877105ce1acc683c6cb0f0d0e5639084ef165239c211cce4b0e960e546c482391a0e101c0eb81cf0a8a394438d87e69a0f0cbc1948d07061e1c6c355854513823942480c6bd17d908e612f8239046a0c2c390877b09b6160467189010d661d645534a8b88de1d2c150839508a61c44391854504d627043628e5088a70fe43a5839507ee024c22986c51ca2338c0c08a8b0369114e13582390e4213bc22981b516d62a2e039849a88a739cc671415d82b200842a8846f1c9605742a5874b08a6003c7218a8b0e22151443585cd03e218242c9889e9d032f6c44c49179382245c0c44a8b87f20fdc434809300de2a2c0198e7f08ae1b04257877a9cff1e944b74a8b90d2091c133886b113e227454588a490d321a473ec8891cf30f54435445382b200842a8846f1c9605740ad854b0e9639e422983f90e2215144e085f71cf716c40d74e7982b605646c485771cab01dc007445388de392c3a583f907ee39e4007846f0126395403681ab006627040c084530a8a126c38d86b50d32196a73cc00f005206ac0da81810b8a126c739826b1c8f1ae47384d7b866e3852548c5d50a652a2e2c98ac290d31044209834303e221a2445ca8b1a56222a4f7c7830f0e1d342ea88dc8043226c451802113de22ac43581f11c8e226454881f10a96154444f8d7b1139391e1d382930e92379c09788a10baa35642ab8e6a9ab3329444e4a7b874e0a4c3a483d50796222444c8a7b06f220a66f38829024e2a8e571800e93df00841d382930e9222ac6ac8aa3074e0a4c15287490cca04fc292812f0a96154451783a1112a227c44e800f13de004407c8051114a057c21a81d90986120420a80991c8d35661d382930e923564551c8a10baa2d644d388990e022a8c6f34e6b913e386e2ea853316b2042c6f388989ab30e9c1498749025e28bc6f388951cea003c13080f900a2386c16140218042226a46bc1ef1ab1008601088a28a1707740f687b6804319941c2813f004211cc2a885571156228444f85d51a6e14cc2338823104e) (ReplayFast.packedGroup 6 0x194445348b9898a28243e587b711721f7c000812086870d0c6534a27887619324e0c1811cf526863448683046630ca4b0c09f03f9240613d8d9714da2b4c55b48e3813a3a8a46ccb4d08f523561c5838d0236336a466c6cb04e21a1a464cd37134e119c3aa87571962208c2c7882a918301dc729464b887a192a45ec43508f611f430185ff082e0ab456148b98f5a30fc270838d017a140a445cded0c1121ee09f887b0aa222d4328887e90f722c443d865184f624ac53688ff06e626fc36e85d902421f743f08c3f0f9e0d3c00a453d84f634721cfc4f11c910e5e6a080310a3d008601088aa85431f543ee423f8e46240210fc44d015b099c5e640219146226c1cb8021015a087c450823f02163aa211fc2930e920e9c44a83a11c323112056c0ad1cbe02b429e839700420a8411f839f00ba3a421cfc0fb074e0e7c0b2423f815a14f41cb823f00ae26e472a423f815a14f445085d5047e042c299889e847f02b429e8397074e008411f8e54854302b429e839700420a84328810b0256222c02b809307ee22f2445c6510256049c07d83a702d2082c049828f07ee222c74c835905860984007465181f60e9c0b2816313de0144623852285430e9c45085d5114e227c4548c15183a227462e8a6b00ba0fdc15086511cba04ac71180928ca30e9c4bf8e5d02c914f61cb80210e96194472f423992d633d2056c89b0a7a08e405648738d2234444c6423980420e5c10f88a10baa21ac0f88a7b10e60de411c487385261d241d383a11aa2049c439805100ae003c049863d1af521ce1d382931ab21a4c1658339082914f60108397015a087c29e83a70e92087c149870f0e2638546a883370126101c02b820b02d2271c3738de90d5e069c1e3453d85261d241d3853d01f6170c46c899f0e3e38546a883370126015c70f453d85261d241d38e6b1141087e1498749074e04bc517897f1c32003a056c21f0e461c943868713072e0e9c01080ad114a2704097853d0742118413888e2815b087c38683970042194445085d50e4a0e9c056805d10e6042c299852d0e022e0446a48738e1a1c4c7268166815b2d6435285d50e4a0e9c43988d511822334548843502160fe44b080ac90e70e9c39288c91d26042c23188b907f20fdc0498a53015a015c0798c5a8ca30e9c51380f31931087e4398651043e1d2c2388397004226842ea88a710d63a4431381f100ba182c25d8a61995212224d0c9a1043d232e02e8a6090e7087c3a58471072e008443988cb00ba2294530c4490d2a1232465c74b1d2121ce328821f0e9611c41cb83a7004221cc748805d0d2a12344c9844d001e049c0b381d91516227a328c21f0ca21d2c45388a11caa17541cb805d1196042c6d1852c8ca31d2c32848d981f62982465c397074e008411f48c98a6614c423188c8847f0fe40b383f71c61087e6c58397074e232c097802111b201740b3821f04e208fc29e846111c72d0c453421f9bce087a465c39711b201741d3802111c6326444283a700ba238c450889f0baa386c299828b051e042c529800e8ca3229c44e8c89114108fe1cb80211196236411f8471114a01741d386951326123c246844d001e311c0938167016a148a11fc3a70042289c45283a700ba04bc0b3821f12f61944699896b047d194634a83a700ba04bc0b383790a4625ec05a8d33059a1244083865101a21c8246cc02108de14f474848cb872e008446588d9114932661d3812f144e25fc71648d9874e017447186951326003c46c80f908e234ba471c12701e6059246cce5d144d232e010846f0a7a1e9446c88e3119632262ea8c1588c63a4a3d2c7a50eee1dd42d88b6094d318dc359453d825e29a2229c3d918290e5e451889b072e114c29e8e671d5a3994618c86b01f6227a29ecead0a7a223e07d886a8a7b3ab443580f901e6227c00783091d41114e22983970a7a03ec755453d88a60e5c29e888f13833a2444f488f913e03e407988a7114217543a48d3708c2003c31e82991a0e1a32229c3970a7a1d2c22980fd01ea13a4623800f1d4a20f631e88a688a7227c097874b072e037c29e8021114e270444e8e9d0a0a140c21a85811ce622921cbc877072e3a041cb886b1caa0e5c010874b025e114c7338e65113e13a4745853e88a700844d4889f072e390c097874b0a7a008445388990eb21e142e6853f15761c4461843978a7a0e5c0f880211d5a114c2ea8609129e160464c889e88ef3704444445383e2229c4508749025e114c720889e88a707c44a785930b9a2aec518889c872f21ac2298dcd0baa00844428397113e1e24444810b068626e4208820b02c20164052889d036a160423b43978a7a221445385d500420e5c0858533111d0e5e1fb82f907f220f41cb80ac907b38f441e43979912149473089b90416058402c839688a7114c43549c1825e275c6b88aba88a70de429e8021114e22843a4812f1bee3abc22988a9130e0fdc5358c89001e01dc71f809302f305e4741445386f20fe43af874b025e37dc1fb809304160584052804d0356003c4e082970a7e1c44229453d8a7a228a75ac3cb113108fe1bc874b025e13a46f3800f047e3a92755c8a10baa1c9443581f11d553ace5ab88989d6322846e6cdcd1151289e0978a271d5e05940298c46815b05940b183f7015a024a757c74b025e05940b180ad0a45)))) (q (q (q (ReplayFast.packedGroup 6 0x320a010c6911d3500061ca8eb1004200041ca8c99026a22a444b82ab1152395c43580fb09d23174535839f0612003c028826100ee276c01988a5085a112c4bc84c58e0e191a1cac001098a0e543bfc92110d51316392888510d60f544448b970b5a16fc723849a872b22140004155916a342c45840ad989e3242000c89f000204d4010889b02aa225c0568395114102b6056889682ab114c45440ad9d4204fc454886b0b2230740aa8c5d0e120dcc43383090a02003c3d2842d00a202b4452434989862c2a0aec1810b62236a000c89f0002226a0aac3950691000664481550ebe04d41528021027e0e54450815d05f213142c08593155e21ac73f88a500020dc41b9836f137e22643008409082600443f583e0800322841c5838d02161f745a987e30ff222f40908d1d000a000405e82570a0a10d444e88b90b9a1dfc50548b98f0e0c9445c48bd8112176445c47dd8eaa18a468489bb0e1513164e28e7f114a0d243818373137e1e0c3d285d103e223221a4c15b138a0e2c3ee81f10b0e105c460860c82bb22245488135027e0d24262858f1d3e22945a6838b071a057405e84e10232141421688bd114e1a4c52b48bd8c4e0a04743415d8216149444488bd114e09fc0ae843d04aa25925a6c703137e34d42e68a0b9516229a262c52511122a4451f813f138a1f741b987a5098a22923eec38b0fba0e323d2c70906e2140c280843d10f513163d284c4938b176473648c9882e183418f8c9a91830c7464d43958baa0e5447c81f91aa122e65a98aff1a5d056e0fc8417014218320aac89f113632244648c8902aa21ac0f88cb082ab154444e85251912282c09a8021027e39fc4528a25048e22e444c840900a203e4460815502b522e621a8759110e2e6c6848783044a0c944e188b9169a2d4c24089c50f7510263af82970812003a505cc89141623262ad8473114217544648d370f0e26fc334838a941732242a883498692149409f8a0b111222744528435144a093412a815d09c202f42824a0b871a1c1c44e88a5111b10d43234349869213164448457947e21aa1a4c525027e063c22b8e9f14120d243ee838b0e120dc41b985010a06006c0ae434983f2131420b834911191f763ee85030e0234743c187e1064a1f3a3eec0bd02421f743f087d50f9e03bc192801b194d115e2928389071a1c0c1b889bf0f061764192813f1ce6160445c889c82b7098402880770066056c460415d92121ecc3d687e1024202240428a0917321d545a9415b82b6057422b83591415367e1ac8d9e9b2f0f542094135826a228a634c0f519e92aee2ea8cfc935331a43c24135826a226a48bcabb078d240631e837f1d4921c60f883d9082504d609a8876872b175468487030eaa1d5c1c588f90f0e182c1928b22826b245c43b890110e20e54010813492f30e34328cc6914ed04d644b8ead027e1944274886b1152229c3a382ab14d6317453b8867026a17342ec800f151614ec29f8011113a1184085897907120e341b98cda920321dc438839510d226a4435465192021942155c74d150e0aac6844d8b889a198a6bdccbd191a1e0a6b8c7870f0a1d5c65e4d518f0e1e1436b8bcf191934be5bd84169a3b137427081209a0f014c0194abb839e0622441c381123d1026079838102fa0f1c17482e3081206ac0d7807b110521e61c0817d1b02126a438c89b004221c40f88abb10f221f4658c593082e253c2c3860d0bb2326c622c31d063e2afe626838a95770e544388c89027e227c4a785cd0baa228432888a715163872438c87110d51dfe3138965086a10ec3bf8ae0952307e41a484168eff1d543bf8dac950b1c64542464b84a6192a542c36d0e3e2a141c64015802a0122545c46b1576042c54548b9898a22e43e5838d187e1c24737487190ee21c448b4a19864a0e2a438c87710e232240108a91113e04fc2928651072a2864453846b1516042c7458aba943322744548a1911492a4609f85250ca2227c62286431d4222a44538c1d13ea370c733487190ee32242928395027e194443888a70e8e11ac545810b157626242e6871b137e1e1c55f838a95171d1c1c4838d04e21c0c4df87830b9a1b2c58348bd957635c44c4487199121e9444f8525027e2a2c438870f0e221d1c45e48db81f2373a438c7a5113a04fc548421f80a6087a3d2c7230f49219e079839e872b228c44d887711b6152c1ca886710d307c45e1486790ce21a443841938326140246dc8db114532a61a781ed082d236e46d889a95ff079457f48db872a236a653ca930f05236e65385250ab611cc46d889e994f22842a8889f1c3a21aa644c021112d0e564518395191232666e68e8c991322141ca4c1f8056116a1cac8a3072a21da1cfc38102520e7a55bc74d1a1128662c88a18872b226c1ca8ab7113e154460f4c5b9bae119a60fc4730cca23244504ab7913e00841ca88970ab62adc62287110e1e1d1c39188bd913a229460f82710d361a1434486cb08c222f43c34c1f87160e244df810b0b9a307c45e4ab7956e311644e88a90e9a164453b8783098a17442ec8bcd8e9a300465e4bab87020e7a204c1cb08112ade44e818f027e1e94548c8a51756286621a8ac314321404125825309c221ee3d987d901dd0e560108a9108e6154443d839511b72754464487b90f6236a548c021112e156c292813f1517) (ReplayFast.packedGroup 6 0x39ec2fe852910521d5c3758782905317342fe87bb109a0a7c45385290bb62284586854f15162b6c44e45298f7621346bd85e10b3a10ec555429f8da614a457042978d2224da0c9c9b910c60a5c1d38193117a17f444c875917261e143c18dbd0d961b3c3a4829310520d5453d854f025e0a7c1d04a7b929622944508e15158a18946e54829882e1d6441449b9917a114c431819313720d2c20b8863052e114c45e819307f20fdc049809513720de41d385fd1632229c3a482930742042c09788a10a66177c53d8da496331b4c6d24a75914a270473549b9911221ac18489b90b7a397453a42979ba6105c45e8193052e22643ac8dd30bfa20a65c98ba312c1064e70088291d6a22f444c87590f061e146de86cb0b9a1d24149894b114a2c6421a8192963322746e08b19114138064148eb51cd91bee26e86fa9abf1c9c6af4d3d8e9234f252bc69314ad08fe12f823e971b1c8c5c64a118e4e28425fbc4a909561de237dc6fb17ed235639f88d495171ce45454d9986f636626d1c3a31c75109e1528426993b1cd464e4d5f8e92383a642c4e9190934f63488d3c9a971d6c6a54d5784ca357a062c2a5018934de39b8d3696331d1c58c4a578aa2295a030c73500c104c61be8130804318d40104d2f8e7634ba63fc55718fd354e39d8d569897152462549558e4e2552287c7110a1d34d63488e00971b16c45c64c99842e354a508c6391421307e3a58c9885571c8c1554b978e82384a4e3c7491c55194e2598c1e853b0cb414e42979052114c45e88631cda1d7c329888910d616f410782971cba249a329c5fd10d616f443b886b0696105c0ec83790efa2e5c45287231cd61dec4e08181138e39741e386ef0c7208ec36988a70e92306c329868d0d1e13bc2364b9786961d7c5cb8da517461b5c4b04a7b8dae07f24f8ca7b114d24de31a89909053114c45e886313e2368c1ea8a7b114e0fdc3698c9d126e1e0c3c384610e02173469a88a10bbe2f1c20b8c9306aa20a26d1c45310c627c445e841108260d2c1aa834103b20774414488d80ae0b0a414c339074e22243e583f71052037c07680e51b461eb444e888d1953229447082630b7216a4490849a911b18ac446482987ee0e9c0c78379105216042dc85a91466126c45082e90a9e2bec1e380cd122d20a64fd83a706f223844528ca90ef61c3472382931051391e7238dbc99531b0435c849b0aca35ec2ce88c88a0f1c1428349f186f2114c45e8e6d1cde0fdc6e98877082e32a449b819f0332077451988a10a9e04bc3a58e730b7216a424d86b905d20f1c1fc89f10126058405780a5062539ce47088a51ce61dec388853f0b9a39ee3c28d710dfe372a739c6c10d721bd424d84bb0bce186a737c3d5111139b66e9841095231c8c5484e6b8e462d843bd496192c21bd2729cb7112b510661aa81ed0831391e3808e529c87391c3c28bbb1c85399626f85e09cc330fc1c64e5f9bb222f42fe81e901d238fc649811702261f3c4248b850f0a35c42ce8a509ca721046464e3f83d203a40a4445388a622a2294c787193a1c0c3ab838d0a521782229c74d1c7e114c6958a770f06300436586cf0dae376472680e301d636f456288a11ca609c4149889707120e2c1b88a4e9ca71d1c152868b129622744528435144a191c31587f69c9b2eec5dc895a9bb307cc6ec445390c6114c733898688a722f4229874d1a5621ac444820f0612397449385810ec139263a488a69c8f1d543ab8bd89c871e0c3c286d7107d2f663808bd8983b0d4420b81f303c207a420888bd0bfa2e5c3c187850dae20fc60e8cb10496334271fce3f11512e5e37f891b0dea191c24f8b969c7f21dc3be840d0f461d341a888bd17861e142e681d91c7d38c671889269c8320ac3fd4e3f93be1bd42c08b4e9c7b0f346864e318b76126a4fbc74b13ed247e0078831123d38b62d58d929c471aac3204e1f886a387667f864701c603ac6114e1b8c8e1fbc3158ad31c2320ac6fbc7fb050932c60f08cb09bdb10d451284810c8e33fc01d8deb8c56038c3fb483b809220ec2654de98b721b043bc4dd79b5e39e444487750eee36dc35c85a909352f0602680b8972b2f045ca4dcf876e373611582849b87240c0d84927861206d40d78077124d05de2d585bb10f104c6098817701b937063ac84dd0f061e140c986cf0bb610ec21e827306ee05bc1dc4b1b8e8e2c6a0c9c64719fe1c1c3828193077136b602b81689b4b0d2c3774da38ab224dc0b18169025638826a8c59d0876140269ac54f159d34be26e8dd0996307cc3e54b83910e2e0c3c14ca78b22277a64dc02b08b122f63be840d1179326627881330a7d32264318c8383ee2d4a627c33112492a462e28a9097b32f645284c1d856e24ec0a3883e975b30fc5f84b978eb21d543ab83e1169b205c41948bd91462d340fb8bad1182105c1aa88bc96f716c46f54b539ba6105a5a6c00110c52abe65e86ec95231aec3bd483b8f8620ea505c7ab0f7926ee2608bd692f3207c21f49218d720ba418748db8b623692464c43b0a1123062c784c10c1922f664984171af617645bd48b98c6e196a45ac5c511631b043bd4885894619323f5c7570ba21e12000c00111551f7607e8962873f0e7c54647a58086336a1cfc82308cd000600088a2872b096c14682c6855718dc70840018002226a09ac72509d6)) (q (ReplayFast.packedGroup 6 0x2f642f1841303d221ac0ec8d0d10ee22a4386870f09ee04fc37c88a70f320a4c70a85bd0f2a2a7430f861d09a6157a37cce911d4236d43988bd90bc6248c26e84530c4e1be40748c0b082610441fd81e1028233bc44c883f0a651be67508e911b6a2f642f18b8f07f622622f1c92308a639bc20981e1185a33042f181410df214ca2f1c4dd1082296c416882b104a211423385e31cf52f6673286a4971f1cc4313892309ba28b4209841117b233bc4308a03171e32c2750ce9f114136d674f8e651142225c5158db48d4b1a944544e9f9d22399438688a9082607640f481f710d6228c2de85eb0f32187c70b8e9d89762b024b0c7110e1a2582737c72f0c4e104c0f081f3082233bc7374e9389222724244496192c21512241c545090611ba748ca2b1d252fe63998bf892c3258429f4bf99d22053a5ecc75b0eba2f62488c7430bd624440e58e17066e1012488c5eb17f2244474f861e9d273a4c4358daf1d392d3e3a285bd0bd2385c20086cb12062d3c3784e9f8956135a583c73f160d37b626183491bd93a764548e65882607847324e939246228a732ce6508213a46020803b1b9d3a3612587ac971f33445c74db5822e14cc5228389082610441b8831d03c207cc0fb8db5196139967328c2d1985377601a8ddc9d17263c35d8cec8d131a244534e8981d2164c5194e87916a126a198c6af06621b9241fc7cb0f7620fc668884d06ea178c3ae856f0e1608bc1de4daf8f3236ba742c4df0a053a0e12882ae96f717bc5bd4849811620243e788490f6e1f040a78b771a42179416c8ca50006012a690c7cf10922ddc0a785e50c16329449980170a0a1c043828d209cff163c4644e7b8e623252739c9590bc51be62f188451cca20aa116c6f9045a0e3a737cc2d1982256c732c59b0ed1397e06f8e4b90d6391e49388889c872ecc71dcc230c8d38ae1928cb09b870604184871b0e3e1c5c48f83c700ee0cbc6e146878d0e229a64dc4b3193531e663c865a9c4b229c23588a09c270be45354e1187b222a2707c69d09352ece2c48bb29c03114c44f4dff80920ada6fbc9871151373e1c5838d050209fc5274c7d8baa31f2682c75902da17644df8d0499ab240466a4a858b9a2a126e5c6ad078d37061b78a449b7b16b424d4d41958a35c266acea50702003a654c9490afd313603d8dc2983b18b43354b07822e2c1a5c1c73917052fee1388d2493531d644d489bc9777194c28d4b0799aa291253dc56709c614aa4dcc43908f9233608b89b9119a0e2253ac65308b612c418847dd88921a544c087dd1871289e07e8dfe9383115407e851a917b00c400748018f663a123d2c03d0f491d2607e8e248d1701740288d408a53025c15b44c59002216a229c4c5053e1d7c0c9813f09ee22643ac872d117a2b842fe88a717261e0c3c28dd9145a1b2c4358c4d0b7a14a422981e1028232c43dd89bd19a2213444b87490526252c452886109ba3992229c4f7032604fc14f875f098a1cb445e8899145a21ac2de8529054a313407587590f061b3c3658dd90f0a2e4c57088a7082e104c1a586eb1cea0a5c4528ded113a114c44b8a27110e2284138868a88a717343a4829308a629ea294cdd306d22fea262c29f0ebe064c1d985290e5a22f46268dd901be038c075886b0b7a29d415289c11112249c470890303b2229418c83f70826225c26283e0938337641a5841703b207844e08e6b114a369436b87b70f620934315864894eb0a7c39688bd0a52064c626886b0b7a037c3af8dd310ee105c60e81d914e914a614f819303d203a465482a50e5a324c0a781491bb2105c1a58e5f111214a45dd87850e021d543ab8a51108214143d58581002e1ef4470804b1b4e2292294cb070a522cac0914ca9832607a45a944c590261f3c2ee84c502260712626c1930e5a376445e85fd053e1d7c7214b0781d204542948a32944f045c52289b907120dc461f86d71bed1ac635882430c8126e639c8c4d148925862a6846e88a711ac2a68b06853f1cb422941938e5a064a0f6ce210911064e0c984531b8222f42fe81ed081226e44b0888911320dbc3ac8887137a2e4c6de8ba7052e229414f8355195125866e0887688130be41a58e4a832722f42fe81ed1372289c4b088bd03da1df4229819310c6083c206840892c30d2c20b89610dae1bba513c1ed10d50a7e04587bb0f9e1ffc42687e1053e34741428225045a289c7434dc186a207b445e85fd137224dc654c41712c320a44b0440990d622242de840901f2249a414c1bb17461c0c1c641ed83da3ad44144a8b86de1d646e788869373064c44b49378dae09dc55f45dd838206fc4df838c8a53162c2ce8d7a83db20a40c988630a52105c0f689b88a530f5422988bd06720d041a88529195224dc07280ed112e13144df878507161bfc32482250fed13160e185dd071a10ec2624937917a114c1ea833906a232a4294840f068224dc2ce8195112e21dc2ee89bf0f0e07141c586cb0da6047413888a71b4e2a2c4504ca990ee32a4444493786a20d0446488970bba24da56dc8a715171a2c44e45dd8bba070c1c683890e060dc43c18ae10d9e38424dcc829082e06640cf81dd117a17f451986ef0dae1eec4268b85126f29443c248298326104420981dd10c614a6229834b06820d5445e8dd3112e22242fe87bb109a0a7c4538297114a) (ReplayFast.packedGroup 6 0x130c67b8abb0baa165c30588d703be314a091c1f102450fb61f68e369197155c4654c5b80ba0ea41664ba58b262e92629ccbd0f0d2a6e2a88a9a95df2bbc2154c4d8e4a1dea616c3a914d530960288d30820b0a2c0824c1f89d2152c28e4c1d87b20772605c7510b0a1d82507c347141d2fe60f38da097db044c0ed81489037160448847d1863a2c3236dccbd1ad111062c9873301d2053c0a4896916ee29443048a4308f2026c0898017093e110440d87d10f921eac36d85e497c3167c4ef4bab812a132a5d2c1df0c11290e2c98a42971f33ec215488d874e0a2c4468a9c9713070c1c64b6584de126a5a7c4df16c92ca66df8bec93d709444f54b139b7e217a509c635142508e602e854b074e1d2c097897f04720592127c6951b150926124824f121928e62bd8a38896700ac259845e96070cfc1a987ce8a8313c4094854095fb16644884a6b8856085c4be42c18582121a0eecaed03b9298e3868a6294b705440658c5294431f7434a89e71a1d08ce13582331c2909e636a82790ce1286e0218a0b86a60ad24c2c7590f0525860208cdc926303ac589492786a60cfc4ad491187b61da2481c74f0ec1207e40f883891730f344c348b58c6a27a447889e704ba32fa445c5d50a611d963668c1c83bb1d94208841303ba330a440c1f1130921b60748bae8c7b003431e846b1a8d21261db83230f0520fe24a84990d8d202e26e85330a56046c62d47c38a5a14ac08e8b448e530d1c74145e385163a6229cc2911c5d10ce04782f68003086471b800088071cc440543e1807610cc2404375897e131c6bd42d7815e227a0f9c7750eee16b4594417789d6126a0a0c6b71171048e2cc8a30820b097416240af88a622ac2f18141015e3ad443540af828202bc2f18177020a07dc451840f1cea1e642de8de90a722d3c24d41058282178c73a8177070a02bc09f8bc310ee041444c88a3082e376419c834105ae22940f987110246338c1ba41239132178c45183e101d6038c20b8341067223046ec8bc310ee39d41c284f7027e1a7435c89ab024605342018583146218242e989328807228c3d5890d0f7a088c025800f08e632942b185cd1992307c45041239182100c2c186091992048a201c8c11846256c50484ff0c8d0dd6451833905ae22944608403092a159439487c31c3e0dd23e1c401124a01c404947298be23382201c40108050f8620b8341118237645e18b771c3e0f82201c49b0d8235920f9c417068223046ec8bc3116a37b41ba877b0b0216c4595860909361a740f98cc901d6048c0a6804b12661efc2e9882a86eb230417c86b9093615941f080e301d6308c323864909fe1fdc304860d06ea089c3758403141207040a683bf00961d6c505440391021d6c4ad43e18292053c67f8017009624cc3df87c3021a1eb45c58be906ea089c5d242d78d7a098c18b8071153904165e188771cea13dc3cc8daf0b7a37a43888539093617a420b857f0802100c19c817f01262bf40388213020a36220bbc141015e10340bb81f70d461ca445141778282178c73a818f08a602bc2068bc310ee105c6ec83410d461ca41f0889711460b5c399836f03720e341c580eb0f96373c52788a7044a0a5c0bb88a487c3105c1a08dd90bc639d417c83e111591ca63cc85bd12221de2351c8990cef225c32bcdc1114107ce34e86b91c9a222a0bbcb8b09fa1d74430414187f605040bb81e910d505de0a083b3015e178c73c81f3082e195c074889702ee228a32bc417068237642f18e7907c221b20f9c40d027e0eb40a080af0bc61e645e184170672375c386871110d603a471f814f112e21dc0858117006a22842f589611c2e15143408677059505de1aa83411786114c0a48113022e21220a0c65703ee228c32b80af0ebe36bc2f1840f03ee07cc0f088970e661a94377817701d605041c48e611c55195e20b8dd906960d044448897031e0ecc05783e10f3236bc2de8de90e2214e4581849a87c31ccc3af85e311460f8440888130f9e044c5a8838d14420dc461240af815e22a42f183d910d502be2f180af1ccd048e504812285af2304399836f07160c740dc808b0ffe1edc3e58a4516ee34844ad82d70d462094399838d021e0e2c5228cd10f620a140a78bf9002e119450d866a82ef1bd43998da719fe2e2449340af815e228c6418903015f22a42f18a6b061220fc27b87290e220fec58181771262003c43b807714b6099c5c7830d062a26bc057865700652c0e2f48e2c92c317ac4b04927964e10f4265838b187e20da41fc83f114607dc5a9883f1207228c45485e314d60c24206813f07f626bc1d6889706c201c448180df124e042c08b88a11756003c130804f1a7626ac581865509622f6635686c2924f1ccc1c6870315b9240e2c88d00907f22a42f18a6b107e24c443b883f061205dc00783fb14b6225c399801107fa26bc4818095124e2fc42c087030ec12e3e17182e9120638c252dc01101be225c3998be117e231ec5d6837306e2140c42089090b1220cc5e18bd3196124c61848177001e01dc1308d9f120626bc130807706c224c45788b030d5a134424d40a78366029c0d7492984fe1fda43cccab0c9105de0be817710f20ff4626483f8bd216ac6e18d92809f013c13080328bc7114c2f188aa8df324a4337461f8af217ea2f1c92311463a4474f8db51d42))) (q (q (ReplayFast.packedGroup 6 0x216240ec34704a211e449b86f5056e246c32684c30982132400b86ff087e20745cc4edb8c4e1cbc04a89d30c8e1bd41238255103e11d42398b430d2e09c46894a2795420874513447984a20d1c15b864d0dea339400b8479103d3b6624c85c89daf11b43414c4f989e0c4a76ac46b0d351b0e24a84990d853b4e3a3846b154928ae1ec8a2a8413082410e80929da3016c1634ecf98162c8a751ce491d45029e0c080a69d9b16a42dc849a9d9704bc1d2821b02ce3b2602c8aa09d8f13ac2d388f09d8b2dac761ca9109353b062e68daf8e8e13a46d74ebf957210fa61ecc3d00953af617386b9061d3aee08a81c49d73207421f4eb78b4e126a758c463098632bc2978531007613942eb89189d5f1b2c3414ead812e2e824e7c887137a2d6413a89ce9d57002400682689d5335bc1498a2f08d93a8e149894a9d172edc7454043898611ec2408043161920060df88008203063c08043878e0e0e1c2014bc789a61222379c4dd178d15e62bc87208afb15f4390433b8daa0cec3794ea189a608743104e9f8436058a74cc5730af21462056c4e9015926d63478635136936be2358dae9d23187405a86189d1716e43bc4e5b8b6a1dda6e7c5590436188a220c1eb0881202e39f880a8e7b1cf46e74dd18e7226a260ac73518291f0e39f87c290931d6442449378e7224da2eec7390bb91f762ab87dc914f1cec6e8488b8d22229a39bc737111536b61d48dac8a8315442a04e15842e38524c2c73913092e3e39c8e76944f0e8c5c748a38b5e396a000c08f000121be2ab8a268f4316d443745fd8bfa1e822adc5fd0ab5158e2fe85628abb17f42ae42218bfa08822e5c5fd0b9517262fe85c88b8f17f42e345618bfa15823d3c5fd0f4d13662fe84d889ab17f426a45f78bfa17da2fac5fd0be917e62fe85f88c431884451461b8c36228a30ec61d1145186630c88a28c47188c45142198432228a10ec21d1145080e10188a2840f081c45142098412228a2f3c5e7114516ae2d588a28b5316a445145a78b4e228a10dc21b1145151e2a388a28c2f185c451454f8a9e228a2a6c54d114515662ac88a28c27184c45144d189a2228a30ac6151145134e26988a28c1f183c45145ed8bda228a2f4c5e9114517ae2f588a28b6716cc45145bb8b76228a2dcc5b91145133626688a28b6f16dc451420f841e228a109c213114516f62de88a28c23184445145558aaa228a2dac5b511451e663cc88a28f3b1e744514215842a228a2a9c55311453a0e1a886f29cf31ad44da4b6d8e461aec5b64e6f8e8e11ac3444e658e4e098c5094c058d723012726c4bd0b2a18324b1c4490aae258a4d2c74708d604da053c0a7134a06ba5b9c37d16e538fe17486b70629207e24f843f103e132a576c6cb0d1925e63b186ff0c8e19243b48aed10ba00742cf897894031a545004dad842e36b2718c6931285364e1e8898698731a4c02e8d928fbb112439387dd119609741328471001e13a407a851e94e30ea453849558e4e112461c89550a4138be31a8720978f105c5e384108a8311ac2a049898a9226226b3c6b51acd28862ab8a2083cf053c0a581e7149d38b641e8e2c9797221c4de8285021e2f2a716ce4906f61c82715c23908de25426b1c7231ac5388e17d86ee9c3f045c4de4e1789762c4260dcaa7183538561b28a969beb0acc17d82b4922f00341728309122d0dae17c836a9bdb0b14161805b0d2d37a627487470e4137960748a329baf09445124dc3851a1a1a6dac5d9174618226d7c5490a7522d61a386ee8d63118c64e46658cca1ac2198c6650661229e45a88a68a7314e445342338466229a509ca13114d18f631e88a696bf19945af44838cca120a6d1ce8b114d335666a88a697072e0c45348cd919a229a58dcb1b114d35766ae88a69b4319947114d6f9ade229a14bc297114d008601088a6872b0e5445349019202229a439c873114d26864d088a69897312c4534895912a229a643cc87114d252e4a588a6980b301445348eb8cca23aa5cbcb97114d357e6af88a69a6b34d445349c7938e229a52bca57114d364e6d188a69a7b34f44534d8b9c2a229a6c4cdf5114d35866b088a6996f32dc45349b19362229a6b2cde5114d250e4a188a693af275c4534d1f9a3e229a635cc6b114d2ba657488a699db33b445349f593ea229a4c6c98d114d2d8e5b188a6985730ac4534b6d96da229a5ffcbff114d306e60d88a696032c04453465d8cba229a4f0c9e1114d27a64f488a693e727cc45349899312229a14dc29b114d0a4614888a68d031a04453467b8cf6229a146c28d114d0a6614c88a688d711ac45346798cf2229a371c6e3114d1b8637088a68cfb19f445342938526229a3a0c741114d1d1e3a388a68d231a4445346938d26229a347c68f114d24b6332892c8dcb199437242a38cca0a8a346c68d114d1a1634288a68d071a0c45346758cea229a374c6650dd119fe33f88a68ce719cc45346418cca190231dc63b114d18d631a88a688e3199423846978cca1a5a237c66508dd1a66332869889af1624742419b83360532256c4ad09ad351e40983dc8f8b01143e247d1808a2ccc3e287d1056534c6605895c9a43274c00e864696d3044c5b44d0f819a28e2670c3d3121529ae1d48a6b06ca25f2262c4c50dbd3376133866099631324641c3530de931ee586806491af) (ReplayFast.packedGroup 6 0xd6644488ab00021dfc08583fb06b10e660e580570002227c3bf8e011156042c09583a70bc60fec44483599cea1cc41a58a41166a1e220e5ce01153a22aa0c1c12b024e042c3bf8525074e05bc02e869510e6264c238800f04ca22fc4cb82c882df1cc4292846d113a2a646b7413184c2222208fc45504ca00ca000c183051e0a2c000811f0262063c75a8e7d07f60d6400481ca82630e9c43589ef14a603dc049800f09da04c208fc00103060a2c147877f0a4a0e9c08f886b1cc639740b1815f00ba156a08fceb507f62bc2000c18305260a2c3bf83a700022a744f7811f113e13742c9816f0a02164c0f88bc903e2164c26e850311e603b40728a5482df0e9c0c1828b00022a744f7811f113e164c0f8829304e21dfc39d84150cda183208fc3a703060a2c0008a9d13de015c1fd8899052609c43bf813f070a047c007801101fa05942ab889d09a20e640b788010c5e100a1ccc4030e0e1bfc1dc411f874e060c1458001153a27bc0f88057012a0fec44c877f05260e64138813f070a02ec07a895f19f205ac44e84d107f2175c08f87e10f9e105418d83b50e060eea1fcccf91ab100063bf818305261cec1cc828f04662bc400081cb8efe060c149873b05160a3c1d3800f11d6014407e83f91dce057a0c1c77f03060fdc20086128307072c11983a7129a003c1be8b730e561d14578800181ea257c0e78093080e00040c1494d8efe0e9c4bf88950e561d1457888ab11d60fe404980570002059c2ab8d0b113923ae3bf86139ca222aa1acc77f0a4a234c435889913e20fec4fd83f911d6003c049800103062bc20e5c3a700a2072c309894d04c20d64529809311a60fe444c494d874e39d473e83f714a5184e0478ae314a639f20e5c3a703962a7400589ef03e22b8c520888883970e9c70c80510efe14945f58af1115603f40af81cb0002024c1fb861311311dfe4508b59159e152c70088ab114204bc3a58acf0aa21dfc2378293074e25fc517800f16b2309c2a5889d113e10045298df910d5224e22988aa8eff25344508893159e152c44f877f10d52536450812f0e960e9c4bf800f114204bc6138b59074e27dc5298e69129927de4508acf0a962d642008af0929b2d6461c88a08eff309c2c98b591142114c097874b0efe15144a688aa8eff228438f84f10e960e9c097897f001e27dc1478a53184e2d6459e877e959f228456781d916b230e659e8412959f228409783a702ce346c02e8057188e27dc1478293159e024a613c8a10e9604bc1d3854f184e311c4fb828f052630d429180930bea2b3e0eb846f159d30d602b821902cd309e450854f0e9604bc1d38d1b1c3208641cc8522967b2cf45acc23311352cf61d3874b025e25fc59e83b311a639d44498e95001d2cf644c83a70e9604bc1fd8de7052638ac578ce01115527be4358e5d13dd2b0625a849a91cb2b8c2f1800e917f34cc05b8d3891270df41d389f709e20a3c772435986b238a2286c5110a1a05a2119c3e507e208cc75988aa8ce31d6461a46158bf6186a309cb590aa905c6231873b184e229c201867103861bfc36a83b90f7605c46bb45f580ba15640b344d188c61cbc61343a18b9a356a1cdc5730be908ce1d3829319f608cc1cd82c2846708cc1cdc057154108ce4398247052639241d3839b13ee0fc41d0825b107a08cc3658beb10e6229445589ff0f050e8614983a7073627dc72483a1024e2a8410b824719f622f4007802d0052098457884bb1582085c1d3816910e60a4c7248c391b161894387863b09a21b1c26a86150c261dcc43983e50c92239445f88e91125134638d870f09521344290855a87370dec1be8aa1042e0e9c1cd8b3d02bd334e28d84a71ae6116c04680b10e4e05a40b0893d183e0e9409e49558d2a2552465c219040e024a11cc05d0472232c2388872999f1c9472d4c978432134c3104c7d89a6188a2bbc0f3135e0ff41ff820b0aed2cbe41e828d1cdd2b36634851e940315542da893c937f156456648f789ca046c29647a58c6a1a444f38dc3001d1c06146800e8cd3099450044a3965e1822045c6350cb5021602e855702d1000e63e85d50e6623dc4d38787137e047408d87010eae1d541c5852b064a19a45918607010a1f2404587c3191a1ef43ff84a309021e940238003050902162ea87330f0e26fc1c5832501092cbe04f8606810b02144d38c970baa238a513cbb7144d2c561d980c48de30524756814a8c971b7c37841e784ea079c58a80e1029a076c66d450781da10f4283864a921f240c5f187610dfe191c325890e9377094c59742af8e6636c477482af0496239c6678a0b1376334c5bb49bb8dea26ec3774ee9999e0ab45bc8cd316ee39fc5b4892699a7050c1c44ccf941636c46048ccf056a092c19f8a4f19a61f2a505c03f1415333e60482b705660cfc1a98275149e333c66d49818d2a260276cc4971db10c9e19382a29dcf00040494909886a191c6d3864d0fde1c14315801901ca1404484858b0b3a20ca772c12701e627bc09880929dc71c942da87729a7b0abc1388684806f0d4c01b82b690e734f409388728c33173425d86189493084c04946878d0e29242474ee1812a1cf276fc61d095218824a6c5cd129a17aa76ec5b90ee52166230868c904331041a3825108f21bd437782b712762e1c32684c30982005c36f843f1042)) (q (ReplayFast.packedGroup 6 0x1cae26386f48dfb01041ab45cf8b9e202a37cc63b0eea36dc36346dd83d62a0a36cc6d30e662b843818c9d071a2c843c346b1953e29c2350c29114e11a7e2a685eb1d42266a286c1e30a1919b60f58a308cd713a42a3851c8c9f154c763462f8d421a7a30fc1e5082d184e26e89cd0e6610ec21e85e319260d0437786f5064a180c1c583711015178e66487c28afb23ec1408ad28a2328241c64015802a0ad2286c1130bba17640e244e78446293a21fc43f0036005c0a744d1815e056c50487b70fae1f7c68e85010a06006c05e80ee88eb2edc3bc44158dda0c7c1ab41e7829a052c1b781b903fe0e3c5d080e703cd101e0d0819f0291100e6aa8646880318e41bf872087f3252457c43f18e263192156c4c30dda0c7c23f8ce5055a011c3de87c9023a39c21f7c6550c9e3abc37640138026006415943598dde0d6437643bb86e62b921dac37117e1020626e8559011e01640408bfd02d10e7610d85591d9610ac1f883ef154202dc64b8d870c450e6634d8ed686b302841ab42f586f63812164cbb7199d0a9e31386d31476191c23a86ec851f151c648428b8d262cba130c639130108e63918e2e8397025455041ad854e1bba0c9c5ad13c5060e26e81718baa2d8a0b7c5551d3d031e063811709cd04ae248854908e100c60188d48823f18ec35940fb8afa15fa059c46d0d1902060498e2104322f1c0b384611a9900061d38001010204ac07d80b3023e30d2059c12b01f6000410c8057010202cc3bf889f09ba22941d38559113a047c0af80df14b1047e02b83a7011a178c4d18219024e0e6400782931a7601bc08f80b881f722243bf85250002020445280b3113e04ac07d8e0111561d1429286471b4a189431386cb0526362a095c0b30395041644c8e67121503ee02b842d086a22742ac84d31d2502ce04080010efe149408280fb02de02cc08f88a50c4e11c42aa8a610d2d047e2698696816702040b780fb020a0e9c05980fd01ea003c08f812b0bc6222414584f7114a000416583391db505be08283a7016603f407a800f023e04ac2f1888905161dfc2928e49107a362c0a9c6cb1b4905461238dc681f7047c09580b301fa03d4007828b0efe149404980fb1c9220f419b8d8a81f700043bf8081020a0e9c05980fd01ea003c08f812b0bc603ec73e8525153a22ac0498987115216d439281510516155419482c3048e267421685190c3e186c25d89b2823f041405980fd01ea003c145837b0002155404088a5074e30d40b38523112a265438a86fd0489041605980fd01ea003c1118081114a1dfc29283a7070a0a9401a805d00ae054c44e8a9d112a2fac455862708c630542ed8b430cd611f436e86d90862390414140b3800215541d380b300ae0414049812b040e058a082c0b300a20174000855501020e9c147811f020a05bc00784ed16e61c34345416f8122268c147837b04b60b841228a75186d047e028805d0aaa0e9c10785b702c6146c329845b035a0fdc24a8a04820b02cc20088ab0102000473e8df700a201742aa87250b6a146c22d80b589621dea059c0010aaa0204452877f0a4a08cc1d3816519e605a4093820f0432024c14780b3001e178c54e8e7d1156261c45487250b6a146c28e899f085a1c5c1fb8d99066e091c4b28d8a81670e9c000855519e605a410c8093041e0594093800b016622f4130851b1cfa0fdc2c085b51132260c45440b3874e00042aa8cf302d20864049828f12f60b0a040c001074e02cc0288265016a227c2aa80fd13b627040b4811f09d6143c2d985b70432126c35b8080816b060c059805100020e9c05a855501fa059205ac0b50d2a22743bf80b300a221cc231873b00020e9c44f84dd08a605bc4558d2f0eca070c08280df02be086454e410590822ee473940b58efe02cc02888730e76149423882650012190c00083a7020a0b24138828f02e2268c0498889043230d445f80b502be155444e88ab01be227c23183fb113223a435286f882e302cc02883a700020234103815f01fa072a059c0b30efe149409f8193113e08e4236889d0d6235ba05ac001074e30d42aa8e00816700043bf83a7115602cc138828b0526003c09383fb153a226404a8219186a27bc2fa85551d6a227444f84dd08c61cc466c8170816700041d388ab0e8a2dcc007837b12fe097431c839d08022a741fd8ad90d2a015c10c839905ea1ab424b8183113e155457b83bb10bd00063bf8525074e0004085812706b202d411c872708da22746b784d104e235d44558745076a003c1bd825d0c72100454e83fb111a2b6402b839901660bd4356849715ea143433043bb8a2205a21dac3a700a203f4132811f058602a454e439d874e09746898a9c820b0e9c6128105001d02d63bf80b511561754398800102163a3c29640b5953a02d43a288a50002015c1ce8293131a0e6412388890c92369431286cb0d090e76452877f06b20004093852508e20e7444e8d5304e20e641a48888873b015c1d3855713b2123c007828b1be102d6452877f06b2000409581270a4a0e9c4e4839d00ba155c3498a9d016a02143a480fb001e21ac2f181f107f6222473a8a40816b155c02e80b3016a1224216844b12ca003c123888c873b227400083490d2e22241498a9d073304ac09383a700ae23921acc89f0002049c1d38e0103960e741ac83991545) (ReplayFast.packedGroup 6 0x2b662db886a93cb232c0b4816300ae2792170cd0f0a250a5614a82e115b1085610a886a898b0944394893b170e2f8c26282869a270ea443b4b4787a6260a1f7c42d168e0fba685cbb71dc533ee172897d06c60c3a3d4c6490c8e095412687a88573323c15c82ea94f71d0c39044a194f6168c2508e0c8f431e843354cf98e5a2e4a4c4c4e91311098e1af826299570a2c2a0800e8e9f1d3c56e491b9956246a2e7c5cf12192b9e3ad8ae6810302340404b4d969a0f721f6c3a507da27c24d9c72f099226ca677c33711952ca660788988ecf09441ed87668383097c59441a38382068a088c11101c20522567c725159d26660b987e50f950b2e4cc82ca91bf23743a688de85cf18fc17386b299bb112c2a985b50a31336621a8e4299af0dbc2884cc989c203942814b138c0a1bd2529c15b16f2324c66446fb887a1bea50ec43d01d6287225ac4b1096a1462444cb131111098e1318888865b294c44442f985f20cb241fc2f9107d1be617c86f8993b35b444448a7914e22222bbc577111122c64588888989f313c4444c8f9d7a2222645ce391111320e71f8888980b30144444917922e22224d1c9a31111320617c8eaa98db39944444c659a6a222232ec65d11110e561ca888898b735944444c599afa2222577caef1111315e17c8db285d70bac444404f809e222261ccd9f111107ce0f98888828305044444c379d0e222261acd81111126ae4d58888852f0a5c4444921924222220aec15d1111309e17c8e74843f087c444423f847e222260ace03111126464c8888886130c244444bfd9b7e22225f5cddf11112846508888886cf0be41b34bc985f2349a5dcc2f918b12eb6636888886b70d6c444442188422222568cad1111129f653e888893fb27f444449ad935a22224b6c96d111101c6038888880df01bc4444307860e2222170c2e11111020e17c808285d30ba444442e785ce2222185c30b11111ae635c88888d6f1adc44446c785f21b1a03bc07711110b96172888886bf0d7c444426985f209a203fc2f900fd0bce17c82f285e30be41784925924a222218ac31511110c46188888886270c4c444407b80f6222203ac07511111afe35f88888d831b04444426b85f209aa187c30f11110c5e18b888884b7096c444426784ce22221b0c36111110d8e1b18888971b0f5c4f54b838a061c1448d40a78b62029a1a2c03f06892e060228df50ec529be0718a6e96cf2c1c23088cc95f73b844be496f8a9e18723f3c3370dc90bae31f87e6851325bc44442058c7e0a24175824481230ea4048820515f527662a589d885c70b8c44449d989d224f46f9800e905f0b0c162805d0d2d0c3618688888fbf1d1c2a0846b0d260a2c4ec800e8eaf17443ab8d088eab1b4c47f462f8eaa20ba2b6c13d011a25f20fdc75315b9031e5198b770a0634743f087df0f9e211c2f284a2813b045c59e860d0ada211c42285950b22031c317409783f6025c04e82b48fc7137c68e87e310652d8e0b380cb02d11e763ce88aa9627227c224864f1625258e393871b18fe258a566ccbf15992d666b18ecc96871d0c4554b299652222259ecdfb0c151af635e8b3d0ddd23060fd88c0967b0d1c4444abf88d61d1c3448ae904e21b2c55f48bf8c4e23ec45f4b2d89862cb42618c8295db221c3c1827115d92cbe65f837d0e412cb658687bb191620ca590c36f0e152bd62f3861c8abf134c2af4ae5869a1caa0c9c72503252a4e21d8a93180123c62a988f091c32384444426189d213b465f846d1a220982571cbb119cd2b3e2da877a95831bd418f86ec8fa70e3444b47878002225a316c9071131098e34a826318b51326369878704f31b4c26184c9098217542ec87d30c5a2cec62b8278838b176450485dd10520712553c63b0e8e1aa43468ed50d090e7e08b8cd1073d2a8e0678382953b1d1c4504a99971a222212fc25f11112a0e6bf8d4309d62b02540c83d001d29d61318888933326641514a7196461bb2531c62d1a9529865538ea29117222c43b4a59913623be1eb88ee94ab15642a989ca94a71c3c35c86b3065e0ba42024a498a3e14742168581198929065198aab003603ba517c5950ec10266261882b12b6208c234847f01322a224acc4d712b22e12253c6430a8e13a45118b810e1a1d2c53185cd0cd602b457c84a714b6186a34fc8ab0f3a1a7a4fdc72d0bbe1e124fbccdd111127c65b3888893df3aa41498d608e7712ec289428188c62cb439d8cd7022e09fc1408eb0822b1cec231876519de332408a49e396c23b8a4e5c89f139302bc43149a9975a1f2a30cc74d0ec21bb43c085810c3126761138256932f39740d540f781ee21aa4bfce5d10d5243e2c88b2b1816243a196ca8105e20cb434246fb8c4e10d421d86fa914f1c940f9453189d225fa221cab90885138e020847f013e053208ac463114e14c4271811512b524fe2a3893e8c5f18bc415456d932e18322b4c56d0ad2181a4cdc5d11901265e2b3860a83f307940fc87ca932b0bec4e949938b0614024c6c50109c2137c486497f8a8e26a24bdc203149125960b18d8302c90dd61ba86f4903b2074410495f869a272a4a6c25d04c119c6369867091d7229448e887691cb22845cf8003112d22fe36989b30dde02842608c8e911b225c420c0031141200671688968faf0a4416147c38eb22e0a398c2c91135))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac6d3889d0696105c710861f1b4a1bd430280b912ba1b2c51983670e823894540828d0d1907b67108450814f227c4528349113a33fc2678b6e80db01cc036808d036901ce04781b480db227c057886300a2087c454809300e201cc052806d014e0f1c0c081a91cd5029e10f88a90e46227c05788631cc6013402881ed1cba003c17980a710ce2d84762863711421604555842d055619641348d6b057e156c5b141ed843e22a444f80af10c60144206863905de338c24d823b15c6339c1fd856516f6029c3c7878b17ca225c45080df069623e4519841712ba1804674868c80db024c0398071113e02bc4318051043e22a470088ab00da126c5bd80a71142037c519834b1626105a036c89f015e3804455804d012601cc22f88a50156029403888631cc6018c028834b0dde1b2c03683fb078e09ac5f2889702fa0694355800f044607b2036c89f015e218c1778e5d00d909ae1e386b302fa18fc00741ed8d3a126444f821f115202bc431834b0692105c37786f5113a1b2c30286030d6607b413588a1155623dc21e86130f5a15f40fc426b8e86154439081610ed614d43cb41ed89ea15440b0853703d901b644f80af114a01340c78863059e0bbc00780bb10ce05f44508c5709ba160428185010fa6006c3ec834b0f660934180404d809a01b40dace011871013644f8893113e02bc43180f9009a0dac0da404d87f601320bccaab0a02228426d8a7a809b225c5f2821f1152338c2c0889f015e218c07c817900a2029c008818f135e082c02681ab078609ac019842d0a122aac280870909c214441c680ef05420482135c89f015e218c02688970d3a002c004821f1152091c45e826b04ca22941ebc34b144a1bd44e9864d113a12ec309869307633894245426b848e225c43b826b0a7a2d845804179913e02bc43180f900ee05e470088ab07fa398c7238ce30d7230144fe83fb1332091c44b885710ed087e44f821f0e5a2f9445586f707f6317210fc89f015e0ec462e83d907ae21ac18485e5001e087c3a78c0b0b8d1796431886b10ce15dc4508e971155087e1d8889f0b222a4c45283d910d602bc43183d7043e2274726840f1511171e1d883d910d6227c057886318ba0f5c1848e5d0b2220cc3ed87d3001e01dc0bc85c700ee056c57f87bb0c1a105c4e284bb067222ac1fe8e631782024a2e3c3b118ba0f6444f859110661f6c41588450f7e022418c8c930b8e179430347d390c621ac05d8867148222822f2c0af0b22114c45585e5146629041fd80c1017a1f4a2e3c3b1081e0f64435889f015e218c62e83d7061239747318e470b22056c3af84bb0c062adc4558577001e004403b81790356024c0c0804d1782171c1b084af10ee00cc26182471bfd0ec61d8889e92e304c401941bf837e25c208fc2e9023d26ae24f864c8bd717ac4554999934626aa30ac7990c29212642489990771351627585550b4e14725eacb0502c12f1618a830f015226ba5acc7f70c9a2de46aa4af3812a29dc3178ac48433156410c4af1836a21aa10cc059043205a2576c411067a256a095c12b09152afe04684d300b2123c0b38b6308d604f2556c6b719150a7614e86b292cb04a44b24aa7976e2d646734a5b8e1e2afa4fbc5b110d516be2d7886a93db00bc00747178e2e1c6c3ac8aec8e930e943a48aa08b6f16042db8e4f10d50fe62f383f90afd14c6399853092df1c9c2d989ec92a711344fb48ed8bce25ba462c2d5113e228e4528da711390b56074889e85a70b4c16a890c8393072452d866b02751cee6ae8dc30e8e11b22fcc21b155909ce21a843b087a09ca2f0c0e917890576431889f015e226a0aacccf113d01461bf8381001e055402880f902ba226a29cc73b0de912c645483c18e9a083e56e889e82ab014407c8155041e170c427802b0369083e1078af082ab103446f815485db2a2444e415d82ba25f2107c05101f226bc0aec3c11a89055603b80f900a20f040d54079934604c418640519cc62314476820d11be083444d871302aa338c3bd815d118a398c07c871f0e321c7403c8a9115e6014417640798e2605540ae88c5041e1c7403c866908a30d2444e40798e260554671877b0d8e0572028c05101f21b1c03c84b10066091c452889f144a274c44e8a570a710576389815d186d0dae10589ae85db0554107820101f21c7c38988ab1c0236542a585f91146126c22885c1109d05562f081551cc60bb438e8bd50d661c64462829112960dac476c07711d9231610681d916a6226a2f0c1551cc60bb438e8bd50d66082c6b089af0d6a398c107820d06f222ac5d889531c0217841998003154e23126b0ce630e3a2f540aa820b041a1c641488d8b1c6626bc3f288aa82ab082c0aa8c39935e22aa476c1311871237e52c88a882ab08343f284990402083c3be85f7041a0de438f87190e2631fc23788ed02aa2ec44a941558efa055400188df15c12f5619b8e628fcb227c229889a8bc322bc22988b282e70dbc2f088450fca20ac0b98bd49abf049c4b24d5989d215246bf4d538892193c0e04d4d841e21aa6a5c05716c635e26a4c09512f934ee1af842a9a7316042cc888f0a3534d61238bfe926733944994d339266052a697c1f519ca053a57ac5a915e9349e2268a5694431c9c2248a2101ea13b46314cab8e8e32aa130cd6f0d2218d46af89e704c1) (ReplayFast.packedGroup 6 0x12ae37188aa87d70fac45544a38f1622aa241c7931155117e3c888aa88af1e5445543fd8f1a22aa1fdc3fb11550f5e3cd88aa87971d0445543c38e8a22aa1d3c54912810e7e39f839e838b1ce40e2439d8e6a132213cc73504f10dae39c878286cf189c69042b98c2a188a05fc009017d096e12d82b886ab166c5494341818e27ba197c70f0df10cb60f48d9686531ce441443238e7e2412190c25f19f50c261d389e485e71c943d042ef89be264a171c3a507390afe00b8c3c85771d343c142a18e46368a14ac72519b909fe3938d5284ef097c14a426b86fe245a127c73f11ed08b62ac8eca8447156464b406f8c6e39e2027c06f009d087e383822c83f318dc55641ed8e4a28020e6c7470a81070e132824e836b0c846e64179815612b209ec6b514d1035609e80d516b505463bb87750d723b32077c9631441031e3bf8d6f0a4a11b205fc0f51abd029e1918b1e811f25ec435408d815e227c5fe8c8a802b330462f801480eb17a445540738e4a16fc45840518f3222aa015cc5d07b2014443540159b363334576400d843e227c454800d113200ac00a8073015e218c000889717ca0dbc1c5838d17b601d418e8c931432327a03ac1c3015e13442c085830b1e18044708417114a0d543e7895b0fc2347457340738056087c454800d1132227c0578863002a000444b8bdb17ca0dbc1c682a5179e01cc1a088e309a216042c188e1114a023404781e500ea18a44ad408f815e218c000889717ca0dbc5ed838d068213442c188e3179e0a94652889d1c3610b427c8a5715ce178c450408d86de0e2c313827f13a6191c690825709fe13e43fc8be90e1501d620781e5039a256c3ad8a0280e702bc4318001112e105c5f2836f071a2f6c0398b1309a101ce05788630002225c5f2836f14321bba00ac02b001a226444f821f1cda01d46e98014809b1cb473b40158c3e22a443b88d307962f3c04686090946181c261889d002a2294352879f00e61a74047804d0ddd023e05780be809b24ec36a8d34802b181c26184a308a622ac5e780af17c61bbc02686d50da20c940478015105a029c3df404d8c0e130c25186090c3e02bc0fc87c90faa1ef4026801512ba13446dc873317dd02fe0fc895b014f1f54026408f8e82227443188250f82119c00a8e7b04e209dc4508e25112e04bc4eb8b971bfa1c4461b408d90ee2c4c5e140759ba621dc59a8bc280e72a64761404d89be1d745bb85010ae2006c05f80ee80571024006c04d10d628fc026886b03e22d4c10f88a900ea1ae4360849b0aca029c44f80af10c601cc0da808d009a21ac2c9894f0b9a00ac70088ab1bc6227471081f111ea229430684bb19920a94000889717ca324c04780c7001e00343758416818f0a941118c5b0c4e274c69087f6811f0a94057801100de308c32486470fee10b41b88225009e14441c780df018d003635c86c109362294004800d070213cc0c28d290afe1dbc04787150e8205e457589d3087a24a2047c7210f2e36840474075814e227c057886300e606d4046804d10d6164c10f88a9129e00ac70088ab1bc6227471081f111ea229430687750ef63b640a8849b00ea07b419c8dd3062e054c53e8247001e294c4e988a10e8215020f6c86b03e2105a0e9c50719b600520a8c4171c0222ac45284bb0672374c0a98ca110960b943c5891f0c4a19043248693048e3b4433f848a814f227c026886b0b26103410f88a9129e17340158e01115607c445281b5011a183425d8711014e1db43b581d307f61e3c20b832d0672374c0a8849b0afe0f0c421825b1789054603a84b902a20c5a0e9cb5302a702344d18152814f1c44386821f1152227c026886b129e173470088ab036a023403981f10f2e105c19c8dd3014e301462d81d30d821dc424d857f0786210c037807883a7227c026886b0b26087c454894f0b9a02bc0158e011156378c44e80730f2e029c3498c5b10c606d40468e2103e223d4452860d09761de40a9800f1942150424588a10d022ad4529415380de04c418b40a796be1b9476c8778811f19f4339848a80db0ff4455402b809a087c454845700560b8c3cf88e1011e0ca41898ad1061e00a403e402b843e22a4391889f009a21ac4a781f108ae1e7c470806d04ce07b42e4857502a6099c2e6802b00de36343308663012618d44d781d31156120c5d4406d913e013443581f10b26087c45480af10c61e7c47080a703da172442582e5082e0ce4036831700020a5c03e82a3014a25b411dcde3113907b6470879f10d607c425b8153862e0ce420b40a7809a21ac0f88a7516a501b643581f116a5013644f821f115202bc431840d009a01b405381531522398c46d849b0e462d843ba805117620a843c7826a82a72a44057886300a2103404789af065e0cdc57185b116c209ac24d40a7809a227c05788631c0222ac0a983fd014d054e1848577001d029e44f80af1c0222ac1fd889717ca087c454886300a226bc046806d1cc6236c452804d014e117c24d82a102a607b411d415382a609aa150c3c305de265a11dc69d00da013444f80af10c601442068dcb0d5a1aac0be834b0692105c007889d0dea181411184bb098202e41b383d7048e0954122898d04e20a3415d8645156619ba053c08d113e02bc4318e631c0222ac452821f115210342e28e4501be39740798b77014e)) (q (ReplayFast.packedGroup 6 0x126c1ea873d09920ba435c86b280630ce46e9834b02620b0c0188023109d08f620680af113e0e1438c836d027e002c1bf823d046e09045f283ad11320e34522810b11421e340fb8bdb082e104c19c8c5d1cce0f24647891500e62384186849b009a01c425b8dd3074e017a3c6c36d071a042c35685470eb22a143c2478b808a292a3bfc3cb09920a7434646e581fe21d457846d9898a22d2350c07701f22bc230bc1631a361712308c955130218dc43a4327801632ec1938c248a17349c655429590da11020f0c6a11c6d061656c8547042a027e5dd8af0809b22a404f804c815b15f4626404d9c021c940c2857d0ef6078444c804d0b9a06142068a0d16ae38042be87250d721b0424d877709d615fc5da86170c8a05fc05680ff10c622840078dc11001078670081850afa103444e8725039e1dec5da8295015a22840f08555111e35341cac76d0c2907864318b0b098e0782056c54701590a56700857d0e4a1dec0e78073052a13ac0c08c510c2229720f0c72d0c5e0d2c6d28b0b082e1b5c25f81e11a810a56039877e830b1034396889d114a380439281f3114e2ed42da82950f1601cc24d856509d631442aa85470c22218c450857f03d2044451e816b030a324c20b862f1bb22f0c6e98c5b001e00445ac862b0c8e10c44ad8ac51d750a5639688991d6a2e4c5ab8a2d0826104428588631ba60d443fe80011516225a0f9c34b07aa10420e7c7250afa1dda04fc1cf03e638042da85530e4a1cb4452809f0f1601cc24d84eb03260a5421688310c8e193431287070c4e091c3728de9112e22841c58a4504e2218c0f6800f05ca091204fc72d0aa611cc27b834b0dea12ec20b81d9013e186c2e687850dfe191c324801d103d07ce2048e010b6a154c392872d03e62264450804d16ae2e4c31785cd0bb6177c1ca88631bb228b46e0895b112e12743c5849b09d6187c68182950ccb38b400743958b6a154c0f6886f001e12d475a84110672374c02e8693072912d6392888f026a11da0f9c899009a2d5c76041cf9c02073c43188a5081a12d40f981f70e4a19946cb857c8ccb152452f8c9101be10b40a4810b1452262225ac1f70e4a103425a41f38e4a2ed40f941cf9c021c94206878d0f1e07c40e784b59142175430485810ef9073e700872509d215e436c83790e9604bc1d38ea50cca0f1c0e784b48af313a463f84a51b5e07343a38831150215e236cce01112e155c36c478f8e4a15f43be478d9c0222642ab87251caa2f6c274857d111e147230bc5210a3a194c30b8af08ccf270c46c8b0d0cce191a3c5c6b9159d1dfe35c849a8efb2ed43bb41d58a921f7c0ea476f9da61292052c417082207641ea8af1035e01fc0528bd48edb194c578476b8c561d76527838c8e9f0a3436245178a2e353a3a2c0bd10f51d0e75b889e8e8317ac5a184d08e7f17ac5a1893e8df3015c37bc3f507e6024a375c0f504dd1ba62a481d48707002c1c1448f94662282243c4871a2e123a2fdc83d1591165e43182d51c0d12964c485fb1b5d0426392810880cf165c033843109491b9e14d82f086eb0ea4106842a84db06ac18b826d03190ca644e8329069220fc5674329963218d4391856508a6227c27586e5112e0d2c3968da50dae105c19483748dcb392446846e38e4e29d460a814109361b8c2d688e08dc729d460a87270282126c27588a90dc2316c31a826113d2279c44b891f0e8e22842368c1d0006233432288628dc334b445446d5881a0a244708bb50b690efe3ac83bf0f5e1e12356c4e90a8e2d0c2f583a715f11a962a8847088bb01c40d840b58ca606cc017845d08b61c9405a467f84a21cb41a28db1144a0d1c3948b1113fe2f8c4d584cb164e20e45d18b510f6119f63968b9b068e2e4c3ab8b4a8ce7173408589b08cb301c457846458aaa223c56c851c8c83223c60f463f81fe32fa0c4c499186a073c0c446398b4e25d230fc5af12e918564478ad90a35184e35683168c070b941358181078d14de221895b0076006c59b44b58af614da056c4e9096a02b20eac4e9131236bc4d281d5026a14da2fec6cb0b9a13422fdc1d50a6d17de0be800e806701dc01941bd8ae2171a04bc1bd012d17ce0be8c348be3014c07c81688bdf18ec26484d10d1a17ac23645ed896e17222f4c05b09a601c405c45e580f60c5a297c4dd168a14ba2e5c18f0ee517263f384d08b8f27dc24d45c581e6003a101c61d1d22080c04945c382f22bc22e0c6cb09a116f62d5849a855b1cfc156418f831e17222ddc18f0b95041e0c781068107063c041407d831e01f20c4c18f0311062e0c7818a830f063c0c34103831e040a0d5c1ab10d506c60d8886a836706cc43541af835e21aa101c20310d5084e109886a8b6316f443545ab8b7621aa2c1c5ab10d50806100886a80e301c4435407780ee21aa0d3c1a710d503e607c886a81ff03fc4354211842221aa105c20b10d50836106886a8afb170c43540f381e621aa03dc07b10d515de2e0886a8ae317144354181830221aa0d2c1a510d506a60d4886a82f705ec435417f82fe21aa0bec17d10d515063be85fc88171df4205453d8efa1e8a29bc77d0bed14d63be86e889f31df437344df8efa17ea268c7971155133e2f688aa89931b8445544b98be222aa1ffc3ff11550fd61fa88aa87e70fcc45544b78bde22aa256c5f31155) (ReplayFast.packedGroup 6 0x22a40fe848580521066670840587d62262101c3eb04050c8e2698dce8407227c3f8889883fb00a41c281fd114a21dc1c282150f3a10341f583f50dee0fcc1ad809508560ebc44f81d7064616042f5854f04050c8e3998391113222841b7890511a9084e2a381c88337045c0cd8a72839317ac35681c90c3907f601482150f3a07f41d786e5085507f656c8029042a1e742aa888f072a185431181af090a1c62015c3a5081100a6014877d0055026e4c18898805722a444d802914b2307410940299136227c057809b10c600a4015854f057207cc2d8402b8056026c45280291136227c05788630f0e0d2c057886300a21bd425d81fd0ab222841918d4d0b62188a191c34b0de507f6450889d1b4a0d2c37a8733015e10d448484c70c8e1c1c1918a1903fa105a014c02b1136227c05788630002026c44d889f015e218c01480510a9e17ac3a0833711963a743104029912e026c55884051136227c057809b10c62294484889d0ab2014420c8223096601440a8870d09a20cdc20888cb067218742dc8ecd0ee21abc01444b398723ad220cc8a51136227c01580af10c62284484889d09ba35442e684cf1cf614cc4d18461023a12cc18c806d1d6a226420c836f15ce2d144e8895b01da2d3a259c05d0ab2232c04984d3178e12cc54b440580a216c40a887790e1a1c4435c86c1093601d42bf818102f613442e484ab0809026e46f88a50056026c44d40e58b0616f204dc89f015e218c44f88a901ca0a94483889901362274325cd4d07fe01b44d1809300e2134c54b435586aa2cac617887912061d8421e824d0ea22432188ca070621026e21a8c2f1766166c12b402b90ee00ac04d877d115100ae44d802b07b2343204dc89b113e02bc43188a5113600ac325805111520144708809b113d192e44d864b0a9e1d0419b88cb0e79026e2cf809a8c97226c44f802b1142374c37940e58b3e0f6404dca9512f1021e1288a25123a0adc5c3864d17c6005c0438b8b0f5a162c0728e84810f1efc42a8049010e026c32542b980a217ac3a08cef0c3900ae43b889b00560ae443180af114a369440e88eb098914e6637889c868b094437789d315ae13146d88733068a2fc215cc02b1136272444f877d115200ac44d89c9113e084e56c8907113203fe03683ff012601c4109845d15e203fc3b641d78de21da2015c877114a14e4128802b03ae1c7444f41d780a216c445282511a9a226c6d289d30d960f2c3a084d11622075c03a84bb144a0ae452a889c805700ac45445398a7221da3bec051199d14e6015889b1a9a0d4445480510b621de435c86c1093601d429c473d8bd618843a084bb0d963a0a2f7c4c90d6504161e585ee8057226c015834310ed00ae082889f111e3534015839484af10d46d3864d0c8e1fbc00c862b0f561fcc12b41059a9a226c39e875f005603e4079800f0a220412015c89b0ebe35340158af1035e01dc082876d8a2217da015c55911361d7c6a685810b0616ac24d802b112e0fec733876880570e1448383ab0ed222642f8802b0a2217cc007473d914a227421a8cff185e241c06f858111320c4e1ff806d06262bc238ec5551b8e185238cc61d02c217ac58246f1998a1d84481843b0ea21d4c5a646e587ea0d6a355cad90aaa223c30a839502d2058c0d7848501a628e430d439595b2155444783948ccb15f439284e914be03fc332466f96ae32da309c40d154202544608d7a8bcb1aac3548ae88a230dfc30142f78d82179203cc18108ba25f2005c00b05ee01e225ec5a9043623b225cc57b08ba1bda232c95b121a043c624445581be10ca03dc57700f62bc2219c6f117460522209c74d179a0daa12cca0b06a609d412c43bf8e662f843a68c0106de364c4438e1f137a26140dc8b8f04ea043c317895901d6029e05383be881327c41088aa08793087463a43c586ca1bda189c071012500a6189830f005201f2179c89f0892258c393864f1112097c5fe8c8b1599004e13d801305e6119447e866e85e7208c61f838a85d3229444e84c3157622842748cfd19ee18342e685d903d6218c2a58af9025e225c0308937165908f631b825f19162cbc5d642219a0a33e45a541c7808a043c089811705661f444dc8cda80cf12f4033415b8c260c32018c15b038e1c4c3bb80311132056c057889f145a15f20e3c031113228b40e341e9913a158426185251679071e11e840d03d200c40ad875f015e227c389813f0afa2384458877b009a1ae4028849b177e21dc174800f01fe01dc37281b3038e0884219807885d31c7c06780d9036615fc0d780710972088211ec37b047a225a0f4c4090063056c1bc8031112d056e057889f06da22a40f4815b1c22399c1bc889717ca0ba42c085af0aee2b64288849b03ee1a746498ecf0c190ba645481e902b6399c7098e1100ee02bc44f80ff15e206cc0ec81c7078a01e45a941e9906218b20adc8a9015e227c38f87131456104c49180ff03b22b646d58df3109e29543b64031847a0e04007836d148a2284057889f0062104c0fb81e901fe0bca018c75f047a0e04007836d148a228420680af113e1c4c38e8031009a11540ad877d051d056e057889f0b5a15f41ea808c806308f41c0800f00220e141b68a4511422f941c6810b071609c4206813f075a02bc44f871d0d5a07dc20b80310b0216fc2d6857d02b6))) (q (q (ReplayFast.packedGroup 6 0x13ac4e983670c8e10b428c854b0aae228444e8a8908c60ab2189c72503e2126434e86b904d61dd43bd8581146222742ab82ef11422d0c2748c7f001e117c55442ef83e223cc47c8b230c190b860398bdb05c227340f88dbd17b61c9464988990936316c2b289d9114223e447a895b0fde10b43758cf504dd0b8602d88988157226c014804f114a02ac057803103ee227c392857d00e61dec35c89cd0936324c27580dd0c8e1924216801d04de037c07b84e702910ace5a1807702620c5418b86af134612b426842878a2202d412dc00f04470e042f940b580ee04c44fe40ab809e0e1405588630e4a15f43bd86b900e6229444781c7093613ac09a826f085a191c06e8557016a116c0bf8382843b0f2c27784b708d61512100c43505de30bc2c7825682f708040bd81ae841705ec0d289a3061907f62b08c5083cb10d42618a4b08f601045608b0c83a728242eb87888367082c100809280db10ec617405b8d7206c2027c8a9113600a402780af03ee005443887a7120e226428883ff187201b44d183fb027e005401488a5075a016c4e982a3048e37b202dc3cb035222740a9869300b624e20d4c4c3194a048e2fe86ec809f22a444d8029002a2294431800d024621c4027418b87b21da2027c88f113a241c02e8899038e14442bb85af009e126c38985150be630d400781a912e1048e091888f120e302c54488990316079420781b2838f223c0c641b39b36330a02fc317061e01c403b892d00bd068e20a86f4809f14444478557149232fc61c844b009d062e51885810319005600a887680d701dc68340158316229400a889b0052003427b82511042274c36c4015802a01ac44f889b034621a401441a390c61c94014857d00e61dec35c83510e4a223c544849b113a155c30f406b89ee02aa003c24b000e1eb43d888150f7e1f1c2c98bdf0a0e33243998909185e10ec03581a30f6e0cfc0e941a38b26077c66b8ba507be068a024c5930a0e3324326843b16f22b0c5ef89d317c6001c3d6890d0ffe1efc02482b705660cfc1438cdb0ba62e920d8c4c9023d06360668312802b21dc00a818b91362efc014415b830206ca0a9cc0b10f2193432485950c52054655c843e81e307dc0578045142a053408781c704a603c200ac877002a22a209dc71b09d202ca00ac89b015600a4452813b00520fec733801482770eac316886310e2033409d40159996005209dc88f171a14441ff8c3900e206ac0be8e5910a10376312862707961c82066c20b187102de0498e21017102ae44d800d0051021e006889a805300a405580870f3a02a61e486f6810f00a43ce80cd07d61bdc10e80ab085602dc05480dd113230a466780870cee17ac310854d1189021e0148363114a0ce444f808710ed03762d88af105c206c2055c02902b603343ce80ab0752218c1d183eb083a03743bc86a30bd61d0428986a90835037601486f7012a0fac0ad80cd0f3a333c1d48863074622942c085b10b5216e444c82d50cee1d045f288970936227c34e84c90bc206e4464862711f6256a055c0cd0052056c1d488630f3a333c09d85eb07d60fd437b83f3083a03743bc8e910a261ae42a680ab00162314081c45d16fa2bc206ec79d0dee0fd41f58ccf07520e8c2d885a90b722264081818b0b661c4c388877102a62f9444b836f071a042c06e849a82771e7466783a907460fac1fa86f7083a04ec0fe8103044606341d4879d199e0fac37b841d03fa040c1d183f5027616a40c58ecd02a21ae4389871102a6037606e825b001d088e37b83f507d61e7403a84570316088c15ccbe70ef1088e3ce85b90b661c4c388877101ba054c76682e7001d07f62d882d1031b3a442af851282b700a461483af019a00a43ce841d114a06340ad81fd097a153c3a08edf112e0ae4264849a83fb225c01486f70f3a056c111846d019a1a6c0c683eb114a0ae41e5832f0d061b2c0fe889888372fdc363415b831a00a4066879d199e0fac45285cd0bd6120c22b88970572227c197815a85733104689418d805203343ce841b083a1bdc1f58899031a088c34d8897090a12f45a1854f0e820ae476f8621015616cc38887710a76313c2378681020916ce62c849a890b0544387870d09a21b2c0fec46d17ca0dbc1c5827110ee23fc344418d8b9a17ac2418457112e333c44f81510e1e056e44c836f17ca22841c58c9504e2118443b892b0d190336454848500520fac25980290f3a07f41f58c2907ea1bdc1f9815b019a2d0c1e4821d153e063425d85c10dd906360388513017216ac15e831717b20c32066ca9f0bf208740388a9f10c616cc3b0858108ba2bc4066818d09321b0c492415b80521bdc0fe879d02b60f222d9c7030ea62af4630415b80520fac0ad83b799c222620adc02903fa01d437b821d07ea2a7c1f584b300e20b4430785ab01720af40ad849a85a301c422e8d0f15e107262d384eb0c72340c0c3857e836b151c2d981c882db0edc1dc82d1036a05b467843458752352a0fec8a910ee07f42de88a5005223a41a383eb185222b41a2881c8b7b00a461481fd027e00a43ce83f50dee0d6c10e8ac683fb07f401485339852225a0fec8a910ee14cc0fe88a50b7a13dc23c45bd913e167c3b3453383fa218c45282510e3a2294014879d113e375c44e825110f2133e2c08e171b9d12ce474889883fb) (ReplayFast.packedGroup 6 0x1c0708015005222941368863057a01ac10681d680d7103443c824704a6092c03542bd94ce10120ebc21d057901ae60589030ec2075c3b48cc50ea6227c216889907ba223c288881110261ec43da80bb0862003c035889c857b16042c88c3115e109b61368015080a001c5338028850f1bdc02b82c305c2059a136c0e1002a00a4136828710c6083443b889f111e021437b807b09aa01c470a428790c6344c00a426d914a001c0708015081a00a42c881d683d32ce473f8b7712b6293c1548b78816f308c3244007800e02dc45441a5879618ec2648684816f038400a83d7114d001e45480b7000e227c00a8c290052164c00a88a5034a218c16a81eb1bca287c5ae8dbb0292228444e84db0ce50696431889705aa07ac0a78b5d12d2005c3848196809315cc2e4400781c200541eb80b7081a00a4452813f07da069444f88970b26141c6648007113e04fc02441a5802a038443b83a907ae34ec10b86f6816f02dc45441979dc21bda05cc35f06e902de070801501720a9405b819718520eba0cbc3d702db1b940f440b7817205b444f801501c2083415280b713ee15c424d86b90992065c173897e816f0f2c00a820d07ae03843bc877704da1b0435c871101be126c45184b909a215fc36584ab07ea0694376835b097602da136caf1043b01c437b416d802a0f5c07083ed017205b444b419781c200541f583f50dee0d6c038826c82db00546078404817300540708029114a065c05c8877113e30a444b83d718522f940b6857113ee0f2c431849b050e132444c83f509a20dbc0dc8dc107160e6c0f0c1e504e22b6a0b6c89707ae1de435c86c103c21c44431849b04020fac44e889902da195a05cc029032e005407088a510ee227c614889707ae0d7c0f481e10e1a08742c087710582173430386090976076437b807101720af418b42c18c4e0f5c26883310dee01c45f5421d87ae189c0f0870d0ef21b0435c8a4d0c8e172421685cd043a206424d84b7114108761af81e90936219425c84b7042211c42ae84d90581078662c8db7039f171c3bb4197862600520b6c4b719520872048c54b072e1a2c0488169153e1f5c71b411580ba1a4c0f0816881c3073c4528015005203841288c29112e208427b859300920b545c140e1839e00a41778877039e04541e58015005222941eb816d10c607ac47a895f035222743498197113e0384181853281c305240a680e701c2012c3d487bf0c561eb2181c10b022e2624450419783d6164c0748a431d1230bc0a784bb1c4a37720b6c3d710ee0f2c689823314d6225c5f2889906de0f3c4af8197098606a43768ac103be1eec42d86df07161d6c0b6419787ae29ac44c823317ca225c44e8197113e155c1814197913a01741e7836f0b263324617842d087a10ec52b88a109ba28cc5738197049a173a0e7c1cf11520ab400a41ef83de257c60589ff16f2054c1928a2f1056078c56087ca86ab302c37684c1064a09547118cc719823afa192c8790c0a054a0e7c115002a00a445283d7065e073c5aa889d04a20f2c45a8b1112be1ca45c386490d96131449d84c104e21c1434685e31c49073e1eb81cf113e0f2c43b82431852218c44b8be506aa093412a8325086a06a46d3814714950c964af8877113a1a4c06e8ac11ad2130436583250da22ba447385cf11410d564af8ad70c922874315875d1ad20c94569434990fa08cc45941e199e62a7c0f04345801203f442843038fbe0c0a0f7c59106a907a621582110ded045600a8115057d04a673087ca822b229448e801507ae22940948627005207a443181eb03de130c03381a912be1bd45a18115114107a61eb862710c630a444b89d312be0d9c12681cf113e29340f44129914a04a400a80290d2e2274261891d13a621dc68982470dea0ce418dc6f905990c4e1218876825304a447542ef95fa22a2170c10b10a504a6452801505c211cc09488a907b625e2094c01504662294014889705c20f5c535889906de0bbc44f85571bb6091c09483038dee08cc10b834482531c9400a805d07522d0c2748c7f078a20bc565800f025225aa177c72f0c4e164c4e9824d04aa30bc53186fb199210ec6c2890c85c3090c15fc2ad115102164478084855b23a4202424387ae0f141ba419183220ef20cbc0df0b26074c324819711e6308a0f7c62703d6274c126864711ea257c0f787a9057e03840a741ef8df62d720cbc1d903de065c0af83050606042c18d852e802b005444d420b89221a94245404f936e0b2a00ac015009e28fc0144015802a226a06eca4f01b907a647d8c7101bb037466887bf0f96012c60440dd96d234ca00ac029002a013c055c34b1b91005644d80290156013c00a800d0e4a15f44478641069600041a4889d0aae21bc28d8445014902ae46f804f913600a4055804f112e0fec740404f8156226c0278015114a1e1c4e587250afa01cc431877b0eee225c01886b90786126c27580dd0e4219243238247085a09bc07b82430416117c52e40ab913600a4055804f002a2294156800d00e61c945ed81f11926218c44c803105c2126c27580dd139a191c216826f0326037c5b48baf0f762284426854903d10b8601887250d3a1ae461a81890eea1dec06985810946117c33682ef113a0e9c45042ad97b607c4649813f001a1c94039889905c2189c1898dbd0936)) (q (ReplayFast.packedGroup 6 0x1c39689df0b021d343b183d3042a0514753861a828b001c3a6872d0ec60f4c67c89df0b02005425d81790dea2bc406f8b3f06ae01046064133913a229400389df0b021d3451e84a7114103761ec80859a9a0e52034c86311422d9c44b40678d960aea025c28d13590056452801500ce09444f583db0c9a10b4034804b010a218c2aa8614809701a427b88a500ce012c00a891b04a222143268b8717c624741a3828316aa302c75f882b002e1fec1584085914a001c033867f08f101a60338015000e2294588891b04a222140ba874d1136227c56e8a250b1203745c58897106e2eac550406790ee02142398069081a001c00a874d0e5a019c47489df0ec60f6c44c804b07ca225c09988630276051c45085470289051e0038015010a277c00380150e9a1cb4452862f0f0a29142b3870706e20dcc201414589d2061406f8651086504ee2c2859512be130c2868aae826702142398069002a1d7c003820d072a150454483391859019e0428069000e00543a6872d114a23a44ef8067113e22645128da71802012c21a858907ca093412a86470fde225c4868707105602f43fd8285072502160428069027621dc27b889d028a059c2068007002a1d3439688a50aa604cc1ed83d110c6085456c889907ca225c181804b0866037c28d81af085a1114225818102fa193424d800f048e1d3a0a2c015000e229409983d110c622644ef81ef06aa161417d86d716960f942868896827704cc45280070e5a00543a68085041e01a420683db07a2218c44f889913be16242cd8e1d087a13fc02583e5112e0a2c219824d05f6044c5b8806c8267001c4c38014810b01a444e8133010a21da099c13310ed021600380150e9a02141ed8762810b0ea40424133913e01a4003872d002a1d34107821b075210344ef859f113a04cc2ac805d0bea17c43498115021625cc54788a08267001c00a874d114a1d8c4ca894680d300540ba889a8097012c0034067800e0a9c452404b8dae35a200ac04b1152001c026889b002a2edc0aa8bb708e6001c39688a5086a30bc2c08cff1212191c06f82150dfe2bc40bc8ad50a25005623980070e5a22942618cb912be2c4456086ed10ee1b2c3678015113e1c94034889704660a4c72483e5027622645cd8133093a019c218857d08f607f42928b0c82672cec6b84069800e130c452872d0dda1b3c560895f1972000c450806910c6143458687cb0f6e11ec23f843108722cec646895b187e182c30385690ad6051c0a2870b01923082034c015113e13a4452800719721d1c39284c3162221dc376895f08e6344c048888f18d233dc0338901197a341444c4015800e130c45286ed0d9e2c444af8a250eae005421a8da7049a0954416890d09021f0407180468097001c02688a500d222a444d804b08f2037444b88a5176e2274003867f05c6218a06ec347114a0944003881d0cfe2c4415b864d13560372025c007009a01a40258133113d059e00388a50da6189c4e986ef049e1bb2099c89b059222a2025c877000e013444d88a900d2012c5138896809713dc43b8007009a226c44e88a900d21cb4452813310c6059c349828b049a095416f88a1022e0e7c5468a7308ce33943f6804a85bf2edc003854d08d60cbc57481e30d963a2c37684bb090d0a2e0b38007114a21dc44e872d13fe2b5c3268649085a18940f48a45114107a6349854d08d60a2c718848d09e201540074167800e229439686d30c4e274c1b386ef0dda191c126834d093e132c6388e61106d04ce1c2887711362edc44e8d1300ba156410d8a6b02ce22640f48693157e25da06ecce5002e20ea034c007114a037448e88a9113a0a0c44b8069113e1c9416f88a103ae312c2748989094a152409985ad026a37cc08042df914a001c12889ff134d01a61a388a504a2001c3ab80150cfa2f8c5c3864d092622d44af8b11087a202436b8cbd16760b7c5d280688507229412882e11039037644e80dd0582001c39688a510ee225c1f2889917362e4c4af87b70ffa0bbc12682831a4a32da177c8a513a632da06ec89d000e000c1c282c1009a229406e889f10ee22a445088bf03a903760038003114a00544af8877114222fc3ab82e1049a095408a88630a1a1b6c06e411592ce295c2a88cab005e0452170c8a5000e1d5c4af801513fe2de45c58b9101122e62160c0070553013444d426d8e7229da127c64704aa0d3440f41ff8e9a29dc3c185cd0d962c6a0f4cb57000d078e57485e51cde0cd427c41d78a9230ac3324085841a02120d1c1e903c62cc20bacd2b000d054e3ac8b20818711ac04ecb8f137a1c5c339406d8f6a24343f481750d9101ae23589a080531c943ba40158b1e01b2003c029000e01ac4528015013a30a406140e192b61f2c75c87ee8187302c5f18be5112e10143a98c0f06de07fc0dc80c3145e2a243c584c300ca0d4c49384390dda2c345738bd70a4e093a061c89d112e2f94487889f18161d4c607836f03fe06e4517830302a631241c782530552256c66d80c315cd02764528029002a0384003806b18521034202889717ca1d4c1b781b90ec2068c0eb8a8909862b04376809d12c20d5a0ebc89717ca06e43a98add113e28bc1b78c0b113a075c181838c83af189c47d83670c8e0d643668ebe834707d430281a282a7302c0a9832516f207d4560895a80d7) (ReplayFast.packedGroup 6 0x21204ec03b114a00542b385a50876221467f864701d637aa042cb8f00fa15bc60b407d8e5a387c0dc89bd171e2614087817280cf229400a80071022204c3fa87b50c522de43f786cf0d4e00744ce403b806e227c03e88a5010a218c03380e90076142421d8e85165636c400388a50e5a2f8c01c403b813a11cc2ce858b010a218c07488a5000e019c4fc8db117c600ec65e86ed0dde132c19f8a3680cf01a445480d3114a019c042886301d2001c284843d0a06136c528801500d202744548bb7146611cc3968bed10ee22842a680e10b522f9c3ba870f0e1a288c71840e1976e005423a8be701c22bd2033c09d010a218c454806900ce034e44b8a2710ed019e0748007006e38045f6806701a62d9c349887681c30764104814f063224ca069c0e9000e16742c580690e5a18bc4158845170a2e3c6b88d4911310276042886301d2228a042c07d114a034c03480070e5a0054070850711522edc1f688970eaa24dc076889d013a13746a88cc902322014042862b04960dc413a8b790462054c16e4085800e1d54396808500710466003872d021b1ec4084c371106902765db801507da225c00388a11c4a12f40e6809d17ce2264745877509361c4c0c440ed92122292070c8a501a6001c034821b002a16044548bb707da1de444b8be70eaa24245f184bd113a22842ac861d013e173440540d380fa01a400380371c020054064c21b10ee22a44b38166813f03b460c40398072001a042c5db101501f65f0800680d3001c01b87e480cf005400388a50c4e1b4c47d835880771cb40ed8b51007318bc4864037800e00e43a6803b006e0a9400a806700fa151c2aa85530ec61a6c236813300d2271c56c8c1101ee07bc44c407d80ce2b6401b800700721d7c29e803b11360d4437a84bb06d2188a033c039000e00dc4c383d9113500e61608037807622940038015006e00e410d8ad90aaa223c72586ab02aa0e943a681af02d61854216899f07e20214437864d112e22645f187ef048e094c49b8887182e2c7413882cf017609140074037800e05540588015013e04240aa80390aaa00ec1f280071baa229423984f7000e21bc44b89df0b42163401b824704a6019c634800f0a3602ec2168e3a80cf005403e8066806f229400389370e5a19345bc864910563afc38380370f962e24136407d892a09aa033c01505ca019c18a807d061d027e04f80150292001c058c89907a6261a04fc0150292001c6ea801500720f944528149000e00ec10d8555113a225c4c389df032a16842c681a1126e2f8c093809f0162146c216864d0c8e1fbc12987070e0a256c4868119019102c600a8039029215543af821b01fa31a441882e504d60f1c361857b084205e430d409f8c3a1734136407d86c601f2033c0150d8609aa025c067023d00e600381550e9a00ec396840d002a012c01c8ad9042a218c058889701c2226467c8133013e042c21980df035e04e40698a391b5d027e10a8ad90aa6043404f4133914a001c36989d3035a3492086c37b1c920a645ba8c7d15410386725851101ed02c601d8ad9000e1cb400a8755126e0c0c4de84331cbe226201cc473000e1d3427b898713be16842c68863114a2f8c0d0819f000e1cb43c18407007227e436b86cf121a0434070404b800e00ec00a804b15b20854431889d016204cc06f814595e201c45504133824e0114396840d029628540dd83e517422e4c44c412786a61caa058c03b000e05540258863054a04cc34d840d112e02c406f818501bb11b446688a08163001c01d8937113a01143a6872d086629cc08588a114ee151c2748c668097055401d8007130e277c0cf81a110c6285444e403b807621da020c0f5024e05ba01dc0070076010402580b101ba051c4c340dd800e1d3400a889b13be30745708581111e353462d81448163001c154804b84360ea44df805d002a001c4528c6900962fec4d64041800e010401d80b10e9a03743b181479822226206ec0070ebe14f43968553002a261c4ef85810c321b2c369869318b6226c06e83d901ee3924149899f0d0903760ff80688163001c1548041881a055402083a30161010606e81550076001c4318899112e26f4020830281bb00541f28155000e00ec4c389df0b02218c44b80410606316c2038146807700ec0fe82c1000e226c06e898683fb00ec042855502aa0054003898707a604cc44c897d18b631a46d64167976e34ea01dc4f7002a001c01d804d10c6261c4ef83d9079a160444c8133113a316c07b8167112e07be0a283f7011d05d603b800e82cf2294003804d0e5a261c1ec89df0e9a34246ec82bb0c5e159c36b85a3097e10c41f086470e0e1daa01dc03b1136055600a8149915204265db80b78b6a042415c40b1800e1d3400a889b07ca277c3b188990b020f4c10a8aa115c201c41688293016e2bc42a380f70c3602c44d640419a5a001a01dc00713be16043a68763002a218c44d889d026601042a380b711320f9462d88970076051e10a80f7028b2bc40d780770bed02de4508863002a001c1e98e1f042a225c1d18e49148e027e55080f70cb10106099889d1136001c4ef8581002a051444c83e518b6225c01d821501ee027a01dc8a5000e277c3a68763002a067c0d085a10b1a05240a78bed021e010401d8b59016e32f45c88c23044e1a9a0a2c89d1136)))) (q (q (q (ReplayFast.packedGroup 6 0xdc5cd8cf9081a072c01b8015000e0d5c5a585650935038e0568098814f00dc003872d15421fac053409f80fa01de04f8007016a01dc396803701c62e6c04c875f002a103467c8cb10f96203c1f18897000e00dc5cd8759171e0dbc4de85d1021e2122071c899002a103404c857d0e4a1ddc05a803700ee313403985110d7203dc5b2842d0f16126c44e88e50a9204d203bc039113e026405a8015081a01dc00380370e5a00545cd8cf906b21b3c369889700062e3c2e685d1013a2d2c37e80bc80ef2264288887701ee01da04cc8a90072227c04c8007016a00dc4d980c9000e1cb445280e90c522f8c324825314ee001c01b85cd0baa1804071809d1046011450a8d9d0f5903a601b85950b0a001c396874d105a20943c280e3800e00dc2e685d50bfe11a4601809d914236bc44e409981320054003803710ee0e8c2a08408813322a444b840d016a0274033c007006e229428680030e9a1cb401c80150ec603246058a2f00ce0f745c98b8f1a5a18bc70d860101320542069c21112f902d601c80b510c6034c44f40b5816a218c00a8037000e150401540b5816a027c43180d38e4a15f400a820d111e2bc4069865304de11da069c57d0aae12d205ec0370986229423f8a4b08d210c462a40b590c602d401b8015000e02f443b40c993be001a05ec541017102d6454809d912e10344528037000e1d343968763126e28bc5f18c0b196202745cd8d7a813f227c01cc00709ee380444d88a5006e02d403e8039017a39fc69780070e5a00dc5cd8b930eae027c27b8e01002a0d5c72940bd813e21dc003872d114a00dc00a80b500fa2e6c3ac803901d6038c05e87f7044a218469284dd03ca32dc44e40bd8072038c0038759006e22943ab872d01a502d600384f71c02226c01c80070e5a00dc05a859303d603a45ef8a5111ea36d401b80070e5a1d5c65e8782816b02d4003872d114a00dc5cd809f0072225c43b8003130a221c45086cb0da6078205ac0150192027c01c80070e5a229401b889710ee2264001850d1142144403b80df1cfe02d412381311682003c45f889d01a2032c4be89b1012a17346b840b5914a001c01b8015013e21dc03b80df1cfe0d7c01c875705ee248424d89f7030213bc2bf8d2f0b9a314a03bc35f014601dc09880b505ee126c4fb815a81471444051800e813f001c27b8e01113602f403e80070e5a229401b803913661d5c6d88b931736027c01f80ed09c2038c1bb8cb115ce39fc4ad403f8ff61f2c01f83531729027e003872d114a00dc5cd80391b62221c4de810f013d028e0be897d00e2028a05ec0070e5a229401b80391b62225c2868937055e09d404f80e306e6068a04fc0371962336a01cc863000e13dc700889b007202f411988768073001c27b8e01113602f401c83e51132001c39688a5006e2e6c5c9809f0b262f7c66487570f9603b67468b8a81c3085c29140bd90c6001c27b8e011136038405e889681c300dc003872d114a00e42c9809f17be332444b8109038a24dc48c4039800e13dc700889b000e1cb401b803907ca22645cd8b930eae184a01cc00709ee380444d8039112e218c05ec0bd114a00dc00a8200817b001c01b8003114a13dc70088bf010b21dc4508115113900e644b8039006e001c3968b930eb2021427b8e01002a000c1b78887130a2e3c4de82750d9e17440df8c1707720b6c1f18803101900e600384f71c02226c003872d114a00dc00a8863017a306473f8b7701c2225c084803881c3083405d84e10a06160435088990183144400740bd81c2225c003872d114a092c129887b018202f41c640e1912e22943268007114a00dc49b875716f210ec27f8833038a1eec59189270a521832069cb7909fa09cc32640c9810a22a2053c0951af5028e10881aa810b00dc653800680fb0f9444c40698a9a11ac3a381370e3613c44f681e88077243403685dd0d9100de01b889f00d20214003874d114a01f4600803b042a00dc700876313be2f8c2c08589013a2c54452807d000e02144ef858102660e443a68c010076085400a82a50e5a028c040869b113a228c60d8cd901be02ec0ba8af081030e9410a822d1142020455040a3800e00dc700803b00fa2294042874d18021cb43b18be313be162404e81330722225c01c89bd023602f445080c31145027600a8d47002a001c45288070f6a18a436786a717a60b62042c03b00fa0054042809d000e00ec10a8015054a22a45db85b108ea00ac099889711322f9c4438b8f130a12f43bb82710b9a1b2c387870d0c3a347c1cc4085810a0f9403e803b042a00dc06980a2810b00ec10a807d054a005445483af010a2edc5774085914a001c03e88631b6200ec3968037002a028c2c085b1165622dc46189bd110e0dbc0dc898504ea029a03ec06900fa001c04289df0b12166c43b88a5000e00541f288990cde095c44e407d90ee01f44528085000e277c2cd85890e9a1d8c01d8215006e380400a8863112e019c12b83a907ba227459285f480fb021400389df0b361624003874d0ec600ec01b8e01002a225c033807d07b9021643b8085144e22a2042c007002a00dc70080c910c6021400a803b013b22a42d8809c81a716c4454409d842a22a423a807917cd021600388a500761cb444c875917262b843178785013a30bc21d843d112e1d644438bcb0456) (ReplayFast.packedGroup 6 0x1ec04f846d0e42001c31a84eb17fa1dfc24d40b1800e26d44f485570d6e097c6348a828127001c1528263007d012e0038be5112e038c2aa804d01ce012c049871f13b620c4058404b800e1554393825f04ce31a465f863912de14745fe849b0b022d1c02588988127013444b809301ce22745f2887701ba228449b80e90aca277c09385a119be35ea074c0070c6a1c9c5fe86610116382405880070c6a322c3938321023e32fc33a872081cf001c10d85550e4e223c56c81af0d4224f47258a3919a6186a071c0070c6a1c9c00188a109d2152c4ed80c91ba222644188de88193001c31a89b50d1e078a049c0070c6a1c9c34889e714ea31b41af83a917fa27cc1668291051a015c71b809318d2003c09281631a8a152c4204019803222a201bc0070e4e01d42d384eb01f5006601b80070c6a1c9c44d88df0062241c44c801907961c8427684eb011a2ff405fc00f0362284424d4019827e226c44b890711be226401c88770e9a261c1ec8bbd19122b6402680c9113a22840228117148a29cc4fd838906e614e400c8cda8073001c31a87270d22279c3718c6d18b6003c1e5888317f900de01b803880e7001c31a89e90d1e091c69e4037800e04fc2068727112e2f9401b8073017e1e74071889d008a301c07388a10426206c07440e7808a045c5398bf9029a039c0ed812881d3001c0228897027e1c9c27b873f0d5a084c0da84610216169c3a184e303ce2ff40d8889881c7001c44b80bf07960a9431a89e90d1e013412389a1068e0f6c488885d1c4a0c145fa819d022102fe05f889d008a038c45080c910360372071c117033629cc0a68199150d037600387270a8e13a42988747019225bc44c85a70936321c0fc8830817f013404ec3db130d01ce44b8599125e19b42e6889d013a000c0394037827e0a941d78037017e0fac3ce889911d205b205fcad917ca225c206874d126e02fc44e80450192228408b814d17462b7c5d040c9800e1c9c2a384e90a6237cc44c8831013d02fe0038ad90aa60c0c22a8d42806f001c44b813f0c6a1c9c01b8073113a2d54022878b00ca130c604842d180e02f42928a730ac2037c30f851f03822ff42768c8b001d02f62348b0d104a07d44238b3c80e7001c1e58897054a18d44f4868f134211845838e24806f24dc001850d114200dc44e8065024e2c3201cc0390832001c31a889710ee277c34889e7130e338444c84071062045c04f88a08073225c01c807300ef001c3ce813f0e4e2b64109889707d622846e0889880e70f2c15680070e4e21dc01f844918c900e601c807311d2001c56c80770c6a21dc44c869113ce20c406e809f800e18d43938de880ef001c2a9888a80e7085456c8073000e21dc4508c6d1c3e2ff403c889880e7001c0268ad90e4e19ac29880f710ee316c44c404d800e193c5fe89b48073000c01c89df114200dc09d889c807300e44508747007f001c3938877113a31b463284c307dd00e64508037800e12942d78dee802b190c003c015006e001c01f8e570099005601c889f1136005403b8037000e0f9444c8073013e19c4450409f800e22944a88461147501ce04f88a9007e0f9444c8725006e001c03388a100e6235c44e40a794ce01f204fc03f006e001c3a683e5113202461e98a6480e700dc003872d17360e1409f803f08e6228467c85d51b8a001c01b85d5168a1edc39b8cad0a55019e11983a50a96312c09780bf112a321200ac015113501862a58c691c6a003a00ac07700ce024400a8007114a018444b4015800e00dc392803f002a225c00188a109d2152c3a3809f1ba22264480807318d2276409a858109361a74174409f806e001c396857901862262048c0670e4a01dc01b8007114a344c44b88770006228445f854b09d2005400387df1ba2024444c8c5b18d101de44d803700ee218c01f81eb000e1cb41f2889911ea2e6c67c80a680ef00e444f886300ee027c03340b592b6119413a8a0a813f00dc00388a5007e07ac2c3889700061434450893713661ba444e8b2d0986026636786ec80ef218c01b800700ce225c2868077114a001c45f803680ef001c01b88970006228443b803f03d6161c0ea889d098623d43768cbd0d9e02f2033c067115100f601e847c80cf00dc01f8599019100fe01f8007013e001c01f8077016a005401c889f00ce02644ef88b9113216044478e4b07ee06ca05ac03f013200dc003807713be16542c2872d1b922adc15d831f0bb227346bd4067807e001c033809f8ebe0aa2033c067000e00fc6968076813300fc44d4067800e00fc03b874d006e1cb44528039113e019c44d89df17c60264431889700060aec55b88a10b9a1764300854b013a105c69c833d069e10b43334099914a001c01b8039113e225c0018d09177a1734078809c80cf019c4318007007e01dc3a680370e5a229401c889f1136225c00188a10a96277c2c285951a72342421686010576386c18f841680cf00fc03b8007006e1cb409f89df0b0a165403388970a1a37246228dd91af5019e01f8067115d01de003804d118d00fe01c889f006e001c07189b3114a01dc04c80070e5a02d401b80e3070a027c5cd8be319f232c401f87bb1b72209c4dd87ad01d2175462184e50a5903a601b8469114201940eb889c817b339405e40e38132005404f80e30d721b0403b80070e5a)) (q (ReplayFast.packedGroup 6 0x2f40ad852514e632fc2b08ca281d3072c0e080e8851f000415882ab05820a3c431889705720b060fe81e9039a03c424d42b99142387c2da801911321cc419482b582521dea147c8630b6a00640e08de9051e0ad4018814b01e2342c44d42b589d6151c1fc42b180020ac415c82b50556225c4318003003207041608de911410b06640823704d222f4016884f0b0215f4336889c85730ac40d0800105560ade44e8b5510ed0ac61588897000603740e081cb0216006400788a10e8e37a41c087c311310ad6374888c8563000401080190396070404981a1055f225c44e8003098622843a382708557092c56782ab048e218c12581fd048a225c43b889d000614345e88b33063a0d4c63d42ab84962b3c0e0824b00320234122824b03fa0aa621682a790ee218c3c5889c8543011423e4111822203ec24d4297898609c212cc76f029103a60e1827101d1001e1938006802b005412c42958c22001a149c50b000d0a2e17980068513005414a42858daa001a141c9e3000d07e60fc800684ff2a9c003427792a6001a09ec13d000d09ce6d58006818f031c003427187de001a130c261000d03be077800684cf00543dc42659ab2001a131c27f000d097e13b800684bb099c003425794ea001a12acd67000d094e131800684a3258c003424f975a001a126c6bd000d092e3cf8006848b0a5c003423f8cba001a11ecc8b000d08e660a800684630a24003422d84be001a115c8f1000d089e4708006844b35fc003421394c2001a108c2f5000d083e2008006841325340034201993a001a0ffc239000d07f64da800683eb005422141ef9ac6001a0f4c64f000d079e3d2800683cb255400341e190e6001a0edcc83000d01be037800683af19a400341d5984a001a0e8c7dd000d07365b6800683971a4400341c79296001a0e1ca13000d070631a8006837f33b400341bb93c2001a0dcc2a1000d06d65ff8006836731ac00341ad802a11020d1c68f000d06864f48006833f27d4003419d9a86001a0cdcb9d000d06664f98006832b070400340218042001a0c4cceb000d06165fe800682ff070c00341418282001a0bccc79000d05ce4e0800682df39ac003416b8556001a0b3ce9b000d056e11f800682ab276c00341518a1e001a0a7c991000d052e7048006829337bc00341479b12001a0a2cb09000d04ee50880068273277400341379ad6001a09acd11000d04ce6ab800682632dac003412996c2001a08fc0150f99046600a8632822b2bdc003411190be001a087ca7f000d042e4f3800681f71adc00340f18d6a001a074c65f000d039e32a800681bb097400340c984ca001a060c44d000d02fe35f800681671aec00340b1889e001a049c65b000d0236330800680e7198c003404d8c6e001a020c723000d00fe22380068073112400340378d2a001a00cc727000d000600c88a90082226c01b800110ee0d0c00c8041113622a401c862d000e392431a872706f202643908bfd09da322c05f4039800e226c01b800110ee392431a87271ba638f444c809917fa26d4645889d151215542db893d001e097c14c8a110d8a126a01bc007113600dc1a1826110ed00de003889b10c600c472486350e4e00e401f804d006e22745fe8c6d10ee374c29c8045048e0ad43308271085a382423e84c910b100fe44d8871012600fc44e4039800e226c43180311c9218d439388b9113200e404c8877011a2ff44da89450a72091c3308e270c0632fa020c8a9003201cc020809187ca12ca020cc29000e1c9c03383e511320e944548e490c6a02442aa821b009a01043a4846d001e097c1bd829904ee0bac27c868c81231d4c2a08091005501ce0398c28813f001c39385af0aee2ff424d823d10bd024e0038727089226d44f48bfd04be13ac2d780f70a4101ce00388630e4e022c43b8e490c6a1d34049834711d21bbc44c86cb06f201cc44e8b8104e2027c0594093800e1cb44318727011621dc2068093009a22741f28899172602c467080c101be285459f81cb1741030610a8144816316045a38ad88133001c39384eb11a1024e00380150e5a1d344318727011621dc27b8c0b145e024c44e878b09860f9444c8b9b1726026429b409381922242045c007196e0e8c1a04019803222a2025c54b12c9006600c8863112e012c44d88df0116024c4838899183a2b640e3409391be02c444e83cb113600fe01f8dd3151100fe152803e8117001c44d872701c6155448385b7130e22644e0893d07b20302025c04b055a012c44b808b013a001c2aa8727111e2b6432286150c7219044e08cbf089e126c00385551a86270439386390436334c474861b1132137c0e88da881172dfc00380031142152c27489db0e8e1c9c44786410c3e16042bb849b182622644188af68097001c02580b1012615543ce80dd01ce022c38f89db10620eda045c007079618d4393803717fa322c045825f197e1c82045c0070c6a1c9c330808b1c121dfc68c810481bb001c3488a7506be0ea418d4093800e02c444e83cb0c6a024c26180dd057a223c10680e900f6097c133800f01b206bc0d585af06160c1c076c5ef093503a600380b1113a0f2c31a8727111e083403d80e917fa126c3308b490efd03a6003820d111e16bc0bd8dab109e06bc1ad83ef02fe0c3c120800e81bb0af400380b1079618d4393888f041a) (ReplayFast.packedGroup 6 0x250a034c17f17ca07040dd8137001e10b40be81af01be01a44c5406b830a160c035405b8aea063a014c45904d205aa010c0410ef6010400081c1037e12bc0bc401b8a22067a001c001010e225c001805b0002227c1eb80850b260aac1e5802110ee0d1c6648bdf003622742618c770bfa181a00dc8770002227c5f281c1034600a44508aab1466074c216801b19b62f740b34029834601040e08ae900521b2c1264085808236dc06940218002227c1eb83cb039602ec0dc80d30b260a244318e370042227426181230c0d00861d482a50002227c020840d038211cc0eb8293010a01745558a33085a037c010815f01ba0354092800e81a701040f781ce807f00fc039405b8006016c07140bb879612ac0d2405b91522b743a984048007225c446806f0006019c02d80b5856e092a02dc00300ce1d1c0e081cb0f861d1c0378041038204a4157889909de0084441820f0192003a001c06f00b6225c446813f01da038c02080d30005010e183813c804f01043ba877b000207040468c9b095e116428b8201004e109421480d906b5000e44e887709862c4449b8747000601040e082270b020714021842d086e02340ad825d001e02ec27889cf01cd016e44b888d00de000407680e300821d1c01485630082218c44e803100b621dc15387570a1a118449b8437085e1dec55280b50ae2383a076c1cb008206ec0e0810f001e225c44681c10e8e13c43e180e783fe0e0444c40e38002227a06cc12d02bd034e1498028819f068c52d802880db256c036837104fa0e2a05ec153023e20b203cc0010396095c1af83a9047e01e41628c9b092e0c4204cc0010781012e000825706be012c11f408383960754380814680f3094c00081cb06be0ea411f81d508b101be00084b080d7034c03c40678382068c0f140659152364c44c405b90c6227403288768097326c18b4031913e218c44e8a1710ed00a63a381c1034611ac4d081b480030004014804b030e000401480310096392402d81c100de019c035846d0b7e020c1bd8379093603c426486b30dce1a32041c0010b7e012c724805b038207fc094849b02a21324359868d046a0a6c1fd82f0806300c400c81c10a9613a46f48155188d019e037800100d616042be80670476226a033c06f005201ac2c080310032019c4508abb113901ae00080290096006415a404b9c9200c400c84eb0b5a38b40ff837d00d6003a014c001006200640e080e3079600a42aa8051050602f403a80ed040e07246a640298096038c000806f08da00a404180990b7e126c0e080f10efd02660008019056a020e03780e3000200a4025846d079600c400c81c109d616b40ff806b01061dec07386eb001e17ec34686cb049a21da041c1c1013101ae07e82728053038c000806f009611b41e581c103961a0c2648029029606fc059849a8053038c1e580010382072c085804b00de11b40d9828d197e07fc3418031001e1bac06c8a5d07fa00a414b889c809700c400081c101c60f2c067806b0a9613a40aa80191bd2020c02d8831026216fc24d80f109921acc0ab82410756003c07a804a82af07040e581bb05f104c600c8c910262052a067c4e90a9600642d684b701da190449e80cf14b901ae01880ef00d5038e00080e302ae061e0948ace82af020c00080e30582061c236815700b6226c0d08c271cd90686194873082af00c42da855502e607b400c81c10396055c09481c3037622f40c44157839600c42aa8019093218e400781e7051a03740ab4187806200040f685550b6a00640e0874709d237a432089d906fe2b3c09485e70afe033e29f812d030d020e0008031019e0f5c0418555043602f414140998d1217ec04c406f800200c401c85570346073403781930935020e067808300020f2c02d8237056d020e00083d700b600c40e080ef0396042c041402980520002035c1c1034601ac0d04083848606e404184d51c2a1bda067c001081a1cc444680310a96096406780310a9613a444b8dd11131055e27c832b02ad033e00082c9111a00c42a584e902aa08f202dc001019e00040fe805b048a226c43b8d0d1d6a09862be822680b70004130805b122a089a130c0010496038c56741fd83fa000211ec1c10e8e33520fec2ab0496342c071c03101c6225a0e3c1f9047a02fc24d41a58522071a082c10503460692076c01909d6220c1078155001d02f603a85a70c3902660e0868918661a0a018c09900021df405e80990002218c7248c2901da02cc078803081db02f404c88631852098400c81c103fa22741538877113610b40768c6e82ef0a6411682eb0935026605e80011c92218c04c8acf016603c41648031893613ac0ff80311135026605e80011c92033c0e0817704e21cb409483470aca026444c8b9317362d2a138c26110ed05de05e80cf04c200640fe813b90c6070443b889d054e10b463980ed848e0232067c019019e04ec1bd8299045a0bac0bb8e2c819f0704125823d1c9232fc007837d03fd02f614780010efa218c1e58237017a227426182b7079600640e081cb021603a406e86f5197e003c1a581ff173e20c406781b905f203b4138826f025103b60e08d9101d908de0d081fd007204a4275826f03fe00b411b883115450aae1eb8230817b092c0fe8245038208f400c8897113a21dc15384c3008a01942168c09180e))) (q (q (ReplayFast.packedGroup 6 0x18c00482270b02092c44e8abb049e009c450403180c6000444f81a307ca08341d28e490382021444c83d70eb21cb40c188a100ce014c54d40258002272c44d8003001601040458025006a0004018827e806b002c13f80250346000443182d50b2e00d444f89691486164c519842d09760ec2021c1cd0082392400081c104960054113827700b6311c0ff40258016000c012804300c6010404580b50275010e03180410116089c4fb8571001201d41bd81768013089c2b889f7049600841188e49000200241be849b08b207fc0b580d701b603445ba8423035619e40214075801e097424d82a902d5009600581cd004a0f5c06940258006002c020808b0002392403180750106068c071802506f60a644e3819b12ae118431e8d3707ca27dc43f84270eed020e0208e4906fa32040ff81b509e604a2012c003001600040318075034607040418347001e03040c4816703c6009437a855d162d020e020808b10ed01d60e681a300c6010472480010382092c1558227037e06d413b858113ee10b411688bd188e126c0ff85f309b613c428088cf11761d640b840698b3e3402005c0690006002c03a88a9113602046e9841107f63172034c07500d10206063805d03c101d600180751152000403ec89f0fe201f203ac0750016000c4548081074a083404188a10e9a000444f872d18020f9444c8cf915e62a82041c12f0a9e225430b4081810222740058003046621dc2a08b55005502060018081185100ce12e8032810322a4396800b0006000444f80990101002e000800b02b901d661480028017000c0058c2880df07ec44c400b801600044e5889b00de000c1f282150e5a0004454874d042601d203cc71306fa093c046407590ee37540624067834607044508e2515d2271c365800f07421e02002c87711360f54686400380060014033806480db01040598edc80cb014403240678002019c3f2406b96c6041a033c00304fe0012032c0410eea1ddc2d4812880c72edc01ec0410b621dda00acbb70461001600288a9002a00f460e889a807b0004101403b8fe2101200ac005001722a40008be1113d0016002800b0006000444f88a9002a226c46f806d1a9a241c44c801b0b0616ac0c281b10935006e2888e4b0d42171200ac2ad000608543ce83eb02da0ebc00d80150076187428981590b8500ee10a82d10ded006e0e085830b56061424d84c9053a041200ac79d06461bda002c00500021f92002c01b001600045f2889f112e22a444e88770e9a005409f800518020d1c4ef812716e22fcc2c48b91092620b408c882504da0eec2ef810d08d200ea002c001113e1d342068c01000a26f4443862f174e1f8c13a81530232124c5d984d7086e1d12002c005130e0f74409810900c600f43d9811b0719018e3a68c01086e2ecc31787b4800b1d344c383dd10222094234803b021a00141dd80af023d00f61b883730f6500ee21b803c802b002c454887700362274000889f0e9a225c0018863008a00546c98c01161e0d1c4ef8a0f16e2162401d4015912e21dc4318001113e0114537840d17ca24dc0318117103229cc0a685df01d600545d04063877e0114537898707ba204441284690542300c21b84c7076a1ec200dc0690036000c10a81a3001600045f281c1113e22a443b80630ab20d1c4ef85810dde1bd436584bb15d21a1c30d88a108c2173464a4063912e068c0058be510c62d9c4508067019d006e0058063027e2f94000889f112e22a443b874d0036226444380c304ea26f45c7862f1142300408e87e30bb602f200dc74d10ee000444f840d08e62f941d9801b114230044c383dd1022204c40b882508ce32542ed85df10662c0c5b840638016068c44b886300d62d9c00d88a08017000c0328063001601e405d808f0796226c46f88a9113a095c483889907fe30e44d18071152e0c5c25d818501d201d42c181810e2215fa03cc00100160572036c9c91135002e00180630f3a002c15f80b88097242c45d400b80c6019415f800307d602ec047800100960fd437b80bf01f601c4005849b0b06040a031c06900ca000c031806d115222646c983a900f20d7c12b818503320ccc205858302f603cc041406d80c6072c035c1c1112e218c44c8b67153a1f0a031c00300ca018c035821503962f94000889f112e22a444e89df0b021624572806d08da022407980f9001e03741468145036502260d78b05193225f2036c001113e1d341d481cb0a9e1d1c20981b7153e1e1415d81d50b9a1b2c554873b001d018e001806500d60ecc0008be5113e225c454889d10c62b944ef85890e9a300410a840d01aa018c2098089022610ca031c58101be03ac27f84fb01b22bc4385822f0c62087c03182290226050c180806d0142120206ac70906e20364282843701a9036607580d5807602be367836a80d701ac02540658006019406a8001113e226c46f88a9015e218c483864b1131035600180650176023c45483eb0966021e1af85e90ded019603280698002227c14f889a80cb01a4032889680d301a444b40659132072c5f2808700ca094a043c86316ce030c450406980d2000c03388a1039608545b388630752156402e808680d3038c4548003042a01a41d4855900ba0a4c043c5f516c615b2034c74d03962f9443189df0b0201a4388808716ce2282043c1c10a9a) (ReplayFast.packedGroup 6 0x227a004c863000e30a400a8005000e002c2928039112e009c5d7825501be09bc4898008802b0014003800b03d62284274814904ca2d0c2a48cb480170f5c0424007800e345400040078a4a001c4318023001600141138581009a005443b400b8016008e00087350da6266c1f28899173633e45318a7080170014020824b044e27dc2b8802504ee002c000824b037a003c1bd825f0a6a0b9a005c74b0082382a003c00700021b4c002804110c6227c44b803f035a261444c800b006205bc09485810ae2126c09c842d0a02142438480eb15f5002e01b8005029e089c00589f70049001e0028007004600b401a404d800207ac6dd82790c19012e2c08226806b00043698863114221dc1ce85d5049a182c0f580ac805b00e402084e9029209943a585ad0b7e009424d872102d600b46234023807e001e0028007111a004e1f28e54800f095448a8148800b22a40118035009630a401580010026086c2ac8005006e0ea4003404b8026156427b879d00960a2c0098005099e2442025c00103a221da01ac023000a00d4025400780ba26fc003806a80970274129807d007d00d627b80130ab2001404e828a804700d40118203000900d64ef8023000a167c44f4023800200d423880050096008c2c08052807b013401e4053968e1012011c0130aa600e4002822b033a13b40808023178e1bda025c001006a11c400980051baa154c0f4803904560674276810100461224266849b013a07e201ac0130d3e37540a44013915200140538013006a0a94446802a806b21dc00280590069004e4548035000a012c2a8800500b6004c1d280330e9604bc10b8523188e014c0b280df00d2227a009c0010e5e1664292847310ee225c44f80131a01016e00280598b322444129404b8aa213a40aa804b074a00cc3a5812f188e0382025c00104ca13a40e8804b16860064634820f0051012e2cc89de806b22a401a80050096299c0138863125e228444c85d507f5012e00280350096227c431859905aa123a02ac289112d012e01b80050b3200d402589110029012e4318001007207ac69f88a1112e12ec08b8935025500d64548035014e001201ac0050a4a00d4431889f035a225a01ac005006a152413284e9007e2d0c06f85990dba218a01fc00110ee1d5444b4035807e09942a48149007200640028599006e00d40998b430202032c1d38e990b762444005403f800a16641d78035122200045a18037029200640028257001605042dd84b7083e172201ac74d000a16643b0402f8b02040a015c3eb005100866968000800b22a4002802107ca22643a98c2915c20002010c001054a225c0178028803f006401c855315b2098c28d863f0a3100160008005003e00d4259401f800221dc10a8d2d010d001600280210056007c4544033874a3b2454d401f8b22007a015c005006600140158541185100ce12980290a2225fc05180c100a600ca010c8a9007e00841d2820d113e00642ab888f033a187c2f8816302d20f942bb8a0500b201fc0d5402180420a9444f8029041a006401c8557111e099463184ed0ada058402c897c804308340108385074a0d242ab888f1d9205a2010c877004203bc6c7804a8043000443b8037075201741f382cb06722a7c0db8020808700dc358403f841a227c00c80390aae223c128822500f6187c276803d849e0442002c03d000a01bc454403d9152000401acd2d07d500c65e4813500022f2401b803107d2003c54f8055058e0f9c15140318302126401b837f12fa0d947688bb9078d00be3aa83ea804334c40004005800a227a005c257006e02fc01f4005800a22a40058091000200e400c819509d60f942d788990292228433883c30421002e0488001007203dc1328021114215dc2d78185093601340fc8079001e17cc44c86710786027a002c0050016009c0a482650aee16bc0d3849b1b5200a60008897165221da005c00b004f000444b886310ee228413d8c3a804b013424d40218032148438d84eb038e32fa002c0010412001401080f704ca0a5400488dd019221d465f800f06fa04544ea83c28043005410480f70012160400fc4b313be0faa00ac3a3006e095c6918aa08013082401c80190011001600288a8801703dc132400590c6082401c8019112e03dc13288a1000a1d842c0800983ca14840648cbe800b1c0c5224003841200dc00c82570472050424d85af01ee0792000c003004a02040048015000a0024000800b113e226c006845300a200f200ac0090016000444f889b001a114c02882308013000c012800b001202041f2802f002a00c45db821b074a226461483cf0002227c44e808110ee0d1c03680411c9207043968759003e008466480290ee616a424d869d004e228426e8a330a0210b40468247190213d40ff836d0e16099c117819105f900a61a38129049a1bd42b286cf097e0b4c12482fe804f0204000812f0a9e225468d802880432e4c02085810b3a162c3b98129049a2b9447686cf197a22845628ba70f11005601782270b020aac1258021002a0e94724889d09862aec450812f004e181c44a825d0b9a003c6ad867b16e500be1d280810002068c0218083006a1564550805909a60864248802f020d00d602183e5010200c643b8899068e30a43ab82208013002c00180250102018c01882b70006009400580311852)) (q (ReplayFast.packedGroup 5 0x1c47780028023001c05580038016004400188a900a202da001c863000e28ac00140118006001c0f880131152092c00e889d16a6095c008401d800e005e0f88015809628c2008c0390021004e00388710005004601b807280070004003872f04c222a4001800b003e11bc39f84f7113a228423187650942004462e809a80232b6400580fe8007218c00381f716a6001400382610f4e002c001889d0022225c1fd8c5d12450046000800703ee32942e6800b120e0a0444c88a11686172428880fb0566096a005c86300160044196800680230004431800705ae0a14370400b80021b4c0058da5000d002e002815d000209843704007913600160058c29000e0014005802b0f3a0ea40544005800e004c002800b185100160008005000e002c237889d10c6225c008803b113e1cfc4508463160d0046000889710c6001444e80070016085420288e906de01dc37b8197113e01c4008802f1261004e13f88a88017001c13f80211151001e00580071851002e003802b0002001c00583d7000a2274042801314d622641d4813f09860a94155872f14c60cec1fa86f707e6025402b8217002a22846a5855b1bc232bc23184f7002e29e402381f50f7a23d40ef87c8802b000444b83d714d622641b7808500822d0c00a889f0b26181c2e684d10b922d7c24b84990b95005654f83a9112e0d142a5806101ba0a1a009c001112e218c0f5828111422d0c0d4400b8002001c00288a9113a225c261800b027e004c014887716aa32cc13d8a1b002a166430681df0f9e1f844958a6d06e60e1c0904015827e1034106801b0b02183404b860680270ab415e800106be095c1d486f700ae01c4161892d0619002e000872f000a22742618897000e218c69f828111420ab40058877054e32cc022827b14361f14604801d1351002e00080071686095c1af800b0026061407d85ec8027087418b400b8002001c5a1800508de002c0c284ef096e14ec2a284230dee158c4a485af08b9002e000835f04ae001420f805e8013088c135800e800f00040028cb911390016002827f001230a400380090002002c119889f10ee004c01981d9041a164c1ce860c8017001401680128013001c004801500560004002801507ae29ac02e83a9006e002c3978041113e225c44c8593004e008c3b98031004a063c4c784a9041500c638a8b43026e150c450402786de06dc50488530085009600084990091008e00081290aca257419c804e802b00fc00083a900ba00dc1ae82cb0672251a004c007000a00e42ab819300120f5c02081290ee90026000800703a200fa003c00504fe218c0038c29000a001c005800900aa) (q (ReplayFast.packedGroup 4 0x21dc008801b01ca088c0054011800e3174686400b849e14440ba81da800b000400280031152001c00688df0016095c4838d4d1132006c28880e503b6088c0ba4009913e000600880030002223c00381f3001216d4113401180060004447800f800e002e70881dd1151000600080030012155400c8d4500220a9400581ed0b6a0a0c00e81730a36267c0288699001e052c0948093046a1acc19b85348023002c43b8001000600242da80191a8a155428d814b050601441f88129016207b40b9800f0cd6001c06e8205061214d4173834b0149002e0038003001222a40058907183a226456c8d4d1c950026009801100120d1c44080068013004400480071152005c44e80030496006401c855704a209dc0ad8acc8027004400381f11b2e000c00080130022001c0f8887703a2005444e40118006223c0038011002615f4228801d8006155c0ce4013801222a2008c00904c222a2004c0030012223c2cc818b000d0026004800706a200441ec8a348023002400388ef06a20bb400180190072155c0ce82250c3e15dc276803d093500263af800b000e0004001887703a2241c60e8899001235d461c818d019a0d84038857709aa2a5a004c003003213a42a58c1f02aa187c2bb80090935002e00288de800700140ae80030022002c03288a88007) (ReplayFast.packedGroup 1 0x3800500020194001400180020032002c4530011000e00388a9000a21dc00783430002000c003800d1a9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479467 : (runProg 6 (evenMask 217) (s2479467,get4 s2479467 0) p2479467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h52 h54 h58 h60 h64 h90 h94 h95 h120 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,Z785,(R u95 Z1597 95),Z2439⟩,⟨⟨(R Z297 u69 69),Z3993,(R Z297 u69 69),(R Z297 u69 69)⟩,Z935,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2639⟩,⟨(R Z487 u90 90),(R (R Z1099 u54 54) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨Z635,(R u121 Z1280 121),Z2329,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,Z809,(R u95 Z1641 95),Z2486⟩,⟨⟨(R u7 Z344 7),(R (R Z4026 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z968 u67 67),(R u37 Z1907 37),(R u37 Z2714 37)⟩,⟨(R Z515 u3 3),(R u7 Z1141 7),Z2168,(R (R u121 Z2945 121) u125 125)⟩,⟨Z671,Z1391,Z2349,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z159,Z3746,Z159,Z159⟩,(R u65 Z854 65),(R Z1735 u33 33),(R Z2537 u97 97)⟩,⟨⟨(R u1 Z395 1),Z4060,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1016,(R u56 Z2025 56),Z2799⟩,⟨Z547,(R u56 Z1191 56),Z2220,(R u121 Z3036 121)⟩,⟨(R u7 Z720 7),(R u95 Z1485 95),Z2373,Z3353⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3868,(R Z190 u67 67),(R Z190 u67 67)⟩,Z902,Z1765,Z2592⟩,⟨⟨Z441,Z4152,Z441,Z441⟩,Z1050,(R u57 Z2074 57),Z2843⟩,⟨Z594,Z1220,(R Z2274 u124 124),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z764,(R Z1525 u26 26),(R Z2404 u39 39),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,(R u95 Z1604 95),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z314 7),(R (R Z3999 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,Z944,Z1866,Z2644⟩,⟨(R Z492 u90 90),Z1115,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R Z647 u69 69),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2335,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z821 1),Z1652,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4032 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,Z973,(R u101 Z1933 101),(R u101 Z2729 101)⟩,⟨Z523,(R u95 (R u71 Z1163 71) 95),Z2188,(R (R Z2998 u90 90) u124 124)⟩,⟨Z687,Z1437,Z2358,Z3317⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3754,(R Z163 u3 3),(R Z163 u3 3)⟩,Z865,Z1752,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R Z410 u137 137),Z4105,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1020,(R u56 Z2031 56),(R Z2805 u120 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1196,Z2251,(R u121 Z3040 121)⟩,⟨(R u71 Z736 71),Z1502,Z2377,Z3382⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z911 u90 90),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2613⟩,⟨⟨Z453,Z4160,Z453,Z453⟩,Z1058,(R u121 Z2093 121),(R (R Z2857 u103 103) u120 120)⟩,⟨Z598,(R Z1233 u120 120),(R u37 Z2281 37),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z770,(R u95 Z1582 95),Z2411,Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3601,Z35,Z35⟩,Z798,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2467⟩,⟨⟨(R u71 Z330 71),Z4009,(R u71 Z330 71),(R u71 Z330 71)⟩,Z950,Z1870,Z2677⟩,⟨Z497,Z1125,Z2152,(R u121 Z2933 121)⟩,⟨Z657,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2341,(R u95 Z3247 95)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z833 u145 145),Z1724,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z993 u52 52) u148 148),(R u101 Z1937 101),(R u101 Z2745 101)⟩,⟨Z531,(R u71 Z1171 71),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z702 u94 94),(R (R Z1446 u90 90) u124 124),Z2365,Z3322⟩⟩,⟨⟨⟨Z181,Z3773,Z181,Z181⟩,Z877,Z1756,Z2577⟩,⟨⟨(R u65 Z422 65),Z4133,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1025,Z2052,(R u56 Z2810 56)⟩,⟨Z573,(R u56 Z1200 56),Z2258,(R u57 Z3111 57)⟩,⟨(R u71 Z746 71),Z1509,Z2385,Z3388⟩⟩,⟨⟨⟨Z287,Z3972,Z287,Z287⟩,Z917,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2619 u52 52) u179 179)⟩,⟨(R Z465 u26 26),(R Z1070 u69 69),(R u121 Z2106 121),(R (R u56 (R (R Z2882 u52 52) u54 54) 56) u184 184)⟩,⟨Z609,(R u57 Z1250 57),(R Z2299 u173 173),Z3201⟩,⟨Z774,(R u95 Z1586 95),Z2424,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,Z802,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2482⟩,⟨⟨(R u7 Z340 7),(R (R Z4018 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,Z958,(R u101 Z1901 101),(R (R Z2698 u120 120) u124 124)⟩,⟨Z505,Z1129,Z2164,(R u121 Z2938 121)⟩,⟨Z664,(R u95 Z1378 95),Z2345,Z3293⟩⟩,⟨⟨⟨Z155,Z3691,Z155,Z155⟩,(R u65 Z847 65),Z1728,(R u121 Z2523 121)⟩,⟨⟨Z386,Z4053,Z386,Z386⟩,Z1001,Z1957,Z2788⟩,⟨(R Z541 u67 67),Z1182,Z2214,(R u57 Z3012 57)⟩,⟨(R u7 Z707 7),(R (R Z1470 u31 31) u157 157),Z2369,Z3327⟩⟩,⟨⟨⟨Z185,Z3824,Z185,Z185⟩,(R Z889 u26 26),(R Z1760 u97 97),Z2588⟩,⟨⟨(R u65 Z430 65),Z4141,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1044 u5 5),(R (R Z2061 u103 103) u120 120),Z2817⟩,⟨Z588,Z1209,Z2267,(R u57 Z3118 57)⟩,⟨Z758,Z1516,Z2392,Z3417⟩⟩,⟨⟨⟨Z291,Z3982,Z291,Z291⟩,Z924,Z1831,Z2627⟩,⟨Z477,Z1076,Z2122,(R u57 Z2920 57)⟩,⟨Z628,(R u121 Z1274 121),(R u101 Z2313 101),(R (R Z3208 u94 94) u125 125)⟩,⟨Z778,(R u95 Z1591 95),(R Z2433 u103 103),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,Z788,(R u95 Z1598 95),Z2444⟩,⟨⟨(R Z298 u69 69),Z3994,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z938 u3 3),Z1852,Z2641⟩,⟨(R Z489 u90 90),(R (R Z1101 u54 54) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z637,(R Z1282 u90 90),Z2330,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,(R u95 Z1642 95),Z2487⟩,⟨⟨(R Z360 u136 136),(R (R Z4027 u26 26) u90 90),(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z969 u67 67),(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨(R Z519 u3 3),(R u7 Z1145 7),Z2169,(R u121 Z2977 121)⟩,⟨(R Z676 u142 142),Z1425,Z2351,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨Z160,Z3750,Z160,Z160⟩,(R u65 Z856 65),(R Z1737 u33 33),Z2541⟩,⟨⟨(R u1 Z396 1),Z4063,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1017,(R u56 Z2028 56),(R Z2800 u120 120)⟩,⟨Z548,Z1193,Z2221,(R u121 Z3037 121)⟩,⟨(R u7 Z723 7),(R u95 Z1487 95),Z2374,Z3359⟩⟩,⟨⟨⟨Z247,(R (R Z3942 u26 26) u90 90),Z247,Z247⟩,Z903,Z1773,Z2593⟩,⟨⟨Z444,Z4153,Z444,Z444⟩,Z1051,(R u57 Z2076 57),Z2850⟩,⟨Z595,Z1222,(R Z2275 u124 124),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z765,(R Z1526 u26 26),(R Z2406 u39 39),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,(R u95 Z1605 95),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4001,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z945,Z1867,Z2645⟩,⟨Z493,Z1121,Z2144,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z649 u69 69),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2336,(R u95 Z3244 95)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z823 1),(R Z1658 u94 94),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4033 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,Z976,(R u101 Z1934 101),(R u101 Z2732 101)⟩,⟨Z525,(R u71 Z1165 71),(R (R Z2191 u44 44) u171 171),Z2999⟩,⟨(R Z699 u94 94),(R (R Z1442 u90 90) u124 124),Z2359,Z3318⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3756,(R Z164 u3 3),(R Z164 u3 3)⟩,Z868,Z1753,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1021,(R Z2033 u39 39),Z2806⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u56 Z1197 56),Z2253,(R u121 Z3041 121)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1503,Z2379,Z3384⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3962 u26 26) u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z912 u90 90),Z1799,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1062,(R u121 Z2096 121),(R u56 Z2869 56)⟩,⟨Z599,(R Z1234 u120 120),(R u37 Z2285 37),Z3195⟩,⟨Z771,(R u95 Z1583 95),Z2414,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,Z799,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2472⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4011,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z952,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2683⟩,⟨Z499,(R Z1126 u94 94),Z2159,(R u121 Z2934 121)⟩,⟨Z659,(R (R Z1367 u31 31) u155 155),Z2342,(R u95 Z3256 95)⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,(R u65 Z840 65),Z1725,(R Z2511 u33 33)⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R Z2748 u125 125)⟩,⟨Z535,(R u95 (R u71 Z1172 71) 95),Z2201,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z703 u94 94),Z1447,Z2366,Z3323⟩⟩,⟨⟨⟨Z182,Z3774,Z182,Z182⟩,Z880,Z1757,Z2578⟩,⟨⟨(R u65 Z424 65),Z4134,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1028,Z2055,(R u56 Z2811 56)⟩,⟨Z574,(R u56 Z1201 56),Z2260,(R u57 Z3112 57)⟩,⟨(R u95 (R u71 Z748 71) 95),Z1510,Z2386,Z3390⟩⟩,⟨⟨⟨Z288,Z3974,Z288,Z288⟩,Z918,Z1818,Z2621⟩,⟨Z467,(R Z1072 u69 69),(R u121 Z2109 121),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z621 u5 5),(R u57 Z1251 57),(R u101 Z2304 101),(R Z3205 u125 125)⟩,⟨Z775,(R u95 Z1588 95),Z2427,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,Z803,(R u95 Z1637 95),Z2483⟩,⟨⟨(R u7 Z341 7),(R (R Z4019 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2699 u120 120) u124 124)⟩,⟨Z509,(R u7 Z1132 7),Z2165,(R u121 Z2942 121)⟩,⟨Z665,(R u95 Z1379 95),Z2346,Z3294⟩⟩,⟨⟨⟨Z156,Z3696,Z156,Z156⟩,(R u65 Z849 65),Z1729,(R u121 Z2525 121)⟩,⟨⟨Z387,Z4056,Z387,Z387⟩,Z1003,Z2011,Z2796⟩,⟨(R Z544 u67 67),(R u56 Z1186 56),Z2217,(R u57 Z3013 57)⟩,⟨(R u7 Z710 7),(R (R Z1471 u31 31) u157 157),Z2370,Z3328⟩⟩,⟨⟨⟨Z186,Z3825,Z186,Z186⟩,Z891,(R Z1761 u97 97),Z2589⟩,⟨⟨(R u65 Z431 65),Z4142,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1046 u5 5),Z2064,Z2821⟩,⟨Z591,Z1210,(R Z2270 u124 124),(R u57 Z3123 57)⟩,⟨Z759,Z1520,Z2394,Z3420⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,Z926,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2630⟩,⟨Z479,Z1087,Z2124,(R u57 Z2921 57)⟩,⟨Z629,(R u121 Z1276 121),(R u101 Z2317 101),(R (R Z3209 u94 94) u125 125)⟩,⟨Z779,(R u95 Z1592 95),(R Z2434 u103 103),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,Z790,(R u95 Z1600 95),Z2450⟩,⟨⟨(R u7 Z304 7),Z3997,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z940 u3 3),Z1857,Z2642⟩,⟨(R Z490 u90 90),(R (R Z1102 u54 54) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z644,Z1341,Z2332,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z814 1),Z1650,Z2488⟩,⟨⟨(R u71 Z361 71),(R (R Z4028 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,Z970,(R (R Z1931 u54 54) u166 166),(R u37 Z2719 37)⟩,⟨Z520,(R u7 Z1148 7),Z2170,(R u121 Z2978 121)⟩,⟨Z683,Z1426,Z2353,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,Z859,Z1749,Z2551⟩,⟨⟨(R u1 Z398 1),Z4071,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1018,Z2029,(R Z2801 u120 120)⟩,⟨Z551,Z1194,Z2222,(R u121 Z3038 121)⟩,⟨(R (R Z728 u31 31) u143 143),Z1490,Z2375,Z3372⟩⟩,⟨⟨⟨Z264,Z3948,Z264,Z264⟩,Z906,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2594⟩,⟨⟨Z447,Z4156,Z447,Z447⟩,Z1054,(R u57 Z2080 57),(R (R Z2855 u103 103) u120 120)⟩,⟨Z596,Z1225,Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z768,(R u95 Z1580 95),(R Z2408 u39 39),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,Z796,Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z320 71),Z4005,(R u71 Z320 71),(R u71 Z320 71)⟩,Z947,Z1868,Z2646⟩,⟨Z494,(R Z1123 u94 94),Z2145,(R u121 Z2930 121)⟩,⟨(R Z651 u69 69),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2339,Z3245⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z827 1),Z1712,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,Z982,(R u101 Z1935 101),(R u101 Z2736 101)⟩,⟨Z526,(R u71 Z1167 71),(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z700,(R (R Z1443 u90 90) u124 124),Z2361,Z3319⟩⟩,⟨⟨⟨Z178,Z3757,Z178,Z178⟩,Z871,Z1754,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z418 65),Z4109,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1022,Z2048,(R u56 Z2807 56)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u56 Z1198 56),Z2254,(R u57 Z3106 57)⟩,⟨(R u71 Z742 71),Z1504,Z2382,Z3385⟩⟩,⟨⟨⟨Z284,Z3963,Z284,Z284⟩,(R Z914 u90 90),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2616 u52 52) u179 179)⟩,⟨⟨Z458,Z4167,Z458,Z458⟩,Z1064,(R u121 Z2100 121),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨Z602,Z1235,(R u37 Z2287 37),Z3196⟩,⟨Z772,(R u95 Z1584 95),Z2418,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3603,(R u1 Z38 1),(R u1 Z38 1)⟩,Z800,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2478⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,Z954,(R u101 Z1891 101),Z2689⟩,⟨Z500,(R Z1127 u94 94),Z2160,(R u121 Z2936 121)⟩,⟨Z662,(R u95 Z1372 95),Z2343,(R u95 Z3257 95)⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,(R u65 Z843 65),Z1726,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2784⟩,⟨Z538,(R u71 Z1174 71),Z2203,(R u57 Z3010 57)⟩,⟨(R Z704 u94 94),(R (R Z1468 u31 31) u157 157),Z2367,Z3324⟩⟩,⟨⟨⟨Z183,Z3820,Z183,Z183⟩,Z883,Z1758,Z2579⟩,⟨⟨(R u65 Z427 65),Z4135,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1032,(R (R Z2058 u103 103) u120 120),(R u56 Z2813 56)⟩,⟨Z579,(R u56 Z1202 56),Z2262,(R u57 Z3116 57)⟩,⟨(R u71 Z749 71),Z1514,Z2388,Z3413⟩⟩,⟨⟨⟨Z289,Z3978,Z289,Z289⟩,Z919,Z1819,Z2625⟩,⟨Z470,(R Z1073 u69 69),(R Z2112 u97 97),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R Z623 u5 5),(R u57 Z1253 57),(R u101 Z2307 101),(R (R Z3206 u94 94) u125 125)⟩,⟨Z776,(R u95 Z1589 95),(R Z2430 u103 103),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,Z804,(R u95 Z1638 95),Z2484⟩,⟨⟨(R u7 Z342 7),(R (R Z4022 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z964 u67 67),Z1905,Z2700⟩,⟨Z512,(R u7 Z1135 7),Z2166,(R u121 Z2943 121)⟩,⟨Z667,(R u95 Z1384 95),Z2347,Z3300⟩⟩,⟨⟨⟨Z157,Z3701,Z157,Z157⟩,(R u65 Z851 65),Z1732,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1010,Z2022,Z2797⟩,⟨(R Z545 u67 67),Z1187,Z2218,(R u57 Z3014 57)⟩,⟨(R u7 Z714 7),(R Z1472 u157 157),Z2371,Z3351⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,Z894,(R Z1762 u97 97),Z2590⟩,⟨⟨Z436,Z4145,Z436,Z436⟩,(R Z1047 u5 5),(R u57 Z2067 57),Z2824⟩,⟨Z592,Z1213,(R Z2272 u124 124),(R u57 Z3124 57)⟩,⟨Z761,(R Z1521 u26 26),Z2398,Z3424⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3990,(R Z295 u69 69),(R Z295 u69 69)⟩,Z928,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2632⟩,⟨Z481,(R Z1097 u150 150),Z2126,(R u57 Z2922 57)⟩,⟨Z631,(R u121 Z1277 121),(R u101 Z2320 101),Z3211⟩,⟨Z780,(R u95 Z1594 95),Z2435,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3522,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z791,(R u95 Z1603 95),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z305 7),Z3998,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z943 u3 3),Z1865,Z2643⟩,⟨(R Z491 u90 90),Z1108,(R (R Z2142 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R Z646 u69 69),Z1355,Z2333,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z817 1),Z1651,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4029 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,Z971,(R u101 Z1932 101),(R (R Z2722 u54 54) u181 181)⟩,⟨Z522,(R u71 Z1161 71),Z2181,(R u121 Z2980 121)⟩,⟨Z685,Z1428,Z2356,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3753,(R Z162 u3 3),(R Z162 u3 3)⟩,Z864,Z1750,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z402 1),Z4077,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1019,(R u56 Z2030 56),(R Z2802 u120 120)⟩,⟨Z557,(R u56 Z1195 56),Z2250,(R u121 Z3039 121)⟩,⟨(R u71 Z733 71),(R (R Z1498 u94 94) u125 125),Z2376,Z3375⟩⟩,⟨⟨⟨Z267,Z3960,Z267,Z267⟩,Z909,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2606⟩,⟨⟨Z451,Z4157,Z451,Z451⟩,Z1056,(R Z2086 u33 33),(R (R Z2856 u103 103) u120 120)⟩,⟨Z597,(R Z1230 u120 120),(R u37 Z2278 37),(R (R (R Z3183 u54 54) u58 58) u190 190)⟩,⟨Z769,(R u95 Z1581 95),Z2409,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3599,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z797,Z1620,Z2463⟩,⟨⟨(R u71 Z321 71),Z4008,(R u71 Z321 71),(R u71 Z321 71)⟩,Z948,Z1869,Z2676⟩,⟨Z496,(R Z1124 u94 94),Z2148,(R u121 Z2932 121)⟩,⟨Z652,(R (R Z1365 u28 28) u155 155),Z2340,(R u95 Z3246 95)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z830 1),Z1723,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨Z529,(R u95 (R u71 Z1169 71) 95),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z701 u94 94),(R (R Z1444 u90 90) u124 124),Z2362,Z3321⟩⟩,⟨⟨⟨Z179,Z3769,Z179,Z179⟩,Z876,Z1755,Z2573⟩,⟨⟨(R u65 Z421 65),Z4132,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1023,Z2050,(R u56 Z2808 56)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1199,Z2256,(R u57 Z3110 57)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1508,Z2383,Z3386⟩⟩,⟨⟨⟨Z285,Z3971,Z285,Z285⟩,(R Z916 u90 90),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2618 u52 52) u179 179)⟩,⟨(R Z461 u26 26),Z1067,(R u121 Z2102 121),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨Z605,(R u57 Z1248 57),(R u37 Z2291 37),Z3198⟩,⟨Z773,(R u95 Z1585 95),Z2420,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3604,(R u1 Z39 1),(R u1 Z39 1)⟩,Z801,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2480⟩,⟨⟨(R u7 Z339 7),(R (R Z4017 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,Z956,(R u101 Z1892 101),(R (R Z2694 u120 120) u124 124)⟩,⟨Z503,(R Z1128 u94 94),Z2161,(R u121 Z2937 121)⟩,⟨Z663,(R u95 Z1373 95),Z2344,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z153,Z3690,Z153,Z153⟩,(R u65 Z845 65),Z1727,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z370 71),Z4048,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2786⟩,⟨(R Z540 u67 67),(R u95 (R u71 Z1175 71) 95),Z2211,(R u57 Z3011 57)⟩,⟨Z705,(R (R Z1469 u31 31) u157 157),Z2368,Z3325⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,(R Z885 u26 26),(R Z1759 u97 97),Z2584⟩,⟨⟨(R u65 Z428 65),Z4138,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1041,(R (R Z2060 u103 103) u120 120),(R u56 Z2815 56)⟩,⟨Z586,Z1203,Z2264,(R u57 Z3117 57)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1515,Z2389,Z3415⟩⟩,⟨⟨⟨Z290,(R (R Z3981 u26 26) u90 90),Z290,Z290⟩,Z922,Z1825,Z2626⟩,⟨Z473,(R Z1075 u69 69),Z2117,(R u57 Z2919 57)⟩,⟨Z626,(R u57 Z1254 57),(R u101 Z2311 101),(R (R Z3207 u94 94) u125 125)⟩,⟨Z777,(R u95 Z1590 95),(R Z2432 u103 103),Z3495⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3635,(R Z61 u130 130),(R Z61 u130 130)⟩,Z808,(R u95 Z1639 95),Z2485⟩,⟨⟨(R u7 Z343 7),(R (R Z4025 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z966 u67 67),(R u37 Z1906 37),(R u37 Z2712 37)⟩,⟨(R Z514 u3 3),(R u7 Z1139 7),Z2167,(R u121 Z2944 121)⟩,⟨Z668,(R u95 Z1386 95),Z2348,Z3306⟩⟩,⟨⟨⟨Z158,Z3742,Z158,Z158⟩,(R u65 Z853 65),(R Z1734 u33 33),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z392 1),Z4059,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1011,(R u56 Z2023 56),Z2798⟩,⟨Z546,(R u56 Z1189 56),Z2219,(R u57 Z3015 57)⟩,⟨(R u7 Z716 7),(R (R Z1473 u31 31) u157 157),Z2372,Z3352⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3866,(R Z189 u67 67),(R Z189 u67 67)⟩,Z897,(R Z1763 u97 97),Z2591⟩,⟨⟨Z440,Z4146,Z440,Z440⟩,(R Z1049 u5 5),(R u57 Z2070 57),(R Z2832 u39 39)⟩,⟨Z593,Z1219,(R Z2273 u124 124),Z3158⟩,⟨Z762,(R Z1522 u26 26),Z2401,Z3425⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3991,(R Z296 u69 69),(R Z296 u69 69)⟩,Z932,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2636⟩,⟨Z484,(R (R Z1098 u54 54) u150 150),Z2135,(R u57 Z2923 57)⟩,⟨Z632,(R u121 Z1279 121),(R Z2325 u125 125),Z3225⟩,⟨Z782,(R u95 Z1595 95),Z2437,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479467 ok2479467)
