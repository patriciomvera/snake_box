import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (lf 155653) (lf 26941055115281) (lf 69825364418591) (lf 3490133)) (node (lf 82814444134824463330082835) (lf 139100905971869) (lf 1925291) (lf 1695879)) (node (lf 8117414157133615890572) (lf 128106595147973) (lf 1711436586065690716) (lf 105564659515436)) (node (lf 95119098552483) (lf 120960574849172) (lf 3408153) (lf 13422420040))) (node (node (lf 188423) (lf 3959840787) (lf 1153045214564843680) (lf 3408231)) (node (lf 117110136316053) (lf 11732696719070832476190) (lf 139104127639725) (lf 98966247473176)) (node (lf 18144022470681) (lf 5436448837) (lf 14093884496544365527102) (lf 12080242740)) (node (lf 8560081976655523119240) (lf 6510157849) (lf 3227943) (lf 17046683727))) (node (node (lf 9887797112474236461060) (lf 1482921) (lf 108203214782563847118569510) (lf 3342711)) (node (lf 1253401) (lf 9371810785588751483038) (lf 7449976881) (lf 98966515908636)) (node (lf 106113677893777) (lf 778319) (lf 1157564759124213952) (lf 15033876576)) (node (lf 1417261) (lf 68725718605853) (lf 3391797) (lf 1417261))) (node (node (lf 927837191354318982) (lf 106115557187757) (lf 7047028777) (lf 10469212167)) (node (lf 102815008792731) (lf 1613893) (lf 7986798679) (lf 12215189544)) (node (lf 1368227) (lf 5839167571) (lf 3211529) (lf 109964048269376)) (node (lf 4228243495) (lf 123709890928797) (lf 3178821) (lf 4228243495)))) (node (node (node (lf 1327238) (lf 35737416572945) (lf 140202833862815) (lf 3318163)) (node (lf 29139004465171) (lf 9298023808194401697948) (lf 7315742765) (lf 14362402902)) (node (lf 4228112411) (lf 1044945627757707400) (lf 141304224522429) (lf 13892943916)) (node (lf 56628003282983) (lf 14899929238) (lf 3195163) (lf 126457259802696))) (node (node (lf 1368199) (lf 1387137825643986964) (lf 1925283) (lf 3359083)) (node (lf 116560313385109) (lf 140200686117051) (lf 1957999) (lf 10201096216)) (node (lf 35736342732825) (lf 7315628109) (lf 140754603065534) (lf 123157382692916)) (node (lf 58827831877675) (lf 6376087635) (lf 3424553) (lf 126458065109076))) (node (node (lf 112711552966797) (lf 1384601) (lf 16040911047) (lf 3375485)) (node (lf 10268876937) (lf 1441187619047604256) (lf 1657385143260479536) (lf 10469531676)) (node (lf 123708011454609) (lf 1827023) (lf 3227907) (lf 105565599039546)) (node (lf 97318390292621) (lf 68725987057693) (lf 3522869) (lf 97318390292621))) (node (node (lf 3288473613) (lf 103916399665309) (lf 15638012073) (lf 12080021511)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 8523849851) (lf 109962437656616)) (node (lf 2751766563) (lf 5839151123) (lf 3244301) (lf 117660629778496)) (node (lf 11745452199) (lf 139103053717709) (lf 3227975) (lf 11745452199)))) (node (node (node (lf 4630585349) (lf 97318524526761) (lf 1843297) (lf 3514795)) (node (lf 29138736029701) (lf 35738356244527) (lf 893005) (lf 15436144742)) (node (lf 10805829787) (lf 12175328519692063703106) (lf 1153060608667254972) (lf 126455380754476)) (node (lf 8486285992611741450374) (lf 5839167561) (lf 3375389) (lf 14228774996))) (node (node (lf 22541666230281) (lf 12819292311) (lf 195720318353444) (lf 3408241)) (node (lf 47830836387863) (lf 105015911309487) (lf 7449927727) (lf 116558433779736)) (node (lf 35736342700049) (lf 15906480325) (lf 141304359002337) (lf 12483739706)) (node (lf 10994736881380318601250) (lf 14832853147) (lf 3195179) (lf 126458199326806))) (node (node (lf 1302673) (lf 11585104751532957909018) (lf 1908841) (lf 3473789)) (node (lf 32437539397651) (lf 1441187619047604256) (lf 1007735) (lf 116558702215196)) (node (lf 8265006124671490523280) (lf 5436448785) (lf 3326211) (lf 13893058618)) (node (lf 8707709976289488486540) (lf 105180088500219139439820828) (lf 3350935) (lf 8707709976289488486540))) (node (node (lf 10805715085) (lf 139100906021021) (lf 7315742763) (lf 12482723847)) (node (lf 10478164980977407000588) (lf 56630687899719) (lf 8523833451) (lf 117659019165736)) (node (lf 24741763391493) (lf 6241820741) (lf 3244303) (lf 139650862661696)) (node (lf 16040452263) (lf 8265136760400524181660) (lf 3244363) (lf 16040452263)))) (node (node (node (lf 4630683653) (lf 864788446912512144) (lf 123710025212065) (lf 3424613)) (node (lf 46732801122309) (lf 69823350956063) (lf 7315497005) (lf 17046757502)) (node (lf 14966579355) (lf 1794255) (lf 69826438225983) (lf 102266661453876)) (node (lf 10920940892388331929636) (lf 5839069209) (lf 3522845) (lf 15034081376))) (node (node (lf 110512261243017) (lf 12282306713) (lf 1892455) (lf 3539313)) (node (lf 118209782161559) (lf 140200551866527) (lf 140203773485231) (lf 138548666662936)) (node (lf 106113677910173) (lf 15906480269) (lf 17249050849) (lf 1491023)) (node (lf 102816082649251) (lf 53332555817045) (lf 3440941) (lf 139653010145376))) (node (node (lf 1433735) (lf 104466222637210) (lf 7047274569) (lf 3408255)) (node (lf 50031738740763) (lf 9445602264933595480224) (lf 679987) (lf 138548935098396)) (node (lf 11208532131) (lf 101553310987325458780586000) (lf 3482023) (lf 126456320278586)) (node (lf 4228259887) (lf 139103053766869) (lf 3473729) (lf 4228259887))) (node (node (lf 14027071633) (lf 139101174472877) (lf 1941739) (lf 1105987)) (node (lf 103914654638229) (lf 1035945575865442438) (lf 2072701) (lf 139649252048936)) (node (lf 2751766533) (lf 14765695172) (lf 3358995) (lf 15033172035)) (node (lf 35737416622121) (lf 69825498701915) (lf 3244369) (lf 35737416622121))))) (node (node (node (node (lf 286725) (lf 3288703017) (lf 105784551419033653416149022) (lf 3359067)) (node (lf 1220629) (lf 139100905906333) (lf 1941613) (lf 14227767303)) (node (lf 2214846491) (lf 128107132035271) (lf 1711436586065690716) (lf 11543273516)) (node (lf 99517413499043) (lf 1761367) (lf 3424537) (lf 116561655005256))) (node (node (lf 319495) (lf 1482805) (lf 1153045214430625952) (lf 3424615)) (node (lf 117110136348821) (lf 106115691405495) (lf 139104127393965) (lf 12215058456)) (node (lf 35736342749213) (lf 7315529805) (lf 14093884494345342271550) (lf 13893009460)) (node (lf 1400875) (lf 6376104027) (lf 3309863) (lf 17047347326))) (node (node (lf 9887797121270329483268) (lf 1482905) (lf 16040927463) (lf 3449251)) (node (lf 2214797333) (lf 9371810785588483047582) (lf 7449944113) (lf 12215091228)) (node (lf 123705863938193) (lf 909391) (lf 3162371) (lf 15436529766)) (node (lf 11068262641749675245580) (lf 68725987057749) (lf 3424565) (lf 11068262641749675245580))) (node (node (lf 1187857) (lf 106115557187741) (lf 7047028777) (lf 11274616839)) (node (lf 120409073885339) (lf 5704851525) (lf 1684415537855905878) (lf 102265856147496)) (node (lf 1400995) (lf 6107603027) (lf 3227913) (lf 12885549120)) (node (lf 7449468967) (lf 139103322218701) (lf 3227973) (lf 7449468967)))) (node (node (node (lf 872488965) (lf 4362477609) (lf 140202699612375) (lf 3342687)) (node (lf 46732801122323) (lf 9298023808194401632412) (lf 7315742765) (lf 15033171975)) (node (lf 6375596059) (lf 1044949476249747592) (lf 140754468831452) (lf 116559775957036)) (node (lf 10846892702916925472774) (lf 14430027926) (lf 3244315) (lf 138551887888456))) (node (node (lf 1630343) (lf 169328347742228) (lf 15705358498) (lf 3162479)) (node (lf 1237015) (lf 140200686117047) (lf 7449960551) (lf 109961363914776)) (node (lf 53328528777241) (lf 14832771277) (lf 140754602934462) (lf 126455917625396)) (node (lf 58827831894059) (lf 6376087579) (lf 3457321) (lf 138552693194836))) (node (node (lf 112161729937549) (lf 864791196094234776) (lf 16040911015) (lf 3391869)) (node (lf 1269787) (lf 175926223028272) (lf 1657385143260282928) (lf 109961632350236)) (node (lf 7084274890716363292816) (lf 1958095) (lf 3252619) (lf 12482797626)) (node (lf 130303739125925) (lf 68725718556749) (lf 3359035) (lf 130303739125925))) (node (node (lf 2214731785) (lf 139100906021045) (lf 128108541313192) (lf 12080701492)) (node (lf 10477894764999764770828) (lf 117111747322053) (lf 8389615723) (lf 11274936360)) (node (lf 29140078338083) (lf 6107586579) (lf 3326221) (lf 123158187999296)) (node (lf 12819226795) (lf 121510330736797) (lf 3342663) (lf 12819226795)))) (node (node (node (lf 1409392645) (lf 106114751783085) (lf 53332689952801) (lf 3539297)) (node (lf 46732801155093) (lf 35738356244511) (lf 892973) (lf 16912449543)) (node (lf 12819112095) (lf 1695949) (lf 139104060407996) (lf 138550008840236)) (node (lf 1384489) (lf 5839167513) (lf 3391773) (lf 14362001487))) (node (node (lf 40134926016521) (lf 104465886920854) (lf 1603340847951675428) (lf 3441009)) (node (lf 47830836371475) (lf 105015911309471) (lf 8523735087) (lf 117657945423896)) (node (lf 53330676293657) (lf 13758931085) (lf 141304359002305) (lf 12886392896)) (node (lf 102816082665643) (lf 14967070875) (lf 3244331) (lf 138552827412566))) (node (node (lf 1433745) (lf 11585104749883086422042) (lf 860263) (lf 3539325)) (node (lf 50029725442067) (lf 175926222913568) (lf 974931) (lf 117658213859356)) (node (lf 2617548835) (lf 6510223433) (lf 3350935) (lf 116560715481146)) (node (lf 8707709974640019669132) (lf 123709890978005) (lf 3375425) (lf 8707709974640019669132))) (node (node (lf 11879456909) (lf 106115557138589) (lf 7449960491) (lf 12483354682)) (node (lf 10478164982626875768844) (lf 98530627489893313900199942) (lf 8523833435) (lf 123156577386536)) (node (lf 3020234789) (lf 51132995510293) (lf 3260687) (lf 1695811)) (node (lf 16040583343) (lf 9298167940976811278492) (lf 3260747) (lf 16040583343)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 1153045214564942032) (lf 3457381)) (node (lf 83418980732527781374738436) (lf 69823216705583) (lf 8389501005) (lf 85772107743256)) (node (lf 14966579351) (lf 1925327) (lf 14093884496544902529118) (lf 105565196386356)) (node (lf 89464347790445215167578120) (lf 6510256201) (lf 3178785) (lf 15435874383))) (node (node (lf 1155085) (lf 1499305) (lf 13208400242012188368966) (lf 3359091)) (node (lf 118209782210711) (lf 140200551833775) (lf 140203773452463) (lf 139648178307096)) (node (lf 123705863954589) (lf 1695823) (lf 17249050817) (lf 1695926)) (node (lf 129205167055019) (lf 68725987057755) (lf 3457325) (lf 138553901154406))) (node (node (lf 1433759) (lf 855787295844155546) (lf 7047274537) (lf 3539327)) (node (lf 10404224882845128286226) (lf 565315) (lf 1666398940255895602) (lf 139648446742556)) (node (lf 11476967587) (lf 123709085556937) (lf 3514795) (lf 138550948364346)) (node (lf 3154468903) (lf 139103053766813) (lf 3506497) (lf 3154468903))) (node (node (lf 7674638256168252833928) (lf 139101174472861) (lf 15906726059) (lf 13422878792)) (node (lf 8117414157133615939732) (lf 1646665) (lf 1711436586065690716) (lf 98967589650476)) (node (lf 29140078338053) (lf 120960574849172) (lf 3490067) (lf 15435874371)) (node (lf 3288719401) (lf 53332690034719) (lf 3342673) (lf 3288719401))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416605713) (lf 140202833862875) (lf 3473755)) (node (lf 15944596496403) (lf 7084401006900703232156) (lf 893035) (lf 14228185172)) (node (lf 4228128799) (lf 128107132035269) (lf 208915598770268) (lf 109962706092076)) (node (lf 1368103) (lf 14899929286) (lf 3490073) (lf 117661166649416))) (node (node (lf 581639) (lf 169328347856932) (lf 1925351) (lf 3457383)) (node (lf 98966516727957) (lf 106115691405487) (lf 138554371817676) (lf 102264782405656)) (node (lf 35736342749209) (lf 7315497029) (lf 141304358756543) (lf 116560312827956)) (node (lf 32438747504683) (lf 6241869907) (lf 3375401) (lf 117661971955796))) (node (node (lf 95118293082253) (lf 1581225) (lf 15638257863) (lf 3187075)) (node (lf 2214797321) (lf 1581121) (lf 7315529777) (lf 102265050841116)) (node (lf 123708011454621) (lf 1712335) (lf 3187075) (lf 16912924796)) (node (lf 11068532859376786292772) (lf 53332555767837) (lf 3473717) (lf 11068532859376786292772))) (node (node (lf 1140957193) (lf 139101174472891) (lf 15638257865) (lf 11275395112)) (node (lf 102265185861787) (lf 5704884293) (lf 2105577) (lf 105564391079976)) (node (lf 1351717) (lf 5704933395) (lf 3178765) (lf 13893107776)) (node (lf 7449600047) (lf 123709890863261) (lf 3293509) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 3288670225) (lf 8265145767599913156766) (lf 3408225)) (node (lf 29139004497941) (lf 9298023808193998979228) (lf 68726792478765) (lf 15033491552)) (node (lf 6375596055) (lf 1044949476249731208) (lf 140754468831420) (lf 117659287601196)) (node (lf 10847144907794593103878) (lf 122060220711062) (lf 3277083) (lf 139651399532616))) (node (node (lf 1122313) (lf 12685058197) (lf 7315431461) (lf 3285391)) (node (lf 17044108140563) (lf 140200686117039) (lf 8523735147) (lf 10201194520)) (node (lf 35736342732817) (lf 15906513101) (lf 140203706269886) (lf 138550545711156)) (node (lf 10994520702001000833058) (lf 104576584825608357357961242) (lf 3522857) (lf 139652204838996))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 15503777959) (lf 3416479)) (node (lf 32437673631771) (lf 175926223028256) (lf 1657385142991847472) (lf 10469629980)) (node (lf 8265006124671624773784) (lf 1712209) (lf 3260675) (lf 109963645616186)) (node (lf 6936768500368374268044) (lf 68725718556701) (lf 3522875) (lf 6936768500368374268044))) (node (node (lf 5435957257) (lf 103916399599773) (lf 1925227) (lf 1490951)) (node (lf 85837127537679366701088780) (lf 13691846853) (lf 8389615707) (lf 13892911144)) (node (lf 3557072931) (lf 1744981) (lf 3162383) (lf 126456722931776)) (node (lf 16040452267) (lf 139103053717661) (lf 3162443) (lf 16040452267)))) (node (node (node (lf 2483134469) (lf 97318390276241) (lf 12986944728738600452128) (lf 3375461)) (node (lf 29139004465157) (lf 69823350956091) (lf 8389501005) (lf 16912539772)) (node (lf 10671579287) (lf 1794253) (lf 2089087) (lf 139649520484396)) (node (lf 26940786663433) (lf 6510272585) (lf 3440925) (lf 14362992726))) (node (node (lf 40134926082057) (lf 1499317) (lf 195720049623076) (lf 3457393)) (node (lf 10256777031044682629126) (lf 140200551866551) (lf 110621361574202983892762670) (lf 123155503644696)) (node (lf 53330676293649) (lf 15906611405) (lf 17249067233) (lf 1491011)) (node (lf 102815948431523) (lf 122060556427418) (lf 3309867) (lf 126458870415456))) (node (node (lf 1695889) (lf 855787295844155546) (lf 7047274569) (lf 3359103)) (node (lf 50031738724379) (lf 12953575613) (lf 974899) (lf 123155772080156)) (node (lf 2885984291) (lf 5436416017) (lf 3416479) (lf 117660227125306)) (node (lf 3288719403) (lf 139103322218715) (lf 3408193) (lf 3288719403))) (node (node (lf 10805715081) (lf 139101174472885) (lf 13355992209000642732074) (lf 12885426183)) (node (lf 88521223397525) (lf 127008023060679) (lf 8523833403) (lf 126455112319016)) (node (lf 29139809902597) (lf 12544200348022960848916) (lf 3293455) (lf 14227767363)) (node (lf 8781505959783715651750) (lf 9298154428528259072156) (lf 3342667) (lf 8781505959783715651750)))) (node (node (node (lf 1105927) (lf 3557187619) (lf 1013431976714698912) (lf 3539301)) (node (lf 99516339658901) (lf 69823216705567) (lf 8389500973) (lf 92369177608216)) (node (lf 14966841503) (lf 1925339) (lf 14093884496544902529086) (lf 12080144436)) (node (lf 10920940892388331929608) (lf 6510256153) (lf 3162407) (lf 16912449615))) (node (node (lf 24740957921293) (lf 1499289) (lf 13208400242012188368934) (lf 3228023)) (node (lf 819742003801809030) (lf 140200551833759) (lf 1144045712696983758) (lf 92369446043676)) (node (lf 123705863954585) (lf 663631) (lf 141304224555201) (lf 14228570196)) (node (lf 129205167022243) (lf 53332555816989) (lf 3522861) (lf 139653412798566))) (node (node (lf 1695903) (lf 103366643761306) (lf 860233) (lf 10200743943)) (node (lf 10404368998033204142098) (lf 581699) (lf 8523800679) (lf 94569274638376)) (node (lf 1351843) (lf 123709085556881) (lf 3547567) (lf 139650460008506)) (node (lf 4228243499) (lf 123709890928845) (lf 3522881) (lf 4228243499))) (node (node (lf 1812111379) (lf 103915996946589) (lf 1958123) (lf 1695751)) (node (lf 8117414157133615939724) (lf 44535120437257) (lf 208915598884972) (lf 12215222316)) (node (lf 3557138469) (lf 14765695124) (lf 3178773) (lf 16912449603)) (node (lf 4362477615) (lf 69825498701911) (lf 3391829) (lf 4362477615))))) (node (node (node (node (lf 1335431) (lf 4362477613) (lf 140202833862871) (lf 3195229)) (node (lf 29138736029715) (lf 9298023808194401697964) (lf 8389501035) (lf 14362001415)) (node (lf 6375612447) (lf 936859236700815496) (lf 141304224653501) (lf 11543371820)) (node (lf 56627600613411) (lf 122060220711062) (lf 3522841) (lf 123158724870216))) (node (node (lf 1237127) (lf 169328347856916) (lf 1892515) (lf 3539303)) (node (lf 116558702772373) (lf 106115691405471) (lf 130307833036972) (lf 105563317338136)) (node (lf 53330676293663) (lf 5167947789) (lf 140754603065566) (lf 117659824472116)) (node (lf 32438613270563) (lf 6241869851) (lf 3408169) (lf 123159530176596))) (node (node (lf 112710479126669) (lf 1581209) (lf 131407277777095) (lf 3219847)) (node (lf 10330320810210796666888) (lf 35738356162593) (lf 1657385143260479568) (lf 105563585773596)) (node (lf 123705863905425) (lf 1695943) (lf 3195139) (lf 17047142526)) (node (lf 11068532859376786243596) (lf 68725987057741) (lf 3506485) (lf 11068532859376786243596))) (node (node (lf 2214731789) (lf 103916399665325) (lf 15638257833) (lf 11543085063)) (node (lf 119857371906203) (lf 5704818693) (lf 2097384) (lf 11274838056)) (node (lf 29139809902627) (lf 6107619411) (lf 3195149) (lf 116561118134336)) (node (lf 12819243183) (lf 139103322218653) (lf 3162439) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 4362477585) (lf 9371954918371161129118) (lf 3490145)) (node (lf 46731190542357) (lf 1564735) (lf 1024109) (lf 15435874311)) (node (lf 6375858207) (lf 745549) (lf 140754468700348) (lf 123156845821996)) (node (lf 127005875298467) (lf 6510272597) (lf 3326235) (lf 14227767375))) (node (node (lf 22541666164741) (lf 103366241058964) (lf 195720318353476) (lf 3375473)) (node (lf 47830433718291) (lf 140200686117023) (lf 8523735143) (lf 13892780056)) (node (lf 53330676293661) (lf 14832738501) (lf 17249067261) (lf 139650057355316)) (node (lf 10994736874783114616866) (lf 14967087323) (lf 3162411) (lf 123159664394326))) (node (node (lf 1187975) (lf 11585104751532957909034) (lf 1071984270166769830) (lf 3441021)) (node (lf 50029859676187) (lf 1441187619047604256) (lf 1657384043480219696) (lf 13892812828)) (node (lf 8265006124671624741008) (lf 6510223437) (lf 3285391) (lf 12482895930)) (node (lf 8707709976289488486564) (lf 68725718491165) (lf 3277119) (lf 8707709976289488486564))) (node (node (lf 5436088337) (lf 139100906021037) (lf 7449976939) (lf 1491079)) (node (lf 10478164982626875818004) (lf 1630279) (lf 8389615675) (lf 116559507521576)) (node (lf 29140078370853) (lf 5704933445) (lf 3211535) (lf 138551351017536)) (node (lf 12819226791) (lf 139103053652125) (lf 3195211) (lf 12819226791)))) (node (node (node (lf 4630618117) (lf 106114751766673) (lf 123710025212113) (lf 3391845)) (node (lf 46732801187861) (lf 69823350956079) (lf 8389500973) (lf 17046683655)) (node (lf 12819095707) (lf 1925325) (lf 69826975227967) (lf 12215287860)) (node (lf 10920688686960707141640) (lf 6510272537) (lf 3490077) (lf 15033172047))) (node (node (lf 79791760533807327459983364) (lf 1581239) (lf 1603340847951675428) (lf 3482023)) (node (lf 118208171548823) (lf 140200551866543) (lf 140203773485287) (lf 126454038577176)) (node (lf 87046200935750735069642768) (lf 14832738445) (lf 17249067201) (lf 13423263816)) (node (lf 129205167038635) (lf 1810525) (lf 3391789) (lf 138553498501216))) (node (node (lf 1302663) (lf 104466222637226) (lf 7047274537) (lf 3383707)) (node (lf 50029859659795) (lf 12953559201) (lf 1007667) (lf 126454307012636)) (node (lf 2886000675) (lf 6510223377) (lf 3449251) (lf 123157785346106)) (node (lf 3288719399) (lf 123709890977949) (lf 3440961) (lf 3288719399))) (node (node (lf 11879587985) (lf 106115557073053) (lf 16040960235) (lf 12886007872)) (node (lf 121506572230805) (lf 1035941177416278150) (lf 8255135803) (lf 138549740404776)) (node (lf 3557105701) (lf 121510330671253) (lf 3326223) (lf 14362001475)) (node (lf 1450033) (lf 1826911) (lf 3178833) (lf 1450033)))) (node (node (node (lf 73735) (lf 3557187603) (lf 1153045214564941984) (lf 3359079)) (node (lf 117108525703317) (lf 11732417495893935505438) (lf 7315497005) (lf 94568200896536)) (node (lf 1318945) (lf 128657491869900) (lf 14093884496544902398014) (lf 109963242962996)) (node (lf 10920940892388331913224) (lf 5704851481) (lf 3211559) (lf 16913129596))) (node (node (lf 24740957888517) (lf 1581237) (lf 13208364209916567142438) (lf 3252619)) (node (lf 963857191877664902) (lf 7084410014100092207262) (lf 1076488969238724782) (lf 94568469331996)) (node (lf 123705863938201) (lf 647239) (lf 17248821441) (lf 14362787926)) (node (lf 1053937981860438178) (lf 68725718605909) (lf 3375413) (lf 139654889193596))) (node (node (lf 1695919) (lf 104466155389082) (lf 860201) (lf 10201653272)) (node (lf 10404369013426501148690) (lf 680003) (lf 8523800663) (lf 98967321215016)) (node (lf 11476983971) (lf 123709085524113) (lf 3178761) (lf 12885450816)) (node (lf 7449468971) (lf 139103322218709) (lf 3547567) (lf 7449468971))) (node (node (lf 3422724115) (lf 139100905971885) (lf 16040943787) (lf 1105999)) (node (lf 8117414155484147122316) (lf 4899512329) (lf 208915598884956) (lf 102266124582956)) (node (lf 3557072901) (lf 14295793812) (lf 3277079) (lf 17046683715)) (node (lf 35737416605737) (lf 69825498701855) (lf 3424597) (lf 35737416605737))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c62bd8080809b15d4026456d8ada01322a6c571009900162a680048a8b0cf42a2418d804606320c5c023031512d61a184b488070d0420142e985b60ba201bc01f006d0bce01282f286b30cf41ac40b5804202d248fc2b50a5902fe01380be817b009c05e41918052064225fc34b097d103e1a4840e897b0d2c25e440d86921032291c3490a45201601388048ae7101c20f429f843e08740ba854a821f147426481fb0a361324087820d0ae60a7a3fbc28f0fed151e2a3800490871f4421b45cd8bbe17322e5c6570b9501de03b8842923b1014295458b8b7e136e32b84da8a9300142a4858a92370fdc1c24919875e14aa48bc335066e074248ac4ff12271fa41154911804e00a4119461f8cae187c21d45c38ea2170a487c1770d390ac613682b0921b11dc294490b8552095a484c4a9098d166e026856d0c8a166a483c4b70a5124161a483450841240e257843c920313a427f48ff8bda17822b9c573009923f613688fb836e095a47cc7d504511a46348800882a313a40a848f7875e0e1247ac5030fad23ce3c288f1880e0e12477c2bb057a01821fac31707e923b6013800891d70d4c26748e98c9e13fa339c151044d170e339806082a3170c0a884fe91cf06040da81cc91cb13a428f45438c8a150c00245e38c7e178a2b1c63f0ac500e62348039061916963ef85a48beb0f2427f43118bea0c42471c267045d23860bb845f033d237e45f843091bb0f641da450389ae140c46dc61b0861235e01688d691b30b8c21748418afa16ae42085aa91af06140ce48d589fa234e40684ce84ab038412a48d1842e084c030484b8c3610ba321c4fb0c37212c30d4587891e13f22c1c6430b0515762ae85868adf15bc02648cf82661ee2466c46509cd232e02481d29193124c463c45f0aab15542ea45598ab216aa30bc04d0bee19142b645558aaa185a462c7dd033d16a632185a8918714e43dc47dd8fba16a22f8c5f10621230609482cc917f20ec2d348bd88a210c245dc2e308ba10da45cc02d033d22de2498430916b082c16948b3840e0b4a2f9c2790a7614420b8c171033d153e188854f0be5161630885849163086c3fa48af88a210ba30bc6170861208e26b84d51045173e099881109f90e061ef83808afb024c115454580de06640cf81e1009a15b42a2859b0bee04dc01a83588543013415085738ae618b42e7409b800a026c2a186450af922b62138008817302e41c445ed8a8a17b418848ab895e0ff429048a984b20ecc29648a789d213f20a8c6430c9d05360a6805102a1148e08c83b3081d148629184d10a41229627a824e9147135426b851e9143135c44fc435113b1f4c11245ff8c8617fa44dc1b504ad226626b84fe85630ac4030889781c20acc12c42b183660ac244ac363077e0dd2449c1a304ad224625784c6911f14cc28645ef8bde0c42446c0a310c90ac615882568b2f120c285455b8ab6165a445c52f0a1d222615b82b900c1221e2988885880e14aa441c0e104b922061f385310a1d21fe0da825c854f027c43242a5854a0a9a43ec3fd0a3d1fde3fb825683d7096412e811303d50846108806090f70fb443cc2710a1d21de15b825690eb127428248738386071c23881b090e30f9c287486f87ce21b6140850e8c971554325883109fd0b3e14782ce90d70fb413d850e855f201c32442ad855a0abc030481d903a187a434c52f09cd073e0da81ce90cf09c412c486587da0df2431c429063d07ae0f5806090c3175c169485f886a186c2ac85c50455217613c850e90b709fc326c183045d164e326859290b320b4115485786620cbc28548558a72139a407c22b0b83203c2e0485385ea0e2a407c555101d2146274884f893a13f23f2c7e5086d213627784fe907f071c41f84fc909718dc32848498c3a1724114484784521f4c21a42a7854e0182422c0290011210e0f3811300c121062ac85c48b3315742cc483f8ca216ee31b85ba907b18c441dc64d0c2d20e630b85550c62133a41bc3c901e520d620383888b13191c2c445b78c9a16da419c5c30c8616e2418c3b706f91f963f28616905f19ac004482d8f8a17522d8c6470b6120ae342879100c120a633b80088c33190c30c48278e3614ec39648258f4e14d43d648238ff60b2a410c11901cd207e19782ec903b195c317481b809a0c442b786470bdd206618e83f2902f0b841bf481587c20df2409c3ed0a1d20463f182d28c1f1844307480f8baa0b4a406c7e10c61202e403862e8ff7147432ac7fb0ca9188e321862290130f7c1be48078cae1952402c1150179200e07183b4900312bc26447ff82520b4a3fec4830a191fee32b85d28b9315742e4463b879a13fa26dc63b09b51fe6051822e8fef06d400445778bd6154e02685530aed1fd60b782248fe705f411247f184361fbe0bb82248fdb04cc16647eb8436140c11387e98aae193a300c55b0c011f9e10d82268fcb19342ea47e38baa1f86326864a8fbf195c30f47dd8c86175a3edc005009a151c323856e8fb303cc077804301a215a42a5c0050a93152c2a447d7844a1f5621887d38b8a1f4631b861a8f9f086c11245dd8aba17723e6c2ab056a0a122fec64d0bf91f2e00283110a9218fc2f847c987be142a1fac31d07e9155e2ab85c28f8f13bc27e4551800a154c2a847c58c9a17023e1c3db07de0c7a3e0c2070595) (ReplayFast.packedGroup 6 0x40e14982cd0206094250fc1ff143b04cc16941f983f20a5c1654a1b8b6215ba50cca1309fa141416982cb09d613b41e5812503ca206a50bc371085d05e617381790869285610d85dd0b92278c4f28a130fce08942b780870122059c2a34a138412284609882d2941f0f2c24a84fa941b081c36e44ab895610ea0b8c02f02e1282e098854c941300bc0bc819e940f067c0a9819c940b11cc0d740ab8156067230bc61706b1280e3cf831e94030a544af49ff8bc615324fec791063d27ee1a6841c93f30a0c34d49f78406082c38049f582ee10c24f9c8c90be105a60b4843093e3087410f89ef82ea27b62a589a893d704bc16649e9852a25224f3c33d06861332216c1fb03c207940cc842d0991279609282930599278e0fc829105950ee61b183b907f215d2083c105020e147a4f0c3430682146a4efc2df09b50a6e27a829b09661472484c9c9086a0b942f74185830a242437b49dd8dda0c7a484c9090dc1276e049896892131b8c48489d9846a1b7a4ebc4910be12426377869d121226be1cf86e89213024c11b86e5135e1f9c2e286030b7e201c376866509ce114423286f5073a1bcc211834d06be274c37c88ef0a1614a4241890893a70a544c949af8a7214bc37989af0df106160c28745046a274a4eac713030618f24e9c7450eb61ae43d5872d012608dc3b7820b0fce26c42e28559018a23824e8c21b12c1273e1058133136127362d0818c939712bc26e851a9393121421849bf895a1214264421988be24fa028c05b00a208622a2c80b099106160c287530d621cf411a8725137e151411b8766926b17143e889348a8b1d4c2a286b0938f20b411249c3852a23022a2c72504361a0c10589c30e1605bc22f84930fea17143e285590b761f4430185d5038e10dc26782d305960c9c09981290a89271614784a90a5122c645885d49387143c14186d11383023409489b0937f14ec29c8767137b1e9c4ddc20b02660b4c4dcc5d50f8a1fc2498c8ff05d106160c28930930308dc39848cf838e071402081a90bda159245ec2370df906164c08093119e05dc11585c50fa222f427340ab830a02ac11949b78eca0c7a4b4c7e7052a25a245ec50b090605dc45e49b58b56067a4d9c39f07261e124d8c5c10fcd26be14a87e7026625a641682cc919f233c4b449478506144a05dc0bb0715233e29785390126082c4678946935b174c4038520935705bc40749a9852e0a642a648cf8fce1f142ea82cb05a60a5446749a788ae10c24c7c9910b4d24ee3e884349263263c49d8931134e08dc38d49a7927608d4498c9310e2d24ee49d89a58e62254611a87189277260449d8951046a268e1c98726934313d414a887c933f1c8c18f499d88ee12fa4a8c20b046a26742ec86030a160e744a88728933b0b4c1658133051e0a5439488850e5d266e09981290da924ee10587170a1e09fc14086fd0d8604a416985d5107624ea4ccc39f0e6d265e39d831e881f20f426440bb8176103c1c24991907610d24c7c9811322263a4cac1730e19264e27a897a932314e41ce82350e51263e29c898d873a1d024c5c19f131300b4184898385c210d24c0c6a50d4626044c182370d4d260e4c1820b121e117c3e785c50f8a180c2ea82cb051e0a5435d850b0a52120c25484c8930f13d414a8985859619544bd49838a7614bc35386bb052a082c16585d50f8a243c3e749818d4625fe11a86a092fb08d4351438f871e1aca43ec4df10f925ee26e84af0a3925e6230897785c610d2458c7c5116125d61cf874c92e70fe41ff881a92e300d4231819e92df117c2184201840200f40e3495192a2139a4b6c53b0a5e1dc24b5c39d0ecd25a61ce894092cf25244b2c5d512c71f143fa49618126089a4afc20b0595257624988ba92b7109c31e4959873a1eda4abc39f0f152556213863692a70e4c201495188a2120c211834d099d253e1ce8728929b0e7c3c2494b85ee181e2138606929307fc1654947873a1d5a4a2c39d0da9250e1ce8786926324c439949418a7614e43b5493f82e610c249ec203099d24ee2738451116f05cc45b493988ca1b5a49bc207099d24d62858933890610c2498c275125f14ec287492d82e6067a495c3c9025e03ba494c6eb0dce1f6a493c7790f2e1a2c3ed492583fa121c40d49238aa6182a292c4230a4a1072490c2b504bd232610e821f0a950ace07082b304b51a3615a825684270984109821704ab0a9412a80608d13141427e83c1079e13ac2f846858762097232fc1770d79195e0da862c8ba306cc0da85d100c1191e2a5849b0be119160da88288c8305cc4644545820a151231fc68d001118f634a80088c6f197c00446358cde0022316c685001118ae34480088c531a6400446258cca0022308c67b00111826340831e8c0f00ac00442f9868e0be217bc34705ed1746340800885e70cfc16e82f28b1f17442c7456b8ba215aa026c6090099179630485e4800b18b400244e38c7e138a2d0c63f0b4117a631f85e88bdf191c2f745478c8e151a302c6470c0d159e32385668adb19142b645e78c8a18aa2d7c6450b5d1676322859c8bbf19142f345ad8bbe16b22dec5df0b7915c630885708c0718dc31a457b8c6e189223ac65708e915d632b85748103195c04044e38c7a138a2bcc64109c511d63148474875b18141d645758c060eb2040c5790101)) (q (ReplayFast.packedGroup 6 0x1d361058198820f041c4a844138406234a167c2991521041e08384e708a208ec37182370e9208f435284130eb60b3c105874d006a237a418c08310612a4e115822501222322548c56f0a9a151c547c8c9010e089a46fc48f02ee237c47042cf820e2a3c3ab84e704761b8c11b874908261d6c46682cf0eb12a3e11b874904761b8c105823d0d4a104c3ad810702660b4c2ea883b09ce11444fac48f13e9234e46985049463232426d4a1988be2862450c177086e22845184a8d88be05dc0cc4a73852e0a6440d4a63890e298a536c1fd124a206c531c4eb09f9298610781fd01620a82527c22b053e089a4d2c48f08ba2352420c84114a10abe24782af114d262e22984dd14c526062298902859f123c16748b5862a0ebc520475385a6133c09883588e9704cc45a410788261d6c11d8237046a08f437187490e321a94083875d0a6a1d5c1058133073a0b4c3a985d50f8a123c2e78a3909ae0edc113867181060df2083c2370e9208ec37182350e3208f433886a48187192432988070bba172450981f9130205d40b380c3044e1354464854d1352041c16640c3810e030c2a5874a930308ac1128091018623243a5c9a9059919c6338874b0e9e05dc4c086530bba172411582250122030c46482cd142626a24c0c4130eb621862748586859f082c22882cf0c3229ca167c5d70c9e18cc26484cf095212bc1a6875d0a6a14141db84230a52047c167418f831e08ca209c4130e61210e25185128c4729e43f64413908629b442187570c461b8c12486a5134a188c371823b0492104c3a684530eb21d5617a811a8c47117c209c9810e92210c3ab8a8d04161cc411e86a5026621844c0874910861d5c527852f0eba104c398823d0d4a04cc14c874d0eaa2a3410583830ce21d3c2d486190c46262c3ac84af05a6176430184cd09ba12bc1ab8576882726043a48a4f0e9a1d54546820b070614bc3ae88430eae19c43a78731047a1a9453885d30baa175c2ec8807107616a4301898b0eb212bc26e8521099a0ffc209498b93021d24527820b09ca0bd4530898a951b1b8c11d873082370e2c1c2811b0179298e257843a94c308d438c823b02ee1b8a3aac75510862984531457b8ada159402044f189e215ea545c29703fa0b424ebc48513ad15ee279881a8827082c1ab84130af615da544c3d906f92a1e177843a950b09fc28641dd83ba0a82540c61f0c29295624189a782ee269a527ca4f0dc6295412486a494ab210c3ab8a8114a92a0e40e84cc9503293c3718a7f88d2139a53ec35308c6133253dc12f012e0b4c53cc82d044d29de24984c8949f293c3984a7587b2143a532c3350a1d293e22f8a6513021d2442187570266293c1058a7505a617543e284930dfe09fc14187190d8a05dc046822a94eb1ff4527c4e714ca26043a4820b10861d5c09983a10e9a11943ac8a4f099212a4257875d0a520a3c53885d5107629ce218817712a129c609982d094db1d5c11e83a10d49299611e86a4903b207421d4a638eae0e5c3524a5587421d324d2c3970ea9210e4c0884292eb20b44b0484390862152457c5ab12e1210e3a488430ea62954457827f12ea1c62457c8430ea6298c24186ff115e18742e489a502fa15f453248af8dfe114445782e30e9a11a449f86e294ab2954421875314c6120c3a883e307ce0f54362831f09421bfc536874d05c629c430e88ae94e3172453886e30482092438c86a5012605f41154a718b9205cc1cf86a504861c64537c097045529b622884690dc605cc53084310d4a1cc430e808f046a172411587189087298c421846914da0cc41764a6d87be0de2421c84314c929ae21b8a6985c20de2533c4a1063d210e29c83df0a1e210c116880890871b8c38c817707be1144531848314ce0a0c362808d06f208ac17088430b89299e531828514ce11e42534a6787be14e4198832d070203e42114a638a72298c3e4875294c71d2442a89a50a7214344baca630dc6092423489750d49298e2288a6314cb29843524a6382ee024c11585c50aae1f442eb843109261bfc14187ff0d89298611e873094bf255c2644a5d8952296e297852894b3175c1644a5787be295629c850e94a711f42944a51841625c2527c95705a5207e40f837c918b215c176480d918a0b4a280c501101a132a526c73109de1d124abc6030bb107c6166882d13a107be0f781f10a5106fe0f4815f037d0dc61b886f708d2255a2bdc2d10af61762523c11b017d0dc61b887bb08ca255a1b8c4510e8a291c17282e7011e1e743498235046e1cb43b781770252082c2be85c70b8a155c2ad85590fa2175c470819908620b24018818909260dc42b3c0ef01e6042402185670add291e5238a4b8e5a292611a8744948f05dc21a8a458fa615f22bbc43d087606242bb82f29487027c1be4a4185da0de251fc3d3080a107a245c48b127d28f61b383690f9528ee05880af0fb528e64088504897312e42944a37914e28d640684c89433123c0bb857d0b8a1f142ab86030baa193c50c4a3394561274518c7d10ca213f2517c4fd101a131a516c48f02ee13f43f482249447123c5114a2b893a24fa2c7c24f04a211c406e858f062128a629a85728fff082c3ff4121819a04840774a278e3e11943954a2589de04cc105881109fd288e277820b0b9d28863c382f50f5d28661058a190991) (q (ReplayFast.packedGroup 6 0x1454162823b0586226c25340778a7221c201cc03900eb10a40e64039813a09c41208a6507de14e4289848306720cc4196816102ba058c12b825d01c20de416281e7000e11a401c80a90202053c03b807483cf0b140f38453095e07d41038ad90e0a115430c86330e1e0d4c44841f588a61324318883b03ea03d438584550e0907d639284550e3d079e388872b15ae1ea43da878902fa22ec22e83531071074610380f4839b09c418f80e302c609720b2c159039a02740b241cd86960d243d1852f0a4d05960ac823b02c90606574817d1139059613887470a5e2c4c2868429094d056611d874481eb124c5748453081d032616587e310a10276213804880f71cac397848f00a32c04567404984da2cb41368049036a014415982110d1a218c18b8801000e12f403d8235013a123c064409d84da05940e681f7013a151456840c989f22ca410a80c880f70a8c03d40c996561db2028c863062e20041368007036a01240288213121607340b284bd00f60a3c4fa407b836a09b40248007042607340c1815910c60744196891701ee07d412a8aa700f6040406480a880a3218c1368007036a012458b80f500ee01440c0821103a6038458f405180a21b8207ac1b5163502760fb8b2680a3064c43180f704da001c0da80490aaa060c0e681d300a20cd419688e304ae097407a809d03ce1a8c39e839d0a4a1d022aac55502ee1c5a2aac26d036a01242aa81d10906299c399455584da001c024880111361c5c14780770e66257c2ea87c50fc2089411585551131218e43f886295a309b40b281cd042605dc38d49f58e862b443a34545965e27d42a2872e965f05dc395430d88ca0c323fdc4e90ff6257a533cb2d0429273626f87268c870edc321480184da06d402488011635220e22f8b01134d2006136887f036a01244e68a67090620044414b1f866a03f2400c1f704da292c22f81b502ee10c430c8633084e1eec58f88010f7d2cb6147889a92371f7c403898b13960bbc48d4b1f8d1a1d124e6c1b5009209b458f48e7939a26a2441c6f7110608422aac083076e040210ac45f0aaa257a108c00711ce08541084b2b95a21dc44fa872e95a313a44bd865910762b42594c6f70df2186c37a4b278df2151437a42f9861a0c1c23282f893eb257c2ea883b13e92c9610586de96470d4c4d24b2184161bca58fc15d03a52c761d086ba90fb13a443e4b1b82ba0732024c87f0091299e2518a668093012443147f983061fe207bc87f01ee0fac43148cb92f61caa0f3c1e711952c6622f84530de9232e10982c281ef06d4136881f11960de407b825c919706d413682ed066205744654b1784da226a1f5c2eb07d60de258ac08d0252203a589c52f14cb29942864b118a6a1c52587c4d109f92c363a385350e812c2e3978a9d0e512c263e287e11132089a40cc31710312c1e1ec83e9132d2c1604a88c890ff09b4071887e92e708340fd89729607167c0c64b01895e103a57fc5570c9e214257ec5570c9e229a57dc3a10e6d2be639f83990e6d2b9621486348aff11ec12b40b58afe02d232bc65704ad126e2748a63114e13fc24d83bb1035166e0ba81670a9504de2cd813695672b944784a6d87321eca45fc8bf117524b6230892c83430e843db407580ea06821fac3d90a15014e02983f491bf117c46f410f93c2043a51dc20f14d90fd601583f4885b117c2164021804228ea4b9c34112e527d622d89f4947b0b6c55942df85be28f2494c19303090956131825491b3198c494445588aa23621dcc4f307711d463a8831e85f300ac17c42f780560bda2f5c2cb05a60a4409a854c89570d8c1b285510bd60c4417984aa8e9b116c3a64af783322bd62d58224836f06dc12e4af392da143a578c4a10a192bbe3d1831e9143123c45043f5897e0bdc1af84210836050c1fa4aed804e00ac1c54aeb84e2144a574c17d09262b3a45ac385116a02ea573c2b50a512126249817d10922b3a572c4470a4d207640e84c690970dfc1be82e1076e212a40fc81f06fd248608a892095c704bc34d454589d2123c2a24ae1891e28da56fc26b04b12b763b482070e192b6e389852f0e292b663b382070e152b5e3b682070e21186e247861b15a12b5617a830895a725043db4ad1891e2b3e2298430959b13744c04acb89ba12bc32487df08a610f21c7c38f15921e9c1cb87a495930e741c987ae871f1ac41c786b4858f04d4163824f02aa07543ed4115822a02fa0d5c5f103561532563c61908612b1651086b515870e7c3d34ac1812e02343584abf89d217d21cdc39b0f591b3e367831e94830f7c5204abd8dfa05bc37046098c12002255dc34b0692149a3fcc27d0ff12ae60bb821f010e08a255bc49302fa10c24a8c3c112a12ad624187c89307260c1bc4ab38a8617841744ab1886a10c419282e8955f0f7c42fc37d06f2020c170885e955b05b40bf88c90a8e2aae0448226955305b42a5443782ee10da553c14102720182552c83b145513ae0a98224891b13ac24684fc954723c454e846708d20bda550ca950595151622985448c37186c4534a9f8caa1fb2492c20f092a2492418c227106213fa54aca950ba92a7629a84e695370efc40d4a9984962a5e05188148a8b25ec2578544820f041c398484b9096141254ac7e110c1254627684fe91a71254282475b89fe13f419483bb0be1) (ReplayFast.packedGroup 6 0x1b8e05d83b70566134426a823b0dc60f7c1f086f70d7a19ce04686728dc708ec26e82b309be1e4442982b30cfb0e8437940bb89ba137c1598791018213541be8379010619f405d87430dc2119c27386ed0a721b8c3a246ed85661b84122873305f60df404185150e8215040998969020e0bb422e83310e46144c0be826f0df902ee26e82b310c602ec06084dd0566137c3c8837d0cfa0bec04186ed09aa21fc23388708ddb0de429c86ec90ff1354273823b0a7221c637b86e3891e2bf411340bb89ba0acc43184dd09be0acc3c883790a2a030433e82fb05da0c5405d833108ba1c8c0be844505660df4041851509ce08ec11b85410dca1bcc36e813312d20d2c371467d90a619f43a1485390a6218e11d86f490a708ec20e86e88f47119c23286e88f231bc411d873e82a313540a882248e4713541be837901060b84423464382ee190a33ec7550e6d0ace29282b28c871e4424780830862190c1be42b389ba137c159867d0f3e1c8c17d87a310a6218c11b874507be1d02431c4df09ba1e7c39182fb10a60de41768331046e1d143a0853b0f91214e3b7876b107314e4401c3df0dda0de23d1c4df056613743cf83a10e451e7e3a18799846e1db2391c751119a1c8c29d8795846e1d123a8c7510ec11c8e39187688e771d0408d82f515f519f626e873b0cfa1dce11b87428cfb1cec33e8765846e1cf233ec0930e76137c3b2867d0ee61e4626a817708be123c47c4773883a1eca3b2c73b073e1d4611b87368e770acc26f84dd0eda1da43b3839f0e4710743b04709873e250a33ec53b119917462e287d10433124c10c445589a213540bb8461044a217c2ab83b711d10ace29284df09ba135433e82b30f661eec1058177061208a438485c50f1615643e882f508ca117c4c488e08613020c0498454856719f426e82b3061218bc3da853909ce114426a8177126a08a2184c08301261552159c62f0326137c06084d50ba20de415987a71642024c562817708be0e7c11487870b8a1194184855911710ace2e883790a72139c466845105651c2626a82290b562942159c53909aa05dc384878301261a3411486cb0b8a155c3e885d70862280424182b3020d1c260bb803504161a022e8c2e109aa1c2404985d08e130b8431786af0a72139c46684510dda1e0c105803502ee263c47046ed90ae2902357c4270c7d19f626e867d0d5e1eec34686d907ca0f5c2128a028d5f0f9c26e853909ce1abc34689390d951abe01a820b09ce114434081930d1a197a340c4d515ea067a33ec62f09be137428a80c10f6a1edc3a0867d0d021a3436a83ed0f5e2b1405d468d89aa023453c87fe8d030f64561467d8c5e1d0426f87af09ba1ed428a8a2111ee02ea317c1330bcf082c0bb85448ba305dc11485c50fa2117c21a455586fa1ea22a2c4d5138e0b4a292c4d109aa28b225ec5e70bed12661f683d907d21b3a22ac37d0f55107621388ed10a50e8e41d8ae8869709bc28943498b4226a21a3c16d15210d161078a10867704d4196c20f05a50176103805c863707f4548400d8e76003411d86ec8633123c587421585ca10ba0facb05045505762cd88c90116089a006c00d0e75030e2748a2c801b08543ca823d0d5e0e5c061800d0f3214e43cf853f0eca082c29a87a3076e0d141a4841d023e2a5416940c382ba1c8c11e86af001a1dcc33e833b06320c6c3cc85390a6a14fc3cf87a30eca07d406184fa863708f41cb86ae863308f4357800d091e1e7c29c83970f31084610d8a2c83972a340b4818c82cb236c453415d846a1cea02ec497146d01560e5822e801b003439180550f3208540b2879480ab08440ae800d0e46017402a8243029624120aec15d0f3208543ca800d0e4605961cb82430d5d05761a3834902ca003439182430d5e0d141a4841b07c20572108c00d047e1c8a006c00d0eca08dc39d415d87261e42006c15d001a084410584af06261c2426e87fb0f3e261c16581070baa20ec22a4313904625941654211801a12bc22d873b04160c6418d8313052a041c1a5879f047a1abc10884c90906143413782710e121b3c0b78b1484231cec1478295020e00341a5879f042208f435781a305320a5c105867d067618e431885bd0b5a20ec1d1832d005e1154384816f0386103c58a857a88ab09bc52a850c881f12640f3432d80620cb21d1c20b11c10d2e0068339895e116c1058ae0862f13a43178631100e1f8428d83a309fd003610587730cfa0cec22f831709d2228424788df145a23540068011119201b44d4431782ee1cec105831906360c4c3cf800d051e0a5408383170d9e2c54196c23d0d5d0c5e340805d00aa0c6c189827104ae14342e884a6801b05dc10587730cfa0b2c2ea85d70f8a16a4112822b11c22a3410e821f104600342a384b316050a7e14f857c858705bc11542b387ce09c42884255806e158c2a64215868e0d241c242138b361d6a0b0c1610321084618c805d04ae097c13880e683ef0a5416641f586320c6c1a48313069613bc2748751123e1e8a0f3c1ff02de07120e6c7e3114d05961c2879482bb2aec3d1414f82ee269c3e987ce80ef05dc44e89a6807300e403ac23b048a1cca01cc159084e00e40b2405f87b6200a01cc27100ee00e428983ed07de0f6c03a831b0f321e444cb823d073a1aba01cc03904e2017c02e831b0626)))) (q (q (ReplayFast.packedGroup 6 0x1f4421884830926123c3a840bb8206139c22880750d1a134426a823701761d9c3b1875f0cea1b9404989610b7e171c2e285cb0fbe156c3e8839f02ee1d84218843508ca120c172888f0eda1e7c10c89c90ede1c04285850d076e0a0c13786c7020e0e74090876b080e23c4442852705de00ac14788e3095209441278063087e03540ed881a8177040c27380750d1a134c26884d501761bbc04989610b7e171c2ab85cb0c02175c327839f0f461ba449a839d0de6101c478802b0606106c21083b7023e0dd417281d509fe1bda0eac935080e198c37386eb09a213544428527051e0ad415d88e3020e12fc03183e7049e094423686bd0592075406680d5103502ee292810309ce02ec228820b0ffa040c273846b05f6082c22880750d1a030426a801f005a00c401784c7012625842ab85d7073a0e4c06282c9051e0be43d988850f6d0be62ab85d704160b2414785c50fa215642e3855b09aa14ac17c888506121ed43cb83b700ee2ba4546848309221c3c0f0850d0506159c36a42f98af20e3c0bb8435082e0b8417c43098aae175c2e2860304160c222bcc1770862120c2858904898f00bc018801f09aa1eac3c787a902ee01dc11284830926171c2e2850b0a1a1c2c2ad85590fa20edc141826f151a2ac436881070312178c04681210a990c262858483127102ee22880750206134426a843908ca28b405d8309098e15ac2bc44c78416131c01a87fd82ee1a02263c4d50f061e2c049896102ee171c2e286810ab61f44018802f086a10c410c82e509061c14021850b0a1a0edc14186cb018a03ca184c39907261e0a03ac30900ea0c244d7810309ce114426a84c702ee123c3eb479f89aa1db42478076898f040c27384510d1a030411184d5098e092c0bb82250b8a1f4410c843109061d463a287fd0df9131e08184e70ea211ac17d830908a20db426a82370f3e1d8c3af876f00ee05dc2638483092212142498aaf0e4614342e385c50e02271c1db83ed04de156c3e886c7020e10d4046812b01e603bc00b80d511fe2ac2499c3e9136d223e44782370bcf179c3a1488f8ed213843b647fd84f2223a3a8c10309ce119422883090182134426a8751135e00d45168177074226bc11184d5044a1a042e282030fa224cc12587450dfa10c413c87fc926708dc4e389330edd271e3b589c5846e1d024d7c6e5109708dc370464389a2190a184c10309ce114418484d5091e2c3c32985c9044e020c425467d8cfa1ba24c4c78907321ec24b2c5c50aae180c2eb84cd138a0b2a49ac6f509c21bc2263c10309aa131a499c9330f91241649a87b2898f089c112808d12090c26081868d098e0c2411d84e708ce11a44a1c2f70e821d0c47885e789c21cfa184c4c7020613542f38227044a023448287b70db20f84184493589c21eea482c59d0bbe197a2f3c4c706da040c34685c50aae15643e886030bae139c22889050d261e7437b85e70416284c4af817714122a340928a51156207844ff4905920a04a449a84831272082c10386dd0bbe1af249cc2cb09920a3c52e49358a161f241f6899a920b0b4c1668b210416081c14787c90dba247425084a313b9131e099810309aa131c1138225011a241411d87450d86177c0be86fc920b197c2ce85df0bce1bda2efc283102516760be81770db9131e099836d02061a342df85c70b8a155c3ef860f0fa2180c2eb82d3059a082c0fe828f09ce131c11d846915f5131e22886f714b614ac25483f7120a131c2178431069e0d4c00d816d0f460ba437a85e109c2177c2ce82f3031610fa482c483098a142c477c3b7082918be27381038c5e08ec34685370e6618bc11d868d0a6a1d04477862f047613544828557044a089c043808d0122134439c87350cda1b0c24787f302da173c58786fd0a8e083c0fe86490ca615bc2e585dd0206247e0838917813a18d2482c4d10c9e161a477c62f04761a3429787448c5f1a3429b852f09a2135431786e5145a1dba317c68d0a6a14bc26884d50c5e1bac37386630de61bdc24785cf161e083c10381fd0c92194c36e85cb0bba172411382250122023432f816d1522040c0838625813a1892317c68d0a6a14bc31785250f6d1a3605d88b909aa02ec34687150df217462e887f48d1b02ec34688b984761d1a44cc28307da144c1bc84a305d91a3605d86f90d1a23bc45c8279113123be05d86f909a2135429d8a2d0f7d17d626885f48f870e843c6400d801a1f0a04ec00d0139012600680489003003440040f7801a03da468c00d11a10c7e006831e91c700344774889801a2222156c00d055907ae00681ea8563003415842a5801a0a92030c00d00c12316006809d00111a3605d868d0df222e605d85250f7d1a3605d87710df222e444c82830db602ec34686f8917302ec29c862f0f71226626a850d090605dc22f87d690ff003404e88288c7b003404e863c90e3119c273486389422bba429c7bd084e18a23c8c48f08611cee3d6839f0f191bb600686db013a18a2159c8c506f102ee15984dd09aa02ec37687430dc21cf4233873b10aa1d144b085570c9e218239dc0bb0dda263439e45c1840e17044b046ed8566137443184df05661e4420e80bb047626bc37746e38e8619ce21386348177134426a80bb076e1b8c37683df07c21d1433986c28ddb1b8c15984dd09be1e443a180c10e75) (q (ReplayFast.packedGroup 6 0x60c0e7413587b224d207bc0f70c6901fe2ee85c9139a0894115813500fd2b5648b86fc8b9b0a5439840198456089421a8431043a087c00c85cc8137087410f809a95a31f9c3ae809d05861c520e8c4af03a12b161e68a670ca624024fac21b13e9169626b87d6888316942204ac38ede28cc3804abb820e2ad60bb8810956309bc37d4aaf859a174c2ea88070f8a228c1124aab84162c8a553c20b130d29f6147894892670f644994a79957e194c533c5dd0b9225e2009c16f03fe273409a856f0b62004c32988508027000c2e485bd002608aa52ec16f10b22522163c295058d28d613387128d230124348449986da109424c837c8a47148c1c44979841225e410f8aaa841307e44d582cd04120b4a515c4571455251e0bb822a90e70fb44a34013802621ca2e6c3251479126624c86d0858f086c2ee85c90b9a0b1c1664a2d8fde07da30fc4af0c3d27e62a3859f031527d62c587ce93db2c844c346558caa07da4f4c969020d1e7e0ff879e8563018c15841e989ea086c26d419180d604da0afc1910466057c12b41918466095c0f48190939b07fc1694209841226a24d5c123025a15324bcc59b03e925de3878965813a18fa0fac1f5044918b604e862c858f1f3c3f382cb02ea0b1a44fc17712ed204650087ef905a1f3a3cfc2cb0ba6175440387c511461fd2391c16f03fe07e416582d3053204d42a688c915fe089203fc07f043a02644f6468183fe26aa2a2c16f0a89179e27483c309fe194c2e48649100e0894115807f043a02642a3854b0ade26a41ff88e4858f022c16345458f9e20b44f444df8f5a137c3d244e18f1a137c3c244d580ea27343974047808e0402216c8db09f90fd6205852c82a3108418182f680eb054403a8309848e095611b86a282a3138403a815104921a8a0a8c4e102a2095418486e1085a11ac43443098e46054427082550bce135418486f70dd2117424783190ca6193c2e48619044e10bc04182e105c60dfc377430982a2138412a85e7087205dc12a84e1145a117c105815107ea0e0c28a84d5044a1a042e2801f006615640cc84d5044a155c2eb85c50c0615144f382cb020a078418445f5825e20442fa45e78bce1b82321c26f0a19179e1fa886908a214bc26a85e702ee08942e287d10862120c2858741080e24e41ea83e30f3d179e29784d50e6e25943f7452589ca1c3a12ac4e10dc210b427086e102a21ccc0bb84d5044a171430182fb10d2114444f85250416008c3408011041605dc4f382548a4b13540bb820b08be2bda1fac6e10bce149439b8425085a118c26a852f02ee227c11282e30b8a1cf43e884310906142c1fa89348a4b179c2328869085b14943a241ab89a21354128824f01a20354066854b0355095622f820b0d02227c26a82250aae175c2e286030ab201d42a2895f00d6041421682548a2f01ac0ce44e184761382272c4a1063d13860a8864309c208f42728517080e14d403a84d510aa08f4442869d0d4e23c414782f706061084105890f023e0894474c82d0591145e28b840710aa24e422388f089c301d427081510c8608f4272823d00ea1a74487853500ea135411285c50fa223a4355846112f210c455a86b091d3119454e464382a201d451a8a5d13ea08f403a84d109aa1a7435a86b70d72243c22b82250c86155c47486b093eb01d426a852f047a1a7435a86b7121e01dc241850d00ea082c24989f513f21a7a474c3c311d1138611e86b309c21ada51ac075146a297611e86a692cb082c1a9846312c928d628b8a3508ca11440a8852f047a297244fc4d5113d297603a84d50d3a1ad448786ab044a082c1a98964858f049c1634a3582a221a428b4a2d8dd214943c54a21946a13f2339c20b14f905460a8867313ff1d1c26e874293eb04bc2a249af8e8e137c39f41518476054249dc46708d20bda3fec12f12d11c8e213882889cb01d4272415182a2145e03a823d09cb1a7429286b888ab17744af415182a201d426a823d0d76115426f86b3083a21543558451121e1ff411286b10b8a0b8c49d4151847a01d422a81510d76233435586a70d6a1a7426a820b121e08942e285570c06175c53e851712bd115635d84dd0d6d054603a823d0d761ad427286b908aa1ac41e1890f02a1115603a823d0d76137c35984dd0d6e1a7420e84550d55139603a823d0d76137c35984dd0d6e1a9c35a865d0d521ab434e84e504161c8c35889af0ab21f44487845f11c210d401682e105c62b5435549af89aa17642e2895f0676089c11289a90116166a391c075047a1a7410586bb09be1acc26e86b70d6a10743558463121e1c8c2a283ed15c5200640086369287128c1f78512927314c4293493587d20c7a482c425160d23fe071831e91870ad4119488f85d60c7a3fec3df0e451e7e25b831e8427298c109475181ee002207cc531080e0f7c404850f083e03e4052468d95ce041a317c4270b2f2bb4004405380a601822bcc78d08d21be2271c7a707ce1b42263c7b907ce1b6a20bc50f09420f6c4fe438f89422772081c53f0a6e1ee205dc0bb11861efa05dc52f0a6a1eda03ac0bb0476040c346807514fe18bc233894280eb0e7403a430989c6153203ac0bb047601d439e42f987b60c7a10cc59700ed07561038a1c817702ec37080c1044602ec125810309ce114403a868d09aa1cf44b081770b8a) (ReplayFast.packedGroup 6 0x103e14b829909d21e3c3ba8683081e083c4d48a930aae193c24d440f943a173c2ea84870f8a1f84549875a832f2a543f6415d89d216fc2ab88070bae193c28e82cd03f2284c4538901024a15bc194846f077e17ba01ec003007a0a6414b819702ba1edc3a0823b0d161de43cb86f316420fe61e1816702ea0fbc45386530bba17245098a9087df024c24a8487078a17545098a911036155c1df864f12010f163e28b09044e0efc4f943c389d2024c2be880f0aae04c43278901141e298c54d4197800600f414c8297073a057600286ad0d52197435a86b90d460f0c48086530bba08ec34e833b0bce05d40ae403d8006001401e839d000a00f43db83c50d161de43cb8a18807b1ad435c83c31202194c2ee895f1001000e00187a7000a1ac401e83ef020e065c30986d0832f0a0c0cb870a87df09bc138870b15b205ec368403d80061e9c002803d0da20fbc309810687df1b443d386b107de0a3c32b870b15b205ea1f7c6d1011a27ac2ea87c5045605dc189403d80060014358803d020e26f4189c6ef053708ec39e403d807a000c31641c389e610d42188491126106ee2f182e8807b000c00286b10e162b6401e828f052a0a6414b873d020e225c12c825701c6011c0d187a703aa17542db80e902661e3c341816f0d02079c20781c30122120c2bd851300c60fbc41581bb13f900f6001870b007a041c0cbc73d04761514377403d80061cf4126800500061ac401e804784761bba01ec70b0f4e07542ea87c50b6e2b643c787750d0605bc18984ad0966259c3cf8a93043a0fe42d94003800a011c00186b5007a09bc1418757052a154201ec70f040e00f408382710daa05ee0be8b14807b274414a85570bae1f02001c005008e1ad414d828f052a1d040838003037a1b5411d86f3164205dc58a4003851e0a54083825901960a5c14c80930e1e081c00186d513362c542e082d302d605ec10f85d5124e164c01e80ea80071c3c103828f0e820a54083825703460a5c049868b0ef21e5c074823b0de605bc340822b026203142e289a90bfa15642d0800302e2065c22d818c8537001402386b50d161e5c2a884890eae27440f884f5043616fc09881250b96201c128829b0a3e0eac2a9860b12a515464cd82cd0e8217543e2857d047605dc3794489812625dc52e83c58de60ee611d8740808f0e7402341bd9286027447e886701c61822023c0050aa21a8c14a8107008e09bc138869f0d362b0409786810ea1011e3518295020e0a3c32e86a90d5a0964065804711f606f434d8ac1025e0f1407785950b26155c2ea89790ea106f64a188fe808f0a54083828f04b2032c34f80470d362b0409783c501de164c2ea88b2808f1a7c3518295020e1d44351828f04b2038c44b80e90196095c0d1865d0d521ab411183b9013202a431b8681000e06f40dc811f001a0c7c0238060877305bc10385fd0676174c2ea83b90b6e1f140e2840f044a12244f945fd82de081c14b8299135223243fa85c50b76070c207857a8aa300142a885fd0d49184e56087fc8bfb17f4427890e8bfb20444004551800a197435486ad0c261a6c560812f078a27ac2e985d5100e164c3e285fd01e608ac113801509ae136410e821f114614741ba855107f212b419383108c27001430980050d3e1c8c35285451001213e11d86a28e47001434f87230d362b0452e88018ea21a8a391c24d0d3e13e4400816f0e461a72400c7c10baa1f142e988070cba1aa4356822511461a8c1fc89350ea308ec34e4723807218da325c59b11920892309c4f9100114862478504800b08f400287468247048c0fa4455841e07d62b7854d155a07d21a0c76704e20a0c0838ad9130d045e22e849306a624da07bc3430682148207ac4af01e900161248005013708f43a04005847a1ccc11e86e1000a004e11e891e800b045c11e80050cda1cd439c874514f21b0a002c117000a08f404d829505320a5c2e6874509d203dc37e80130baa1f8442740138e721cd433686fd00261c8a04dc09b000a027c08b823d0e8a1cfc274887d0c96196204dc005013e03a408b836d047a03041be8aed076e115414a8299052e17343a284e909fe194c2ee85c90ea21ce439a866d0dfa2af43fa8013013608aa22ac005013e0df408b823d076e1d1448084550ca5045e11e81170dc1039e12b80e704b90a9e19884a6822f090c11e8717047a001415386c3025e05dc08b87430416203c041890506f9045e0bb845710be2b945834005800a01fe11e8732800b08f4370807f047a1cf430983f907fe001448f40e7822e039a002c3c50e6a19b4097809712d2082c53d880f05a6087410f81750baa00142c9858d01be03ba309c23d0c26247a4d6c20b095e26b41684613878a1ce439a866d025e025c53386130cb61054105835714f6203c10e821f13de228a05bc0b7070d20be14082830df50b1e37d809d105d01fe11e873d0d860b1c11e807e82bb13a41e184ff0ca617740fc85c90a9a05742f3407f84861c5c1fc807f15761ce439a866d049a2b5449ac20b129229744b383130baa026410e88c9096612b42db85b38b6617c40d8840e858f08f4163491f84861c5a163c2430e2e0b1c03fc5cd15aa117c0bb87390e6a19b403f84930c3a24fa0e5c45f09262ba40e542c78e721cd4336879f058e247c37e42c789ea147c163865a839f))) (q (ReplayFast.packedGroup 6 0x19b439a817705c600cc408861d020e10dc4ae84830c861bf2187c45f0a72197435486ad0d56243c4088107061e1874533829f0d350c3e171843712ba120c321869e8067082c2ee85ad14ce0d2401988e080df01bc48f86a282cf1bec0b38642853f0f9c43c41ad8df6190c13781678946128428783d5133d04de1cc872680930e44359400180021bdc09b81670092022a036c125141501260b3813700021bdc3a2879d0efa1a4c0bb845f05320a5c1478093041615f4024806d0b7e171430e89a90ade15644848a0909e60d8c518419d931e29420b3c001149504de000806b8d72017611e874480931774024400180d600040ae86df00ba1bac373866309d2123c45386490ca6201c2ee85c90a3a0b344b0857d09660494098821d01b705fc548405d85320a5c24788a70ca617742e489610afa087410f817f068a2362000c4e904160174000408b92be17543e281770af90006000808a816b0b6c21740ab917e2942000c06b000210e404cc48f041613a427e86530bba0b4c509864f0c3216b414b845f02d203140ce802311cd01ae274806b0dd6082c02ec45f00b901ae16e806b0117082c550406b80d6197411e866c80d701ac35182430e2e123c0bb816708be0dcc47a406b85320a5c10580010aa21044037823d0d522b1404583cb092a28e409b806b11bd022e11e845f0d5210e40d68099011602ac1df80b50f8a1f84531864b0be102ae2a8841101562b1414c8295041613a427f86490ca61f842ee85ad016a224c16983630a3201ac2ba8a070a92036a0d6c6a909d210e40d683bf016a1f143fe8175045502d62a8841101560a5c10585d50b4e02d444982d3095a01ac2f78a07160506b627f86530b92243c115416788be228205ac5d50b4e145c16940ab958a13a41a485d50fc213fc53183bf14e501be11a8025847a1a82000c0010dee1a4c3be879d0f761d1411a823d0e5a1ae4257820b004a0b2c4118974804b024c257845b04160a3c14b829900da26a403785c50c061324266832309e20092037c29f12c101b60988a130062175c2c185a90156031a012c5510822082c22d84af01260a5c14c802502ce05d403789a8804b08ac3e2806c8003154420884e9004a198c37386eb0dea12bc0ae86df05ba024c000897b0cb619642ee85c90fc22c2416582cd13a2283c1df81fd024a06b2000c4e9052e0a64000820f1352154c30580b5124a229c32488070726100c4e541ad924a083c2b785b1040e28ec2f786490ca611d42e481ad043a258205ac093077e0c5c48a400185320a5c04984af09d2000418783cb092a2c2428083930cb20d4424489ca80030a6414b83c301260f1409882d30baa175c3f087fd1612160c5318001001e0efc2a78393016a031a1e2c299052e0f0c25784e91352154c2fd831714e6121c5318a370ca21164301835909950c5e04983bf09fe194c32785c90bfe258444a801b11910b7634e82b1847a1b820aec2350dc101be2cd88c915220d942c540498b92284c4b089f10af9009627480490cae08f4012868f0f361dec39586b7012601bc0ae87fb12be15f425685d502ea1f8450783c480df082c14b829907f100960248657047a082c4c38025020d01b62d3863112e2067c26680310c2d0096274820b08b60174012806c80bb278440589e6804b082c22d84af146e1254274879f05320a5c01285510822017416e87511506189c2ee839f1426185a012c025003e008c220819c80bb13a43cf8299052e082c22d84af146e0fbc105845b095e28dc274879f052e0a643f1805d00de1254243866b062e17543f084ff077e0ac45394317895e116c1058a3709d21e7c14b8299092a121c2a88411142629cc2a983170bf613341cf835880df082c37d87030cce1c1c1f7406d8416116c2578a37092a121c274879f0d42197435486ad112617542ec87e10c0613fc26683bf14e617c4037806d10fa2032024c243046a1d0c274845b095e1a8c02e87d50dfa1b0c5538107009218d232bc7430416116c257866d0e721cd438b87fb146e0a5c14c83ef0e7219b439a8ac50d8612bc22d820b09d21544351813f1126174c2ea85d9100e1f8430189cb0cae13fa449c20b146e12542438ac50aa21044169834900de01ac26686390c620c5c2d685f1033e21f60ba859b01161ff2167c6df0dea12bc37b84e90dd61b9c33185151632123c5948a37114e05fc0b6820f03fa192432988070b920b3c4bd47fd8fc2298c1e247f588b6184a3f1c4e90faa082c36086610d9a1b243fd8a37052e0a641f7c3c302ea059c1f747d58ffe18ee3f1863a8693082c0fc895f05a60a6409b418b8692062a1b9c7d506e608aa3cfc20b13091d5e1038a768ea30b7421d42f385e610ea391c3bf09fd195e26683f7076e27ea316c4af08a62b82309c17309260142304c893038917f622b893e833705cc2458169033607140d8801f1435179e1358a348b8304c42b745518a2a0b141b680030aa216ce24d87288aa31454162836d000600142a8839d058a1454002897c8af70a5446281068aa30e7435045458346071224dc2350e811226491840288df1bf448b86c2881f002c2bd4197894626da01ec8790d8d000e00280030ed625ac3534003807a000c00286b10f4e1eac0cb873d09d21e3c3ba8683081e011c1058175143a173c2ea84870f8a1f843ad8a8f0b35) (q (ReplayFast.packedGroup 6 0x2d62ba816502da05fc05a454980a22be42d585750a9217fa305c16d02fe04a404682cd0baa1f143f08227114e298c4a8821f0c8d02d614b829909d201d4247845d114e1924329864f100e172430c89e1016a0d54548823b0cc50d561078355134917fe11d86f082cb123c22e81648b831b7446286bc8b57132c19c45a18252023442c82cc86f70f8442f433980a203041bd83390e5a08d408d895b05ed0dee19c878b14da0142176c2ed06f5165e0ff880c8b1f02742cb43498a82139a19cc34906721b842c5c2410e2d160e39383970e5115d611d86e88a3304a435e4349867208ec4ec43398692014418983390a3213a455587408a33073438b8a970d850ce619c8519046a18bc395455187421ca228cc051073214622a4c39900a1146611a8726839b123c0e687fe89bf137c3c383970f09137e1d083990f5d0c4e26f807500021eac265831289e70e843d344df81321346392838f846a1cf20e5c5150132137a044c29711cd0146044824909a6022427984ad09a2014411e81cb0dc10e0629c8a890702215c1c787c88a030f7c28041cb82ee0b1403a8515000a2044083845f04161ce439a866d0e861d1429c83df10f6233428786c30e6e09bc53386fd0c3a18e417e81ca80a3134c1628089095a134411e80750a2a001437081d102ee082c40880510e8a1bf408384830a72190a268c4d30112146411e84d08a33132c25644f3811213cc03a80010a2f08f439e44cb82ee132a279c4d309e30264392408989a60222192c855012b24ec08d408990021a8427886b912aa064c48785170d6a01d400086b10d5a1aa432e86b708ae13cc1f6869b14ce18743138639134e10d4192812f041612bc566880f0ce6061c0448095147913ce22b8075000213cc35845178a72139c228807500021ac41ef84f28a03233415941cb839616ac4bc44f38326243c42f44f18d42064c48784ca89cb117c0b984930fca2522269c24312f9134612486e085fb124c0b985d50bae176441d85a90c0610cc0cf82fd099d132e274848f09fa1256327861912dd0c66194858e8133026403a800081330c6424a894f0632000426e8099099612520d6c5390359132e1cf8a2710a912ae09487ff141a0b4a244c48102c610aa18cc235092a263411a84950132145400089ff10aa11944cc40ab82e602aa163c11f1251063e08a818f108a08ca04cc00100ea12ac38b8489000212ac03a872d04160264083829506310266255800100ea1254268872d0faa1b0404c80c9058d0266000849500ea12ac390872d09ba0262255c2350956130e12086e0895708d40008745041612ac2e68319859617543f083188957000411a8745092a13443ea845f146611ba24ac495000201d425584ad847a1c5a255c243092b0004351807512fd122611d86de890f09c413786be88eb0d8423a447b84061fd2201c01f080511d626984aa88b328743a9405188a60142220c07513e9103e26e861e8807019420741bd84e206f2199c2831285073e13381ce85db0ccc17643ef84d62ac210ac49104290f1610f822685a304c410782d08647192432988070bba147426182ca8193081c0644191803e0642053c4af15c2082c053415387261cfa019c6b7119a1aaa000c03302a6154400083230a7229fc39b4153873e054a1dfc29f0da50d461cf86a0865b11e42154323847600020b3c24904821a82019c033000205640a980010476059a0c5c1250b81059e24784e9114e1924329864f100e17742e4861913c2059c28e82cb059a12cc261820f024a02d438b857d02fe05b43368a9082cf0a5c14c87170cda1cd42be896102fe05b44648a9100da0cb20a9c001025b092442741238bba172416582cd041e07f409140a788a612bc24784e9114e186c3168a2f0c92083c0fe833d0fbe201c4c0851d0046054c0c540338482000601985510002029c09686df02ce155c2eb80c10a7213e41b68055020e276c4e1811f077e1af202ac29f00aa082635e86dd0b3a081c58a41678a7227442be810700aa1672096c03302b9029e01982dc80ab09bc32183230942143c1ea89dc8067015455d8551000201540968539006623342a88539053e088c10580a7165e2c5436b40a78aa214e414f80a7041605dc4418b150906190c35f40a784161fd202ac0010aa200cc09680c105f60db402a81070aa214e446682fb07f208d4553874280ab14e414f83510a1e143453283d5078a059c1e180e7014e0152096c0010aa214e401988cd05f604b40838ab5020e14e446682fb08060fe2096cb190a720a7c1f78209025a1afc36b86430416120c441412d82ee025c11585570bae171430187d10ab2082c470880f13ce07e400f812d1356158c0bc8036841307fc10486130dad08260b78097045617142ab85590fa2180c2eb81cb83fe05bc0cc802313ce07e410485a10395100e55382430d6d0fe6553806e87df14e414f83510a1e143453283d509ca0f0a1e2c1c10787129c23d80e686a309ac1378b250df6117c309806f944e139a019c06f0aa200041a8803302ee15f42ab85d70a72082c5008b15020e0a7c36543bf87ce06121b9caa70dad0d4603783498e3e0d1611a873686470f8c2518510862f128c4cb430f851e173456f82570a1e143453283b108f6265a037c39f00671544000806f061e08f439b830f08be14e411e84110e72) (ReplayFast.packedGroup 6 0x6b4388405584de09c402a81598b3a082c58a848703a21b5a085c0b5019214e4466819b00ea000402882c50f520d040e886d10e160c641378106819303240ac84448193111411d8051033601d411182c5054e032408382870b9a042c4f281c105960b440fe830d0b6a19b4026430d843613a403a848f0b0e192419185cb100e0c343eb40c980ea0a9c22a80c909310a9e27489e1054e196224cc6fd04da1b0c2d087350cda182a22ac7390cda1cd40df81650d8609b437e4445816a01440cd82fb051a1e743be86930dee05dc22f820b10222c5408386d904da1c4c249864112be284c0fc82990ade154c2fd83250c3a18e421b84cf06421162192c1770b9216b455c822502e208742a3428d80a201d411182c509d20a340838287052a086c0e084cb0dd6198c247810b0b0e279416582d10c920c8c0fe856f0b96201c3eb85b1061b229428e816d14090a3626586eb0cc61b9c0df86bd04da1b740b280c8837f13a42c386530b921774094859705a62a2c14c8454833702d40cd8539119a0a3439584af08a606fc05a82fb00a21b7c1fc810704de09c41f786c10eae255c255428d851a02d40cd8539119a0f7c120823504d609fc08385cd05161c4437a8a6909c90a2e5538a0d130d066e146828b01131cb40df84e90b0e193c30c86530b5a16f42ee848f0cd21c8433580510dbe2c943ff845f142607e431682cb0d8205a414a82990af602240cd86fa85170a2c186810714920904192433189ea0b1a192c4f5052a0c9419883ab84160d1616382ca86631af413e86dc864b13d402882c713850a2e18682c503822a5c145430d84d20c3411a86c2861b099c0288129061a179c0e686dd04761bf2186c241016a081c16985d90c0617543f0883b10a21bdc249845f02e615442678757086600b41a684af05c20c343dd428d816a0a3408384f1064a09fc29c80990e16233410389870f510c96278828d020e0a54028832501321eac368827d01921c2a192c4f50132270c3d582c78baa0a9e3f08586851b0a3413584f0851b0a34278826701321c2a14bc2970d8209b437d429784d2099c35f428d83820a34278826901321b42146c051058a03a4146824101321eac0e686ee840b0a542bf41cb82fa2aba0d6c29502fa1fbc3e040b580a2030405a82970395068611d8324816b068402880b50cfa14e40ae86df00ea000440186ee80071c9403a8002834301440e581ad016a06841028107054e0b1c38f878702ee1382163c20b006a0e842918728854f0d141d0849a840b081416382a709320e841d58728840b0304576823504090b1e2d5809909e506860e580b500a214e40d081070662200c20882c7073e16aa198c539046a0f0c4048a4107be0de411683310a210f0e04c873c834314e40608515058a0f0c22281a08b5702643c143c38a720a7c1358a570a1e2994286809907aa27f425083c2839702d40e580508aff2a7c4d040038a2a000c392452382ee11844da87f0858f13e40608725063205dc27182c7145913860998a2c89bf25a451680830702167219ccab50e4d072e26f88390396145427080010f05072e0e5833889331c7c36581770b4111362508134835b02d40288295035a041a187c2f7023506f60468680835b03040d681bd052f08ec08d860705ed05ee103817a837b06b40de823b0e6d06f60d681bd1072137a0dfc23b0e2d06f628a82410c2506b606081bd037e06b4374871f00ea05dc0008783054e185a0d6c0c1037a06fc14b828f0342145415381ad061e1132153caed07da2264153444d90720eac22644459072139c12588b5088a0bda226c8390dc21b7445a826f11360bdc22688ed04650eae22e820b006a266c0bb880c861f2bb40e0830f07da0a9e13880090a260de421482a6861f05f422e8207162a1af433086c90d9a00d423d8a510aa21b5c2d3849900da1f140418a4e835b15fc0d683aa8343145416284f100ea000c0008539053e1bbc3688177034106fe1478515046a2b7c0df88050a72148a0dfc23504d60c3a0dec28f018214542d584d5000217fc0df86e90e3e1e0c39b8177037a185e365820b162906fe30b83a10732187a0dec1bd037d187e38687af04de295a30bc5150c27135419cc001067117fe57c81c10a2a16ac26a8001051e03042ff86e90e3e1e0c0ff8177037e2c54365457f8c2604cc2bf45ff8b56145426a8001073217fa2bfc6df08c200d42a841bf87da09c4433851304ae04542bf81bf0465184e36f872908c200d429c8551053e04a436045ff83821e943788727132a118401a81ff162a1544369813310f614e43d745ab846a2be21c6c38d100a0ed22cbc60b0b41059614b829910a205f432981650bba17241698a9300d915460b985968757154438f410b8632086c03a84e90ba6277c0854319825202344b4410b84360a5403a84e90ba617542e588070f8a1f8412888e50fce229c426810b0756021c18c459b8af61bf22bac07500051526549859b010e293a19cc3990f490c4e04c86ee8343026410587ff0f061f744b840b5816a06840ac86f6855f00e400441a1867202d43c5805106260684230817700a2082c5288b150b4e1b6441d83e1130502d62a48aed00a2030405a82059296046a05ac3390a9202d42748075055e147c1fb83850c5e0bda05ac4cb016a01420b2c851040a194c2a685c91525))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca092c45f02e60662064c6d907ca1eda053c7b3016a1eda02fc40b00bd0266000815f01921a5c3d0872f0efe029c14882930131029e064800102be1cbc3ae80930efe1e8434b816b04761be409280a70e2a04a4376416b8192054e0008746814f082c169880f0baa05d43f080a70ff90326064816b073a054c098c68b0ef21e5c11d8a190de5049624b809300021a040cd8125026207720cdc16f03ce20cc2be416b82be253c064c39308220a3c00080c9016a054c11d86f10f261a1c50c816a831f2c242ea4099813227420c5c64f147505ae0af828f02d5054e4c6828f016a054a04cc5570bae193c04c416b816a268a04cc09914c6029c40d8a3b1421057e0af8165800204520afc235051e263405a823502a5056612c852b029b0ecc410412387321842064c77901921dfa08ac2350e8d03de387870d1622221206dc45f0f2103263bb80b58a6a2212053c3cb11a50266276872280db10a418f40558a9623240b5822480a31cac17a872680070294544400180a202d406080030002090411d80990342046c17782f50e2e13e457680550e7219b439a87430e8204cc0e8898b0dfa189c2ee81f7020e1fdc09182af0d850006000809900aa295c03680a6813301b43a28003048201b438b848f114e194c2e485dd0e6a19b439c8051037e1b0c04c82cd05960b4409281fd01b6153204cc7350cda1ce4337805102ca166a044c1350a1d000628a800100db08ec001c0030dc2014404480b50192000c060811b05ea1d041778b19029a082c53885d3081e1d0a001c003019202d4036808900aa014420e81150de61bd40998235016a0144060809901ee041c32a8992822b014404480b500da032400180550182026411a815901ee041c27a820b14e2174c2ea88070f8a1fc446540f795da03dc1f683eb0a26002423c809d094d03de07b842b02c6029454480e681ef0c7424080e681330a3c14a8099020d032602880c9011206f2064c15f019203dc04486f30de2062c1fe805102661b7c33286e70cc61bac0e581150b81062e0288205020d045604681230c46196c45140f781ee01441cb845f01ee01b4001815f00a2082c53885d5107604cc0648727022a05dc1f6898281ef03dc04486ae82bf014407b80c1051e0a540838055031e096208ac7270da605dc046880e81ef0224036800300a2032402a811501ee1bcc37886f5153e22aa07bcb1906da056405a82fb00a2082c53885d30baa175c2ec8807107616a4301839701ee1ddc3d8872712f605dc50489bf038505660288b210f6a1ca40e8888302ee1c3c2418811162a041c36a83ed0695045602880c1051e0a540838259022a057a064c2350192066c02840c980a2022406486af000601b44468051046a02244cd8741029a1cfc3a183fd1359053602a828f0b9a026624482568007022416283c3046a0264001408980da015402884110a72295c18983c3046a0264278817704162c54271850e80db01b4044407b81820292036c0b500da1074028807b0299032606486f280db01b4044c6f700f61cb410586930efa1e7405a82fb00a205dc22f8811162a041c36c863d0e26124c3208a1303f20b2c1698299031615b419285f70c3a18e422c84330642133a036c4e900a2145403d84d50112132c37586630dce1bc424788a7037e192432986bd100e17742e4815911ca147416682d1080212cc03680db952605b406d41598cca1b9c33186eb00a205942bd86dc829b022426582ce814f06f4028407b846a1b843a2820b00f61734550407b80a2073422f848f10c211bc3278173158d00064d780010e79015605a805101820b1402a807b014e11a411d824109ce0264284800306fa020c3a081330e2e27a413880a4814f02d403d80a7029a06b40288159020e0a5427a87ed0ba6175440387c513a6082403a851f07ee0e1417a87f10de9082620e872a82b3014405a826f04e2107458c828702b20822143c3ef0e5607544ab84af0ead06b60d6814d816a029c03d8051018214541358107052a13d40a682350fda174c403811b05ea27fc28e84af0e850536162805500a2030403d8281029a09ac08380b509f21bcc14384e70a1208b41be8928850f11944f687b4814f015402880a7037b066c3a040df81be03aa053c23b00f6015402880a7050e160c0d680c900a204cc0de8107137207da143c07b00aa014413581070e82081439f40a780f6014411a81ad014e0a1c3788205020e09bc1388208850f014414381bd826609bc138839703790a1e083820506710566137827102b106f638681bd0da5029e11a80a7035b01ec02a80510de61ca40bb8b2110222c5408382710da9066e1cb873e82172afc046891281930e5c37840a78e4e0e5c028407b816a01ec234851500aa0b141a4407b8a2a01541628541016a0144466807b051a1bdc3dd820b02ee11ec5538b150e26041c13686d880f7145402a82c50a8202d402888cd05f601ec08380a7019208d413e874505160cc43da8ad7143903261fc86de814f0a541628289133608d416683310e8901ee58c8515014e03a413482970e5a1b7c592817300f5029e58c80c9046a14544ff8745014e1d0a064cb190e521cb4592872b0d8217d40534055816a032429c8a7f021602d40648539119a01440cd8055020e06b414182870a32137a143c20b02ee2c541b941ad8516) (ReplayFast.packedGroup 6 0x8942e285570fa2175c57481d50dea1404379416182c2031411d86dc82c303140b086f70dd61b9c33182350dbe16740c780550de5063e11a86df00561bbc29a84e708a20dea0b0c23b0189015624b820703aa173c2ea84d709da1f143f0822701220152062c02b018a14bc0c7870b02c21b720c7c02b018a14bc07f873d0dc21c5c43d810702fa1f3c2e287d115d221c43a1416187da29fc15940ff90da0fb412086ee818b031426180ff0e2d015624684fd0a0a135c1e3805481ff1d1437e849d03aa081c2ea85cf0f8a135c3f940558be2089c0438054818b00ac16280c1018a03fc3a2802b0482047c28a873d161a1bf43a0871707c2139c24b8207084611441a688d502fa1692062c02b058a030406280ff8dde2a6437940c58a2a090458686fd0e2e081c27382d308ce17541d18742811705fc554407181fe01c407d406f88fa149a02fc44308d5014e2058388805700ac000805f00de1cbc029808b0df1014e11d805280df08d4029c15300570e74062802b00de023c094805f0e52014c3798b2102c1014e11d8052818b08d4029c98d005714d41cf8393153a00ac4668785080e2aca015c39300de023c094805f00a608d411d81bf00a608d411d8a9d08a201bc094805f11e2101c177802b018a0dc44438939056a238c254810700c607c433487210e3a1cac59286df0592174c2ea85cb0fbe20ec21d843f042a05e40c381aa818b14d42038a9d0726014c0d088f10606106c1db823500de023c094805f039a02660c782cc80a72a741c9839f058a03040e1824b0e7e0314037812907262a7439f805f06da0dc40298098838711a449d88f2837f1c9c3788947041623a20d0c2f711e22532062c535080e23c4273888712720bdc0f9899d06061434210826b03a1029e03088e3097614a204cc10709de18ec166406f813214bc0538945014e06fc037809900be054408389d10aae175c3f680c50e1e0a0c199850d0a1e0f6c29240c580be27442ab85d70fda17142ac817d040e0b2406284e7047611440cf86f282a309c4098c2b50341029e0df806f0132070c05383e307aa1b3c098806f0132017c4438407056a24e411d86c5096e1af44e881510416155c08f8a58814f088c16280c10a1e142c0e586d3014e0a1425184a10d9e0e44202891d0d9624e415d88cd097d029e15a80a6839723c44438407145200ac47180790835070e0df809911020a7c141810703860e4c03789d10aae175c2e2855900be0b1456e82c9018a2a7411d84510de216740cf41c387ce23c44438a290056072a0dfc06f01321b0c0e181bf1591070e11182c5018222041f3829f0506142c0b58483038625842e287d1035a0e4c386878503db05f445d41bf858a088c1c181be8387221c2038573022624e40f982be82d7086c398406f813214bc0b5806f129d02ae205838c80df05ac360809903862204417820700be0b2c440882f0baa20ec11d86df0156057c03741c382d619ac16280c10386268a0b5c16b128a0264297828110da143453283db03bb11e418f41d182260afa0b5c099046a14c443786c282630e4c3694099813204c44ac872d0126017c3a2823b0dee082c1cf8393153a1e2c3d9846502a2047c0b0c8e9128d04c604c816b02c2253c1ce813082c305ac04c8535039a058446681d10baa1f144e88107056a02d44d941d18a6a233411d805f073e07720b0c09902d6073429a80c103a217543e289d1020e0ad405a852908fa08ec25f816103da24820e8c16b0476017c166811f02a20e4c0e841dd92be1ba20a8c53509ce101c0a888f083a3257c37841cd839a175441d87e104761b7c22f848f142e14120e6c05f059608ec59241cb8286238a0b5c09902d6263416280c10a6a21c412541c39546092a0b5c2c5018205ac4c681ad953a11a4125416b8e120bdc47889b281330264524415f88b622da055c4930155026611a8393131a026439f40f789de161a04cc09906da014c08384ef00be0eaa04cc2350985014e05a853509ce101c47882b9056e149c015844700a5017e000809900be0e7405d405f873a000402f80990f7e03dc0af872f04761be40b5850f0a1606b438a816f0afa21042e2878d0fa2233457487bc835b120c000805f0df202643df836d04de1d7439d814f119a1ef20b5c05f000202643df80f702be1cbc11d86f90416139c22880930f421a5c1db84c702520e7c3c688cd0f7a251c2e385c50ab615643e880f311c228245468ae9042a01940f0856681ef00043a3805f8726017a053c52f0a56291c2978a5b118608ec0d6405f82d6017c083829303860a3c053839d020e27442e285590b7e1f7c52d84a900ea072c3438793073e21a43c2823b08a2119437887b1041603da0e5c10713a217142ac85bf0fbe296c254852f00ea221c3458797073e21a43c3823b08a223343798b210f6a03de47080310aed017e1ce8001051e029c297816b0126017c0d0826f01ee081c0be880e83870b140b58223037e029a02fc52f025204cc0e5899b0f5e017c13881c28397221c1df41c396261434486831e837f03041ce839f10d2092c234893b0f0a23c43c341ad88960582053c099051e0e4c1ce80a682d70e4c0b5416182c208ca0d0c5290a1e2464532850d033711dc18f417588fe07b425f416183de05820b5c099051e0e74525816b0e4e08d439f416b910e)) (q (ReplayFast.packedGroup 6 0x15520fbc1fb0e561bd458c8b2f024506360fd8b2f031905c610580bc813f027c0ee81fb015103de24b8412813f020c0fd872b04121d6410d809f044e05c42ab876d0c9e14ec07b87ba813f020c0fb809f0dae092437a81fb0e56091c3b68b2f025e082c40741f784121d6435b839707421ec4273878906f20c0408d82370eda05c604180010f7a05c404f86d7025e07ec39589b1041607da0b8c1fb0e561adc4e78170844b1d2c0f842098e8607ec39582090e2208943dd81dd0d6e1e6c3bd868f00aa1e62112c1dd0d6e0824388808303f61cac107876d02661a040f8420f84ca24ba104c6910dae07ec3958075014a08243dd83c9010607ec395848f0a0a194c2e4822b165e07da104c26f03ea143a102c1fb0e561db40f88b090baa1ffa0fec21b04a507ee11a874283f3125427d40cd819a09420fbc6f504721d0a0fac53b0a72222c00241f18002011c3de41e98b8a1f444b741dd847a1d0a0c6c7bd0dea09240b8c0470d6d03d63488758807b1ccc11e849308be080c353816f038219d43af893f0c3a17242de85ad157202640b885d109ae08742a3859f1586124c01e81c512da076c07a818c810f021c1e241d9874a136a0e8c07503d1072e0bb8122838705ac11241bf87be0df40df81cb038507360578700839714c41ef87c906f20bac0ee41c387be18a40df806d86f20bac03641bf8a720f7c18e83150f92143c24184a704fe09bc2ef81bf080a28fc46e80a5027a03920dfc72f0eba0bec27388cd0af2053c3de41bd893e071c1938432835b063417485e50b4506ae06e81a18b8a1f445744197806a148a0c7c2250456086c046874904e21b1a091c5a5085902463b080910ed60bdc1ca8122831714e4297813082f7118421840af8942065a01ec2250456086c04680af007a1d220b0c07508ae2a044d341318aea1dc2092c76d0eaa1d82048c2430121048e08d8768821308340fd881a81ff178c2fc40eb820a064206fc3ed15d5037610d87f2817b04bc16940b180021eb401586ba815f024c046876707da1b1a04cc203024902564a0850c8123001403a871a80fb000429d870080f705dc0cf404780560304062800f008e1bbc03e86f101fe01ec13f852f0bbe02941c0407d808e0314007802b0dde01ec13f86df04de041c10d852f0bbe1af4094808d00ea030433186eb070603e443486f308a2089c4d885bf0aae07f410787df0bae0e843f689e50f460a3c2a686f514b617a425482f280f714bc589850d0a1e12841ec89dc808f08ec023405384de04c2023c00f008e030404a82c5048206f40d68838808f00ac14d401585060ccc20b850c801f014c37b800f020e13bc33186e70dd6011c03d85870ca617742e489e5002a1af409488c105a60a4410781f513b1005627785870ca617744f285c90cc61b9c37582350dbe086c3f3822501060244043816d102a152c37985eb06760c6a007c0530dee198c37386eb018a070428a824d00f6005437882350dbe123c31286bd0252023400786530b0e298c282895109ae0f3c11383110b8e155c2b585850ab6175c16682d3015e03ac063400f8252177400782cc802b01ec15a80530dee198c37386eb0cca031405a86f3026608d436f848f118a1af404683c90132141451c80150ca501ee370805384760424029807b020e05ac05887350cda1ce43a28741149a1cfc09980bd00fa0234048808705220a4c06e858681630424162807b020e014c11180c10a6a2a740d6887108a205ac03a87350cda1ce43a28a4d0e7e1cdc3a1848f0fae0d542c382f102fe05b432486530fbe136c2ee843b06d2279425887da80f70424029804700f606f41628223018206b440f407b81620424111807a816303140848053013a02c404e8223058a03040d681230c5502c64b283970c55014e0848047018202c429a8053020e05ac3a08133017a020c048837d076e1d1403a84ef109a192432989df0bba172433682cd13ca0b4c11282910e72083c1a340bd8266089c2ab85d70cda279439a873902f61d12029c0c1008e02c429a8109018a163c4cd874100a602f43a2405386fa0dfc40c832f00a60fca05ec083017a02641e486c2817b1b0c1e48b090baa0b4c39a866d0e72005424786530a09014e08d80530762037c15c80bc81bf037c1fa41098476162a06fc25f089206cc25f40b194fe21c41874047816200ac02340b180561cf2034c40b076a2014029401583b202342e485990456089c41b892b043a00540348109152102be0468161015e02c40c582d3162a17542c987c51612089c1e7821d01bd003e04681610bba003c53082d2831707f410782a082c31f9c14981611362155c1e783c1031503ae0fe820f05420424075800b0085003e04685dd0b9215742cc82d30456089c06381fd041e087410f800f0542150c084856501de03ac1e7804281bb086c03a86490ca6172c2ee85c905a60894107856f152216240aa84db04a60d9c06e40df8a9e1f2c2c6801501bd05ee3f381611362155c1e383bb031501f610d84ef059a174c2ea85cb0f8a1f8412782510fce1f3c42684fd02aa11c403e83a70122191a07fc3970de5031607f80c5047608d435e86dd02f61b7a0b0c84d0fd21f9a07fc0ff0dc1025604a886881ff031436186fd048205ec38b40c5805603140b0852f02a203fc083823b0dde1b7436f821b0b3a) (q (ReplayFast.packedGroup 6 0x26e210809a851b107c04d428b8836026a144c4230135051e0a3809a8293052404d413b8276026a09ec13d01350a1e1eb809a850b0f5404d426b87a6026a12fc35d0135094e1af809a844f106404d42198812026a108c40501350816203809a83d70f7404d41cb87c6026a0dfc35b013505b61f0809a827f04fc04d41438286026a0b0c3e7013505161ef809a826314c404d40f98a7e026a05ac1450135015629c809a803714d404d40058a7a026a001c0550d5a03e4001800500361d8c0f8878100021e84111824b07320e843c980b50135006e11b87388007006c001879d01f206ec375412590f6041a07cc2490d5a064c12287630002011c3d04005800a0d0c19f833d00ea123c229881c803714d429f801b0f41037e0dd8046816b20d411880b4800b088c3ce8005003a1e0402a86ad07420e7c1cc809b0f1e1e4c07c87a10236000411b8762800b001402ac23d0e71006e0008762800b1e74356801b0a72139c29c8343067e01d422884690dd605840bb80050906124c31387070b92190c3a7821b0f9208a4049878e80371e741a1833f00ea000c53f84e70dd611440b08177000a120c24986270e0e172432187cf0e9d000e29d852f0005001619f83430875000e0018005003500f6439833310c5006e0008852800b000c0008075000a02c402a803d01361aec2a0801b0416024200dc4f902660db434b82d30baa17643e2883b0c062ba40438adb0036120c43986db011a251c048c8b90df1006e22984cf085e2b3c1a7801b02da28f202ac09b000601d40028001163900f6001800100ea0014058809b0d761f0c00082fb09ce15e40bb820b162a1b6c01c85df10f61c540d58106807306ec3df400380061dbc0dd80030a821b9411d82050dca29fc048400381361dc403a80050262000c083821b09ea00e401e88650012020c11385bf123606fa01ec3ed0ce21da41fe84f50436089c2df8807139607e201cc6c70d4e023410d82270b7e0e5c3b486a70ee213d448d83a100aa1d82001c4f9000621fc0048701007200f4372400381be04c403a800504461b1c09280030399037e09881cb0e02037c363812580ea0014353809b011a00f40be84930dca0e5c11587690b8a1f4411d83a1159e04920e5c13104de21cc098834b07b21914073409b8b660ee4379809b0377123c22f81ca834313bc10840fb8a0623e2038c07103d603ea07fc32105d203fc1ac41978416123c3ff8a390baa175c1e7883b0fc216a42178689141206ea04dc09b0b6505660c98046814f05cc4ae4089831a022204dc0a70f4e271c015809b0d69029e3db80a700022b4c0ac86f3000209143b5415980021dac0ac8135041e041c10d821900021dac0ac813510ba1c3c107810703e2091c3c386b5006a03742e28559040624b20acc0010ed60634387886b0daa091c35a8027011a05f40d0822a814f1edc3dc80bb01361ad40ac8107014e094c12f876b032e011a12fc279031a04d444541978f0e064c590819684a7056408387b90bbe1b5404d86b5011a070410d868b0f2e07c4434845108d21bcc03b8177044e120c24885c70b8a155c285850d0ab615642eb83b704f21dac4cd8b210e9a03cc164819f141206240328566814f1ee43db80bb0136056408386b50e1e27143b580c5014e06ac0f840a782de07fc10d8787014e25c20acc7b910f6094c154826502b1094e3dc825f0e1e21ec36a809b0d6a1dac12980c484bf09bc321844d1115094e046816f058617142ac87d114a21e1c57481f0814f258c2d3409d836a02740734007800e029a127c007118907e600381f8849b001c4684239800e238a112c0071111084e00382ac83d7001c0f54209800e0a92030c00700c10026003800882eb10e40ba4055883a0152048c4390121029e0538054840b21c402a41fb88720cb20fcc8ad00a907de483805483e3233402a41dd897601520ecc4b700a906fe213805480b310e42354057888e0152027c439097d00a62278054804f109402a401d88720bda003c1d903ba0934337805900ae00a401380070a2a07c2003c01d000e20a40ee866f046a19ac11e823b0c6e199402789bb0c7d013e027805900ae00ac41581bf0cf600d41058522803b007433b81d9846e19ba00ec007000218a4027805900ae07dc31b802b10561a540ee84ef0cde08d4007866b043607ec329801d0baa1f14418401d83ba13bc003863703f6194c27e84ff065207e4015821b00ea19e433f801d13ca284c4f1854d0ade152430285bf0ffe07641e841fb8cf219fc00e8a1483f3077433781f9051e24420fcc21b09de19e433f801d0fda174c2ea85cb0f8a1f84127854909fa11c43ad41f7847a19ba0f8c2c104650776337805900ae013c2e180270052230c34c800704660a8c0008828813f20ec55b405583ba015437a86b703e209143b640558326027c35b80550f6a07ec3b9876d005600043d487bd037e03e44c440f5891e07e202ac0550411027e0fb87ba80ab027c3dd80550dae03d41024055813e1eec02a80f5848a07da02ac1fb0e561e6c3bd868f0eda01540f882250e22175410980f4813f1dcc04f418d84f22bc204fc09f03f61cac3b6802b0f520fb436b800103e2082c0c68b14840b027c1db81fb0e560234102421389de1f143f0808704261f3a0fbc48f03ed027e04f820983ba1ada04fc09f073a) (ReplayFast.packedGroup 6 0x1a1414b8335066e074a02cc05700b2041c02d80a514920edc51240a5861e016c02b80a504861ae2052c20b091e0ce4121869a80df011c34e405b80ae090400782430d3901661338009036a1a1404e4057847e0a2a028c6e114461d12014c2430d4d009601281cb0191009650181610d9d001e0c389028007000c028872e8007000c25686a08007000c1d08007004a1c9c10285370a56084c0a4809b00f20cac15585270182145419880f300ae0764055899e804b0e640014007800e00a400d400780060e8400182fb0e36056401584e700b203041258b25004a01bc0fb848f0dbe118c392805b014a14a410c899f0952077400381eb04be13241448639040e17743ff86c081e7000c17d86a1003a044409b40a5842209ac03c82390a550096012872d05f6029438d84ad0d4200ac1598724817f217403e40a58e5a12b435080a501e602fc12286de81e709e418b40bf806a051422e807d0926080c0b9892d0b4e20ec53540a58e4a12b41a8405180020afc38d404384c201f2014c3a100050096396852f104e00040fa40038e2e000c38f82bf0e3608f435080010e5e0cf436f8b25144e21a4585872d08be123c3a585d70bb216a430184c9099e12a41a68029072e0142001c2bf0e36000439780430a5e1cb400d833d0dbe116c38e8025095a1a84015813300061b04127807d062a287a012c2bf0e36000439780430a5e1cb400d8717067a1b7c38c8a230049010e15f871b00021cbc19e8b250e2e010c396806f091e08f435086df08b614a425484c90c7218c42ee883b0ffe28ac360807d049e0cb438c406f8e360004397828f056a1c64277834480b7149c29584a9051e0b5a021c2bf0e360004397805b00de016c23682bf0e36000438b823d0d4200ac38f84e70e5e0cf436f845b0e3a19a4052828f057608e415a82bd0462018c38c80430a16222c250807d0f9a0694103832080870fdc15f871b000200ac392871f0e5e0cf459286df0e3a19a41db814507da04cc19281a50d820b2c1c585d50bae176c18085930b52183c1bf8a09082a020c1a780ef01e60354021856b0599029602d82bf0e360004529872e80b70afc38d80010e2e08f4350802b0e4a1c7c39780a5009e016c0f781f30a5602fc4478347133d02fe20580bf0465029615f871b00021c5c11e86a100561c94397833d0dbe1c743348ae70a4e1c641a4899f04220ebc54481a5111620bc052434990ae0d1e1f483788687120c249833f8c8601f219cc3c906710cf60ac8166867304bc51c43318e5e14dc27342bf846e1c5a148c27900f9081e09d820682f705b4144411982320a42043c0050a21008e0438023043a13aa045c08b057d01f603e86fc82970f243ff85d50fc2148203ec2370e020cf419886dd00fa08d419c407d867a030427c807d117a1c040a583310e161b7419f86fb13ee167458a86bf10260fb40bd850a868303e4273433986721c4a19fc2350df90cf634f823d0df90cee1ec8378867306ec37d407d8e2601f456d417b82f61b7434f8331048a1c02198c00102b21c520bdc50706720cec19885c50fa205dc0bd433b867205dc28384870dfe1fc42e287d102f7120c0f8817b0e090ce624189a70c3a17241988487029e1bfa198c6fd02ee08ac046823d0d3d0cbe5658860865b13bc510432989262b3c41e8756864f086c4244325875e0a420a3c1450a2504f60a3813d00c10c8e0a3825301350c8612982888637058428741138226018218bc145000a143a0fac7bf03ea02ea185c49d061507d604881f50e5e0e8418b41f588ba25b40fa831b022e1c5413782830eba1b6c3f8831d905a05c218dc1770c7218c42ee85c9107605c43e78ab7090e1d720fac39b12da05dc03a820b08ba0e8435d81f507da1b6c0978171101a175417f899085cb0b9417b4319846e1d1a18bc2430d750c3e3fc8008861705f409142d181460c3a159c145056509460a2850a815723dc05540ff8c061f4421980ff099d081e0a18060805300a446b830a83530a140e589fc834f072c28541a588be05cc1038493026628742a885d30baa176414d8031005e172c2db883b0c0607140de84330eae069c0d481a5147a0ba425482210bc2296c16882c1051e13dc06b8250862b2a942ea40d181a2035417b4313809e149a188c315063a129216bc20b12be123c22f8a5e81c713bc3f540d9840a14aa008c1770b4a1fc410d85bf0b8a172c2ac85bb0fa201ec0e281c7086e06f400881a505ea019414982d701b20942038c0e300e10a8e04682a2861f05b41be430d85d2178c15f419789420c5a001c003032d0bf600189d68213000c08440eb800603aa17bc0030f950646001819085eb000c20142f3800611d216fc00305bd0086001802085e3000c2bb42eb8006206a16bc003119d0b4600185ec859f000c2f742cd80060c42026c00300990b06001856c857f000c2f842af80061532152c0050549062e29d818a855b0b5c14442a3840605bc45782c2851708d439941b987261da20a5c69f00561c02088c2050709000e00182a281cb09ac146800906fa01e41da80a1014608b408880e5029601840dc890a80f30a3403c828a854f072c15042a583961442151c721046a1ce2150c285063d0a7e0a2850e8537117417e4023804627e20f6c49303d90a660a284e2852f10441f9429588220fc2148c4110819)))) (q (q (ReplayFast.packedGroup 6 0x53e135837c811f023c0468724829b05140d4413f8dca00ac377402581d2009209bc37d0147028c0394121847e048209ac479035d0486372800100de00e208dc05503e1045e2878285039a143208ac31b00e5039609f807281630be40394091831a0394150850e80e3290c039406d829e01ca01ec16d00e500e604881150e5e02c408d81170d7600f4105802b0f5a01cc3bf869708be00e4249806907da004402a88790eb900f601587ad022a1cbc039803903da00f42ab85d70e96015201ec1a5022a1cbc3f8806d0eba01c401e4117847a1d1a058c11b00e61d1c05881170f7d02c63b8827b12da204c058411b8e8e046c11b87708237082c08a872f02ee2c5411e86ba822f04540dd872e81f70f3404b80fa81cf04bc34040b186321dc411e80b0816b02d403940e58396084a057c0c900e5021610180bd0bb2180c2eb85a90baa20ec2db8593005605cc22f8493022e28240de84330132044c0e2820105d2078c0ab84730bc228f418685af058202141de8121036102ae3f88106814307ac16c40438086096204ec13104a101f627b82e5086901ce039823d0d8501ce34d86c3046e1b1c01586d1013a08d4050801b09ce114400180730cbe01f414c885e81431a6c363800300e61af4330806982ee117c099802b04161d2c40685d5006a1f14034407d80e601f435e4053891e05cc029409d8db6000436382370d8501f60dd86d880e70924122869b0d8e056400086da80db020c051800915a21cba034c83b0031017e0c68b0680b7003c0014059830e1b82014c6b900561eaa007c23f0052003a029c8c70e95003e007838e805300a401584d28053003c02f896b0051003e02b800f02c900760d9831e801f07e402c801d001e085c0e481fa801f08d4029811902ce041c121800f0d45014e00e805183fa002200ec059048607e402f80a30012055411a8241045a01a4029801d0d46016c028810680a70164004822d00d2090c120806f046a058c21480a303f2017c03e805304ba0adc0a6831280d3085c04e888a80b307e402f852f00b20df4050800900e608d400ec11b003a01a4036407383f2017c297805906fa00240b181550142028c11a8241045a01bc03e805301ce089418880af00e6061203ec7450472041a007c74509de01f4007409d836604d202fc05f026e08d43a281530482090c11f805f0232059c083828b049a01ba02fc23f02a6006c121809d053e0124055805e813b29240a9801b04660e3c072824f020e027400440e584220392127c1530482090c02b806f04660e3c168824d846a08e6277807d8d4601f4361423389a608fc015828a82a708d40a9805680fb0b1c3ff405f80be01f2019c03300f9016e02d807c832f065c03e4217950a01f2109c84300f9027604e807c807b00f403e41c183822b620c6c18d00f907f6326807c802b005403e40c5838203120dbc1b700f907de1a5807c83eb0ccc03e41ef90e601f20f6c5df00f907ae126807c83a723ec03e41cf8be601f20e4c85b00f90116022807c836b072403e41b3894201f20d7c1c1094d0696141807c80970704025418583a601f20c1c4a300f905d6137807c82cf099c03e4155830601f20a8c21700f9053e13b807c829309b403e411984fa01f2038c3db00e102be0e7807c809f07cc0274089836601f202fc27f150a143c14280ae80a7096412b817511520464296400d846e0032019c27901110036353897f0092017c00086bb00a608ec34e8149001a053c019400d8d3a082c02f80010d761aa434d81510d4a05542418167001a128403e845f0021059e27c888b030a0a0c08f807d116227320aac50b004e00320a4c05f00021aec029823b0d3a01240f886ab08c605240a7c35308c6082c09781710bb2176c301860f0ce623ac25484830a4e142c1fb88ee8293082c00086bb0d521a6c0a885df0d4a01f4249801080bf14bc29d805e80a708dc35380010d7608d4350823b0d3a116c487805300fa124c194814f09521a32029c2370d4e000435d823b0d3a082c02482350d42014c352814f0fe2120c2ab850d0bae0a0c05e869a826f09fc03e4113840629da045c493127901e623d81f880bf1aec00086a68093015412a86a700021aec024807d00be142c25084a3063e08442958527051a01e40f9811280bf0954353805500be1a842738451026e1a9410d80750cba1aa41db8161028a0a9c34d86b108da2b043f385bf0b8e17142ad86010ab21f4410a808b06ea0b8c17386ab03e211a434e84db041601ec546807709ee061c17e80d10ac603c40778067006d022e1b7836506c6022c423405f809201f412a86a700021aec02a8a8504fe017a09bc04900fa095435380010d760154137864300bf222c25082a68093213c02a80490d62139c228814512fa1a740b9885f0d41012612a86a70002015435d80490d5607c4273846909261a742fe81730d46187411a85c90d421fc4537810702a21a6a024c13705f6012412a86a70002015435d820509ce149c0b3805e826f0954353800100aa1aec1c886b301b2044408382b50d4504460f687d301b903560b7849303d20372026c04d05d616d41de80d509ee03bc2c885950b96155c0fe822b02aa06ba079c45b095e0d4c1ab83fd07fe0bc2012c28700490326127807c80b3016403e40ab80560e3a052c5c913a1016e1338009036a) (q (ReplayFast.packedGroup 6 0x5640f5406382c2023c03140c7824205a205bc0c50a1902ce0a4808901c2096203fc159016d01de089816880e306a40384075835204da039c9d5045d00e60c2803880c7069c2874007841e001a02ac073036a096a026c177113a10da016c007022e1dba003c1f90516001c38d4017834a143a003c007026a1b92003c007002205dc2298675009a00b42c987c5107602ac4b78ae9086a0d0c0ba848309220b8402a80b30a260cec4db83b700fe1a9c0468ab9025608a41d0821d036e28f4065801701d90136229804d134e1864319861d0b92185440387df000e00440d4817700ea19d4031851300ee143c0e6805512da2a2425788910106035c11484d70a3501de02689a70c3a17240318007002206a423d8af280c706940d380dd0e91013600380110352120c24981a50a2500b62d3817708a6001c008875f0cea00b425484af12da00e40b4811d0e6608f407981310d4e1d240558061011a086c19385c700c601dc2ad848309221304128850b0332282409583b7030e1f62016c6310b4e18840bb807508a6001c008875f0cea10ec21e82ef030e0624399810f047a120c24284910d4e023402684cd11c228244b8834d005a00c43b0830705c210d430e87d10b922ae406682290a960bdc0a384d709b20abc06783fb077a0eb2026c6210e6608f4353807508a610f40878491090a120c0c48631017e1964306875f0cea13141068195009a031c1a181f700aa0edc09589730829031e03a875f0cea1d24055821b09ea264c2df84db13960a741d48108809b02343068581000e00443af867512da0944285833f02560edc3a480c7082a0434026410f800e0044399823d0d4e023431880bf0cb205dc03a84530cea269c30e85c901561f3c0ba822909ae043c4b680f30a1e074c4994117826a1b9414581bb0e35024e254828f02d1001e003807f0d4d001e09a86e505161c6c0bb845f00ea0db43af86750182024c1cf8761035a123c248876f03160d0c08b8749043608a42df87df073a046c1258179000e07240dc40078fbe074400382f2839306140b68039046212a45438386822f024c30e85c9019a0e741618116838305dc0f441ad851604d438d86e502ee25bc14581350dca1c6c0bb8a44826b08ec39940fd94ca04d4286404f8072013c0b640e981d20a52039c0fd00e5046608c8072834b0694039413b827601ca0a1c14300e505860b08072827304e40394045808a01ca0a0c14100e506a61f68072834f09c4039419d84c601ca0c7c28100e505ee13d807282df09cc03940e181c201ca01cc527007105b6295803882d314a401c4159843200e200dc01b0071054e0ec8038829f0adc01c4149857200e2098c2bb007104960ee803882430aa401c4113855600e2079c2b50071037e299803881b314dc01c40d789ba03ca066c047031d022e22f808a817f117c089400789ba001a05dc0bf002102761208120802300443b34069932e065c0d3404780d2000401c80bb02620364023802b002202742e2816d0fe20494039409d800200e402380bb00d200ac008886908a2027424180d903fe05bc2ac85bb0fa228240cc8a5103ce06f42fe843702d2076c0d640bb8266000401c806901b2011c4e685d50f8a05bc015801101760fb429788790f9e041a05dc0010072011c03480d900e60234073406980d2000406f8038815b0a4c0664069800200e4023802b0d261df4105806902ee117c05d8149029e020c11585c70b8a15643e88a8d14a2067c50489c90f1600c40f88acf0312061c21a849105d228f418685e1043e0dac16080ad01ae15c20a7c02b06fe00420a4c0010d2600e40238069017600ac008845f02ee0b840a4814f02a606743c5415385c20b140608223000200e402381930056004412584e702ee223c1828153086a18742e4822b011a01cc103817a8293000401c80470056004422f817706ee217a078c211007103660158011018200760a4801d07b2000401c804701e207bc0fb807301b2041a078c001007200741ec80f1020e05d444540f18292120c0008039008e0db43f881770b8a155c2eb80d394261564105874b08be294450480fe803b034c00e810700e603c40a4c00d0d4503c60008039008e036610589c081a705d4059831f03660cfc00080c58a5e00e2059c3e9042500760f781f50039023e098803880cf03c403380ee8103020401c4089829201ca00ac26900e50046268808f002a0224574861d0b921cf40be82c508a6124c0e080010eea2094059823d04761ac437781a9002102ce0448453002a0c2c3d54089802a124c16281c1000200e43ba80890a5e1344059811b0f06117428b86b1008e0a8c008c07300220a6443c810681671344047c517002a000401c86830d6201a40624089800200e43d584d103761bbc0ac82490d610206044887680df02cc1754015802a008628b86b0802b000401c87750d0603040ac800f000601bc105845f02ee06ec03487ab017600540398129011e06a42df85c50aae15643e885d7141223845468a5113920b2401881e10f060a3c0f880d9134e061c3d284350922008416f8a3d061a087c06980808353088c047822a830b081401c416d811a0b0a0b3c1ff154a1754165416583fe0a6c05e4101820201ca064c0730192041a0b1c3db00e50096012807282ab0b440394153857612e2014c0290edd) (ReplayFast.packedGroup 6 0x3414880df016e060c0d9850f01d20ebc0274019801a03643ca8011001a004e036818d14ca02c4287401183f2003411f800d0006004406c8ae90c3218cc0d58107018e12a405f4011800605f400b849308a6004409186f68023000c00b8ae90c3a172400680d900221a740be8019004205ec13280128033000c03b80c70385005e122800c8027023419381068023091c006c00d048200b40068003008e04b2006c00d0dca00a416e800d801a00b400481330026117c105801702e6124c00880bd0aa2175400f883b010a0b6c2194011805a00ac008804700ea000a00bc02d004a0036016800d002e0024249845f025e05cc0ff82d302ca20342e985d50bae176400f85cb0b6e20ec2d48603040207140e38433037a026426481df08e600fc16d8157006e15842af85b10a8e0b3c16081b1044213dc05640178026005c00680c5031e03f200bc02d001a005c00480030032025c0734017805a0034004800302e607fc22f8493158e175c31985b912920b4c04580bf038e049c1a781e505ea01ec04f85a6801b003c009800d002200b400b8009000600660bb812f08be082c0b8880d0baa007c00c401780e20074350400d801e00b40048003001a0c7400b400d8026009c11e800c804f03140d2850d0a1e058c0cb40138026009c3728029808e057436f402780260024013876f0d261df40148085004e004c3b78047001e1cb2014c02700261dbc00480c1005200e40b9845f0926011c39680a3102e10cc30e85dd03a900e63b780c10052011c39680a3023201ca013c013005a009c0a58008804f004c016800900a600ac00880470006028c08c805080270b74009806a80331f1441d843505fe0062009c063046a004c351400b81520402004c009046e002a010c0210a19002e0048103004e002c0b6402194ca00f2005c0f10082002c0048103004e00840248169009600240058275000609940bd8107020605a40788159009a00e4092831f00c2072c12f82ac809b0234193404b858a143c0e5819b0129010600580090206009c148850f02da040c0ac8227014100f623b81ae804f002411f80090016048401e810305aa0b14001816b012a29940d78181004d00f616a81030121002e0048245001500ee05a806d05b100e60a981688017002411b8745001208dc00586e1001208fc0018039011a05dc11585c50fa2036a01cc309001100d612386a28063006c0014021848e002200dc17708be123c07d400b8012040c05a801b001600f4010816f01460404176828904a606fc02540218006006c0be800b001208dc1a084510dc21d1424e802104062b1c0b585b90a8a0372010c03d0682114424e8a690099002e004823f0012212c00487650006002c00d80090f2a05f424e81c10af9002e001801b001200c401082dd08be002a018c05d01ad002e101849d02fa236c46f8ac70b4a283c2dc81c7038a019400581a3008215a42b1803702220374083401b80121e540078009000601b405a82370dc2006c2478177020e07043e7402f891e06ec3e386ef014a194a00dc1030199002601680090326006c4278047013a000a012c04700b5006e1248008802b0224079400980121b940ae8003008e0b72004c009005a009400d80d70252005401c836d001e124c22f81ff02e615441698031006a00bc07f85d8803700b4012845f0072003c55281670c620a3c05f84a9003605a201cc06301aa035a012c243005a117c00a8013000608f410581770e8a006c1288483158e175c319895f01261322009c1bb0025005601680090022005401580d70092020c249845f03fe05cc1e68aa501ee18c43ab88750ca6193c2de8619040207140de848b014e057c0ef8359097a12d200ac2430036004400a800908be00940c28323007205b40f9813d00c2026c03f830309cd00960c280b900061cdc00b85c50fa2227a00ac01100c6005200bc17714dd0056016800908be08f4001801507221cdc0bb8a6f0b8a1f4400b83b70e8a046c52a850a802f05dc53785c50ab2082c0cc87d1139219b41b085c70c02156c04b8179042a0dd416d87450236269c02c81890686041c0b5844101a213dc03e806700de15c200ac23d0e7d002600b80090dca1a74023813f02aa1b7a004c017005a009400480d7008e292a004c02d0376000c04780e1002203b4051803d093a07fc0b9803b020e0054004811f0276050c16980610baa053c2db8608807712740b987c70ca619442ee80d2801312740ff8173020208bc01d81c7107e00242db84ef02b617540838a7d04ad038601580ec81af012435c40b381460142047c017005a02cc012c08f02c2012401280d5808e000a059c02d0166000c02381bb0d7102ce04181550021020e1b680290103003c031c1bb0005005e15880e1002e004c02e806301aa041a012c18f0a1d005e07080250dee023c00b402581c200b422f800f000605dc0728025018203aa012c1770f9e00940448106804b05dc11587cf0106041c04080b300c201140808161004a035c3a240eb841617142ab85590bae067c0cc895f05a60784075401782c2005a079c08101660182070c0e1002503b60ff8173093a117c55281670baa169c31882d30132067c264810503c60642070c23d03761b8206ec121033a095a06bc0f303a5033e0a081390102018202ac0e100a90336090816d05b2))) (q (ReplayFast.packedGroup 4 0x91c004801f0002001c01680f9002e001411b8245001e006c00583b70dc2005c007800302ee0042005c0b500da00340058208801b02d4006803a8037005c004801f000200b41228237001e000c003810702d6030c00b800f000600bc34e4011801213a407a400d80da01540f54007802e0024000802d000a01b407c81150f2900160048001005a005c002800f048a000c11b801b0dc100160048001005a005c00280f9046e1d14003818d050a01a2002c00d000a00540184005801a005c02d8177015617143e8896f002e0024000802d090600441488005010e0a941428237031a265a005c0450015007e0048019002e007c02d4021802e02ba00fc00d0376005c11b8745052205143a280f9003b073c53a8196803300040164017801201e400640158012000402b4011801200043ca802c801b0024000802d046e0082004c011001e000c00e8019002200340048015011a04ac1e4848f0a0a194c2cc80ef0196038c08381210085005600b8019002200340d08107003e036400a4017801a08dc00b4021848a1b8200bc0170dc10076001801d0376006200ec01d0019007e03680ce802b048403682d902a2005200ec247048a1a7200cc019003a1e54006401d8022003406f80328033003400c87ab048e1ae41ce8008803300640fc80090022) (q (ReplayFast.packedGroup 3 0x4005873d0012006400a800303f200d4003874503760012003c0090032005c29d829100be0032002c007000a002455f80110215001e0048019000e08dc39a400d8a760072003c00d002e001a006c2370e8a005c184800d001e000c004848f0dc6008439887c70c360046197862d0ca605fc0eb85c9004500363a28011002e01b40068003002e02ca006c1a100190046005873c801b005c064400b800a0e7400580018012000411b802c8017002400080350059001e29d8012800b005c004801f000200b400280f9000e1eac05d818d0299001e002801f001200040168007048a1bba003c017010100160048001005a) (ReplayFast.packedGroup 0 0xc00087348007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h56 h58 h60 h64 h66 h73 h92 h113 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1194,Z2401,Z3713⟩,⟨Z410,Z1545,(R u113 (R u101 Z2745 101) 113),Z3920⟩,⟨Z704,Z1847,(R (R Z3182 u30 30) u64 64),Z4002⟩,⟨Z891,(R (R Z2169 u108 108) u122 122),Z3433,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1254 57),(R Z2486 u108 108),Z3786⟩,⟨Z482,(R Z1579 u27 27),Z2788,Z3942⟩,⟨Z759,(R u37 Z1906 37),(R Z3235 u64 64),Z4023⟩,⟨Z1019,(R u44 Z2241 44),Z3501,Z4130⟩⟩,⟨⟨(R Z269 u5 5),(R u124 (R u92 Z1435 92) 124),Z2619,Z3857⟩,⟨Z546,Z1603,(R u56 Z2863 56),Z3962⟩,⟨Z798,(R u37 (R u7 Z1973 7) 37),(R Z3314 u120 120),(R Z4043 u27 27)⟩,⟨Z1076,Z2339,Z3564,Z1076⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1528,(R u50 Z2663 50),Z3897⟩,⟨Z628,Z1712,(R u57 Z3013 57),(R Z3982 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u57 Z2067 57),Z3352,Z4067⟩,⟨(R u7 Z1146 7),Z2368,Z3632,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1199,Z2418,Z3756⟩,⟨Z446,Z1549,(R u56 Z2757 56),Z3924⟩,⟨(R u7 Z719 7),(R Z1868 u108 108),Z3200,Z4007⟩,⟨Z924,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3443,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1312 u28 28) u58 58),(R u121 (R u113 Z2532 113) 121),Z3801⟩,⟨(R (R Z490 u66 66) u73 73),Z1583,Z2806,Z3946⟩,⟨Z770,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125),Z4027⟩,⟨Z1032,(R u37 Z2287 37),Z3510,Z4135⟩⟩,⟨⟨Z293,(R u124 (R u92 Z1440 92) 124),(R u113 Z2632 113),Z3873⟩,⟨(R u92 Z586 92),(R (R Z1627 u28 28) u30 30),(R (R u56 Z2881 56) u64 64),Z3966⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),Z3321,Z4050⟩,⟨Z1105,Z2345,Z3570,Z1105⟩⟩,⟨⟨(R u7 Z337 7),Z1532,(R u124 Z2693 124),Z3903⟩,⟨Z652,Z1734,(R u57 Z3106 57),Z3987⟩,⟨(R u50 Z868 50),(R u57 Z2080 57),Z3375,Z4071⟩,⟨(R u71 Z1167 71),Z2372,Z3645,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1209,Z2435,Z3763⟩,⟨Z454,Z1555,(R u56 (R u50 Z2765 50) 56),Z3930⟩,⟨(R u71 Z733 71),(R u37 (R Z1888 u5 5) 37),(R Z3208 u125 125),Z4012⟩,⟨Z966,(R u44 Z2225 44),Z3451,Z4115⟩⟩,⟨⟨Z158,(R u92 Z1373 92),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3827⟩,⟨Z500,Z1590,(R u56 Z2813 56),Z3951⟩,⟨Z775,(R u101 Z1937 101),Z3293,(R Z4034 u27 27)⟩,⟨(R Z1049 u5 5),(R u101 Z2311 101),Z3519,Z4142⟩⟩,⟨⟨(R u71 Z320 71),(R Z1470 u30 30),Z2647,Z3877⟩,⟨Z605,(R (R Z1631 u28 28) u64 64),(R u57 Z2919 57),Z3971⟩,⟨Z810,(R u56 Z2027 56),Z3327,Z4055⟩,⟨Z1126,Z2351,Z3613,Z1126⟩⟩,⟨⟨(R u71 Z362 71),Z1536,(R u37 Z2710 37),Z3907⟩,⟨(R Z677 u30 30),Z1773,(R u57 Z3116 57),Z3991⟩,⟨Z876,(R u44 Z2128 44),Z3385,Z4078⟩,⟨(R u71 Z1174 71),Z2377,Z3665,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1233 u120 120),Z2465,Z3778⟩,⟨Z460,Z1563,(R u56 Z2769 56),Z3938⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),Z3231,Z4018⟩,⟨(R Z992 u28 28),(R u44 Z2232 44),Z3458,Z4119⟩⟩,⟨⟨Z187,(R u92 Z1428 92),Z2594,Z3832⟩,⟨Z529,Z1595,Z2847,Z3958⟩,⟨Z787,(R u101 Z1941 101),(R u124 Z3302 124),(R Z4039 u27 27)⟩,⟨Z1060,Z2330,Z3530,Z4152⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1496 u89 89) u125 125),(R u56 Z2653 56),Z3882⟩,⟨Z615,Z1656,(R u57 Z2928 57),Z3978⟩,⟨(R u65 Z840 65),Z2033,Z3335,Z4060⟩,⟨(R u7 Z1137 7),Z2361,Z3617,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1541,(R u113 (R u101 Z2732 101) 113),Z3913⟩,⟨Z690,(R Z1817 u97 97),Z3158,Z3998⟩,⟨(R u50 Z880 50),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3401,Z4089⟩,⟨Z1187,Z2385,Z3691,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z1195 56),Z2404,Z3733⟩,⟨Z440,Z1546,Z2753,Z3921⟩,⟨(R u7 Z707 7),Z1850,(R (R Z3183 u30 30) u58 58),Z4003⟩,⟨Z895,Z2170,Z3434,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1288,(R Z2487 u108 108),Z3787⟩,⟨Z485,Z1580,Z2799,(R Z3943 u27 27)⟩,⟨Z761,(R u37 Z1908 37),(R Z3236 u64 64),Z4024⟩,⟨Z1023,(R u37 Z2278 37),Z3505,Z4131⟩⟩,⟨⟨(R Z270 u5 5),(R u124 (R u92 Z1436 92) 124),(R u113 Z2621 113),Z3861⟩,⟨(R u44 Z559 44),Z1604,(R u56 Z2866 56),(R Z3963 u27 27)⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),Z3317,(R Z4045 u27 27)⟩,⟨(R Z1097 u30 30),Z2341,Z3566,(R Z1097 u30 30)⟩⟩,⟨⟨Z334,Z1529,(R u56 Z2666 56),Z3899⟩,⟨Z635,(R u50 Z1726 50),(R (R Z3024 u27 27) u60 60),Z3983⟩,⟨(R u113 (R u65 Z856 65) 113),(R u57 Z2070 57),Z3353,Z4068⟩,⟨(R u7 Z1148 7),Z2369,Z3635,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z1200 56),Z2420,Z3757⟩,⟨Z450,Z1550,(R u50 Z2760 50),Z3925⟩,⟨(R u7 Z720 7),(R Z1869 u108 108),(R (R Z3205 u122 122) u125 125),Z4008⟩,⟨(R Z938 u27 27),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3445,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3818⟩,⟨Z493,Z1586,(R u56 Z2807 56),Z3948⟩,⟨Z771,(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),Z4029⟩,⟨Z1038,(R u37 Z2291 37),Z3512,Z4138⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u92 Z1441 92),(R u113 Z2633 113),Z3874⟩,⟨Z599,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u56 Z2883 56) u64 64),Z3968⟩,⟨Z805,(R u101 (R u71 Z2000 71) 101),Z3322,Z4051⟩,⟨Z1109,Z2346,Z3589,Z1109⟩⟩,⟨⟨(R u7 Z339 7),Z1533,(R (R Z2696 u114 114) u120 120),Z3904⟩,⟨(R Z673 u30 30),Z1749,(R u57 Z3110 57),Z3988⟩,⟨Z869,(R u57 Z2083 57),Z3380,Z4072⟩,⟨(R u71 Z1169 71),Z2373,Z3651,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1210,Z2444,Z3764⟩,⟨Z456,Z1556,(R u56 (R u50 Z2766 50) 56),Z3935⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125),Z4015⟩,⟨Z970,(R u44 Z2227 44),Z3452,Z4116⟩⟩,⟨⟨Z160,(R (R Z1393 u89 89) u123 123),(R u50 (R Z2564 u49 49) 50),Z3828⟩,⟨Z506,Z1591,(R u56 Z2815 56),Z3952⟩,⟨Z777,(R u101 Z1938 101),Z3294,(R Z4035 u27 27)⟩,⟨Z1051,(R u101 Z2317 101),Z3521,Z4145⟩⟩,⟨⟨(R u71 Z321 71),(R Z1472 u30 30),(R u56 (R u50 Z2648 50) 56),Z3879⟩,⟨Z606,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2921 57),Z3972⟩,⟨(R u1 Z814 1),(R u56 Z2028 56),Z3328,Z4056⟩,⟨Z1127,Z2356,Z3614,Z1127⟩⟩,⟨⟨(R u71 Z363 71),Z1538,(R u37 Z2716 37),Z3908⟩,⟨(R Z678 u30 30),Z1787,(R u57 Z3117 57),Z3992⟩,⟨(R u50 Z877 50),Z2135,Z3386,Z4082⟩,⟨(R u71 Z1175 71),Z2379,Z3666,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),(R Z2482 u108 108),Z3780⟩,⟨Z462,Z1568,(R u50 Z2770 50),Z3939⟩,⟨(R u71 Z749 71),(R u101 Z1896 101),(R Z3232 u64 64),Z4019⟩,⟨Z993,(R u44 Z2234 44),Z3469,Z4122⟩⟩,⟨⟨Z247,(R u124 (R u92 Z1429 92) 124),(R Z2615 u49 49),Z3833⟩,⟨Z538,Z1597,Z2850,Z3959⟩,⟨Z788,Z1958,(R u124 Z3303 124),(R Z4040 u27 27)⟩,⟨Z1064,Z2332,Z3531,Z4160⟩⟩,⟨⟨(R u71 Z330 71),(R Z1497 u125 125),(R u56 Z2654 56),Z3886⟩,⟨(R Z620 u5 5),(R u37 (R u1 Z1666 1) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3979⟩,⟨(R u65 Z843 65),Z2048,Z3337,Z4063⟩,⟨(R u7 Z1141 7),Z2365,Z3618,(R u7 Z1141 7)⟩⟩,⟨⟨Z386,Z1542,(R u101 Z2736 101),Z3916⟩,⟨Z701,Z1818,(R (R Z3179 u58 58) u64 64),Z3999⟩,⟨Z881,(R (R Z2165 u105 105) u108 108),Z3408,Z4093⟩,⟨(R u56 Z1189 56),Z2386,Z3696,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,Z2411,Z3738⟩,⟨Z441,Z1547,(R u56 (R u50 Z2754 50) 56),Z3922⟩,⟨(R u7 Z713 7),Z1856,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4005⟩,⟨Z917,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3437,Z4106⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 (R u113 Z2525 113) 121),Z3789⟩,⟨(R (R Z487 u66 66) u73 73),Z1581,(R (R Z2800 u114 114) u120 120),Z3944⟩,⟨Z764,(R u37 Z1911 37),Z3247,Z4025⟩,⟨Z1025,(R u37 Z2281 37),Z3508,Z4132⟩⟩,⟨⟨Z287,(R u124 (R u92 Z1438 92) 124),(R u113 Z2623 113),Z3866⟩,⟨(R u44 Z564 44),Z1606,(R u56 Z2875 56),Z3964⟩,⟨Z800,(R u101 (R u71 Z1988 71) 101),Z3318,(R Z4048 u27 27)⟩,⟨(R Z1098 u30 30),Z2342,Z3568,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 Z335 7),Z1530,(R u124 Z2681 124),Z3900⟩,⟨(R (R Z646 u69 69) u73 73),(R u50 Z1729 50),(R u124 (R u92 Z3096 92) 124),Z3984⟩,⟨Z864,(R u57 Z2074 57),Z3372,Z4069⟩,⟨(R u7 Z1149 7),Z2370,Z3639,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1201 56),Z2430,Z3759⟩,⟨Z452,Z1552,Z2762,Z3926⟩,⟨(R u7 Z723 7),(R Z1870 u108 108),(R (R Z3206 u122 122) u125 125),Z4009⟩,⟨(R Z943 u27 27),(R (R Z2222 u105 105) u123 123),Z3446,Z4113⟩⟩,⟨⟨Z141,(R u92 Z1326 92),(R u50 Z2560 50),Z3823⟩,⟨Z494,Z1588,(R u56 Z2808 56),Z3949⟩,⟨Z772,(R u101 Z1934 101),(R (R Z3263 u123 123) u125 125),Z4032⟩,⟨(R Z1044 u5 5),Z2299,Z3515,Z4139⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1447,(R u113 Z2636 113),Z3875⟩,⟨Z602,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u56 Z2884 56) u64 64),Z3969⟩,⟨Z807,Z2011,Z3323,Z4053⟩,⟨Z1123,Z2348,Z3596,Z1123⟩⟩,⟨⟨(R u7 Z341 7),Z1534,Z2700,(R Z3905 u27 27)⟩,⟨Z674,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3111 57),Z3989⟩,⟨(R u50 Z873 50),Z2117,Z3382,Z4074⟩,⟨(R u71 Z1171 71),Z2374,Z3661,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1220,(R Z2459 u64 64),Z3775⟩,⟨Z457,Z1557,(R u56 Z2767 56),Z3936⟩,⟨(R u71 Z742 71),(R u101 Z1891 101),Z3211,Z4016⟩,⟨Z976,(R u44 Z2228 44),Z3454,Z4117⟩⟩,⟨⟨Z161,(R u124 (R u92 Z1424 92) 124),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3829⟩,⟨(R Z519 u27 27),Z1592,Z2832,Z3953⟩,⟨Z778,(R u101 Z1939 101),(R u124 Z3296 124),(R Z4036 u27 27)⟩,⟨Z1054,(R (R Z2325 u105 105) u125 125),Z3524,Z4148⟩⟩,⟨⟨(R u71 Z322 71),(R Z1494 u89 89),(R u50 Z2650 50),Z3880⟩,⟨Z609,(R u92 Z1633 92),(R u57 Z2922 57),Z3973⟩,⟨(R u1 Z817 1),(R u56 Z2030 56),Z3331,Z4057⟩,⟨(R u7 Z1132 7),Z2358,Z3615,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1539,(R Z2722 u49 49),Z3909⟩,⟨Z679,Z1799,(R u57 Z3118 57),Z3994⟩,⟨Z878,(R Z2142 u58 58),Z3388,Z4085⟩,⟨Z1177,Z2380,Z3670,Z1177⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1244 57),(R Z2483 u108 108),Z3783⟩,⟨Z478,Z1569,(R u50 Z2771 50),Z3940⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),(R Z3233 u64 64),Z4020⟩,⟨(R Z995 u28 28),(R u44 Z2236 44),Z3498,Z4128⟩⟩,⟨⟨Z261,(R u124 (R u92 Z1430 92) 124),(R Z2616 u49 49),Z3853⟩,⟨(R Z540 u73 73),Z1598,(R Z2853 u120 120),Z3960⟩,⟨Z791,(R u37 (R u7 Z1962 7) 37),Z3306,(R Z4041 u27 27)⟩,⟨Z1067,Z2333,Z3534,Z4161⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1498 u89 89) u125 125),(R u56 (R u50 Z2659 50) 56),Z3895⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),(R u57 Z3010 57),Z3980⟩,⟨(R u113 (R u65 Z847 65) 113),Z2052,Z3339,Z4064⟩,⟨(R u7 Z1143 7),Z2366,Z3619,(R u7 Z1143 7)⟩⟩,⟨⟨(R u1 Z392 1),Z1543,(R u113 (R u101 Z2738 101) 113),Z3918⟩,⟨Z702,Z1831,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4000 u27 27)⟩,⟨(R u50 Z882 50),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3412,Z4099⟩,⟨(R u56 Z1191 56),Z2388,Z3708,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z1197 56),Z2414,Z3743⟩,⟨Z443,Z1548,(R u56 Z2755 56),Z3923⟩,⟨(R u7 Z714 7),(R Z1866 u108 108),Z3199,Z4006⟩,⟨Z921,(R (R Z2218 u105 105) u108 108),Z3439,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 (R u113 Z2529 113) 121),Z3792⟩,⟨(R (R Z488 u66 66) u73 73),Z1582,(R (R Z2802 u114 114) u120 120),Z3945⟩,⟨Z768,(R u37 Z1912 37),(R (R Z3258 u123 123) u125 125),Z4026⟩,⟨Z1028,(R u37 Z2285 37),Z3509,Z4133⟩⟩,⟨⟨Z288,(R u124 (R u92 Z1439 92) 124),Z2626,Z3868⟩,⟨(R Z567 u28 28),Z1614,(R (R u56 Z2880 56) u64 64),Z3965⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z3319,(R Z4049 u27 27)⟩,⟨(R Z1102 u30 30),Z2343,Z3569,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z336 7),Z1531,(R u124 Z2682 124),Z3901⟩,⟨(R (R Z647 u69 69) u73 73),(R u50 Z1732 50),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z3985⟩,⟨Z866,(R u57 Z2076 57),Z3373,Z4070⟩,⟨(R u71 Z1163 71),Z2371,Z3642,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1202 56),Z2432,Z3762⟩,⟨Z453,Z1553,(R u56 (R u50 Z2764 50) 56),Z3929⟩,⟨(R u7 Z725 7),(R u37 Z1875 37),(R (R Z3207 u122 122) u125 125),Z4010⟩,⟨Z958,(R u44 Z2224 44),Z3449,Z4114⟩⟩,⟨⟨Z155,(R (R Z1339 u89 89) u122 122),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3826⟩,⟨Z497,Z1589,(R u56 Z2811 56),Z3950⟩,⟨Z774,(R u101 Z1936 101),(R u124 Z3291 124),Z4033⟩,⟨(R Z1046 u5 5),(R u101 Z2304 101),Z3517,Z4140⟩⟩,⟨⟨(R u71 Z319 71),(R Z1469 u30 30),(R Z2645 u123 123),Z3876⟩,⟨Z603,(R (R Z1630 u30 30) u64 64),(R (R u56 Z2885 56) u64 64),Z3970⟩,⟨Z809,(R u56 Z2025 56),Z3324,Z4054⟩,⟨Z1124,Z2349,Z3610,Z1124⟩⟩,⟨⟨(R u7 Z343 7),Z1535,(R u37 Z2703 37),(R Z3906 u27 27)⟩,⟨(R Z675 u30 30),Z1765,(R u57 Z3112 57),Z3990⟩,⟨Z875,(R u44 Z2119 44),Z3384,Z4077⟩,⟨(R u71 Z1172 71),Z2375,Z3663,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1222,Z2463,Z3776⟩,⟨Z459,Z1562,(R u56 Z2768 56),Z3937⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),Z3229,(R Z4017 u27 27)⟩,⟨(R Z991 u28 28),(R u44 Z2230 44),Z3456,Z4118⟩⟩,⟨⟨Z163,(R u124 (R u92 Z1427 92) 124),(R (R u50 Z2567 50) u58 58),Z3830⟩,⟨Z526,Z1594,Z2843,Z3955⟩,⟨Z780,(R u101 Z1940 101),(R u124 Z3297 124),(R Z4038 u27 27)⟩,⟨Z1058,Z2329,Z3528,Z4151⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1495 u89 89) u125 125),(R u50 Z2651 50),Z3881⟩,⟨Z612,(R u92 Z1644 92),(R u57 Z2925 57),Z3975⟩,⟨(R u1 Z823 1),(R u56 Z2031 56),Z3333,Z4058⟩,⟨(R u7 Z1135 7),Z2359,Z3616,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1540,(R u101 Z2729 101),Z3910⟩,⟨Z685,(R Z1814 u97 97),(R u57 Z3124 57),Z3997⟩,⟨(R u50 Z879 50),Z2161,Z3390,Z4087⟩,⟨Z1182,Z2382,Z3689,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1245 57),(R Z2484 u108 108),Z3784⟩,⟨Z479,(R Z1574 u27 27),(R u50 Z2772 50),Z3941⟩,⟨Z758,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3234 u64 64),Z4022⟩,⟨(R Z996 u28 28),(R u44 Z2238 44),Z3500,Z4129⟩⟩,⟨⟨Z264,(R u124 (R u92 Z1433 92) 124),(R Z2617 u49 49),Z3854⟩,⟨(R Z541 u73 73),Z1600,(R Z2855 u120 120),Z3961⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),(R u124 Z3309 124),(R Z4042 u27 27)⟩,⟨(R Z1072 u69 69),Z2335,Z3563,Z4167⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1499 u89 89) u125 125),(R u56 (R u50 Z2660 50) 56),Z3896⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1677 1) 37),(R u57 Z3011 57),Z3981⟩,⟨(R u65 Z849 65),Z2055,Z3351,Z4065⟩,⟨(R u7 Z1145 7),Z2367,Z3620,(R u7 Z1145 7)⟩⟩,⟨⟨(R u1 Z395 1),Z1544,(R u101 Z2742 101),Z3919⟩,⟨Z703,(R u44 Z1833 44),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4001⟩,⟨(R u50 Z884 50),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3427,Z4101⟩,⟨Z1193,Z2392,Z3710,Z1193⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
